// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What this node and the other sequencers' tell each other
//! (`docs/abi.md` §11B).
//!
//! Only the holder of a turn can bring actions into it.  So an action that a
//! client sends here goes on to the holder's node, whose answer the client
//! gets.  When this node is the holder, it takes the others' actions on
//! [`PeerListener`], and tells them there what it promised.
//!
//! An action that came from another node is never sent on: two nodes that
//! disagree about the turn would pass it back and forth.

use std::collections::{BTreeMap, VecDeque};
use std::io::{BufWriter, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicU64, AtomicUsize};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use knomosis_kernel_process::peers::{
    HolderRequest, Promise, PromisesRequest, PublishRequest, WaitingRequest, MAX_PROMISED_SLOTS,
};
use knomosis_kernel_process::wire::{
    read_reply, read_request, write_reply, Reply, Status, Until, SUBMIT,
};

use crate::frame::MAX_SIGNED_ACTION_BYTES;
use crate::kernel::KernelResponse;
use crate::listener::{ConnectionSlot, PendingResponse};
use crate::queue::{assign_conn_id, QueueHandle, LEGACY_SIGNER_HINT};
use crate::verdict::Verdict;

/// The most connections of other nodes at once.
const MAX_PEERS: usize = 256;

/// How long another node may take to send a request or take an answer.
const PEER_TIMEOUT: Duration = Duration::from_mins(1);

/// How long to wait for the next promise before answering that there is none.
const PROMISE_WAIT: Duration = Duration::from_secs(10);

/// How long a turn's holder may take to be reached.
const CONNECT_TIMEOUT: Duration = Duration::from_secs(3);

/// The longest reason that a kernel gives.
const MAX_REASON_BYTES: usize = 64;

/// How long actions are kept for a relayer after it has asked for them.
const RELAYER_LEASE: Duration = Duration::from_mins(1);

/// The most bytes of actions that wait for the relayer's next question.  In
/// hex they fit one answer.
const MAX_WAITING_BYTES: usize = 256 * 1024;

/// What `knomosis-l1` says about the sequencers' turns.
#[derive(Debug, Default)]
pub struct Peers {
    state: Mutex<State>,
    /// Notified when there are more promises.
    more: Condvar,
}

#[derive(Debug, Default)]
struct State {
    /// What was said last of the open turn, and until when that is so.
    open: Option<(HolderRequest, Instant)>,
    /// What this node promised in the newest two turns that it held.
    promises: BTreeMap<u64, Vec<Promise>>,
    /// Actions that this node's kernel did not run, the oldest first.
    waiting: VecDeque<Vec<u8>>,
    /// Until when they are kept, if there is a relayer.
    relayer: Option<Instant>,
}

impl Peers {
    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Take a request of `knomosis-l1`'s that is not for the kernel.
    #[must_use]
    pub fn tell(&self, payload: &[u8]) -> Option<Reply> {
        let mut text = String::new();
        let status = match payload.first() {
            Some(&WaitingRequest::KIND) => {
                let mut state = self.state();
                state.relayer = Some(Instant::now() + RELAYER_LEASE);
                text = WaitingRequest::answer(state.waiting.make_contiguous());
                state.waiting.clear();
                Status::Ok
            }
            Some(&HolderRequest::KIND) => match HolderRequest::read(payload) {
                Some(open) => {
                    let until = Instant::now() + Duration::from_secs(open.lease.into());
                    self.state().open = Some((open, until));
                    Status::Ok
                }
                None => Status::Malformed,
            },
            Some(&PublishRequest::KIND) => match PublishRequest::read(payload) {
                Some(PublishRequest { turn, promises }) => {
                    self.publish(turn, promises);
                    Status::Ok
                }
                None => Status::Malformed,
            },
            _ => return None,
        };
        Some(Reply { status, text })
    }

    /// Keep an action that this node's kernel does not run, if there is a
    /// relayer.  It finds out itself which of them another node has run.
    pub fn keep(&self, action: &[u8]) {
        let mut state = self.state();
        if state.relayer.is_none_or(|until| until < Instant::now()) {
            state.waiting.clear();
            return;
        }
        state.waiting.push_back(action.to_vec());
        let mut size: usize = state.waiting.iter().map(|a| a.len() + 4).sum();
        while MAX_WAITING_BYTES < size {
            size -= state.waiting.pop_front().map_or(size, |a| a.len() + 4);
        }
    }

    /// Whether the relayer has yet to ask for an action that is kept for it.
    #[must_use]
    pub fn has_waiting(&self) -> bool {
        !self.state().waiting.is_empty()
    }

    /// Have promises for other nodes, in place of those from their first slot
    /// on and of those under another opening block: L1 went back behind it, and
    /// no node believes them any more.
    fn publish(&self, turn: u64, promises: Vec<Promise>) {
        let mut state = self.state();
        let held = state.promises.entry(turn).or_default();
        if let Some(first) = promises.first() {
            held.retain(|old| old.first < first.first && old.opening == first.opening);
        }
        held.extend(promises);
        while state.promises.len() > 2 {
            state.promises.pop_first();
        }
        self.more.notify_all();
    }

    /// Where actions go, if this node cannot run them itself.
    #[must_use]
    pub fn holder(&self) -> Option<SocketAddr> {
        let (open, until) = self.state().open?;
        open.node.filter(|_| Instant::now() < until)
    }

    /// The open turn, once `knomosis-l1` has said it, and what an action costs
    /// that is alone in its posting.  That is 0 if nobody can post in it, and
    /// if `knomosis-l1` has said nothing for so long that the turn may be over.
    #[must_use]
    pub fn open_turn(&self) -> Option<(u64, u64)> {
        let (open, until) = self.state().open?;
        let charge = if Instant::now() < until {
            open.charge
        } else {
            0
        };
        Some((open.turn, charge))
    }

    /// The bytes of the promises that were asked for, once there are some or
    /// `wait` is over.
    fn promised(&self, PromisesRequest { turn, from }: PromisesRequest, wait: Duration) -> Vec<u8> {
        let has_some = |state: &State| {
            let last = state.promises.get(&turn).and_then(|held| held.last());
            last.is_some_and(|last| from <= last.first)
        };
        let (state, _) = self
            .more
            .wait_timeout_while(self.state(), wait, |state| !has_some(state))
            .unwrap_or_else(PoisonError::into_inner);
        let mut bytes = Vec::new();
        let mut slots = 0;
        for promise in state.promises.get(&turn).into_iter().flatten() {
            if promise.first < from {
                continue;
            }
            slots += promise.slots();
            if MAX_PROMISED_SLOTS < slots {
                break;
            }
            promise.write(&mut bytes);
        }
        bytes
    }
}

/// Send an action to the node that holds the open turn, and return its
/// answer.
pub(crate) fn forward(node: SocketAddr, action: &[u8], timeout: Duration) -> KernelResponse {
    let ask = || -> Result<Reply, Box<dyn std::error::Error>> {
        let stream = TcpStream::connect_timeout(&node, CONNECT_TIMEOUT)?;
        stream.set_nodelay(true)?;
        let mut stream = Until::new(&stream, timeout);
        knomosis_kernel_process::wire::write_request(&mut stream, &[&[SUBMIT], action].concat())?;
        let reply = read_reply(&mut stream)?;
        if MAX_REASON_BYTES < reply.text.len() {
            return Err("a reason too long".into());
        }
        Ok(reply)
    };
    match ask() {
        Ok(reply) => reply.into(),
        // Nothing is known about the action, so the client tries again.
        Err(error) => {
            tracing::warn!(%error, %node, "no answer from the turn's holder");
            KernelResponse::with_reason(Verdict::Busy, "HolderUnreachable")
        }
    }
}

/// The listener for other nodes.
#[derive(Debug)]
pub struct PeerListener(TcpListener);

impl PeerListener {
    /// Bind `addr`.
    ///
    /// # Errors
    ///
    /// The address cannot be bound.
    pub fn bind(addr: SocketAddr) -> std::io::Result<Self> {
        TcpListener::bind(addr).map(Self)
    }

    /// The address it listens on.
    ///
    /// # Errors
    ///
    /// The operating system does not say.
    pub fn local_addr(&self) -> std::io::Result<SocketAddr> {
        self.0.local_addr()
    }

    /// Serve other nodes for as long as the process lives.
    pub(crate) fn serve(
        &self,
        peers: &Arc<Peers>,
        queue: &QueueHandle,
        ids: &AtomicU64,
        reply_timeout: Duration,
    ) {
        let connections = Arc::new(AtomicUsize::new(0));
        for peer in self.0.incoming() {
            let stream = match peer {
                Ok(stream) => stream,
                Err(e) => {
                    tracing::warn!(error = %e, "accept on the peer listener failed");
                    std::thread::sleep(Duration::from_secs(1));
                    continue;
                }
            };
            let Some(slot) = ConnectionSlot::try_acquire(&connections, MAX_PEERS) else {
                tracing::warn!("too many nodes are connected; one was turned away");
                continue;
            };
            let peer = Peer {
                stream,
                peers: Arc::clone(peers),
                queue: queue.clone(),
                id: assign_conn_id(ids),
                reply_timeout,
            };
            let spawned = std::thread::Builder::new()
                .name("knomosis-peer".to_owned())
                .spawn(move || {
                    let _slot = slot;
                    if let Err(e) = peer.serve() {
                        tracing::debug!(error = %e, "another node left");
                    }
                });
            if let Err(e) = spawned {
                tracing::warn!(error = %e, "no thread for another node");
            }
        }
    }
}

/// Another node's connection.
struct Peer {
    stream: TcpStream,
    peers: Arc<Peers>,
    queue: QueueHandle,
    id: u64,
    reply_timeout: Duration,
}

impl Peer {
    /// Answer its requests until it leaves.
    fn serve(&self) -> std::io::Result<()> {
        self.stream.set_nodelay(true)?;
        loop {
            // An action and its kind.
            let mut request = Until::new(&self.stream, PEER_TIMEOUT);
            let payload = read_request(&mut request, 1 + MAX_SIGNED_ACTION_BYTES)?;
            let answer = self.answer(&payload);
            let mut writer = BufWriter::new(Until::new(&self.stream, PEER_TIMEOUT));
            write_reply(&mut writer, &answer)?;
            writer.flush()?;
        }
    }

    fn answer(&self, payload: &[u8]) -> Reply {
        if let Some(request) = PromisesRequest::read(payload) {
            return Reply {
                status: Status::Ok,
                text: hex::encode(self.peers.promised(request, PROMISE_WAIT)),
            };
        }
        match payload.split_first() {
            Some((&SUBMIT, action)) => {
                let action = action.to_vec();
                let outcome = self.queue.submit(self.id, LEGACY_SIGNER_HINT, action);
                PendingResponse::from(outcome)
                    .wait(self.reply_timeout)
                    .into()
            }
            _ => Reply {
                status: Status::Malformed,
                text: "neither an action nor a question about promises".to_owned(),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Peers, PromisesRequest};
    use knomosis_kernel_process::peers::{HolderRequest, Promise, PublishRequest, WaitingRequest};
    use knomosis_kernel_process::wire::{Status, SLOT_BYTES};
    use std::time::Duration;

    fn promise(first: u32, mark: u8) -> Promise {
        Promise {
            opening: [mark; 32],
            first,
            signature: [0; 65],
            elements: vec![0; SLOT_BYTES],
        }
    }

    fn publish(peers: &Peers, turn: u64, promises: Vec<Promise>) {
        let reply = peers.tell(&PublishRequest { turn, promises }.payload());
        assert_eq!(reply.unwrap().status, Status::Ok);
    }

    /// The promises of a turn from a slot on.
    fn asked(peers: &Peers, turn: u64, from: u32) -> Vec<Promise> {
        let bytes = peers.promised(PromisesRequest { turn, from }, Duration::ZERO);
        Promise::read_exact(&bytes).unwrap()
    }

    /// Promises are there from any slot on.  New ones take the place of those
    /// they overlap and of those under a block that L1 took back, and old turns
    /// go.
    #[test]
    fn promises_are_passed_on() {
        let peers = Peers::default();
        publish(&peers, 5, vec![promise(0, 1), promise(1, 1)]);
        publish(&peers, 5, vec![promise(2, 1)]);
        assert_eq!(asked(&peers, 5, 1), [promise(1, 1), promise(2, 1)]);
        assert!(asked(&peers, 5, 3).is_empty());
        publish(&peers, 5, vec![promise(0, 2)]);
        assert_eq!(asked(&peers, 5, 0), [promise(0, 2)]);
        publish(&peers, 5, vec![promise(3, 3)]);
        assert_eq!(asked(&peers, 5, 0), [promise(3, 3)]);
        publish(&peers, 6, vec![promise(0, 1)]);
        assert_eq!(asked(&peers, 5, 0).len(), 1);
        publish(&peers, 7, vec![promise(0, 1)]);
        assert!(asked(&peers, 5, 0).is_empty());
        let many = (0..1025).map(|first| promise(first, 1)).collect();
        publish(&peers, 7, many);
        assert_eq!(asked(&peers, 7, 0).len(), 1024);
        assert_eq!(asked(&peers, 7, 1024).len(), 1);
    }

    /// Whoever asks early gets the next promise when it is there.
    #[test]
    fn a_question_waits_for_a_promise() {
        let peers = &Peers::default();
        std::thread::scope(|scope| {
            let request = PromisesRequest { turn: 1, from: 0 };
            let waiting = scope.spawn(move || peers.promised(request, Duration::from_mins(1)));
            std::thread::sleep(Duration::from_millis(20));
            publish(peers, 0, vec![promise(0, 1)]);
            publish(peers, 1, vec![promise(0, 1)]);
            assert!(!waiting.join().unwrap().is_empty());
        });
    }

    /// Actions are kept once a relayer has asked, the newest if there are too
    /// many, and each is handed over once.
    #[test]
    fn actions_wait_for_a_relayer() {
        let peers = Peers::default();
        let asked = || {
            let reply = peers.tell(&[WaitingRequest::KIND]).unwrap();
            assert_eq!(reply.status, Status::Ok);
            WaitingRequest::read_answer(&reply.text).unwrap()
        };
        peers.keep(&[1]);
        assert!(asked().is_empty());
        peers.keep(&[1]);
        peers.keep(&[2, 2]);
        assert!(peers.has_waiting());
        assert_eq!(asked(), [vec![1], vec![2, 2]]);
        assert!(!peers.has_waiting() && asked().is_empty());
        for i in 0..200 {
            peers.keep(&[i; 2044]);
        }
        let kept = asked();
        assert_eq!((kept.len(), kept[127][0]), (128, 199));
    }

    /// The holder and the price are known for as long as the lease says.
    #[test]
    fn a_holder_is_forgotten_after_its_lease() {
        let peers = Peers::default();
        let node = Some("192.0.2.1:7656".parse().unwrap());
        let say = |lease, node| {
            peers
                .tell(
                    &HolderRequest {
                        lease,
                        turn: 7,
                        charge: 5,
                        node,
                    }
                    .payload(),
                )
                .unwrap()
        };
        assert_eq!((peers.holder(), peers.open_turn()), (None, None));
        for (lease, said, known) in [(60, node, node), (60, None, None), (0, node, None)] {
            assert_eq!(say(lease, said).status, Status::Ok);
            assert_eq!(peers.holder(), known);
            let charge = if lease == 0 { 0 } else { 5 };
            assert_eq!(peers.open_turn(), Some((7, charge)));
        }
        assert!(peers.tell(&[2]).is_none(), "the kernel's request");
        assert_eq!(peers.tell(&[8]).unwrap().status, Status::Malformed);
        assert_eq!(peers.tell(&[7]).unwrap().status, Status::Malformed);
    }
}
