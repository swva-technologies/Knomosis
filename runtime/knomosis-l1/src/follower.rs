// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The loop that keeps the kernel's log a copy of what L1 has: the entries
//! of a turn when it opens, and what its holder posted when that is known.
//!
//! In between it goes by what the holder promised.  If the holder is this
//! node, those are the actions that its kernel took.  If not, they come from
//! the holder's node, and whatever clients send here goes there.

use std::collections::BTreeMap;
use std::convert::Infallible;
use std::os::unix::net::UnixStream;
use std::path::Path;
use std::time::{Duration, Instant};

use knomosis_blob::ProofError;
use knomosis_kernel_process::peers::{HolderRequest, Promise, PublishRequest, WaitingRequest};
use knomosis_kernel_process::wire::{
    read_reply, write_request, ConfirmedRequest, FollowRequest, Followed, PostedSlots, PostingFees,
    PostingRequest, RelayRequest, Relayable, SettleRequest, Status, WireError, SLOT_BYTES,
};

use crate::blobs::Blobs;
use crate::feed::{node_of, Feed};
use crate::inbox::{
    follow_request, Address, Draws, Entry, Inbox, Posting, Relay, Word, CLOSING_BLOCKS, POSTED,
    TURN_BLOCKS, TURN_SLOTS,
};
use crate::poster::Poster;
use crate::promises::{Kept, Store};
use crate::rpc::L1Error;
use crate::sender::SendError;

/// How long to wait before asking L1 for a new block again.
pub const POLL: Duration = Duration::from_secs(1);

/// How long an action may wait here before it is passed on.
const TICK: Duration = Duration::from_millis(250);

/// How many promises go to the host in one request.
const PUBLISHED_AT_ONCE: usize = 256;

/// How many seconds the kernel takes actions into the open turn after it was
/// last told of it, or the host sends them to the turn's holder.  It outlives
/// a few blocks that do not come, and ends the turn if L1 stays away, since
/// the entries of the next one are not known then.
const LEASE: u32 = 60;

/// Why a session ended.
#[derive(Debug, thiserror::Error)]
pub enum FollowError {
    /// L1 gave no usable answer.
    #[error(transparent)]
    L1(#[from] L1Error),
    /// The host is not there, or stopped answering.
    #[error("the host does not answer: {0}")]
    Host(#[from] WireError),
    /// The host or its kernel refused something.
    #[error("the host refused turn {turn} ({status:?}): {text}")]
    Refused {
        /// The turn.
        turn: u64,
        /// The reply's status.
        status: Status,
        /// The reply's text.
        text: String,
    },
    /// The promises could not be kept.
    #[error("the promises are not kept: {0}")]
    Store(std::io::Error),
}

/// Why somebody who acts on L1 by what the kernel says did not.
#[derive(Debug, thiserror::Error)]
pub(crate) enum ActError {
    /// The host does not answer.
    #[error(transparent)]
    Host(#[from] FollowError),
    /// L1 does not, or refused a transaction.
    #[error(transparent)]
    Send(#[from] SendError),
}

impl From<L1Error> for ActError {
    fn from(error: L1Error) -> Self {
        Self::Send(error.into())
    }
}

impl From<ProofError> for ActError {
    fn from(error: ProofError) -> Self {
        Self::Send(error.into())
    }
}

/// What this program follows.
#[derive(Clone, Debug)]
pub struct Source {
    /// The inbox, over an L1 node's JSON-RPC.
    pub inbox: Inbox,
    /// Where blobs come from.
    pub blobs: Blobs,
    /// Where promises are kept.
    pub promises: Store,
    /// Whether another node may be at an address that is not public.
    pub local_nodes: bool,
}

/// Who can still post in a turn.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Holder {
    address: Address,
    /// The hash of the block that opened the turn.
    opening: Word,
    /// What a posting would cost at that block's fees.
    fees: PostingFees,
}

/// What L1 has of a turn, without what is in the blobs.
#[derive(Debug, Eq, PartialEq)]
struct Seen {
    /// The draws that an entry may name.
    draws: Vec<(u64, u64)>,
    entries: Vec<Entry>,
    /// The relayed batches, each with the block it is in.
    relays: Vec<(u64, Relay)>,
    /// The posting, and the block it is in.
    posting: Option<(u64, Posting)>,
    /// Whether it is too late for a posting.
    closed: bool,
    holder: Option<Holder>,
}

impl Source {
    /// What L1 has of a turn that is open or over at the block `head`, when
    /// the ballots in it may name these draws.
    fn seen(&self, turn: u64, head: u64, draws: Vec<(u64, u64)>) -> Result<Seen, L1Error> {
        let posting = self.inbox.posting(turn, head)?;
        let closed = turn * TURN_BLOCKS + CLOSING_BLOCKS <= head;
        let holder = if closed || posting.is_some() {
            None
        } else {
            let address = self.inbox.holder(turn)?;
            if address == [0; 20] {
                None
            } else {
                Some(Holder {
                    address,
                    opening: self.inbox.opening(turn)?,
                    fees: self.inbox.fees_at(turn * TURN_BLOCKS, &address, *POSTED)?,
                })
            }
        };
        Ok(Seen {
            draws,
            entries: self.inbox.entries(turn)?,
            relays: self.inbox.relays(turn)?,
            posting,
            closed,
            holder,
        })
    }

    /// The field elements of the first `slots` slots of some blobs that came
    /// in a block.
    fn elements(&self, block: u64, hashes: &[Word], slots: u32) -> Result<Vec<u8>, L1Error> {
        let root = self.inbox.beacon_root(block)?;
        let mut elements = Vec::new();
        for hash in hashes {
            elements.extend_from_slice(self.blobs.blob(&root, hash)?.blob());
        }
        // The rest of the last blob is no part of the turn.
        elements.truncate((slots as usize).saturating_mul(SLOT_BYTES));
        Ok(elements)
    }

    /// The request that has the ledger follow a turn, whose relayed batches
    /// are these.  It speaks of the whole turn once nothing can be added to
    /// it, and before that only of its entries and of what its holder
    /// promised.
    fn request(
        &self,
        turn: u64,
        lease: u32,
        seen: &Seen,
        relays: Vec<(Relay, Vec<u8>)>,
        kept: Option<&Kept>,
    ) -> Result<FollowRequest, L1Error> {
        let posted = seen.posting.as_ref().map(|(_, posting)| posting.fees);
        let fees = posted.or(seen.holder.map(|holder| holder.fees));
        let fees = fees.unwrap_or_default();
        let mut request = follow_request(
            turn,
            lease,
            fees,
            seen.draws.clone(),
            seen.entries.clone(),
            relays,
        )?;
        if let Some((block, posting)) = &seen.posting {
            if posting.first != request.stop {
                return Err(L1Error::Answer("every entry before a posting"));
            }
            request.posted = Some(PostedSlots {
                first: posting.first,
                elements: self.elements(*block, &posting.blobs, posting.fees.slots)?,
            });
        } else if let Some(kept) = kept.filter(|kept| kept.first < kept.next()) {
            request.posted = Some(PostedSlots {
                first: kept.first,
                elements: kept.elements().to_vec(),
            });
            request.stop = kept.next();
        }
        if seen.closed || seen.posting.is_some() {
            request.stop = TURN_SLOTS;
        }
        Ok(request)
    }
}

/// Have the kernel behind the host's `--l1-socket` follow L1, for ever, and
/// post what it takes for the `poster`'s seat.  Whatever fails is tried
/// again after `poll`.
pub fn follow(source: &Source, socket: &Path, poll: Duration, mut poster: Option<Poster>) -> ! {
    loop {
        let Err(error) = session(source, socket, poll, poster.as_mut());
        tracing::warn!(%error, "not following L1; trying again");
        std::thread::sleep(poll);
    }
}

/// The first turn of which L1 may still have something else, when it has
/// finalised this block.
fn settled_before(finalised: u64) -> u64 {
    finalised.saturating_sub(CLOSING_BLOCKS - TURN_BLOCKS) / TURN_BLOCKS
}

/// Follow L1 over one connection until something fails: a round for each new
/// block, and what is promised in between.
fn session(
    source: &Source,
    socket: &Path,
    poll: Duration,
    poster: Option<&mut Poster>,
) -> Result<Infallible, FollowError> {
    let mut host = Host::connect(socket)?;
    let log = host.standing()?;
    let mut session = Session {
        source,
        poster,
        host,
        log,
        told: BTreeMap::new(),
        open: BTreeMap::new(),
        relayed: BTreeMap::new(),
        draws: Draws::default(),
    };
    loop {
        // What is read after this is no older than what is final here.
        let settled = settled_before(source.inbox.finalised()?);
        let head = source.inbox.head()?;
        session.round(settled, head)?;
        let mut asked = Instant::now();
        loop {
            session.pass_on()?;
            std::thread::sleep(TICK.min(poll));
            if poll <= asked.elapsed() {
                if source.inbox.head()? != head {
                    break;
                }
                asked = Instant::now();
            }
        }
    }
}

/// The host, over its L1 socket.
pub(crate) struct Host(UnixStream);

impl Host {
    /// Connect to a host's `--l1-socket`.
    pub(crate) fn connect(socket: &Path) -> Result<Self, FollowError> {
        let stream = UnixStream::connect(socket).map_err(WireError::from)?;
        Ok(Self(stream))
    }

    /// Ask something about a turn, and return the answer's text.
    pub(crate) fn ask(&mut self, turn: u64, payload: &[u8]) -> Result<String, FollowError> {
        write_request(&mut self.0, payload).map_err(WireError::from)?;
        let reply = read_reply(&mut self.0)?;
        if reply.status != Status::Ok {
            return Err(FollowError::Refused {
                turn,
                status: reply.status,
                text: reply.text,
            });
        }
        Ok(reply.text)
    }

    /// The field elements that the kernel has for a turn of this node's.
    fn posting(&mut self, request: PostingRequest) -> Result<Vec<u8>, FollowError> {
        let text = self.ask(request.turn, &request.payload())?;
        Ok(hex::decode(text).map_err(|_| WireError::Protocol("not hex"))?)
    }

    /// Give the host promises for other nodes to ask for.
    fn publish(&mut self, turn: u64, promises: &[Promise]) -> Result<(), FollowError> {
        // A request holds less than a turn's.
        for promises in promises.chunks(PUBLISHED_AT_ONCE) {
            let promises = promises.to_vec();
            let request = PublishRequest { turn, promises };
            self.ask(turn, &request.payload())?;
        }
        Ok(())
    }

    /// The actions that somebody has to relay, if no other node has run them.
    pub(crate) fn waiting(&mut self) -> Result<Vec<Vec<u8>>, FollowError> {
        let text = self.ask(0, &[WaitingRequest::KIND])?;
        Ok(WaitingRequest::read_answer(&text).ok_or(WireError::Protocol("not actions"))?)
    }

    /// Which of some actions would run in a relayed batch.
    pub(crate) fn relayable(
        &mut self,
        request: &RelayRequest<'_>,
    ) -> Result<Relayable, FollowError> {
        let text = self.ask(request.turn, &request.payload())?;
        Ok(Relayable::parse(&text)?)
    }

    /// Where the kernel's log stands.
    pub(crate) fn standing(&mut self) -> Result<Followed, FollowError> {
        self.follow(0, &SettleRequest { turn: 0 }.payload())
    }

    /// Tell the kernel something about a turn, and hear where its log stands.
    fn follow(&mut self, turn: u64, payload: &[u8]) -> Result<Followed, FollowError> {
        Ok(Followed::parse(&self.ask(turn, payload)?)?)
    }
}

/// What the kernel was told of a turn.
struct Told {
    seen: Seen,
    /// The slot after those that were promised, if somebody can promise some.
    promised: Option<u32>,
}

/// A turn whose holder can still post.
struct Open {
    kept: Kept,
    /// Whether the holder is this node.
    ours: bool,
    /// What another holder's node sends.
    feed: Option<Feed>,
}

/// What this program knows of the turns that are not settled.
struct Session<'a> {
    source: &'a Source,
    poster: Option<&'a mut Poster>,
    host: Host,
    /// Where the kernel's log stands.
    log: Followed,
    told: BTreeMap<u64, Told>,
    open: BTreeMap<u64, Open>,
    /// What the blobs of the relayed batches hold, by turn, hash and number
    /// of slots.
    relayed: BTreeMap<(u64, Word, u32), Vec<u8>>,
    draws: Draws,
}

impl Session<'_> {
    /// Read every turn that is not settled, because its posting may have come
    /// or L1 may have changed its mind, and tell the kernel what it was not
    /// told yet.  Then do what is due on L1.
    fn round(&mut self, settled: u64, head: u64) -> Result<(), FollowError> {
        let newest = head / TURN_BLOCKS;
        let mut turn = self.log.settled;
        while turn <= newest {
            let inbox = &self.source.inbox;
            let draws = self.draws.of_turn(inbox, turn, settled * TURN_BLOCKS)?;
            let seen = self.source.seen(turn, head, draws)?;
            self.keep(turn, &seen)?;
            let ours = self.open.get(&turn).is_some_and(|open| open.ours);
            if turn == newest {
                self.announce(turn, seen.holder, ours)?;
            }
            // The newest turn is told each time, to renew the lease.
            if turn == newest
                || self
                    .told
                    .get(&turn)
                    .is_none_or(|told| told.seen != seen || told.promised != self.promised(turn))
            {
                let lease = if ours && turn == newest { LEASE } else { 0 };
                self.tell(turn, lease, seen)?;
                let Followed { next, entries, .. } = self.log;
                tracing::info!(turn, newest, next, entries, "followed L1");
            }
            if self.log.next <= turn {
                turn = self.log.next;
                continue;
            }
            if turn < settled {
                let settle = SettleRequest { turn: turn + 1 };
                self.log = self.host.follow(turn, &settle.payload())?;
                self.told.remove(&turn);
                self.relayed = self.relayed.split_off(&(turn + 1, [0; 32], 0));
                let forgotten = self.source.promises.forget(newest);
                forgotten.map_err(FollowError::Store)?;
            }
            turn += 1;
        }
        // Said each time, because the kernel may have started again.  L1 can
        // take back a settlement that is not final, and with it the claims
        // that only the states before them can judge.
        let periods = self.source.inbox.final_marker()?;
        let confirmed = ConfirmedRequest { periods }.payload();
        self.log = self.host.follow(newest, &confirmed)?;
        // The turn before takes no more actions now, so all of it is promised
        // after this.
        self.pass_on()?;
        if let Some(poster) = &mut self.poster {
            let before = newest.checked_sub(1).and_then(|turn| self.open.get(&turn));
            let promised = before.filter(|open| open.ours).map(|open| &open.kept);
            let inbox = &self.source.inbox;
            // Also while the seat has something to do, which may take turns.
            poster.collect(&mut self.host, head)?;
            let tended = poster.tend(inbox, promised, head);
            // The seat's own duties come first.
            let relayed = match tended {
                Ok(true) => poster.relay(inbox, &mut self.host, head),
                tended => tended.map(|_| ()).map_err(ActError::from),
            };
            match relayed {
                Err(ActError::Host(error)) => return Err(error),
                Err(ActError::Send(error)) => {
                    tracing::warn!(%error, "nothing sent to L1; trying again");
                }
                Ok(()) => {}
            }
        }
        Ok(())
    }

    /// The slot after those that were promised in a turn.
    fn promised(&self, turn: u64) -> Option<u32> {
        self.open.get(&turn).map(|open| open.kept.next())
    }

    /// Have the promises of a turn at hand for as long as its holder can post,
    /// and ask the holder's node for more.
    fn keep(&mut self, turn: u64, seen: &Seen) -> Result<(), FollowError> {
        let Source {
            inbox, promises, ..
        } = self.source;
        let Some(Holder {
            address, opening, ..
        }) = seen.holder
        else {
            self.open.remove(&turn);
            return Ok(());
        };
        let ours = self.poster.as_ref().is_some_and(|p| p.address() == address);
        let same = |open: &Open| open.kept.opening == opening && open.ours == ours;
        if !self.open.get(&turn).is_some_and(same) {
            let relays = seen.relays.iter().map(|(_, r)| (r.clone(), Vec::new()));
            let (entries, relays) = (seen.entries.clone(), relays.collect());
            let nothing = PostingFees::default();
            let first = follow_request(turn, 0, nothing, Vec::new(), entries, relays)?.stop;
            let kept = promises.turn(turn, opening, first);
            let kept = kept.map_err(FollowError::Store)?;
            if ours {
                self.host.publish(turn, kept.promises())?;
            }
            let feed = None;
            self.open.insert(turn, Open { kept, ours, feed });
        }
        if let Some(open) = self.open.get_mut(&turn) {
            if !ours && open.feed.is_none() {
                if let Some(node) = node_of(inbox, &address, self.source.local_nodes)? {
                    let of = (turn, opening, address);
                    let feed = Feed::open(inbox, node, of, open.kept.next());
                    open.feed = Some(feed.map_err(WireError::from)?);
                }
            }
        }
        Ok(())
    }

    /// Tell the host what an action costs in the newest turn, and where other
    /// nodes take actions for it, if somebody else holds it.
    fn announce(
        &mut self,
        turn: u64,
        holder: Option<Holder>,
        ours: bool,
    ) -> Result<(), FollowError> {
        let Source {
            inbox, local_nodes, ..
        } = self.source;
        let node = match holder.filter(|_| !ours) {
            Some(holder) => node_of(inbox, &holder.address, *local_nodes)?,
            None => None,
        };
        let request = HolderRequest {
            lease: LEASE,
            turn,
            charge: holder.map_or(0, |holder| holder.fees.alone()),
            node,
        };
        self.host.ask(turn, &request.payload())?;
        Ok(())
    }

    /// Tell the kernel what there is of a turn.
    fn tell(&mut self, turn: u64, lease: u32, seen: Seen) -> Result<(), FollowError> {
        let kept = self.open.get(&turn).map(|open| &open.kept);
        let mut relays = Vec::new();
        for (block, relay) in &seen.relays {
            let of = (turn, relay.blob, relay.fees.slots);
            let elements = if let Some(elements) = self.relayed.get(&of) {
                elements.clone()
            } else {
                let elements = self
                    .source
                    .elements(*block, &[relay.blob], relay.fees.slots)?;
                self.relayed.insert(of, elements.clone());
                elements
            };
            relays.push((relay.clone(), elements));
        }
        let request = self.source.request(turn, lease, &seen, relays, kept)?;
        self.log = self.host.follow(turn, &request.payload())?;
        // A kernel that has started again may want an earlier turn.
        self.told.split_off(&self.log.next);
        if turn < self.log.next {
            let promised = self.promised(turn);
            self.told.insert(turn, Told { seen, promised });
        }
        Ok(())
    }

    /// Promise what the kernel has run in this node's turns since the last
    /// time, and have it run what others promised in theirs.
    fn pass_on(&mut self) -> Result<(), FollowError> {
        let turns: Vec<u64> = self.open.keys().copied().collect();
        for turn in turns {
            let Some(open) = self.open.get_mut(&turn) else {
                continue;
            };
            let kept = &mut open.kept;
            let (first, next) = (kept.first, kept.next());
            if let Some(poster) = self.poster.as_ref().filter(|_| open.ours) {
                let used = next - first;
                let elements = self.host.posting(PostingRequest { turn, first, used })?;
                let inbox = &self.source.inbox;
                let promises = poster.promises(inbox, turn, kept.opening, next, &elements);
                let new = kept.append(promises).map_err(FollowError::Store)?;
                if !new.is_empty() {
                    self.host.publish(turn, new)?;
                }
                continue;
            }
            let Some(feed) = &open.feed else {
                continue;
            };
            let Some(promises) = feed.news() else {
                // The next round asks again.
                open.feed = None;
                continue;
            };
            let new = kept.append(promises).map_err(FollowError::Store)?;
            if !new.is_empty() {
                if let Some(told) = self.told.remove(&turn) {
                    self.tell(turn, 0, told.seen)?;
                }
            }
        }
        Ok(())
    }
}
