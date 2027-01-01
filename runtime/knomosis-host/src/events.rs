// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The event stream (`docs/abi.md` §11): what the ledger did, as it does it.
//!
//! The kernel says what events the entries of its log have, and which of them
//! are final.  Each subscriber has a thread that asks for what comes after
//! the last entry it sent, sleeps while there is nothing, and blocks when its
//! subscriber is slow, so that a slow one holds up nobody else.  The newest
//! entries are kept here, so the kernel works each out once, however many
//! read it.
//!
//! The kernel knows a subscriber's place by the hash of the last entry it was
//! sent.  When the log has another entry there, because it follows another
//! list of L1's now, the subscriber goes back to the last final mark it was
//! sent.  The mark may have moved on since, over entries it never had.

use std::collections::VecDeque;
use std::io::{BufWriter, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::AtomicUsize;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;

use knomosis_event_stream::{Frame, Opening, Scope, StreamError, Subscribe, HEARTBEAT};
use knomosis_kernel_process::wire::{
    Events, EventsRequest, LogPoint, LoggedEvents, MAX_EVENT_ENTRIES,
};
use knomosis_kernel_process::{KernelProcess, KernelProcessError};

use crate::listener::ConnectionSlot;
use crate::peers::Peers;

/// The most subscribers at once.  They are the operator's own programs: an
/// indexer and some gateways.
const MAX_SUBSCRIBERS: usize = 32;

/// How long a subscriber may take to say what it wants, or to take what it is
/// sent.
const PEER_TIMEOUT: Duration = Duration::from_secs(30);

/// How many of the newest entries are kept: more than a turn has slots.
const KEPT_ENTRIES: usize = 4096;

/// What is asked of the kernel.
trait Log: Send + Sync {
    fn events(&self, from: EventsRequest) -> Result<Events, KernelProcessError>;
    fn changes(&self) -> u64;
    fn wait_change(&self, seen: u64, timeout: Duration) -> bool;
    fn withdrawal(&self, id: u64) -> Result<Option<Vec<u8>>, KernelProcessError>;
    fn outlook(&self, action: &[u8]) -> Result<Option<String>, KernelProcessError>;
}

/// The kernel is shared with the host's other threads.
impl Log for Arc<KernelProcess> {
    fn events(&self, from: EventsRequest) -> Result<Events, KernelProcessError> {
        KernelProcess::events(self, from)
    }
    fn changes(&self) -> u64 {
        KernelProcess::changes(self)
    }
    fn wait_change(&self, seen: u64, timeout: Duration) -> bool {
        KernelProcess::wait_change(self, seen, timeout)
    }
    fn withdrawal(&self, id: u64) -> Result<Option<Vec<u8>>, KernelProcessError> {
        KernelProcess::withdrawal(self, id)
    }
    fn outlook(&self, action: &[u8]) -> Result<Option<String>, KernelProcessError> {
        KernelProcess::outlook(self, action)
    }
}

/// The newest entries of the log.
struct Newest {
    /// The point before the first of them.
    behind: LogPoint,
    entries: VecDeque<Arc<LoggedEvents>>,
    /// Every entry before this position is final.
    settled: u64,
    /// The log's count of changes that these are as new as, once they are all
    /// there is.
    seen: Option<u64>,
}

impl Newest {
    /// What the kernel gave, and nothing before it.
    fn new(batch: &Batch) -> Self {
        Self {
            behind: batch.behind,
            entries: batch.entries.iter().cloned().collect(),
            settled: batch.settled,
            seen: None,
        }
    }

    /// The point behind the last entry.
    fn end(&self) -> LogPoint {
        self.point(self.entries.len()).unwrap_or(self.behind)
    }

    /// How many of the entries come before `point`, if it is among them.
    fn find(&self, point: LogPoint) -> Option<usize> {
        let skip = usize::try_from(point.count.checked_sub(self.behind.count)?).ok()?;
        (self.point(skip)? == point).then_some(skip)
    }

    /// The point behind the first `skip` entries.
    fn point(&self, skip: usize) -> Option<LogPoint> {
        let Some(last) = skip.checked_sub(1) else {
            return Some(self.behind);
        };
        Some(LogPoint {
            count: self.behind.count + skip as u64,
            hash: self.entries.get(last)?.hash,
        })
    }

    /// Take in what the kernel gave for the point behind the last entry.
    fn extend(&mut self, next: &Batch) {
        self.entries.extend(next.entries.iter().cloned());
        while self.entries.len() > KEPT_ENTRIES {
            if let Some(point) = self.point(1) {
                self.behind = point;
            }
            self.entries.pop_front();
        }
        self.settled = next.settled;
    }
}

/// Some entries for one subscriber.
struct Batch {
    behind: LogPoint,
    entries: Vec<Arc<LoggedEvents>>,
    settled: u64,
    /// Whether these are all there were.
    all: bool,
}

impl Batch {
    fn new(events: Events) -> Self {
        Self {
            behind: events.behind,
            settled: events.settled,
            all: events.entries.len() < MAX_EVENT_ENTRIES,
            entries: events.entries.into_iter().map(Arc::new).collect(),
        }
    }

    /// The point behind the first `count` entries.
    fn point(&self, count: usize) -> LogPoint {
        count
            .checked_sub(1)
            .and_then(|last| self.entries.get(last))
            .map_or(self.behind, |entry| LogPoint {
                count: self.behind.count + count as u64,
                hash: entry.hash,
            })
    }
}

/// The log's events, for any number of subscribers.
struct Source<L> {
    log: L,
    /// Who knows what the open turn costs.
    peers: Arc<Peers>,
    newest: Mutex<Option<Newest>>,
}

impl<L: Log> Source<L> {
    /// The entries from `from` on, and what is final now.
    fn next(&self, from: EventsRequest) -> Result<Batch, KernelProcessError> {
        let seen = Some(self.log.changes());
        let mut held = self.newest.lock().unwrap_or_else(PoisonError::into_inner);
        if let (Some(newest), EventsRequest::Behind(point)) = (held.as_mut(), from) {
            if newest.find(point).is_some() && newest.seen != seen {
                // Whoever asks next waits here and finds the answer.
                let end = newest.end();
                let batch = Batch::new(self.log.events(EventsRequest::Behind(end))?);
                if batch.behind == end {
                    newest.extend(&batch);
                } else {
                    *newest = Newest::new(&batch);
                }
                if batch.all {
                    newest.seen = seen;
                }
            }
            if let Some(skip) = newest.find(point) {
                let rest = newest.entries.range(skip..);
                return Ok(Batch {
                    behind: point,
                    settled: newest.settled,
                    all: rest.len() <= MAX_EVENT_ENTRIES && newest.seen == seen,
                    entries: rest.take(MAX_EVENT_ENTRIES).cloned().collect(),
                });
            }
        }
        drop(held);
        let batch = Batch::new(self.log.events(from)?);
        if batch.all {
            // This subscriber has all there is.  If that is not where the
            // kept entries lead, they are not the log's any more.
            let end = batch.point(batch.entries.len());
            let mut held = self.newest.lock().unwrap_or_else(PoisonError::into_inner);
            if held
                .as_ref()
                .is_none_or(|newest| newest.find(end).is_none())
            {
                let newest = held.insert(Newest::new(&batch));
                newest.seen = seen;
            }
        }
        Ok(batch)
    }

    /// Send a subscriber what it wants for as long as it takes it.
    fn serve(&self, subscribe: Subscribe, to: &mut impl Write) -> Result<(), ServeError> {
        let live = subscribe.scope == Scope::Live;
        let mut from = EventsRequest::Start(subscribe.from);
        // What the subscriber has, and the final mark it was sent.
        let mut sent = subscribe.from;
        let mut marked = None;
        // Everything it has up to here is final.
        let mut firm = None;
        // The open turn it was told of.
        let mut told = None;
        loop {
            let seen = self.log.changes();
            let batch = self.next(from)?;
            let firm = firm.get_or_insert(sent.min(batch.settled));
            let moved = match from {
                EventsRequest::Start(position) => batch.settled < position,
                EventsRequest::Behind(point) => batch.behind != point,
            };
            if live && moved {
                sent = *firm;
                Frame::Back { seq: sent }.write(to)?;
                if sent < batch.settled {
                    from = EventsRequest::Start(sent);
                    continue;
                }
            }
            let shown = if live {
                batch.entries.len()
            } else {
                let settled = |entry: &Arc<LoggedEvents>| entry.position < batch.settled;
                batch.entries.partition_point(settled)
            };
            for entry in &batch.entries[..shown] {
                let seq = entry.position + 1;
                // A subscriber of final entries that has some already.
                if sent < seq {
                    let (events, cells) = (entry.events.clone(), entry.cells.clone());
                    Frame::Entry { seq, events, cells }.write(to)?;
                    sent = seq;
                }
            }
            from = EventsRequest::Behind(batch.point(shown));
            let reached = batch.all || shown < batch.entries.len();
            if reached && marked != Some(batch.settled) {
                marked = Some(batch.settled);
                *firm = batch.settled;
                Frame::Final { seq: batch.settled }.write(to)?;
            }
            if !batch.all && 0 < shown {
                continue;
            }
            let open = self.peers.open_turn().filter(|_| live);
            if let Some((turn, charge)) = open.filter(|_| told != open) {
                told = open;
                Frame::Turn { turn, charge }.write(to)?;
            }
            to.flush()?;
            if !self.log.wait_change(seen, HEARTBEAT) {
                let seq = batch.settled;
                Frame::Final { seq }.write(to)?;
                to.flush()?;
            }
        }
    }
}

/// Why a subscriber's thread ends.
#[derive(Debug, thiserror::Error)]
enum ServeError {
    #[error("the kernel gave no events: {0}")]
    Kernel(#[from] KernelProcessError),
    #[error(transparent)]
    Stream(#[from] StreamError),
}

impl From<std::io::Error> for ServeError {
    fn from(e: std::io::Error) -> Self {
        Self::Stream(e.into())
    }
}

/// The bound listener.
#[derive(Debug)]
pub struct EventListener(TcpListener);

impl EventListener {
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

    /// Serve subscribers for as long as the process lives.
    pub fn serve(&self, kernel: &Arc<KernelProcess>, peers: &Arc<Peers>) {
        let source = Arc::new(Source {
            log: Arc::clone(kernel),
            peers: Arc::clone(peers),
            newest: Mutex::new(None),
        });
        let subscribers = Arc::new(AtomicUsize::new(0));
        for peer in self.0.incoming() {
            let peer = match peer {
                Ok(peer) => peer,
                Err(e) => {
                    tracing::warn!(error = %e, "accept on the event listener failed");
                    std::thread::sleep(Duration::from_secs(1));
                    continue;
                }
            };
            let Some(slot) = ConnectionSlot::try_acquire(&subscribers, MAX_SUBSCRIBERS) else {
                tracing::warn!("too many event subscribers; one was turned away");
                continue;
            };
            let source = Arc::clone(&source);
            let spawned = std::thread::Builder::new()
                .name("knomosis-events".to_owned())
                .spawn(move || {
                    let _slot = slot;
                    if let Err(e) = subscriber(&source, &peer) {
                        tracing::info!(error = %e, "an event subscriber left");
                    }
                });
            if let Err(e) = spawned {
                tracing::warn!(error = %e, "no thread for an event subscriber");
            }
        }
    }
}

/// Serve one subscriber.
fn subscriber<L: Log>(source: &Source<L>, peer: &TcpStream) -> Result<(), ServeError> {
    peer.set_nodelay(true)?;
    peer.set_read_timeout(Some(PEER_TIMEOUT))?;
    peer.set_write_timeout(Some(PEER_TIMEOUT))?;
    match Opening::read(&mut &*peer)? {
        Opening::Subscribe(subscribe) => source.serve(subscribe, &mut BufWriter::new(peer)),
        Opening::Withdrawal { id } => {
            let call = source.log.withdrawal(id)?.unwrap_or_default();
            Ok(Frame::Withdrawal { id, call }.write(&mut &*peer)?)
        }
        Opening::Outlook { action } => {
            let answer = source.log.outlook(&action)?.unwrap_or_default();
            Ok(Frame::Outlook { answer }.write(&mut &*peer)?)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        subscriber, Events, EventsRequest, Frame, KernelProcessError, Log, LogPoint, LoggedEvents,
        Scope, Source, Subscribe, TcpListener, MAX_EVENT_ENTRIES,
    };
    use knomosis_event_stream::{outlook, withdrawal_call};
    use knomosis_kernel_process::peers::HolderRequest;
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};
    use std::time::Duration;

    /// Entries, each a position and a byte, and the final mark.
    type Entries = (Vec<(u64, u8)>, u64);

    /// A log of entries with a position and a byte, which its hash repeats.
    /// Every wait applies the next change, and with none left it ends the
    /// stream by failing the next request.
    #[derive(Default)]
    struct Script {
        entries: Mutex<Entries>,
        changes: Mutex<Vec<Entries>>,
        count: AtomicU64,
        over: AtomicU64,
        asked: AtomicUsize,
    }

    impl Script {
        fn hash(entries: &[(u64, u8)], count: usize) -> [u8; 32] {
            count
                .checked_sub(1)
                .map_or([0; 32], |last| [entries[last].1; 32])
        }
    }

    impl Log for Script {
        fn events(&self, from: EventsRequest) -> Result<Events, KernelProcessError> {
            self.asked.fetch_add(1, Ordering::SeqCst);
            if self.over.load(Ordering::SeqCst) != 0 {
                return Err(KernelProcessError::Ended);
            }
            let (entries, settled) = &*self.entries.lock().unwrap();
            let before = |position: u64| entries.iter().filter(|entry| entry.0 < position).count();
            let count = match from {
                EventsRequest::Start(position) => before(position.min(*settled)),
                EventsRequest::Behind(LogPoint { count, hash }) => {
                    let count = usize::try_from(count).unwrap();
                    if count <= entries.len() && Self::hash(entries, count) == hash {
                        count
                    } else {
                        before(*settled)
                    }
                }
            };
            Ok(Events {
                behind: LogPoint {
                    count: count as u64,
                    hash: Self::hash(entries, count),
                },
                settled: *settled,
                entries: entries[count..]
                    .iter()
                    .take(MAX_EVENT_ENTRIES)
                    .map(|&(position, byte)| LoggedEvents {
                        position,
                        hash: [byte; 32],
                        events: vec![vec![byte]],
                        cells: vec![vec![byte, byte]],
                    })
                    .collect(),
            })
        }
        fn changes(&self) -> u64 {
            self.count.load(Ordering::SeqCst)
        }
        fn wait_change(&self, _seen: u64, _timeout: Duration) -> bool {
            let mut changes = self.changes.lock().unwrap();
            if changes.is_empty() {
                self.over.store(1, Ordering::SeqCst);
            } else {
                *self.entries.lock().unwrap() = changes.remove(0);
            }
            self.count.fetch_add(1, Ordering::SeqCst);
            true
        }

        fn withdrawal(&self, id: u64) -> Result<Option<Vec<u8>>, KernelProcessError> {
            Ok((id == 7).then(|| vec![5, 6]))
        }

        fn outlook(&self, action: &[u8]) -> Result<Option<String>, KernelProcessError> {
            Ok((action == [7]).then(|| "{}".to_owned()))
        }
    }

    /// Whoever asks about a withdrawal or an action gets one frame.
    #[test]
    fn questions_get_one_frame() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let host = listener.local_addr().unwrap();
        let answers = std::thread::spawn(move || {
            let source = source(&[(&[], 0)]);
            for _ in 0..4 {
                subscriber(&source, &listener.accept().unwrap().0).unwrap();
            }
        });
        assert_eq!(withdrawal_call(host, 7).unwrap(), Some(vec![5, 6]));
        assert_eq!(withdrawal_call(host, 8).unwrap(), None);
        assert_eq!(outlook(host, &[7]).unwrap().as_deref(), Some("{}"));
        assert_eq!(outlook(host, &[8]).unwrap(), None);
        answers.join().unwrap();
    }

    /// What a subscriber gets while the log goes through `states`.
    fn stream(source: &Source<Script>, scope: Scope, from: u64) -> Vec<Frame> {
        let mut bytes = Vec::new();
        source
            .serve(Subscribe { scope, from }, &mut bytes)
            .unwrap_err();
        let mut rest = &bytes[..];
        let mut frames = Vec::new();
        while !rest.is_empty() {
            frames.push(Frame::read(&mut rest).unwrap());
        }
        frames
    }

    /// A log that goes through these states, each its entries and what is
    /// settled.
    fn source(states: &[(&[(u64, u8)], u64)]) -> Source<Script> {
        let mut states: Vec<_> = states.iter().map(|(e, s)| (e.to_vec(), *s)).collect();
        let log = Script {
            entries: Mutex::new(states.remove(0)),
            changes: Mutex::new(states),
            ..Script::default()
        };
        Source {
            log,
            peers: Arc::default(),
            newest: Mutex::new(None),
        }
    }

    fn entry(position: u64, byte: u8) -> Frame {
        Frame::Entry {
            seq: position + 1,
            events: vec![vec![byte]],
            cells: vec![vec![byte, byte]],
        }
    }

    /// A log that grows, settles, changes behind the final mark, and grows.
    const STATES: &[(&[(u64, u8)], u64)] = &[
        (&[(0, 1), (4, 2)], 0),
        (&[(0, 1), (4, 2), (9, 3)], 0),
        (&[(0, 1), (4, 2), (9, 3)], 5),
        (&[(0, 1), (4, 2), (7, 4)], 5),
        (&[(0, 1), (4, 2), (7, 4), (9, 5)], 10),
    ];

    #[test]
    fn a_live_subscriber_sees_every_entry_and_goes_back() {
        let (last, back) = (|seq| Frame::Final { seq }, |seq| Frame::Back { seq });
        let expected = vec![
            entry(0, 1),
            entry(4, 2),
            last(0),
            entry(9, 3),
            last(5),
            back(5),
            entry(7, 4),
            entry(9, 5),
            last(10),
        ];
        assert_eq!(stream(&source(STATES), Scope::Live, 0), expected);
        // It has read the first entry.
        assert_eq!(
            stream(&source(STATES), Scope::Live, 1)[..2],
            [back(0), entry(0, 1)]
        );
        assert_eq!(
            stream(&source(&STATES[2..]), Scope::Live, 1)[..2],
            [entry(4, 2), entry(9, 3)]
        );
        // It names a place that may have changed since.
        assert_eq!(
            stream(&source(&STATES[2..]), Scope::Live, 10)[..2],
            [back(5), entry(9, 3)]
        );
    }

    /// The entries change and the mark moves over them before anyone looks.
    #[test]
    fn a_live_subscriber_loses_what_changed_before_it_was_final() {
        let source = source(&[
            (&[(0, 1)], 1),
            (&[(0, 1), (4, 2), (9, 3)], 1),
            (&[(0, 1), (9, 3)], 9),
        ]);
        let (last, back) = (|seq| Frame::Final { seq }, |seq| Frame::Back { seq });
        assert_eq!(
            stream(&source, Scope::Live, 0),
            [
                entry(0, 1),
                last(1),
                entry(4, 2),
                entry(9, 3),
                back(1),
                entry(9, 3),
                last(9),
            ]
        );
    }

    /// Whoever builds anew what it shows waits for the first final mark, so
    /// that comes behind the last entry, however many there are.
    #[test]
    fn the_first_final_mark_comes_behind_every_entry() {
        let long: Vec<_> = (0..200u8).map(|byte| (u64::from(byte), byte)).collect();
        for settled in [0, 3, 200] {
            let frames = stream(&source(&[(&long, settled)]), Scope::Live, 0);
            assert_eq!(frames.len(), 201);
            assert_eq!(frames[200], Frame::Final { seq: settled });
        }
    }

    /// Whoever sees every entry hears once what the open turn costs, and that
    /// it costs nothing when nobody can post in it or L1 is not followed.
    #[test]
    fn a_live_subscriber_hears_of_the_open_turn() {
        let heard = |scope, lease, charge| {
            let source = source(&STATES[..3]);
            let turn = HolderRequest {
                lease,
                turn: 7,
                charge,
                node: None,
            };
            source.peers.tell(&turn.payload()).unwrap();
            let frames = stream(&source, scope, 0);
            let turns = frames
                .into_iter()
                .filter(|f| matches!(f, Frame::Turn { .. }));
            turns.collect::<Vec<_>>()
        };
        for (lease, charge, told) in [(60, 9, 9), (60, 0, 0), (0, 9, 0)] {
            let turn = Frame::Turn {
                turn: 7,
                charge: told,
            };
            assert_eq!(heard(Scope::Live, lease, charge), [turn]);
            assert_eq!(heard(Scope::Final, lease, charge), []);
        }
    }

    #[test]
    fn a_final_subscriber_sees_only_what_stays() {
        let last = |seq| Frame::Final { seq };
        let all = [
            last(0),
            entry(0, 1),
            entry(4, 2),
            last(5),
            entry(7, 4),
            entry(9, 5),
            last(10),
        ];
        assert_eq!(stream(&source(STATES), Scope::Final, 0), all);
        // One that has read up to 5 and asks a host that knows less.
        assert_eq!(
            stream(&source(STATES), Scope::Final, 5),
            [&all[..1], &all[3..]].concat()
        );
    }

    /// The kernel works the newest entries out once, whoever asks.
    #[test]
    fn subscribers_share_the_newest_entries() {
        let long: Vec<_> = (0..200u8).map(|byte| (u64::from(byte), byte)).collect();
        let source = source(&[(&long, 0)]);
        let ask = |from| source.next(from).unwrap();
        let mut from = EventsRequest::Start(0);
        let mut read = 0;
        loop {
            let batch = ask(from);
            read += batch.entries.len();
            from = EventsRequest::Behind(batch.point(batch.entries.len()));
            if batch.all {
                break;
            }
        }
        assert_eq!((read, source.log.asked.load(Ordering::SeqCst)), (200, 4));
        // The last batch is kept, and a reader behind any of it is answered.
        let batch = ask(EventsRequest::Behind(LogPoint {
            count: 195,
            hash: [194; 32],
        }));
        assert_eq!((batch.entries.len(), batch.all), (5, true));
        assert_eq!(ask(from).entries.len(), 0);
        assert_eq!(source.log.asked.load(Ordering::SeqCst), 4);
        // An older one is not.
        ask(EventsRequest::Behind(LogPoint {
            count: 9,
            hash: [8; 32],
        }));
        assert_eq!(source.log.asked.load(Ordering::SeqCst), 5);
    }
}
