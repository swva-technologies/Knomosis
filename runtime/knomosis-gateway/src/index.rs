// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What the gateway answers from: the indexer's database, which holds the
//! final entries of the log, and over it in memory the entries that are not
//! final yet.
//!
//! [`Index::follow`] reads the live event stream of the host and stages each
//! entry with the indexer's own code.  Every cell an entry writes is kept
//! with that entry's sequence number, so it stops counting by itself as soon
//! as the database has the entry.  When the host takes entries back, or its
//! stream breaks, a new layer is built beside the old one and takes its
//! place once it is complete.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::net::SocketAddr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use knomosis_event_stream::{EventStream, Frame, Scope, StreamError, Subscribe};
use knomosis_indexer::cursor::{decode_cursor, CursorError, CURSOR_KEY};
use knomosis_indexer::event_log::{read_events, EntryEvents};
use knomosis_indexer::indexer::{stage_entry, IndexerError};
use knomosis_storage::sqlite::SqliteStorage;
use knomosis_storage::storage::{
    KeyValuePairs, Storage, StorageError, StorageSnapshot, StorageTransaction,
};

/// How many cells the entries over the database may have.  Past that the
/// gateway waits for the indexer, which is far behind.
const MAX_LIVE_CELLS: usize = 1 << 18;

/// The wait before the next connection to a host that is gone, and before
/// looking again at an indexer that is behind.
const RETRY: Duration = Duration::from_secs(1);

/// How far an answer goes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Marks {
    /// The last entry it knows of.
    pub seq: u64,
    /// The last entry that is final.
    pub settled: u64,
    /// Which list of entries that are not final it follows.  Another list
    /// has a greater number.
    pub generation: u64,
}

impl std::fmt::Display for Marks {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}.{}.{}", self.seq, self.settled, self.generation)
    }
}

/// The entries that are not final yet, as the cells they write.
#[derive(Debug)]
struct Live {
    /// Each cell with the last entry that wrote it, and its value unless
    /// that entry deleted it.
    cells: BTreeMap<Vec<u8>, (u64, Option<Vec<u8>>)>,
    /// The cells hold every entry after this one; `None` before the first
    /// layer is complete.
    after: Option<u64>,
    marks: Marks,
    /// Counts the changes.
    version: u64,
    /// Whether the host's stream is up.
    connected: bool,
}

impl Live {
    fn new(after: Option<u64>) -> Self {
        Self {
            cells: BTreeMap::new(),
            after,
            marks: Marks {
                seq: 0,
                settled: 0,
                generation: 0,
            },
            version: 0,
            connected: false,
        }
    }

    /// A cell's value here, over a database that has everything up to
    /// `cursor`; `None` if the database has the newest one.
    fn get(&self, key: &[u8], cursor: u64) -> Option<&(u64, Option<Vec<u8>>)> {
        self.cells.get(key).filter(|(seq, _)| cursor < *seq)
    }

    /// Drop what a database with everything up to `cursor` has.
    fn prune(&mut self, cursor: u64) {
        if self.after.is_some_and(|after| after < cursor) {
            self.cells.retain(|_, (seq, _)| cursor < *seq);
            self.after = Some(cursor);
        }
    }

    /// Whether every event here is also in `next` over `base`, so that a
    /// reader of this layer can go on with that one.
    fn leads_to(&self, next: &Self, base: &dyn StorageSnapshot) -> Result<bool, StorageError> {
        for (key, (_, value)) in self.cells.range(b"e/".to_vec()..b"e0".to_vec()) {
            let same = match next.cells.get(key) {
                Some((_, next)) => next == value,
                None => base.get(key)? == *value,
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// One entry's changes, staged over the live layer and the database.
struct Stage<'a> {
    base: &'a dyn StorageSnapshot,
    cursor: u64,
    live: &'a mut Live,
    seq: u64,
    cells: BTreeMap<Vec<u8>, Option<Vec<u8>>>,
}

impl StorageTransaction for Stage<'_> {
    fn put(&mut self, key: &[u8], value: &[u8]) -> Result<(), StorageError> {
        self.cells.insert(key.to_vec(), Some(value.to_vec()));
        Ok(())
    }

    fn delete(&mut self, key: &[u8]) -> Result<(), StorageError> {
        self.cells.insert(key.to_vec(), None);
        Ok(())
    }

    fn get(&self, key: &[u8]) -> Result<Option<Vec<u8>>, StorageError> {
        let live = self.live.get(key, self.cursor).map(|(_, value)| value);
        match self.cells.get(key).or(live) {
            Some(value) => Ok(value.clone()),
            None => self.base.get(key),
        }
    }

    fn commit(self: Box<Self>) -> Result<(), StorageError> {
        let seq = self.seq;
        let cells = self.cells.into_iter();
        self.live
            .cells
            .extend(cells.map(|(key, value)| (key, (seq, value))));
        self.live.marks.seq = seq;
        self.live.version += 1;
        Ok(())
    }

    fn rollback(self: Box<Self>) -> Result<(), StorageError> {
        Ok(())
    }
}

/// The database with the live layer over it, at one moment.
pub struct View<'a> {
    /// Absent when the live layer alone has all that is asked for.
    base: Option<Box<dyn StorageSnapshot + 'a>>,
    cursor: u64,
    live: MutexGuard<'a, Live>,
    /// Whether a cell read so far was written by an entry that is not final.
    confirming: Cell<bool>,
}

impl<'a> View<'a> {
    fn new(
        base: Option<Box<dyn StorageSnapshot + 'a>>,
        cursor: u64,
        live: MutexGuard<'a, Live>,
    ) -> Self {
        Self {
            base,
            cursor,
            live,
            confirming: Cell::new(false),
        }
    }

    /// Whether an entry that is not final wrote a cell that has been read.
    #[must_use]
    pub fn confirming(&self) -> bool {
        self.confirming.get()
    }

    /// Note that a live cell of this entry was read.
    fn note(&self, seq: u64) {
        if self.marks().settled < seq {
            self.confirming.set(true);
        }
    }

    /// How far the view goes.
    #[must_use]
    pub fn marks(&self) -> Marks {
        let live = self.live.marks;
        Marks {
            seq: live.seq.max(self.cursor),
            settled: live.settled.max(self.cursor),
            generation: live.generation,
        }
    }

    /// Lay the live cells from `from` on, before `to` if there is an end,
    /// over the `rows` of the database.
    fn over(&self, rows: KeyValuePairs, live: LiveRows<'_>) -> KeyValuePairs {
        let mut rows: BTreeMap<_, _> = rows.into_iter().collect();
        for (key, (seq, value)) in live {
            match value {
                _ if *seq <= self.cursor => continue,
                Some(value) => {
                    rows.insert(key.clone(), value.clone());
                }
                None => {
                    rows.remove(key);
                }
            }
            self.note(*seq);
        }
        rows.into_iter().collect()
    }
}

type LiveRows<'a> = Vec<(&'a Vec<u8>, &'a (u64, Option<Vec<u8>>))>;

impl StorageSnapshot for View<'_> {
    fn get(&self, key: &[u8]) -> Result<Option<Vec<u8>>, StorageError> {
        match (self.live.get(key, self.cursor), &self.base) {
            (Some((seq, value)), _) => {
                self.note(*seq);
                Ok(value.clone())
            }
            (None, Some(base)) => base.get(key),
            (None, None) => Ok(None),
        }
    }

    fn scan(&self, prefix: &[u8]) -> Result<KeyValuePairs, StorageError> {
        let live = self.live.cells.range(prefix.to_vec()..);
        let live = live.take_while(|(key, _)| key.starts_with(prefix));
        let rows = match &self.base {
            Some(base) => base.scan(prefix)?,
            None => Vec::new(),
        };
        Ok(self.over(rows, live.collect()))
    }

    fn range(&self, from: &[u8], to: &[u8], limit: usize) -> Result<KeyValuePairs, StorageError> {
        if to <= from {
            return Ok(Vec::new());
        }
        let live: LiveRows<'_> = self.live.cells.range(from.to_vec()..to.to_vec()).collect();
        // Each live cell can take one row of the database away.
        let rows = match &self.base {
            Some(base) => base.range(from, to, limit.saturating_add(live.len()))?,
            None => Vec::new(),
        };
        let mut rows = self.over(rows, live);
        rows.truncate(limit);
        Ok(rows)
    }
}

/// Why following the host stopped.
#[derive(Debug, thiserror::Error)]
enum FollowError {
    #[error(transparent)]
    Stream(#[from] StreamError),
    #[error(transparent)]
    Indexer(#[from] IndexerError),
}

impl From<std::io::Error> for FollowError {
    fn from(e: std::io::Error) -> Self {
        Self::Stream(e.into())
    }
}

impl From<StorageError> for FollowError {
    fn from(e: StorageError) -> Self {
        Self::Indexer(e.into())
    }
}

impl From<CursorError> for FollowError {
    fn from(e: CursorError) -> Self {
        Self::Indexer(e.into())
    }
}

/// The indexer's database, opened read-only, and the live layer.
#[derive(Debug)]
pub struct Index {
    storage: SqliteStorage,
    live: Mutex<Live>,
    /// The open turn, and what an action alone in its posting costs, 0 if
    /// nobody can post in it.
    open_turn: Mutex<Option<(u64, u64)>>,
    changed: Condvar,
}

impl Index {
    /// Nothing over the database yet.
    #[must_use]
    pub fn new(storage: SqliteStorage) -> Self {
        let mut live = Live::new(None);
        // Greater than every number of an earlier run.
        let now = SystemTime::now().duration_since(UNIX_EPOCH);
        live.marks.generation = now.map_or(0, |now| u64::try_from(now.as_micros()).unwrap_or(0));
        Self {
            storage,
            live: Mutex::new(live),
            open_turn: Mutex::new(None),
            changed: Condvar::new(),
        }
    }

    /// The database alone.
    #[must_use]
    pub fn storage(&self) -> &SqliteStorage {
        &self.storage
    }

    /// Whether the host's live stream is up.
    #[must_use]
    pub fn connected(&self) -> bool {
        self.lock().connected
    }

    /// The open turn and what an action alone in its posting costs, 0 if nobody
    /// can post in it, as long as the host's stream is up.
    #[must_use]
    pub fn open_turn(&self) -> Option<(u64, u64)> {
        let open = *self
            .open_turn
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        open.filter(|_| self.connected())
    }

    /// The database and what is live over it, now.
    ///
    /// # Errors
    ///
    /// The database cannot be read.
    pub fn view(&self) -> Result<View<'_>, CursorError> {
        let base = self.storage.snapshot()?;
        let cursor = cursor_of(&*base)?;
        // The live layer's lock always comes behind the database's.
        Ok(View::new(Some(base), cursor, self.lock()))
    }

    /// The first `limit` entries after `after` that have events, how far
    /// the index goes, and the count of changes to [`Index::wait`] on.
    ///
    /// # Errors
    ///
    /// The database cannot be read.
    pub fn events(
        &self,
        after: u64,
        limit: usize,
    ) -> Result<(Vec<EntryEvents>, Marks, u64), CursorError> {
        let live = self.lock();
        // Most readers have all but the last entries, and need no database.
        let view = match live.after {
            Some(cursor) if cursor <= after => View::new(None, cursor, live),
            _ => {
                drop(live);
                self.view()?
            }
        };
        let events = read_events(&view, after, limit)?;
        Ok((events, view.marks(), view.live.version))
    }

    /// Wait until the count of changes is no longer `seen`, for `timeout`
    /// at most.
    pub fn wait(&self, seen: u64, timeout: Duration) {
        let unchanged = |live: &mut Live| live.version == seen;
        drop(
            self.changed
                .wait_timeout_while(self.lock(), timeout, unchanged),
        );
    }

    /// Follow the live stream of the host at `host` until `shutdown`.
    pub fn follow(&self, host: SocketAddr, shutdown: &AtomicBool) {
        while !shutdown.load(Ordering::Relaxed) {
            if let Err(e) = self.follow_stream(host, shutdown) {
                tracing::warn!(error = %e, "the live event stream ended; connecting again");
                self.lock().connected = false;
                std::thread::sleep(RETRY);
            }
        }
    }

    /// Follow one stream until it breaks or goes back.
    fn follow_stream(&self, host: SocketAddr, shutdown: &AtomicBool) -> Result<(), FollowError> {
        let from = cursor_of(&*self.storage.snapshot()?)?;
        let subscribe = Subscribe {
            scope: Scope::Live,
            from,
        };
        let mut stream = EventStream::connect(host, subscribe)?;
        // The host says it anew if it knows one.
        self.set_open_turn(None);
        // Out of sight until it has every entry there is.
        let mut next = Some(Live::new(Some(from)));
        // The open turn before the wait.
        let mut held = None;
        while !shutdown.load(Ordering::Relaxed) {
            if !self.has_room(next.as_mut())? {
                tracing::warn!("the indexer is far behind the host; waiting for it");
                // Nobody hears here of a turn that opens now.
                held = self.set_open_turn(None).or(held);
                std::thread::sleep(RETRY);
                continue;
            }
            if let Some(open) = held.take() {
                self.set_open_turn(Some(open));
            }
            match stream.next_frame()? {
                Frame::Entry { seq, events, cells } => {
                    let base = self.storage.snapshot()?;
                    if let Some(next) = &mut next {
                        stage(&*base, next, seq, &events, &cells)?;
                    } else {
                        stage(&*base, &mut self.lock(), seq, &events, &cells)?;
                        self.changed.notify_all();
                    }
                }
                Frame::Final { seq } => {
                    let base = self.storage.snapshot()?;
                    let mut live = self.lock();
                    if let Some(mut next) = next.take() {
                        let same = live.leads_to(&next, &*base)?;
                        next.marks.generation = live.marks.generation + u64::from(!same);
                        next.version = live.version;
                        next.connected = true;
                        *live = next;
                    }
                    live.marks.settled = seq;
                    live.version += 1;
                    live.prune(cursor_of(&*base)?);
                    self.changed.notify_all();
                }
                Frame::Turn { turn, charge } => {
                    self.set_open_turn(Some((turn, charge)));
                }
                Frame::Withdrawal { .. } | Frame::Outlook { .. } => {
                    return Err(StreamError::Protocol("nobody asked for that").into());
                }
                // The host is behind the database, and has nothing here to
                // take back.
                Frame::Back { .. } if next.as_ref().is_some_and(|next| next.cells.is_empty()) => {}
                // Build a new layer from what the database has.
                Frame::Back { .. } => return Ok(()),
            }
        }
        Ok(())
    }

    /// Set the open turn, and return what it was.
    fn set_open_turn(&self, open: Option<(u64, u64)>) -> Option<(u64, u64)> {
        let mut current = self
            .open_turn
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        std::mem::replace(&mut *current, open)
    }

    /// Whether the layer being filled may take another entry.
    fn has_room(&self, next: Option<&mut Live>) -> Result<bool, FollowError> {
        let room = |live: &mut Live, cursor| {
            if let Some(cursor) = cursor {
                live.prune(cursor);
            }
            live.cells.len() < MAX_LIVE_CELLS
        };
        let mut next = next;
        let mut check = |cursor| match &mut next {
            Some(next) => room(next, cursor),
            None => room(&mut self.lock(), cursor),
        };
        if check(None) {
            return Ok(true);
        }
        let cursor = cursor_of(&*self.storage.snapshot()?)?;
        Ok(check(Some(cursor)))
    }

    /// The live layer.  A thread that panicked with it left it whole.
    fn lock(&self) -> MutexGuard<'_, Live> {
        self.live.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

/// The last entry the database has.
fn cursor_of(base: &dyn StorageSnapshot) -> Result<u64, CursorError> {
    decode_cursor(base.get(CURSOR_KEY)?.as_deref())
}

/// Stage an entry in `live`, unless the database has it.
fn stage(
    base: &dyn StorageSnapshot,
    live: &mut Live,
    seq: u64,
    events: &[Vec<u8>],
    cells: &[Vec<u8>],
) -> Result<(), IndexerError> {
    let cursor = cursor_of(base)?;
    if seq <= cursor {
        return Ok(());
    }
    let mut stage = Box::new(Stage {
        base,
        cursor,
        live,
        seq,
        cells: BTreeMap::new(),
    });
    stage_entry(&mut *stage, seq, events, cells)?;
    Ok(stage.commit()?)
}

#[cfg(test)]
pub(crate) mod testing {
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::Arc;
    use std::time::Duration;

    use knomosis_amount::Amount;
    use knomosis_indexer::cells::{balance_key, encode_amount, kernel_cell};
    use knomosis_indexer::indexer::Indexer;
    use knomosis_storage::sqlite::{ReadOnlyOpenOptions, SqliteStorage};

    use super::Index;
    use crate::ledger::event::Event;
    use crate::mock_events::{bytes_of, Change, MockEvents};

    /// An index over a database that a test fills as the indexer does.
    pub(crate) struct Fixture {
        _dir: tempfile::TempDir,
        writer: SqliteStorage,
        index: Arc<Index>,
        shutdown: Arc<AtomicBool>,
    }

    impl std::ops::Deref for Fixture {
        type Target = Arc<Index>;
        fn deref(&self) -> &Arc<Index> {
            &self.index
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            self.shutdown.store(true, Ordering::Relaxed);
        }
    }

    impl Fixture {
        pub(crate) fn new() -> Self {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("index.db");
            let writer = SqliteStorage::open(&path).unwrap();
            Indexer::open(&writer).unwrap();
            let storage =
                SqliteStorage::open_read_only(&path, &ReadOnlyOpenOptions::new()).unwrap();
            Self {
                _dir: dir,
                writer,
                index: Arc::new(Index::new(storage)),
                shutdown: Arc::default(),
            }
        }

        /// The indexer takes in a final entry.
        pub(crate) fn commit(&self, seq: u64, changes: &[Change]) {
            let mut indexer = Indexer::open(&self.writer).unwrap();
            let (events, cells) = bytes_of(changes);
            indexer.apply_entry(seq, &events, &cells).unwrap();
        }
    }

    /// Follow a host that `script` has given a log, and wait until the index
    /// has it.
    pub(crate) fn host(
        index: &Fixture,
        script: impl FnOnce(&MockEvents) -> &MockEvents,
    ) -> MockEvents {
        let host = MockEvents::start().unwrap();
        script(&host);
        follow(index, &host);
        host
    }

    /// Follow `host`, and wait until the index has its log.
    pub(crate) fn follow(index: &Fixture, host: &MockEvents) {
        let (follower, shutdown) = (Arc::clone(index), Arc::clone(&index.shutdown));
        let addr = host.addr();
        std::thread::spawn(move || follower.follow(addr, &shutdown));
        until(|| index.connected());
    }

    /// Wait for `done`.
    pub(crate) fn until(done: impl Fn() -> bool) {
        for _ in 0..1000 {
            if done() {
                return;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        panic!("it never happened");
    }

    pub(crate) fn balance(actor: u64, resource: u64, amount: u64) -> Change {
        let new_value = Amount::from_u64(amount);
        let changed = Event::BalanceChanged {
            resource,
            actor,
            old_value: Amount::from_u64(0),
            new_value,
        };
        let key = balance_key(actor, resource);
        (changed, vec![kernel_cell(&key, &encode_amount(new_value))])
    }
}

#[cfg(test)]
mod tests {
    use knomosis_amount::Amount;
    use knomosis_indexer::cells::{balance_key, encode_amount};
    use knomosis_storage::storage::{KeyValuePairs, Storage, StorageSnapshot};

    use super::testing::{balance, follow, host, until, Fixture};
    use super::{Index, Marks, MAX_LIVE_CELLS};
    use crate::ledger::event::Event;

    fn cells(index: &Index) -> KeyValuePairs {
        let mut cells = index.view().unwrap().scan(b"").unwrap();
        // The cursor says how far the database is, not what an answer says.
        cells.retain(|(key, _)| key != knomosis_indexer::cursor::CURSOR_KEY);
        cells
    }

    fn stored(index: &Index) -> KeyValuePairs {
        index.storage().snapshot().unwrap().scan(b"").unwrap()
    }

    fn seq(index: &Index) -> u64 {
        index.view().unwrap().marks().seq
    }

    /// While the indexer is so far behind that nothing more is read from the
    /// host, no turn is open.
    #[test]
    fn a_full_index_has_no_open_turn() {
        const ENTRIES: u64 = 64;
        let size = u64::try_from(MAX_LIVE_CELLS).unwrap() / ENTRIES;
        let index = Fixture::new();
        let host = host(&index, |host| host.settle(0));
        host.open(7, 100);
        until(|| index.open_turn() == Some((7, 100)));
        for seq in 1..=ENTRIES {
            let actors = seq * size..(seq + 1) * size;
            let events: Vec<_> = actors.map(|actor| balance(actor, 0, 1)).collect();
            host.entry(seq, &events);
        }
        until(|| index.open_turn().is_none());
        assert_eq!((seq(&index), index.connected()), (ENTRIES, true));
        index.commit(ENTRIES, &[]);
        until(|| index.open_turn() == Some((7, 100)));
        host.open(8, 0);
        until(|| index.open_turn() == Some((8, 0)));
    }

    /// What is live reads as if the indexer had it, by key, by prefix and by
    /// range, while the database has only what is final.
    #[test]
    fn a_view_is_what_the_indexer_would_have() {
        let revoked = [(Event::LocalPolicyRevoked { actor: 1 }, vec![])];
        let entries = [
            (1, vec![balance(1, 0, 10), balance(1, 1, 5)]),
            (3, vec![balance(2, 0, 7), balance(1, 1, 0)]),
            (4, revoked.to_vec()),
            (6, vec![balance(1, 0, 3)]),
        ];
        let (live, full) = (Fixture::new(), Fixture::new());
        for (seq, events) in &entries {
            full.commit(*seq, events);
        }
        live.commit(1, &entries[0].1);
        let before = stored(&live);
        let host = host(&live, |host| {
            for (seq, events) in &entries {
                host.entry(*seq, events);
            }
            host.settle(1)
        });
        assert_eq!(cells(&live), cells(&full));
        assert_eq!(stored(&live), before);
        let view = live.view().unwrap();
        assert_eq!((view.marks().seq, view.marks().settled), (6, 1));
        assert!(!view.confirming());
        assert!(view.get(&balance_key(3, 0)).unwrap().is_none());
        assert!(!view.confirming());
        let key = balance_key(1, 0);
        let three = encode_amount(Amount::from_u64(3));
        assert_eq!(view.get(&key).unwrap(), Some(three));
        assert!(view.confirming());
        for limit in 0..5 {
            assert_eq!(
                view.range(b"e", b"t", limit).unwrap(),
                full.view().unwrap().range(b"e", b"t", limit).unwrap()
            );
        }
        drop(view);
        // What is final is not confirming, though the database lacks it.
        host.settle(3);
        until(|| live.view().unwrap().marks().settled == 3);
        for (key, confirming) in [(balance_key(2, 0), false), (balance_key(1, 0), true)] {
            let view = live.view().unwrap();
            view.scan(&key).unwrap();
            assert_eq!(view.confirming(), confirming);
        }
        // The database catches up, and the live cells go.
        for (seq, events) in &entries[1..] {
            live.commit(*seq, events);
            assert_eq!(cells(&live), cells(&full));
        }
        host.settle(6);
        until(|| live.lock().cells.is_empty());
        assert_eq!(cells(&live), cells(&full));
    }

    /// When the host's list changes, what is live becomes what a gateway
    /// that starts now would build, and what is stored stays (plan OP.1b).
    #[test]
    fn a_changed_list_leaves_what_is_stored() {
        let index = Fixture::new();
        index.commit(1, &[balance(1, 0, 10)]);
        let before = stored(&index);
        let host = host(&index, |host| {
            host.entry(1, &[balance(1, 0, 10)])
                .settle(1)
                .entry(2, &[balance(1, 0, 11)])
                .entry(3, &[balance(3, 0, 1)])
        });
        assert_eq!(seq(&index), 3);
        let first = index.view().unwrap().marks();
        host.replace(&[(2, &[balance(1, 0, 12)])]);
        until(|| seq(&index) == 2);
        assert_eq!(
            index.view().unwrap().marks().generation,
            first.generation + 1
        );

        let fresh = Fixture::new();
        fresh.commit(1, &[balance(1, 0, 10)]);
        follow(&fresh, &host);
        assert_eq!(cells(&index), cells(&fresh));
        assert_eq!(stored(&index), before);
    }

    /// A host that is still behind the database counts from there.
    #[test]
    fn a_host_behind_the_database_catches_up() {
        let index = Fixture::new();
        index.commit(5, &[balance(1, 0, 10)]);
        let host = host(&index, |host| host.entry(1, &[balance(1, 0, 3)]));
        let marks = index.view().unwrap().marks();
        assert_eq!((marks.seq, marks.settled), (5, 5));
        host.entry(5, &[balance(1, 0, 10)])
            .entry(6, &[balance(1, 0, 11)]);
        until(|| seq(&index) == 6);
        assert_eq!(index.view().unwrap().marks(), Marks { seq: 6, ..marks });
    }

    /// Readers go on across a broken stream whose entries are still there.
    #[test]
    fn a_broken_stream_keeps_its_readers() {
        let index = Fixture::new();
        let first = host(&index, |host| host.entry(1, &[balance(1, 0, 10)]));
        let marks = index.view().unwrap().marks();
        assert_eq!((marks.seq, marks.settled), (1, 0));
        drop(first);
        until(|| !index.connected());
        // What was live stays in sight.
        assert_eq!(index.view().unwrap().marks(), marks);
        let _second = host(&index, |host| {
            host.entry(1, &[balance(1, 0, 10)])
                .entry(2, &[balance(1, 0, 11)])
        });
        let now = Marks { seq: 2, ..marks };
        assert_eq!(index.view().unwrap().marks(), now);
    }
}
