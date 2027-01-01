// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The events themselves, by entry: `"e/" + seq` (8 bytes, big-endian)
//! holds the CBE bytes of the entry's events
//! ([`knomosis_event_stream::join_events`]).  An entry without events has
//! no cell.

use knomosis_event_stream::{join_events, split_events};
use knomosis_storage::storage::{StorageError, StorageSnapshot, StorageTransaction};

/// The storage key of an entry's events.  Keys sort by entry.
fn events_key(seq: u64) -> [u8; 10] {
    let mut key = *b"e/\0\0\0\0\0\0\0\0";
    key[2..].copy_from_slice(&seq.to_be_bytes());
    key
}

/// Stage the events of entry `seq`.
pub(crate) fn put_events(
    tx: &mut dyn StorageTransaction,
    seq: u64,
    events: &[Vec<u8>],
) -> Result<(), StorageError> {
    if events.is_empty() {
        return Ok(());
    }
    tx.put(&events_key(seq), &join_events(events))
}

/// An entry's sequence number and the CBE bytes of its events.
pub type EntryEvents = (u64, Vec<Vec<u8>>);

/// The first `limit` entries after `after` that have events.
///
/// # Errors
///
/// A storage error, or a corrupt cell.
pub fn read_events(
    index: &dyn StorageSnapshot,
    after: u64,
    limit: usize,
) -> Result<Vec<EntryEvents>, StorageError> {
    let Some(first) = after.checked_add(1) else {
        return Ok(Vec::new());
    };
    // "e0" is the first key after every "e/" one.
    index
        .range(&events_key(first), b"e0", limit)?
        .into_iter()
        .map(|(key, value)| {
            let seq = key.get(2..).and_then(|seq| seq.try_into().ok());
            seq.map(u64::from_be_bytes)
                .zip(split_events(&value))
                .ok_or_else(|| StorageError::Backend("corrupt events cell".to_owned()))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::read_events;
    use crate::indexer::Indexer;
    use knomosis_storage::sqlite::SqliteStorage;
    use knomosis_storage::storage::Storage;

    /// Entries read back in pages, and those without events are passed over.
    #[test]
    fn entries_read_back_in_order() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        let entry = |seq: u64| (seq, vec![seq.to_be_bytes().to_vec(); 2]);
        for (seq, events) in [1, 256, 257].map(entry) {
            indexer.apply_entry(seq, &events, &[]).unwrap();
        }
        indexer.apply_entry(300, &[], &[]).unwrap();
        let index = storage.snapshot().unwrap();
        for (after, limit, found) in [
            (0, 2, vec![entry(1), entry(256)]),
            (1, 9, vec![entry(256), entry(257)]),
            (257, 9, vec![]),
            (u64::MAX, 9, vec![]),
        ] {
            assert_eq!(read_events(&*index, after, limit).unwrap(), found);
        }
        drop(index);
        storage.put(b"e/\0\0\0\0\0\0\0\x01", &[1]).unwrap();
        assert!(read_events(&*storage.snapshot().unwrap(), 0, 9).is_err());
    }
}
