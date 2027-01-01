// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Take an entry into the index: the cells it changed, its events and the
//! cursor, in one storage transaction.
//!
//! On any error the whole entry is rolled back, the cursor does not move, and
//! the next subscription delivers it again.

use knomosis_cli_common::genesis::GenesisKey;
use knomosis_storage::storage::{Storage, StorageTransaction};

use crate::cells::{encode_signer, put_cell, signer_key, CellError};
use crate::cursor::{
    advance_cursor_in_tx, ensure_identifier, read_cursor, CursorError, GENESIS_KEYS_KEY,
};
use crate::event_log::put_events;
use crate::INDEXER_IDENTIFIER;

/// Indexer-level errors.
#[derive(Debug, thiserror::Error)]
pub enum IndexerError {
    /// Storage error (open / read / write / commit).
    #[error("storage error: {0}")]
    Storage(#[from] knomosis_storage::storage::StorageError),
    /// A cell of the entry was refused.
    #[error("entry {seq}: {source}")]
    Cell {
        /// The entry.
        seq: u64,
        /// What is wrong with the cell.
        #[source]
        source: CellError,
    },
    /// Cursor error (non-monotone / corrupt cell / identifier
    /// mismatch).
    #[error("cursor error: {0}")]
    Cursor(#[from] CursorError),
    /// The index was built from other genesis keys, or read events before
    /// it was given any.
    #[error(
        "this index was built from other genesis keys; give the deployment's own, \
         or delete the database and let it be rebuilt"
    )]
    OtherGenesisKeys,
    /// The event's seq is at or before the cursor.
    #[error("stale event seq {seq} (cursor at {cursor})")]
    StaleEvent {
        /// The event's seq.
        seq: u64,
        /// Current cursor value.
        cursor: u64,
    },
    /// `tx.commit()` reported an error but the SQLite-level state
    /// may have partially succeeded; the in-memory cursor was
    /// reloaded from disk.  Recoverable.
    #[error("commit ambiguous at seq {seq} (disk cursor after reload: {disk_cursor})")]
    CommitAmbiguous {
        /// The seq being committed.
        seq: u64,
        /// The disk cursor value AFTER reload from storage.
        disk_cursor: u64,
    },
    /// `tx.commit()` AND the disk-cursor reload BOTH failed.
    /// Unrecoverable; the indexer poisons itself.
    #[error(
        "cursor recovery failed at seq {seq} (commit error: {commit_error}; cursor read error: {cursor_error})"
    )]
    CursorRecoveryFailed {
        /// The seq being committed.
        seq: u64,
        /// The original commit error.
        commit_error: String,
        /// The cursor-read error.
        cursor_error: String,
    },
    /// The indexer is poisoned from a previous CursorRecoveryFailed.
    #[error("indexer poisoned by a previous cursor-recovery failure; restart required")]
    Poisoned,
}

/// An indexer instance over a [`Storage`] backend.
pub struct Indexer<'a, S: Storage + ?Sized> {
    storage: &'a S,
    /// Last-committed cursor value, mirrored in memory.
    cursor: u64,
    /// Poisoned by a previous `CursorRecoveryFailed`; subsequent
    /// `apply_entry` calls reject with [`IndexerError::Poisoned`].
    poisoned: bool,
}

impl<S: Storage + ?Sized> std::fmt::Debug for Indexer<'_, S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Indexer")
            .field("cursor", &self.cursor)
            .field("poisoned", &self.poisoned)
            .finish_non_exhaustive()
    }
}

impl<'a, S: Storage + ?Sized> Indexer<'a, S> {
    /// Open an indexer over `storage`.
    ///
    /// # Errors
    ///
    /// See [`IndexerError`].
    pub fn open(storage: &'a S) -> Result<Self, IndexerError> {
        ensure_identifier(storage, INDEXER_IDENTIFIER)?;
        let cursor = read_cursor(storage)?;
        tracing::info!(cursor, identifier = INDEXER_IDENTIFIER, "indexer opened");
        Ok(Self {
            storage,
            cursor,
            poisoned: false,
        })
    }

    /// Register the deployment's genesis keys, which no event announces.
    /// They go in before the first event and are recorded, so a restart
    /// with the same ones, or with none, changes nothing.
    ///
    /// # Errors
    ///
    /// [`IndexerError::OtherGenesisKeys`] when the index was built from
    /// other keys; a storage error.
    pub fn register_genesis(&self, keys: &[GenesisKey]) -> Result<(), IndexerError> {
        if keys.is_empty() {
            return Ok(());
        }
        let mut keys = keys.to_vec();
        keys.sort_by_key(|entry| entry.actor);
        let registry: Vec<u8> = keys
            .iter()
            .flat_map(|entry| entry.actor.to_be_bytes().into_iter().chain(entry.key))
            .collect();
        let mut tx = self.storage.transaction()?;
        match tx.get(GENESIS_KEYS_KEY)? {
            Some(recorded) if recorded == registry => return Ok(()),
            None if self.cursor == 0 => {}
            _ => return Err(IndexerError::OtherGenesisKeys),
        }
        for entry in keys {
            tx.put(&signer_key(entry.actor), &encode_signer(&entry.key))?;
        }
        tx.put(GENESIS_KEYS_KEY, &registry)?;
        tx.commit()?;
        Ok(())
    }

    /// `true` if a previous `apply_entry` cascade-failed.
    #[must_use]
    pub fn is_poisoned(&self) -> bool {
        self.poisoned
    }

    /// Current cursor value (last-committed seq).
    #[must_use]
    pub fn cursor(&self) -> u64 {
        self.cursor
    }

    /// Apply entry `seq` ([`stage_entry`]) in one storage transaction.
    ///
    /// # Errors
    ///
    /// See [`IndexerError`].
    pub fn apply_entry(
        &mut self,
        seq: u64,
        events: &[Vec<u8>],
        cells: &[Vec<u8>],
    ) -> Result<(), IndexerError> {
        if self.poisoned {
            return Err(IndexerError::Poisoned);
        }
        if seq <= self.cursor {
            return Err(IndexerError::StaleEvent {
                seq,
                cursor: self.cursor,
            });
        }

        let mut tx = self.storage.transaction()?;
        stage_entry(&mut *tx, seq, events, cells)?;

        // Commit.  On commit failure, re-sync the in-memory
        // cursor with disk (matching the v1 recovery discipline).
        match tx.commit() {
            Ok(()) => {
                self.cursor = seq;
                Ok(())
            }
            Err(commit_err) => match read_cursor(self.storage) {
                Ok(disk_cursor) => {
                    self.cursor = disk_cursor;
                    if disk_cursor >= seq {
                        Err(IndexerError::CommitAmbiguous { seq, disk_cursor })
                    } else {
                        Err(commit_err.into())
                    }
                }
                Err(cursor_err) => {
                    self.poisoned = true;
                    Err(IndexerError::CursorRecoveryFailed {
                        seq,
                        commit_error: commit_err.to_string(),
                        cursor_error: cursor_err.to_string(),
                    })
                }
            },
        }
    }

    /// Re-read the on-disk cursor (e.g. after another process
    /// committed).
    ///
    /// # Errors
    ///
    /// See [`CursorError`].
    pub fn reload_cursor(&mut self) -> Result<(), IndexerError> {
        self.cursor = read_cursor(self.storage)?;
        Ok(())
    }
}

/// Stage everything entry `seq` changes in the index: the cells
/// ([`crate::cells`]), its own events ([`crate::event_log`]) and the cursor.
/// The gateway stages the entries that are not final yet with this too, over
/// the index.
///
/// # Errors
///
/// See [`IndexerError`].  What was staged is to be dropped.
pub fn stage_entry(
    tx: &mut dyn StorageTransaction,
    seq: u64,
    events: &[Vec<u8>],
    cells: &[Vec<u8>],
) -> Result<(), IndexerError> {
    for cell in cells {
        put_cell(tx, cell).map_err(|source| IndexerError::Cell { seq, source })?;
    }
    put_events(tx, seq, events)?;
    // Last, so nothing is staged after the advance.
    advance_cursor_in_tx(tx, seq)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Indexer, IndexerError};
    use crate::cells::{
        balance_key, deal_key, deals_prefix, decode_signer, encode_amount, encode_count,
        kernel_cell, order_key, pair, signer_key, CellError, SWAP_POOL_KEY,
    };
    use crate::cursor::{write_cursor, CursorError, IDENTIFIER_KEY};
    use knomosis_amount::Amount;
    use knomosis_cli_common::genesis::GenesisKey;
    use knomosis_storage::sqlite::SqliteStorage;
    use knomosis_storage::storage::Storage;

    fn balance(account: u64, resource: u64, amount: u64) -> Vec<u8> {
        let value = encode_amount(Amount::from_u64(amount));
        kernel_cell(&balance_key(account, resource), &value)
    }

    /// The index holds the kernel's bytes under its own key, what an account
    /// has lies together, and a cell without a value is gone.
    #[test]
    fn cells_are_stored_as_they_come() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        // The kernel's own key of resource 1 and account 2, byte by byte.
        let mut kernel = vec![0; 65];
        (kernel[32], kernel[64]) = (1, 2);
        kernel.extend(encode_amount(Amount::from_u64(7)));
        assert_eq!(kernel, balance(2, 1, 7));
        let order = |round, from| kernel_cell(&order_key(2, round, from), &[1]);
        let pool = kernel_cell(&SWAP_POOL_KEY, &[9]);
        let cells = [kernel, balance(3, 1, 8), order(256, 0), order(3, 1), pool];
        indexer.apply_entry(4, &[], &cells).unwrap();
        let rows = |key: &[u8]| storage.scan(&key[..11]).unwrap();
        let held = rows(&balance_key(2, 0));
        assert_eq!(
            held,
            [(balance_key(2, 1).to_vec(), cells[0][65..].to_vec())]
        );
        let orders = rows(&order_key(2, 0, 0));
        let orders: Vec<_> = orders.iter().filter_map(|(key, _)| pair(key)).collect();
        assert_eq!(orders, [(3, 1), (256, 0)]);
        assert_eq!(storage.get(&SWAP_POOL_KEY).unwrap(), Some(vec![9]));

        let gone = kernel_cell(&order_key(2, 3, 1), &[]);
        indexer.apply_entry(5, &[], &[gone]).unwrap();
        assert_eq!(rows(&order_key(2, 0, 0)).len(), 1);
    }

    /// An open deal is listed for its payer, the payer's agent and the payee.
    #[test]
    fn deals_are_listed_while_they_are_open() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        let deal = |rest: &[u8]| {
            let parties = [5, 6, 7].map(encode_count).concat();
            let value = [&[1; 50][..], &parties, rest].concat();
            kernel_cell(&deal_key((5, 2)), &value)
        };
        let listed = |account| {
            let rows = storage.scan(&deals_prefix(account)).unwrap();
            rows.iter().map(|(key, _)| pair(key)).collect::<Vec<_>>()
        };
        for (seq, cell, lists) in [
            (1, deal(&[1]), &[Some((5, 2))][..]),
            (2, deal(&[2]), &[Some((5, 2))]),
            (3, kernel_cell(&deal_key((5, 2)), &[]), &[]),
        ] {
            indexer.apply_entry(seq, &[], &[cell]).unwrap();
            for account in [5, 6, 7] {
                assert_eq!(listed(account), lists, "entry {seq}, account {account}");
            }
        }
        assert!(storage.get(&deal_key((5, 2))).unwrap().is_none());
    }

    /// An entry with something else than cells changes nothing.
    #[test]
    fn what_is_no_cell_is_refused_whole() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        let mut wide = balance(1, 0, 5);
        wide[16] = 1;
        let mut second = balance(1, 0, 5);
        second[56] = 1;
        let cut = kernel_cell(&deal_key((5, 2)), &[1; 60]);
        for cell in [vec![0; 64], wide, second, cut] {
            assert!(matches!(
                indexer.apply_entry(1, &[vec![1]], &[balance(1, 0, 5), cell]),
                Err(IndexerError::Cell {
                    seq: 1,
                    source: CellError::Malformed
                })
            ));
        }
        assert_eq!(
            (indexer.cursor(), storage.scan(b"s/").unwrap().len()),
            (0, 0)
        );
    }

    /// An entry without events or cells moves the cursor and nothing else,
    /// and a new indexer goes on from there.
    #[test]
    fn the_cursor_is_kept() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("index.db");
        {
            let storage = SqliteStorage::open(&path).unwrap();
            let mut indexer = Indexer::open(&storage).unwrap();
            assert_eq!(indexer.cursor(), 0);
            let before = storage.scan(b"").unwrap().len();
            indexer.apply_entry(3, &[], &[]).unwrap();
            assert_eq!(storage.scan(b"").unwrap().len(), before + 1);
        }
        let storage = SqliteStorage::open(&path).unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        assert_eq!(indexer.cursor(), 3);
        assert!(matches!(
            indexer.apply_entry(3, &[], &[]),
            Err(IndexerError::StaleEvent { seq: 3, cursor: 3 })
        ));
    }

    /// What another writer has committed meanwhile is not written again: the
    /// transaction looks at the cursor on disk, not at the one in memory.
    #[test]
    fn an_entry_that_another_writer_committed_is_refused() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        indexer.apply_entry(1, &[], &[balance(1, 0, 5)]).unwrap();
        write_cursor(&storage, 2).unwrap();
        assert!(matches!(
            indexer.apply_entry(2, &[], &[balance(1, 0, 6)]),
            Err(IndexerError::Cursor(CursorError::NonMonotonicAdvance {
                current: 2,
                attempted: 2
            }))
        ));
        let held = storage.get(&balance_key(1, 0)).unwrap();
        assert_eq!(held, Some(encode_amount(Amount::from_u64(5))));
    }

    /// The keys of genesis are there before the first entry, and stay the
    /// ones the index was built from.
    #[test]
    fn genesis_keys_come_first() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        let entry = |actor, byte| GenesisKey {
            actor,
            key: [byte; 33],
        };
        indexer
            .register_genesis(&[entry(5, 2), entry(4, 1)])
            .unwrap();
        let held = storage.get(&signer_key(4)).unwrap().unwrap();
        assert_eq!(decode_signer(&held), Some(&[1; 33][..]));
        indexer.apply_entry(1, &[], &[]).unwrap();
        for same in [&[entry(4, 1), entry(5, 2)][..], &[]] {
            indexer.register_genesis(same).unwrap();
        }
        assert!(matches!(
            indexer.register_genesis(&[entry(4, 3)]),
            Err(IndexerError::OtherGenesisKeys)
        ));
        // Entries were read before any keys were given.
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        indexer.apply_entry(1, &[], &[]).unwrap();
        assert!(matches!(
            indexer.register_genesis(&[entry(4, 1)]),
            Err(IndexerError::OtherGenesisKeys)
        ));
    }

    /// Another program's database is left alone.
    #[test]
    fn another_identifier_is_refused() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        storage.put(IDENTIFIER_KEY, b"other/v1").unwrap();
        assert!(matches!(
            Indexer::open(&storage),
            Err(IndexerError::Cursor(CursorError::IdentifierMismatch { .. }))
        ));
    }
}
