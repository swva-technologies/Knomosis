// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Indexer orchestration: dispatch events to the balance view and the
//! budget view and advance the cursor, atomically, in one storage
//! transaction.
//!
//! ## Dispatch table
//!
//! | Tag | Constructor              | Effect                                                      |
//! |-----|--------------------------|-------------------------------------------------------------|
//! | 0   | `BalanceChanged`         | `set(actor, resource, new_value)` (authoritative)           |
//! | 8   | `RewardIssued`           | `credit(recipient, resource, amount)` if no `BalanceChanged`|
//! | 9   | `WithdrawalRequested`    | `debit(sender, resource, amount)` if no `BalanceChanged`    |
//! | 10  | `DepositCredited`        | `credit(recipient, resource, amount)` if no `BalanceChanged`|
//! | 16, 17, 20 | budget events     | see [`crate::budget_view`]                                  |
//! | 25 to 30    | `Room`           | see [`crate::room_view`]                                    |
//! | 33, 34      | `Swap`           | see [`crate::swap_view`]                                    |
//! | 35 to 42    | `Deal`           | see [`crate::deal_view`]                                    |
//! | All other tags                 | no-op                                                |
//!
//! ## Atomicity
//!
//! An entry's events are applied inside a single storage transaction
//! whose last operation is the cursor advance.  On any error the whole
//! entry is rolled back, the cursor does not move, and the next
//! subscription delivers it again.

use std::collections::HashSet;

use knomosis_cli_common::genesis::GenesisKey;
use knomosis_storage::storage::{Storage, StorageTransaction};

use crate::account::apply_account_event;
use crate::balance::{BalanceError, BalanceTxView};
use crate::budget_view::{apply_budget_event, BudgetError};
use crate::cursor::{
    advance_cursor_in_tx, ensure_identifier, read_cursor, CursorError, GENESIS_KEYS_KEY,
};
use crate::deal_view::{apply_deal_event, DealError};
use crate::decoder::DecodeError;
use crate::event::{ActorId, Event, ResourceId};
use crate::event_log::put_events;
use crate::room_view::{apply_room_event, RoomError};
use crate::swap_view::{apply_swap_events, SwapError};
use crate::INDEXER_IDENTIFIER;

/// Indexer-level errors.
#[derive(Debug, thiserror::Error)]
pub enum IndexerError {
    /// Storage error (open / read / write / commit).
    #[error("storage error: {0}")]
    Storage(#[from] knomosis_storage::storage::StorageError),
    /// Balance-view error (overflow / underflow / corrupt cell).
    #[error("balance error: {0}")]
    Balance(#[from] BalanceError),
    /// Budget-view error (overflow / underflow / corrupt cell).
    #[error("budget-view error: {0}")]
    Budget(#[from] BudgetError),
    /// Room-view error (missing or corrupt record).
    #[error("room-view error: {0}")]
    Room(#[from] RoomError),
    /// Swap-view error (missing or corrupt record).
    #[error("swap-view error: {0}")]
    Swap(#[from] SwapError),
    /// Deal-view error (missing or corrupt record).
    #[error("deal-view error: {0}")]
    Deal(#[from] DealError),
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
    /// CBE decoder error.
    #[error("decoder error at seq {seq}: {source}")]
    Decode {
        /// The event sequence number whose payload failed.
        seq: u64,
        /// The underlying decoder error.
        #[source]
        source: DecodeError,
    },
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
    /// `apply_batch` calls reject with [`IndexerError::Poisoned`].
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
            let registered = Event::IdentityRegistered {
                actor: entry.actor,
                key: entry.key.to_vec(),
            };
            apply_account_event(&mut *tx, &registered)?;
        }
        tx.put(GENESIS_KEYS_KEY, &registry)?;
        tx.commit()?;
        Ok(())
    }

    /// `true` if a previous `apply_batch` cascade-failed.
    #[must_use]
    pub fn is_poisoned(&self) -> bool {
        self.poisoned
    }

    /// Current cursor value (last-committed seq).
    #[must_use]
    pub fn cursor(&self) -> u64 {
        self.cursor
    }

    /// Apply the events of entry `seq` ([`stage_entry`]) in one storage
    /// transaction.
    ///
    /// # Errors
    ///
    /// See [`IndexerError`].
    pub fn apply_batch(&mut self, seq: u64, events: &[Event]) -> Result<(), IndexerError> {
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
        stage_entry(&mut *tx, seq, events)?;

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

/// Stage everything entry `seq` changes in the index: the views, its own
/// events ([`crate::event_log`]) and the cursor.  The gateway stages the
/// entries that are not final yet with this too, over the index.
///
/// # Errors
///
/// See [`IndexerError`].  What was staged is to be dropped.
pub fn stage_entry(
    tx: &mut dyn StorageTransaction,
    seq: u64,
    events: &[Event],
) -> Result<(), IndexerError> {
    // A `BalanceChanged` overrides the semantic events of its pair, which
    // would count the same movement twice.
    let bc_pairs: HashSet<(ActorId, ResourceId)> = events
        .iter()
        .filter_map(|e| match e {
            Event::BalanceChanged {
                actor, resource, ..
            } => Some((*actor, *resource)),
            _ => None,
        })
        .collect();
    let mut balances = BalanceTxView::new(tx);
    for event in events {
        apply_balance_semantic_event(&mut balances, event, &bc_pairs)?;
    }
    for event in events {
        if let Event::BalanceChanged {
            resource,
            actor,
            new_value,
            ..
        } = event
        {
            balances.set(*actor, *resource, *new_value)?;
        }
    }
    // The kernel emits an action's budget credit before its charge, so log
    // order never underflows.
    for event in events {
        apply_budget_event(tx, event)?;
        apply_account_event(tx, event)?;
        apply_room_event(tx, seq, event)?;
        apply_deal_event(tx, seq, event)?;
    }
    apply_swap_events(tx, events)?;
    put_events(tx, seq, events)?;
    // Last, so nothing is staged after the advance.
    advance_cursor_in_tx(tx, seq)?;
    Ok(())
}

/// Apply a semantic event (`RewardIssued` / `WithdrawalRequested` /
/// `DepositCredited`) to the balance view, but only if `(actor,
/// resource)` is not covered by a `BalanceChanged` in the same batch.
fn apply_balance_semantic_event(
    balances: &mut BalanceTxView<'_>,
    event: &Event,
    bc_pairs: &HashSet<(ActorId, ResourceId)>,
) -> Result<(), IndexerError> {
    match event {
        Event::WithdrawalRequested {
            resource,
            sender,
            amount,
            ..
        } => {
            if bc_pairs.contains(&(*sender, *resource)) {
                return Ok(());
            }
            balances.debit(*sender, *resource, *amount)?;
        }
        Event::RewardIssued {
            resource,
            recipient,
            amount,
        }
        | Event::DepositCredited {
            resource,
            recipient,
            amount,
            ..
        } => {
            if bc_pairs.contains(&(*recipient, *resource)) {
                return Ok(());
            }
            balances.credit(*recipient, *resource, *amount)?;
        }
        _ => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Indexer, IndexerError};
    use crate::balance::BalanceView;
    use crate::budget_view::{budget_key, read_budget};
    use crate::event::{Event, RESOURCE_ID_ETH};
    use knomosis_amount::Amount;
    use knomosis_storage::sqlite::SqliteStorage;
    use knomosis_storage::storage::Storage;

    /// Indexer is constructable + reads cursor 0 from a fresh DB.
    #[test]
    fn open_fresh_db() {
        let s = SqliteStorage::open_in_memory().unwrap();
        let ix = Indexer::open(&s).unwrap();
        assert_eq!(ix.cursor(), 0);
        assert!(!ix.is_poisoned());
    }

    /// Reopen preserves the cursor across indexer instances.
    #[test]
    fn reopen_preserves_cursor() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("ix.db");
        {
            let s = SqliteStorage::open(&path).unwrap();
            let mut ix = Indexer::open(&s).unwrap();
            let events = vec![Event::BalanceChanged {
                resource: 1,
                actor: 2,
                old_value: Amount::from_u64(0),
                new_value: Amount::from_u64(100),
            }];
            ix.apply_batch(1, &events).unwrap();
            assert_eq!(ix.cursor(), 1);
        }
        let s = SqliteStorage::open(&path).unwrap();
        let ix = Indexer::open(&s).unwrap();
        assert_eq!(ix.cursor(), 1);
    }

    /// BalanceChanged sets the balance authoritatively.
    #[test]
    fn dispatch_balance_changed() {
        let s = SqliteStorage::open_in_memory().unwrap();
        let mut ix = Indexer::open(&s).unwrap();
        ix.apply_batch(
            1,
            &[Event::BalanceChanged {
                resource: 1,
                actor: 42,
                old_value: Amount::from_u64(0),
                new_value: Amount::from_u64(500),
            }],
        )
        .unwrap();
        let bv = BalanceView::new(&s);
        assert_eq!(bv.get(42, 1).unwrap(), Amount::from_u64(500));
    }

    /// RewardIssued credits the recipient.
    #[test]
    fn dispatch_reward_issued() {
        let s = SqliteStorage::open_in_memory().unwrap();
        let mut ix = Indexer::open(&s).unwrap();
        ix.apply_batch(
            1,
            &[Event::RewardIssued {
                resource: 2,
                recipient: 7,
                amount: Amount::from_u64(100),
            }],
        )
        .unwrap();
        let bv = BalanceView::new(&s);
        assert_eq!(bv.get(7, 2).unwrap(), Amount::from_u64(100));
    }

    /// WithdrawalRequested debits the sender; underflow halts.
    #[test]
    fn dispatch_withdrawal_underflow_halts() {
        let s = SqliteStorage::open_in_memory().unwrap();
        let mut ix = Indexer::open(&s).unwrap();
        // Seed actor with 50.
        ix.apply_batch(
            1,
            &[Event::BalanceChanged {
                resource: 1,
                actor: 1,
                old_value: Amount::from_u64(0),
                new_value: Amount::from_u64(50),
            }],
        )
        .unwrap();
        // Try withdraw 100 → underflow.
        let result = ix.apply_batch(
            2,
            &[Event::WithdrawalRequested {
                resource: 1,
                sender: 1,
                amount: Amount::from_u64(100),
                recipient_l1: [0; 20],
                withdrawal_id: 1,
            }],
        );
        assert!(matches!(result, Err(IndexerError::Balance(_))));
        // Cursor stays at 1.
        assert_eq!(ix.cursor(), 1);
        let bv = BalanceView::new(&s);
        assert_eq!(bv.get(1, 1).unwrap(), Amount::from_u64(50));
    }

    /// An entry without events moves the cursor and nothing else.
    #[test]
    fn an_entry_may_have_no_events() {
        let s = SqliteStorage::open_in_memory().unwrap();
        let mut ix = Indexer::open(&s).unwrap();
        let before = s.scan(b"").unwrap().len();
        ix.apply_batch(3, &[]).unwrap();
        assert_eq!(ix.cursor(), 3);
        assert_eq!(s.scan(b"").unwrap().len(), before + 1);
    }

    /// `apply_batch` rejects a stale seq.
    #[test]
    fn stale_seq_rejected() {
        let s = SqliteStorage::open_in_memory().unwrap();
        let mut ix = Indexer::open(&s).unwrap();
        ix.apply_batch(
            5,
            &[Event::BalanceChanged {
                resource: 1,
                actor: 1,
                old_value: Amount::from_u64(0),
                new_value: Amount::from_u64(100),
            }],
        )
        .unwrap();
        assert!(matches!(
            ix.apply_batch(
                5,
                &[Event::BalanceChanged {
                    resource: 1,
                    actor: 1,
                    old_value: Amount::from_u64(0),
                    new_value: Amount::from_u64(200)
                }]
            ),
            Err(IndexerError::StaleEvent { seq: 5, cursor: 5 })
        ));
        assert_eq!(ix.cursor(), 5);
    }

    /// **Audit-regression**: an external writer that already committed
    /// this seq must not have its batch applied a second time.
    ///
    /// `apply_batch`'s entry guard only compares against the IN-MEMORY
    /// cursor, so a second writer that commits seq N while this instance
    /// still believes it is at N-1 sails past it.  The in-transaction
    /// guard is the backstop, and it must reject `new_value == on-disk`
    /// (not just `<`): otherwise the batch's credits are counted twice.
    #[test]
    fn batch_at_an_externally_committed_seq_is_rejected() {
        let s = SqliteStorage::open_in_memory().unwrap();
        let mut ix = Indexer::open(&s).unwrap();
        ix.apply_batch(
            1,
            &[Event::BalanceChanged {
                resource: 0,
                actor: 1,
                old_value: Amount::from_u64(0),
                new_value: Amount::from_u64(500),
            }],
        )
        .unwrap();

        // Simulate the external writer: advance ONLY the on-disk cursor to
        // seq 2, leaving this instance's in-memory cursor at 1.
        crate::cursor::write_cursor(&s, 2).unwrap();

        // A DepositCredited is non-authoritative (no BalanceChanged for the
        // pair), so a double-apply would credit +100 twice.
        let batch = [Event::DepositCredited {
            resource: 0,
            recipient: 1,
            amount: Amount::from_u64(100),
            deposit_id: 7,
        }];
        let err = ix.apply_batch(2, &batch).unwrap_err();
        assert!(
            matches!(
                err,
                IndexerError::Cursor(crate::cursor::CursorError::NonMonotonicAdvance {
                    current: 2,
                    attempted: 2
                })
            ),
            "expected NonMonotonicAdvance at the externally-committed seq, got {err:?}"
        );
        // The transaction rolled back: the balance is untouched.
        assert_eq!(
            BalanceView::new(&s).get(1, 0).unwrap(),
            Amount::from_u64(500)
        );
    }

    /// **Audit-regression**: a multi-event batch (transfer-shaped)
    /// applies atomically.
    #[test]
    fn transfer_shaped_batch_atomic() {
        let s = SqliteStorage::open_in_memory().unwrap();
        let mut ix = Indexer::open(&s).unwrap();
        ix.apply_batch(
            1,
            &[Event::BalanceChanged {
                resource: 0,
                actor: 1,
                old_value: Amount::from_u64(0),
                new_value: Amount::from_u64(500),
            }],
        )
        .unwrap();
        ix.apply_batch(
            2,
            &[
                Event::BalanceChanged {
                    resource: 0,
                    actor: 1,
                    old_value: Amount::from_u64(500),
                    new_value: Amount::from_u64(300),
                },
                Event::BalanceChanged {
                    resource: 0,
                    actor: 2,
                    old_value: Amount::from_u64(0),
                    new_value: Amount::from_u64(200),
                },
            ],
        )
        .unwrap();
        let bv = BalanceView::new(&s);
        assert_eq!(bv.get(1, 0).unwrap(), Amount::from_u64(300));
        assert_eq!(bv.get(2, 0).unwrap(), Amount::from_u64(200));
    }

    /// A fee deposit moves the balance view and the budget view in one
    /// batch, and the recipient's next action is charged from it.
    #[test]
    fn deposit_with_fee_credits_both_views() {
        let s = SqliteStorage::open_in_memory().unwrap();
        let mut ix = Indexer::open(&s).unwrap();
        ix.apply_batch(
            1,
            &[
                Event::BalanceChanged {
                    resource: RESOURCE_ID_ETH,
                    actor: 42,
                    old_value: Amount::from_u64(0),
                    new_value: Amount::from_u64(900),
                },
                Event::BalanceChanged {
                    resource: RESOURCE_ID_ETH,
                    actor: 1,
                    old_value: Amount::from_u64(0),
                    new_value: Amount::from_u64(100),
                },
                Event::DepositWithFeeCredited {
                    recipient: 42,
                    user_amount: Amount::from_u64(900),
                    pool_amount: Amount::from_u64(100),
                    units: 50,
                    deposit_id: 7,
                },
            ],
        )
        .unwrap();
        ix.apply_batch(
            2,
            &[Event::BudgetConsumed {
                actor: 42,
                amount: 1,
            }],
        )
        .unwrap();
        let bv = BalanceView::new(&s);
        assert_eq!(bv.get(42, RESOURCE_ID_ETH).unwrap(), Amount::from_u64(900));
        assert_eq!(bv.get(1, RESOURCE_ID_ETH).unwrap(), Amount::from_u64(100));
        assert_eq!(read_budget(&s, 42).unwrap(), Amount::from_u64(49));
    }

    /// **Atomicity**: a budget overflow halts the WHOLE batch,
    /// balances included.
    #[test]
    fn budget_overflow_rolls_back_the_batch() {
        let s = SqliteStorage::open_in_memory().unwrap();
        s.put(&budget_key(42), &Amount::MAX.to_be_bytes()).unwrap();
        let mut ix = Indexer::open(&s).unwrap();
        let result = ix.apply_batch(
            1,
            &[
                Event::BalanceChanged {
                    resource: 0,
                    actor: 99,
                    old_value: Amount::from_u64(0),
                    new_value: Amount::from_u64(555),
                },
                Event::ActionBudgetTopUp {
                    recipient: 42,
                    signer: 42,
                    units: 100,
                    amount: Amount::from_u64(1),
                },
            ],
        );
        assert!(matches!(result, Err(IndexerError::Budget(_))));
        assert_eq!(ix.cursor(), 0);
        let bv = BalanceView::new(&s);
        assert_eq!(bv.get(99, 0).unwrap(), Amount::from_u64(0));
    }

    /// Identifier mismatch on reopen rejects (preserved from v1).
    #[test]
    fn identifier_mismatch_on_reopen() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("ix.db");
        {
            let s = SqliteStorage::open(&path).unwrap();
            s.put(crate::cursor::IDENTIFIER_KEY, b"other/v1").unwrap();
        }
        let s = SqliteStorage::open(&path).unwrap();
        let result = Indexer::open(&s);
        assert!(matches!(
            result,
            Err(IndexerError::Cursor(
                crate::cursor::CursorError::IdentifierMismatch { .. }
            ))
        ));
    }

    /// **Audit-regression**: cursor advance happens AFTER commit
    /// success.  Pin on the happy path.
    #[test]
    fn cursor_updates_on_commit_success() {
        let s = SqliteStorage::open_in_memory().unwrap();
        let mut ix = Indexer::open(&s).unwrap();
        let pre = ix.cursor();
        ix.apply_batch(
            10,
            &[Event::BalanceChanged {
                resource: 0,
                actor: 1,
                old_value: Amount::from_u64(0),
                new_value: Amount::from_u64(100),
            }],
        )
        .unwrap();
        assert_eq!(ix.cursor(), 10);
        assert_ne!(ix.cursor(), pre);
        let on_disk = crate::cursor::read_cursor(&s).unwrap();
        assert_eq!(on_disk, 10);
    }
}
