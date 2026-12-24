// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Per-actor action-budget view.
//!
//! The kernel holds one number per actor, the units of action budget
//! left, and moves it only by credits and charges, each announced by an
//! event:
//!
//! | Tag | Event                    | Effect                          |
//! |-----|--------------------------|---------------------------------|
//! | 16  | `DepositWithFeeCredited` | `budget[recipient] += units`    |
//! | 17  | `ActionBudgetTopUp`      | `budget[recipient] += units`    |
//! | 20  | `BudgetConsumed`         | `budget[actor] -= amount`       |
//! | 31  | `PosterPaid`             | `budget[poster] += units`       |
//! | 32  | `BudgetSold`             | `budget[seller] -= units`       |
//!
//! Applying them in log order therefore reproduces the kernel's budget
//! exactly, not an estimate of it.  Lean proves the "only"
//! half (`Authority.budget_changes_only_by_grant_or_charge`).
//!
//! Cells live in the `kv` table under `"u/" + actor(8BE)` as 32-byte
//! big-endian integers; an absent cell is zero.  Arithmetic is checked:
//! an overflow or underflow cannot come from a truthful event stream,
//! so it halts the batch rather than publishing a wrong budget.

use knomosis_storage::storage::{Storage, StorageError, StorageTransaction};

use crate::event::{ActorId, Amount, BudgetUnits, Event};

/// Key prefix for budget cells.
pub const BUDGET_KEY_PREFIX: &[u8; 2] = b"u/";

/// Budget-view errors.
#[derive(Debug, thiserror::Error)]
pub enum BudgetError {
    /// The underlying storage failed.
    #[error("storage error: {0}")]
    Storage(#[from] StorageError),
    /// A credit would exceed the cell's range.
    #[error("budget credit overflow for actor {actor}: {current} + {units}")]
    CreditOverflow {
        /// Actor whose budget would overflow.
        actor: ActorId,
        /// Budget before the credit.
        current: Amount,
        /// Units credited.
        units: BudgetUnits,
    },
    /// The kernel charged more than this view holds, so the view has
    /// missed a credit.
    #[error("budget charge underflow for actor {actor}: {current} < {units}")]
    ChargeUnderflow {
        /// Actor whose budget would go negative.
        actor: ActorId,
        /// Budget before the charge.
        current: Amount,
        /// Units charged.
        units: BudgetUnits,
    },
    /// A stored cell had the wrong width.
    #[error("corrupt budget cell for actor {actor}: {actual} bytes")]
    CorruptCell {
        /// Actor whose cell was corrupt.
        actor: ActorId,
        /// The cell's length on disk.
        actual: usize,
    },
}

/// The storage key of `actor`'s budget cell.
#[must_use]
pub fn budget_key(actor: ActorId) -> [u8; 10] {
    let mut key = [0u8; 10];
    key[..2].copy_from_slice(BUDGET_KEY_PREFIX);
    key[2..].copy_from_slice(&actor.to_be_bytes());
    key
}

/// Decode a budget cell; an absent one is zero.
///
/// # Errors
///
/// [`BudgetError::CorruptCell`] on a cell of the wrong width.
pub fn decode_budget_cell(actor: ActorId, cell: Option<&[u8]>) -> Result<Amount, BudgetError> {
    match cell {
        None => Ok(Amount::ZERO),
        Some(bytes) => {
            bytes
                .try_into()
                .map(Amount::from_be_bytes)
                .map_err(|_| BudgetError::CorruptCell {
                    actor,
                    actual: bytes.len(),
                })
        }
    }
}

/// `actor`'s remaining action budget.
///
/// # Errors
///
/// See [`BudgetError`].
pub fn read_budget<S: Storage + ?Sized>(
    storage: &S,
    actor: ActorId,
) -> Result<Amount, BudgetError> {
    decode_budget_cell(actor, storage.get(&budget_key(actor))?.as_deref())
}

/// Stage `event`'s budget effect, if it has one, in `tx`.
///
/// # Errors
///
/// See [`BudgetError`].
pub fn apply_budget_event(
    tx: &mut dyn StorageTransaction,
    event: &Event,
) -> Result<(), BudgetError> {
    let (actor, units, credit) = match *event {
        Event::DepositWithFeeCredited {
            recipient, units, ..
        }
        | Event::ActionBudgetTopUp {
            recipient, units, ..
        } => (recipient, units, true),
        Event::PosterPaid { poster, units } => (poster, units, true),
        Event::BudgetConsumed { actor, amount } => (actor, amount, false),
        Event::BudgetSold { seller, units, .. } => (seller, units, false),
        _ => return Ok(()),
    };
    let key = budget_key(actor);
    let current = decode_budget_cell(actor, tx.get(&key)?.as_deref())?;
    let delta = Amount::from_u64(units);
    let next = if credit {
        current
            .checked_add(delta)
            .ok_or(BudgetError::CreditOverflow {
                actor,
                current,
                units,
            })?
    } else {
        current
            .checked_sub(delta)
            .ok_or(BudgetError::ChargeUnderflow {
                actor,
                current,
                units,
            })?
    };
    tx.put(&key, &next.to_be_bytes())?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{apply_budget_event, budget_key, read_budget, BudgetError};
    use crate::event::{Amount, Event};
    use knomosis_storage::sqlite::SqliteStorage;
    use knomosis_storage::storage::Storage;

    fn apply(s: &SqliteStorage, event: &Event) -> Result<(), BudgetError> {
        let mut tx = s.transaction().unwrap();
        apply_budget_event(&mut *tx, event)?;
        tx.commit().unwrap();
        Ok(())
    }

    fn top_up(recipient: u64, signer: u64, units: u64) -> Event {
        Event::ActionBudgetTopUp {
            recipient,
            signer,
            units,
            amount: Amount::from_u64(units),
        }
    }

    #[test]
    fn credits_and_charges_net_out() {
        let s = SqliteStorage::open_in_memory().unwrap();
        assert_eq!(read_budget(&s, 7).unwrap(), Amount::ZERO);
        apply(
            &s,
            &Event::DepositWithFeeCredited {
                recipient: 7,
                user_amount: Amount::from_u64(1),
                pool_amount: Amount::from_u64(2),
                units: 10,
                deposit_id: 0,
            },
        )
        .unwrap();
        // A delegated top-up credits the recipient, not the payer.
        apply(&s, &top_up(7, 9, 5)).unwrap();
        apply(
            &s,
            &Event::BudgetConsumed {
                actor: 7,
                amount: 4,
            },
        )
        .unwrap();
        assert_eq!(read_budget(&s, 7).unwrap(), Amount::from_u64(11));
        assert_eq!(read_budget(&s, 9).unwrap(), Amount::ZERO);
    }

    #[test]
    fn overflow_and_underflow_halt() {
        let s = SqliteStorage::open_in_memory().unwrap();
        let charge = Event::BudgetConsumed {
            actor: 7,
            amount: 1,
        };
        assert!(matches!(
            apply(&s, &charge),
            Err(BudgetError::ChargeUnderflow {
                actor: 7,
                units: 1,
                ..
            })
        ));
        s.put(&budget_key(7), &Amount::MAX.to_be_bytes()).unwrap();
        assert!(matches!(
            apply(&s, &top_up(7, 7, 1)),
            Err(BudgetError::CreditOverflow {
                actor: 7,
                units: 1,
                ..
            })
        ));
        assert_eq!(read_budget(&s, 7).unwrap(), Amount::MAX);
    }

    #[test]
    fn corrupt_cell_fails_closed() {
        let s = SqliteStorage::open_in_memory().unwrap();
        s.put(&budget_key(7), &[1, 2, 3]).unwrap();
        assert!(matches!(
            read_budget(&s, 7),
            Err(BudgetError::CorruptCell {
                actor: 7,
                actual: 3
            })
        ));
        assert!(apply(&s, &top_up(7, 7, 1)).is_err());
    }
}
