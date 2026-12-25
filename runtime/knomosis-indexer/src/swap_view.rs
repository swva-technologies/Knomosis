// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The swap pool, its rounds and their unpaid orders, as the kernel holds
//! them.
//!
//! The kernel changes them in two ways and announces each by one event
//! (tags 33 and 34), so replaying `SwapAction.apply`
//! (`LegalKernel/Swaps/Action.lean`) over the events gives the kernel's own
//! records.  The kernel emits an event only for an action it accepted, so
//! nothing is re-checked here beyond what the arithmetic needs.
//!
//! A cell holds the kernel's own bytes for it (`getCellValue`): the pool
//! under `"s/pool"`, a round with unpaid orders under `"w/" + round(8BE)`,
//! and an unpaid order under
//! `"o/" + account(8BE) + round(8BE) + fromResource(8BE)`.
//! `tests/lean_swaps.rs` compares the two byte for byte.

use knomosis_storage::storage::{StorageError, StorageTransaction};

use crate::balance::{balance_key, decode_cell, BalanceError};
use crate::decoder::{
    decode_order, decode_pool, decode_round, encode_order, encode_pool, encode_round, DecodeError,
};
use crate::event::{ActorId, Amount, Event, ResourceId, RESOURCE_ID_ETH};
use crate::swap::{Pool, RoundId, RoundRecord, SwapAction, RESERVE_ACTOR};

/// The storage key of the pool.
pub const POOL_KEY: &[u8] = b"s/pool";

/// Why a swap event could not be applied.  Each means that the view has
/// missed an event, so the batch is refused.
#[derive(Debug, thiserror::Error)]
pub enum SwapError {
    /// The underlying storage failed.
    #[error("storage error: {0}")]
    Storage(#[from] StorageError),
    /// A stored record does not decode.
    #[error("corrupt swap record: {0}")]
    Corrupt(#[from] DecodeError),
    /// The reserve's balance does not decode.
    #[error("reserve balance: {0}")]
    Balance(#[from] BalanceError),
    /// The event is about a round, or an order of one, that the view does not
    /// hold.
    #[error("no such round or order: {0}")]
    NoRound(RoundId),
    /// An amount or a count left its range.
    #[error("an amount of round {0} left its range")]
    Range(RoundId),
}

/// The storage key of a round.
#[must_use]
pub fn round_key(round: RoundId) -> [u8; 10] {
    let mut key = [0u8; 10];
    key[..2].copy_from_slice(b"w/");
    key[2..].copy_from_slice(&round.to_be_bytes());
    key
}

/// What the storage keys of an account's orders start with.  They sort by
/// round.
#[must_use]
pub fn orders_prefix(account: ActorId) -> [u8; 10] {
    let mut key = [0u8; 10];
    key[..2].copy_from_slice(b"o/");
    key[2..].copy_from_slice(&account.to_be_bytes());
    key
}

/// The storage key of an order.
#[must_use]
pub fn order_key(account: ActorId, round: RoundId, from_resource: ResourceId) -> [u8; 26] {
    let mut key = [0u8; 26];
    key[..10].copy_from_slice(&orders_prefix(account));
    key[10..18].copy_from_slice(&round.to_be_bytes());
    key[18..].copy_from_slice(&from_resource.to_be_bytes());
    key
}

/// The round and the resource paid in that an order's key names.
#[must_use]
pub fn parse_order_key(key: &[u8]) -> Option<(RoundId, ResourceId)> {
    let (round, from_resource) = key.strip_prefix(b"o/")?.get(8..)?.split_first_chunk()?;
    Some((
        u64::from_be_bytes(*round),
        u64::from_be_bytes(from_resource.try_into().ok()?),
    ))
}

/// Stage the effect on the swaps of an entry's `events` in `tx`, which
/// already holds the balances after the entry.
///
/// # Errors
///
/// See [`SwapError`].
pub fn apply_swap_events(
    tx: &mut dyn StorageTransaction,
    events: &[Event],
) -> Result<(), SwapError> {
    for event in events {
        match event {
            Event::Swap {
                signer,
                action:
                    SwapAction::Order {
                        round,
                        from_resource,
                        amount,
                        ..
                    },
            } => {
                let eth = reserve_before(tx, events, RESOURCE_ID_ETH)?;
                let bold = reserve_before(tx, events, 1)?;
                let pool = Pool::running(get(tx, POOL_KEY, decode_pool)?, *round, eth, bold)
                    .ok_or(SwapError::Range(*round))?;
                order(tx, pool, *signer, *from_resource, *amount)?;
            }
            Event::Swap {
                action:
                    SwapAction::Settle {
                        round,
                        from_resource,
                        account,
                        amount_out,
                    },
                ..
            } => settle(tx, *round, *from_resource, *account, *amount_out)?,
            _ => {}
        }
    }
    Ok(())
}

/// What the reserve held of `resource` before the entry with `events`.
fn reserve_before(
    tx: &dyn StorageTransaction,
    events: &[Event],
    resource: ResourceId,
) -> Result<Amount, SwapError> {
    let changed = events.iter().find_map(|event| match event {
        Event::BalanceChanged {
            resource: r,
            actor: RESERVE_ACTOR,
            old_value,
            ..
        } if *r == resource => Some(*old_value),
        _ => None,
    });
    if let Some(before) = changed {
        return Ok(before);
    }
    let cell = tx.get(&balance_key(RESERVE_ACTOR, resource))?;
    Ok(decode_cell(RESERVE_ACTOR, resource, cell.as_deref())?)
}

/// Pay `amount` into the running round of `pool`.
fn order(
    tx: &mut dyn StorageTransaction,
    pool: Pool,
    account: ActorId,
    from_resource: ResourceId,
    amount: Amount,
) -> Result<(), SwapError> {
    let number = pool.number;
    let range = SwapError::Range(number);
    let Some(round) = pool.round.pay_in(from_resource, amount) else {
        return Err(range);
    };
    let unpaid = get(tx, &round_key(number), decode_round)?.map_or(0, |r| r.orders);
    let key = order_key(account, number, from_resource);
    let before = get(tx, &key, decode_order)?;
    let (Some(orders), Some(total)) = (
        unpaid.checked_add(u64::from(before.is_none())),
        before.unwrap_or(Amount::ZERO).checked_add(amount),
    ) else {
        return Err(range);
    };
    tx.put(POOL_KEY, &encode_pool(&Pool { round, ..pool }))?;
    tx.put(
        &round_key(number),
        &encode_round(&RoundRecord { round, orders }),
    )?;
    Ok(tx.put(&key, &encode_order(total))?)
}

/// Pay `account` the `amount_out` of its order.
fn settle(
    tx: &mut dyn StorageTransaction,
    round: RoundId,
    from_resource: ResourceId,
    account: ActorId,
    amount_out: Amount,
) -> Result<(), SwapError> {
    let missing = || SwapError::NoRound(round);
    let pool = get(tx, POOL_KEY, decode_pool)?.ok_or_else(missing)?;
    let record = get(tx, &round_key(round), decode_round)?.ok_or_else(missing)?;
    let key = order_key(account, round, from_resource);
    get(tx, &key, decode_order)?.ok_or_else(missing)?;
    let pool = pool
        .pay(round, from_resource, amount_out)
        .ok_or(SwapError::Range(round))?;
    tx.put(POOL_KEY, &encode_pool(&pool))?;
    match record.orders.checked_sub(1) {
        None => return Err(SwapError::Range(round)),
        Some(0) => tx.delete(&round_key(round))?,
        Some(orders) => tx.put(
            &round_key(round),
            &encode_round(&RoundRecord { orders, ..record }),
        )?,
    }
    Ok(tx.delete(&key)?)
}

/// Read a record, if there is one.
fn get<T>(
    tx: &dyn StorageTransaction,
    key: &[u8],
    decode: impl FnOnce(&[u8]) -> Result<T, DecodeError>,
) -> Result<Option<T>, SwapError> {
    Ok(tx.get(key)?.as_deref().map(decode).transpose()?)
}

#[cfg(test)]
mod tests {
    use super::{apply_swap_events, order_key, parse_order_key, SwapError};
    use crate::event::{Amount, Event};
    use crate::swap::SwapAction;
    use knomosis_storage::sqlite::SqliteStorage;
    use knomosis_storage::storage::Storage;

    #[test]
    fn an_order_key_names_its_order() {
        assert_eq!(parse_order_key(&order_key(7, 5, 1)), Some((5, 1)));
        assert_eq!(parse_order_key(b"o/short"), None);
    }

    #[test]
    fn an_event_about_a_missing_record_is_refused() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut tx = storage.transaction().unwrap();
        let mut apply = |action| apply_swap_events(&mut *tx, &[Event::Swap { signer: 9, action }]);
        let settle = |round, account| SwapAction::Settle {
            round,
            from_resource: 0,
            account,
            amount_out: Amount::from_u64(1),
        };
        assert!(matches!(apply(settle(4, 7)), Err(SwapError::NoRound(4))));
        let order = |round| SwapAction::Order {
            round,
            from_resource: 0,
            amount: Amount::from_u64(5),
            min_amount_out: Amount::from_u64(1),
        };
        apply(order(4)).unwrap();
        assert!(matches!(apply(order(3)), Err(SwapError::Range(3))));
        assert!(matches!(apply(settle(4, 7)), Err(SwapError::NoRound(4))));
        // The reserve held nothing, so the order gets nothing.
        assert!(matches!(apply(settle(4, 9)), Err(SwapError::Range(4))));
    }
}
