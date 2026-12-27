// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The jury pools, the open deals and the ballots, as the kernel holds them.
//!
//! The kernel changes them in eight ways and announces each by one event
//! (tags 35 to 42); a room's proposal can open a deal as well (tag 30).  So
//! replaying `DealAction.apply` (`LegalKernel/Deals/Action.lean`) over the
//! events gives the kernel's own records.  The kernel emits an event only
//! for an action it accepted, so nothing is re-checked here beyond what the
//! arithmetic needs.
//!
//! A cell holds the kernel's own bytes for it (`getCellValue`):
//!
//! | Key | Record |
//! |-----|--------|
//! | `"j/" + pool(8BE)` | a pool |
//! | `"l/" + pool(8BE) + place(8BE)` | a place |
//! | `"t/" + account(8BE)` | how many deals the account has opened |
//! | `"d/" + payer(8BE) + number(8BE)` | an open deal |
//! | `"v/" + payer(8BE) + number(8BE) + juror(8BE)` | a ballot |
//!
//! `tests/lean_deals.rs` compares them byte for byte.  Besides,
//! `"m/" + account(8BE) + payer(8BE) + number(8BE)` is there, empty, for
//! each open deal that the account pays, acts for or is paid by.

use knomosis_storage::storage::{StorageError, StorageTransaction};

use crate::deal::{Deal, DealAction, DealId, JuryPool, JuryRound, Place, PoolId, Terms};
use crate::decoder::{
    decode_deal, decode_jury_pool, decode_place, encode_count, encode_deal, encode_jury_pool,
    encode_place, encode_side, DecodeError,
};
use crate::event::{ActorId, Amount, Event};
use crate::room::{Effect, RoomAction};
use crate::room_view::turn_of;

/// Why a deal event could not be applied.  Each means that the view has
/// missed an event, so the batch is refused.
#[derive(Debug, thiserror::Error)]
pub enum DealError {
    /// The underlying storage failed.
    #[error("storage error: {0}")]
    Storage(#[from] StorageError),
    /// A stored record does not decode.
    #[error("corrupt deal record: {0}")]
    Corrupt(#[from] DecodeError),
    /// The event is about a pool the view does not hold, or a place of it.
    #[error("no jury pool {0}, or no such place in it")]
    NoPool(PoolId),
    /// The event is about a deal the view does not hold, or does not fit
    /// where that one stands.
    #[error("no deal {1} of account {0} that this could happen to")]
    NoDeal(ActorId, u64),
    /// An amount or a count left its range.
    #[error("a number of a deal or a jury pool left its range")]
    Range,
}

/// A storage key: `letter`, a slash and the numbers, big-endian.
fn key<const N: usize>(letter: u8, numbers: &[u64]) -> [u8; N] {
    let mut key = [0u8; N];
    let bytes = numbers.iter().flat_map(|n| n.to_be_bytes());
    for (at, byte) in key.iter_mut().zip([letter, b'/'].into_iter().chain(bytes)) {
        *at = byte;
    }
    key
}

/// The storage key of a pool.
#[must_use]
pub fn jury_pool_key(pool: PoolId) -> [u8; 10] {
    key(b'j', &[pool])
}

/// The storage key of a place.
#[must_use]
pub fn place_key(pool: PoolId, place: u64) -> [u8; 18] {
    key(b'l', &[pool, place])
}

/// The storage key of how many deals an account has opened.
#[must_use]
pub fn deal_count_key(account: ActorId) -> [u8; 10] {
    key(b't', &[account])
}

/// The storage key of a deal.
#[must_use]
pub fn deal_key((payer, number): DealId) -> [u8; 18] {
    key(b'd', &[payer, number])
}

/// The storage key of a ballot.
#[must_use]
pub fn ballot_key((payer, number): DealId, juror: ActorId) -> [u8; 26] {
    key(b'v', &[payer, number, juror])
}

/// What the storage keys that list an account's open deals start with.
#[must_use]
pub fn deals_prefix(account: ActorId) -> [u8; 10] {
    key(b'm', &[account])
}

/// The storage key that lists a deal for an account.
fn party_key(account: ActorId, (payer, number): DealId) -> [u8; 26] {
    key(b'm', &[account, payer, number])
}

/// The deal that a key which starts with [`deals_prefix`] lists.
#[must_use]
pub fn parse_party_key(key: &[u8]) -> Option<DealId> {
    let (payer, number) = key.strip_prefix(b"m/")?.get(8..)?.split_first_chunk()?;
    Some((
        u64::from_be_bytes(*payer),
        u64::from_be_bytes(number.try_into().ok()?),
    ))
}

/// Stage `event`'s effect on the deals, if it has one, in `tx`.
///
/// # Errors
///
/// See [`DealError`].
pub fn apply_deal_event(
    tx: &mut dyn StorageTransaction,
    seq: u64,
    event: &Event,
) -> Result<(), DealError> {
    match event {
        Event::Deal { signer, action } => apply(tx, turn_of(seq), *signer, action),
        Event::Room {
            action:
                RoomAction::Enact {
                    proposal,
                    effect: Effect::Deal(terms),
                },
            ..
        } => open(tx, *proposal, terms),
        _ => Ok(()),
    }
}

fn apply(
    tx: &mut dyn StorageTransaction,
    now: u64,
    signer: ActorId,
    action: &DealAction,
) -> Result<(), DealError> {
    match *action {
        DealAction::OpenPool {
            pool,
            max_deal,
            max_open,
        } => put_pool(
            tx,
            pool,
            &JuryPool {
                keeper: signer,
                places: 0,
                max_deal,
                max_open,
                opened: 0,
            },
        ),
        DealAction::SetPlace { pool, place, juror } => set_place(tx, now, pool, place, juror),
        DealAction::Open { number, ref terms } => {
            let count = number.checked_add(1).ok_or(DealError::Range)?;
            tx.put(&deal_count_key(signer), &encode_count(count))?;
            open(tx, number, terms)
        }
        DealAction::Accept { deal, pool } => {
            let d = get_deal(tx, deal)?;
            let mut p = get_pool(tx, pool)?;
            p.opened = p
                .opened
                .checked_add(d.terms.amount)
                .ok_or(DealError::Range)?;
            put_pool(tx, pool, &p)?;
            let accepted = true;
            put_deal(tx, deal, &Deal { accepted, ..d })
        }
        DealAction::Offer {
            deal, pool, share, ..
        } => {
            let d = get_deal(tx, deal)?;
            let side = d.side_of(signer).ok_or_else(|| no_deal(deal))?;
            let places = get_pool(tx, pool)?.places;
            put_deal(tx, deal, &d.after_offer(side, now, places, held(share)?))
        }
        DealAction::Ballot {
            deal,
            on_appeal,
            choice,
            ..
        } => {
            let mut d = get_deal(tx, deal)?;
            let round = if on_appeal {
                d.appeal.as_mut().map(|(round, _)| round)
            } else {
                d.first.as_mut()
            };
            let round = round.ok_or_else(|| no_deal(deal))?;
            *round = round.vote(on_appeal, now, choice);
            put_deal(tx, deal, &d)?;
            Ok(tx.put(&ballot_key(deal, signer), &encode_side(choice))?)
        }
        DealAction::Appeal { deal, pool, .. } => {
            let d = get_deal(tx, deal)?;
            let places = get_pool(tx, pool)?.places;
            let appeal = Some((JuryRound::begin(now, places), signer));
            put_deal(tx, deal, &Deal { appeal, ..d })
        }
        DealAction::Close { deal, pool, .. } => close(tx, deal, pool),
    }
}

/// Give a place to `juror`, or note that the one who has it leaves.
fn set_place(
    tx: &mut dyn StorageTransaction,
    now: u64,
    pool: PoolId,
    place: u64,
    juror: ActorId,
) -> Result<(), DealError> {
    let mut p = get_pool(tx, pool)?;
    let given = if juror == 0 {
        let cell = tx.get(&place_key(pool, place))?;
        let had = decode_place(&cell.ok_or(DealError::NoPool(pool))?)?;
        let left = Some(now);
        Place { left, ..had }
    } else {
        p.places = p.places.max(place.checked_add(1).ok_or(DealError::Range)?);
        put_pool(tx, pool, &p)?;
        Place {
            actor: juror,
            since: now,
            left: None,
        }
    };
    Ok(tx.put(&place_key(pool, place), &encode_place(&given))?)
}

/// Open the deal `number` of its payer.
fn open(tx: &mut dyn StorageTransaction, number: u64, terms: &Terms) -> Result<(), DealError> {
    let deal = (terms.payer, number);
    for account in [terms.payer, terms.agent, terms.payee] {
        tx.put(&party_key(account, deal), &[])?;
    }
    put_deal(tx, deal, &Deal::open(*terms))
}

/// Take a deal off the books.
fn close(tx: &mut dyn StorageTransaction, deal: DealId, pool: PoolId) -> Result<(), DealError> {
    let Deal {
        terms, accepted, ..
    } = get_deal(tx, deal)?;
    if accepted {
        let mut p = get_pool(tx, pool)?;
        p.opened = p
            .opened
            .checked_sub(terms.amount)
            .ok_or(DealError::Range)?;
        put_pool(tx, pool, &p)?;
    }
    for account in [terms.payer, terms.agent, terms.payee] {
        tx.delete(&party_key(account, deal))?;
    }
    Ok(tx.delete(&deal_key(deal))?)
}

const fn no_deal((payer, number): DealId) -> DealError {
    DealError::NoDeal(payer, number)
}

/// An amount that a deal holds.
fn held(amount: Amount) -> Result<u128, DealError> {
    amount.to_u128().ok_or(DealError::Range)
}

fn get_pool(tx: &dyn StorageTransaction, pool: PoolId) -> Result<JuryPool, DealError> {
    let cell = tx
        .get(&jury_pool_key(pool))?
        .ok_or(DealError::NoPool(pool))?;
    Ok(decode_jury_pool(&cell)?)
}

fn put_pool(
    tx: &mut dyn StorageTransaction,
    pool: PoolId,
    record: &JuryPool,
) -> Result<(), DealError> {
    Ok(tx.put(&jury_pool_key(pool), &encode_jury_pool(record))?)
}

fn get_deal(tx: &dyn StorageTransaction, deal: DealId) -> Result<Deal, DealError> {
    let cell = tx.get(&deal_key(deal))?.ok_or_else(|| no_deal(deal))?;
    Ok(decode_deal(&cell)?)
}

fn put_deal(
    tx: &mut dyn StorageTransaction,
    deal: DealId,
    record: &Deal,
) -> Result<(), DealError> {
    Ok(tx.put(&deal_key(deal), &encode_deal(record))?)
}

#[cfg(test)]
mod tests {
    use super::{apply_deal_event, deals_prefix, parse_party_key, party_key, DealError};
    use crate::deal::{DealAction, Terms};
    use crate::event::Event;
    use knomosis_storage::sqlite::SqliteStorage;
    use knomosis_storage::storage::Storage;

    const TERMS: Terms = Terms {
        agreement: [7; 32],
        resource: 1,
        payer: 4,
        agent: 4,
        payee: 5,
        pool: 9,
        amount: 3000,
        fallback: 1000,
        last: 500,
        min_pay: 2,
    };

    #[test]
    fn an_event_about_a_missing_record_is_refused() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut tx = storage.transaction().unwrap();
        let mut apply = |signer, action| {
            apply_deal_event(&mut *tx, 1, &Event::Deal { signer, action })
        };
        let place = DealAction::SetPlace {
            pool: 9,
            place: 0,
            juror: 0,
        };
        assert!(matches!(apply(1, place), Err(DealError::NoPool(9))));
        let (deal, pool) = ((4, 0), 9);
        let accept = DealAction::Accept { deal, pool };
        assert!(matches!(apply(5, accept), Err(DealError::NoDeal(4, 0))));
        let (number, terms) = (0, TERMS);
        apply(4, DealAction::Open { number, terms }).unwrap();
        assert!(matches!(apply(5, accept), Err(DealError::NoPool(9))));
    }

    #[test]
    fn a_deal_is_listed_for_its_parties_while_it_is_open() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut tx = storage.transaction().unwrap();
        let (number, terms) = (3, TERMS);
        let open = DealAction::Open { number, terms };
        let mut apply = |action| {
            let event = Event::Deal { signer: 4, action };
            apply_deal_event(&mut *tx, 1, &event).unwrap();
        };
        apply(open);
        tx.commit().unwrap();
        for account in [4, 5] {
            let listed = storage.scan(&deals_prefix(account)).unwrap();
            assert_eq!(listed.len(), 1);
            assert_eq!(parse_party_key(&listed[0].0), Some((4, 3)));
        }
        let mut tx = storage.transaction().unwrap();
        super::close(&mut *tx, (4, 3), 9).unwrap();
        tx.commit().unwrap();
        assert!(storage.scan(b"m/").unwrap().is_empty());
        assert_eq!(parse_party_key(&party_key(1, (2, 3))), Some((2, 3)));
        assert_eq!(parse_party_key(b"m/short"), None);
    }
}
