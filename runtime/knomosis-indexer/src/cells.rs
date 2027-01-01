// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The cells of the ledger's state, as the kernel sends them.
//!
//! The kernel names a cell by its kind and two 32-byte numbers, of which the
//! first can be a pair of 8-byte ones (Lean `cellKeyPreimage`).  The index has
//! the second number before the first, so that what an account holds lies
//! together:
//!
//! | Key | Holds |
//! |-----|-------|
//! | `"s/" + kind(1) + second(8BE) + first(16BE)` | the kernel's bytes for the cell; nothing if they are empty |
//! | `"m/" + account(8BE) + payer(8BE) + number(8BE)` | nothing: the account has a part in this open deal |
//!
//! The index applies no rule of the ledger.  The kernel proves that the cells
//! it sends with an entry are all that the entry changed (Lean
//! `changedCells_complete`), so here is the ledger's state.  The list of deals
//! is the one thing added, because no cell says which deals an account is in.

use knomosis_amount::{Amount, AMOUNT_BYTES};
use knomosis_storage::storage::{StorageError, StorageTransaction};

/// An account, or the treasury of a room.
pub type ActorId = u64;

/// What the key of a cell looks like in the index.
pub type CellKey = [u8; 27];

/// The bytes of a cell's key as the kernel sends it.
const KERNEL_KEY_BYTES: usize = 65;

/// The kind of a deal's cell.
const DEAL: u8 = 25;

const fn key(kind: u8, (high, low): (u64, u64), second: u64) -> CellKey {
    let mut key = [0; 27];
    let numbers = ((second as u128) << 64) | high as u128;
    let (front, back) = (numbers.to_be_bytes(), low.to_be_bytes());
    (key[0], key[1], key[2]) = (b's', b'/', kind);
    let mut i = 0;
    while i < 24 {
        key[3 + i] = if i < 16 { front[i] } else { back[i - 16] };
        i += 1;
    }
    key
}

/// What an account holds of a resource.
#[must_use]
pub const fn balance_key(account: ActorId, resource: u64) -> CellKey {
    key(0, (0, resource), account)
}

/// An account's next nonce.
#[must_use]
pub const fn nonce_key(account: ActorId) -> CellKey {
    key(1, (0, account), 0)
}

/// The public key that signs for an account.
#[must_use]
pub const fn signer_key(account: ActorId) -> CellKey {
    key(2, (0, account), 0)
}

/// What is left of an account's action budget.
#[must_use]
pub const fn budget_key(account: ActorId) -> CellKey {
    key(13, (0, account), 0)
}

/// A room.
#[must_use]
pub const fn room_key(room: u64) -> CellKey {
    key(15, (0, room), 0)
}

/// A room's proposal.
#[must_use]
pub const fn proposal_key(room: u64, number: u64) -> CellKey {
    key(17, (room, number), 0)
}

/// The swap pool.
pub const SWAP_POOL_KEY: CellKey = key(19, (0, 0), 0);

/// A swap round with unpaid orders.
#[must_use]
pub const fn round_key(round: u64) -> CellKey {
    key(20, (0, round), 0)
}

/// An account's unpaid order.  Its orders lie together, by round.
#[must_use]
pub const fn order_key(account: ActorId, round: u64, from_resource: u64) -> CellKey {
    key(21, (round, from_resource), account)
}

/// A jury pool.
#[must_use]
pub const fn jury_pool_key(pool: u64) -> CellKey {
    key(22, (0, pool), 0)
}

/// A place in a jury pool.
#[must_use]
pub const fn place_key(pool: u64, place: u64) -> CellKey {
    key(23, (pool, place), 0)
}

/// How many deals an account has opened.
#[must_use]
pub const fn deal_count_key(account: ActorId) -> CellKey {
    key(24, (0, account), 0)
}

/// An open deal: its payer, and the payer's number for it.
#[must_use]
pub const fn deal_key(deal: (ActorId, u64)) -> CellKey {
    key(DEAL, deal, 0)
}

/// What a juror voted in a deal.
#[must_use]
pub const fn ballot_key(deal: (ActorId, u64), juror: ActorId) -> CellKey {
    key(26, deal, juror)
}

/// Who acts for a room, and how it may trade.
#[must_use]
pub const fn agent_key(room: u64) -> CellKey {
    key(27, (0, room), 0)
}

/// A room's budget.
#[must_use]
pub const fn allowance_key(room: u64, number: u64) -> CellKey {
    key(28, (room, number), 0)
}

/// A room's open payment to all members.
#[must_use]
pub const fn shares_key(room: u64) -> CellKey {
    key(29, (0, room), 0)
}

/// What the keys of an account's cells start with, given the key of one that
/// has the account as its second number.
#[must_use]
pub fn of_account(key: &CellKey) -> &[u8] {
    &key[..11]
}

/// What the keys of a room's numbered cells start with, given the key of one.
#[must_use]
pub fn of_room(key: &CellKey) -> &[u8] {
    &key[..19]
}

/// The pair that the last 16 bytes of a key in the index are.
#[must_use]
pub fn pair(key: &[u8]) -> Option<(u64, u64)> {
    let pair = u128::from_be_bytes(*key.last_chunk()?);
    Some(((pair >> 64) as u64, pair as u64))
}

/// What the keys start with that list the open deals an account is in.  Each
/// ends in the [`pair`] that names the deal.
#[must_use]
pub fn deals_prefix(account: ActorId) -> [u8; 10] {
    let mut prefix = *b"m/\0\0\0\0\0\0\0\0";
    prefix[2..].copy_from_slice(&account.to_be_bytes());
    prefix
}

/// Why a cell was refused.
#[derive(Debug, thiserror::Error)]
pub enum CellError {
    /// The storage failed.
    #[error(transparent)]
    Storage(#[from] StorageError),
    /// The bytes are not a cell of the kernel's.
    #[error("not a cell of the ledger's state")]
    Malformed,
}

/// Stage a cell that an entry changed: the kernel's key, and the new value.
///
/// # Errors
///
/// See [`CellError`].
pub(crate) fn put_cell(tx: &mut dyn StorageTransaction, cell: &[u8]) -> Result<(), CellError> {
    let (name, value) = cell
        .split_first_chunk::<KERNEL_KEY_BYTES>()
        .ok_or(CellError::Malformed)?;
    let number = |at: usize| {
        name[at..]
            .first_chunk()
            .map_or(0, |b| u64::from_be_bytes(*b))
    };
    let kind = name[0];
    // The kernel's numbers have room for more than any of its cells needs.
    if name[1..17].iter().chain(&name[33..57]).any(|b| *b != 0) {
        return Err(CellError::Malformed);
    }
    let first = (number(17), number(25));
    let key = key(kind, first, number(57));
    if kind == DEAL {
        list_deal(tx, first, &key, value)?;
    }
    if value.is_empty() {
        tx.delete(&key)?;
    } else {
        tx.put(&key, value)?;
    }
    Ok(())
}

/// List a deal for those who have a part in it when it opens, and no longer
/// when it closes.
fn list_deal(
    tx: &mut dyn StorageTransaction,
    (payer, number): (ActorId, u64),
    key: &CellKey,
    value: &[u8],
) -> Result<(), CellError> {
    let before = tx.get(key)?;
    let deal = match (&before, value) {
        (None, []) | (Some(_), [_, ..]) => return Ok(()),
        (None, opened) => opened,
        (Some(closed), []) => closed,
    };
    for account in parties(deal).ok_or(CellError::Malformed)? {
        let listed = [
            &deals_prefix(account)[..],
            &payer.to_be_bytes(),
            &number.to_be_bytes(),
        ]
        .concat();
        if before.is_none() {
            tx.put(&listed, &[])?;
        } else {
            tx.delete(&listed)?;
        }
    }
    Ok(())
}

/// The payer, its agent and the payee, which a deal's cell has behind the
/// hash of the agreement and the resource (Lean `Codec.terms`).
fn parties(deal: &[u8]) -> Option<[ActorId; 3]> {
    let party = |i: usize| decode_count(deal.get(50 + 9 * i..59 + 9 * i)?);
    Some([party(0)?, party(1)?, party(2)?])
}

/// The value of a balance, or of an order.
#[must_use]
pub fn encode_amount(amount: Amount) -> Vec<u8> {
    [&[6][..], &amount.to_le_bytes()].concat()
}

/// Read a balance, or an order.
#[must_use]
pub fn decode_amount(value: &[u8]) -> Option<Amount> {
    let amount: [u8; AMOUNT_BYTES] = value.strip_prefix(&[6])?.try_into().ok()?;
    Some(Amount::from_le_bytes(amount))
}

/// The value of a nonce, of a budget, or of how many deals there were.
#[must_use]
pub fn encode_count(count: u64) -> Vec<u8> {
    [&[0][..], &count.to_le_bytes()].concat()
}

/// Read a nonce, a budget, or how many deals there were.
#[must_use]
pub fn decode_count(value: &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(
        value.strip_prefix(&[0])?.try_into().ok()?,
    ))
}

/// The value of a [`signer_key`] cell.
#[must_use]
pub fn encode_signer(public_key: &[u8]) -> Vec<u8> {
    [
        &[2][..],
        &(public_key.len() as u64).to_le_bytes(),
        public_key,
    ]
    .concat()
}

/// Read a public key.
#[must_use]
pub fn decode_signer(value: &[u8]) -> Option<&[u8]> {
    let (length, key) = value.strip_prefix(&[2])?.split_first_chunk()?;
    (u64::from_le_bytes(*length) == key.len() as u64).then_some(key)
}

/// A cell as the kernel sends it: the cell of the index at `key`, and its
/// value.
#[must_use]
pub fn kernel_cell(key: &CellKey, value: &[u8]) -> Vec<u8> {
    let (first, second) = (&key[11..], &key[3..11]);
    [&key[2..3], &[0; 16], first, &[0; 24], second, value].concat()
}
