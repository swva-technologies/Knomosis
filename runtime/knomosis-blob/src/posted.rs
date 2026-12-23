// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The short form of a signed action
//! (Lean `LegalKernel/Encoding/PostedAction.lean`).
//!
//! The kernel's log holds each signed action in CBE, where every number
//! takes its full width.  A blob holds the signer, the signature, the kind
//! and the fields, each number in as few bytes as it needs, and no nonce.

/// The bytes of a signature.
const SIGNATURE_BYTES: usize = 65;
/// The bytes of a key that can sign.
const KEY_BYTES: u8 = 33;
/// The bytes of an L1 address.
const ADDRESS_BYTES: usize = 20;
/// The bytes of a hash.
const HASH_BYTES: usize = 32;
/// Signer, nonce and signature: what follows the action in CBE.
const TRAILER_BYTES: usize = 9 + 9 + 9 + SIGNATURE_BYTES;

const TAG_UINT: u8 = 0;
const TAG_BYTES: u8 = 2;
const TAG_AMOUNT: u8 = 6;

/// Why a signed action has no short form.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum PostError {
    /// The bytes are not the kernel's encoding of a signed action.
    #[error("not a canonically encoded signed action")]
    Malformed,
    /// No action has this kind, or not any more.
    #[error("action kind {0} is not in use")]
    UnknownKind(u64),
}

/// What an action's field is.
#[derive(Clone, Copy)]
enum Field {
    /// An account, a resource or a count.
    Uint,
    /// A 256-bit amount.
    Amount,
    /// A key of one of these lengths, behind a byte that says which.
    Key(&'static [u8]),
    /// An L1 address.
    Address,
    /// A policy: the rest of the action, as it stands.
    Policy,
}

/// The fields of each kind, in the kernel's order.
fn fields(kind: u64) -> Option<&'static [Field]> {
    use Field::{Address, Amount, Key, Policy, Uint};
    Some(match kind {
        0 => &[Uint, Uint, Uint, Amount],
        1 | 2 | 5 | 6 | 7 => &[Uint, Uint, Amount],
        3 => &[Uint],
        // The empty key switches an account's signing off.
        4 => &[Uint, Key(&[0, KEY_BYTES])],
        12 => &[Uint, Key(&[KEY_BYTES])],
        13 => &[Uint, Uint, Amount, Uint],
        14 => &[Uint, Uint, Amount, Address],
        15 => &[Policy],
        16 => &[],
        19 => &[Uint, Amount, Amount, Uint, Amount],
        20 => &[Uint, Uint],
        24 => &[Uint, Amount, Uint, Uint],
        25 => &[Uint, Uint, Uint, Amount, Amount, Uint],
        _ => return None,
    })
}

/// The room actions, which are posted in the kernel's own encoding.
const ROOM_KINDS: std::ops::RangeInclusive<u64> = 26..=31;

/// The bytes of a room action's fields, once they are read through.
fn room_fields<'a>(kind: u64, action: &mut Reader<'a>) -> Result<&'a [u8], PostError> {
    let all = action.0;
    let charter = |action: &mut Reader<'a>| {
        action.bytes(HASH_BYTES)?;
        action.bytes(ADDRESS_BYTES)?;
        action.uints(10) // two voting rules
    };
    action.uints(2)?;
    match kind {
        26 => {
            action.uints(1)?;
            charter(action)?;
        }
        27 | 29 => action.uints(1)?,
        30 => {}
        _ => match action.uint()? {
            0 => charter(action)?,
            1 => action.uints(2)?,
            2 => {
                action.uints(2)?;
                action.number(TAG_AMOUNT, 32)?;
            }
            _ => return Err(PostError::Malformed),
        },
    }
    Ok(&all[..all.len() - action.0.len()])
}

/// Reads CBE items from the front of a slice.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], PostError> {
        let (head, tail) = self.0.split_at_checked(n).ok_or(PostError::Malformed)?;
        self.0 = tail;
        Ok(head)
    }

    /// The payload of an item: a tag, then `width` bytes, lowest first.
    fn number(&mut self, tag: u8, width: usize) -> Result<&'a [u8], PostError> {
        if self.take(1)? != [tag] {
            return Err(PostError::Malformed);
        }
        self.take(width)
    }

    fn uint(&mut self) -> Result<u64, PostError> {
        let payload = self.number(TAG_UINT, 8)?;
        Ok(u64::from_le_bytes(
            payload.try_into().map_err(|_| PostError::Malformed)?,
        ))
    }

    /// Reads `count` integers.
    fn uints(&mut self, count: usize) -> Result<(), PostError> {
        (0..count).try_for_each(|_| self.uint().map(drop))
    }

    /// A byte string.
    fn any_bytes(&mut self) -> Result<&'a [u8], PostError> {
        let payload = self.number(TAG_BYTES, 8)?;
        let length = u64::from_le_bytes(payload.try_into().map_err(|_| PostError::Malformed)?);
        self.take(usize::try_from(length).map_err(|_| PostError::Malformed)?)
    }

    /// A byte string of exactly `n` bytes.
    fn bytes(&mut self, n: usize) -> Result<&'a [u8], PostError> {
        let bytes = self.any_bytes()?;
        if bytes.len() == n {
            Ok(bytes)
        } else {
            Err(PostError::Malformed)
        }
    }
}

/// Append a number given lowest byte first: how many bytes it needs, then
/// those bytes.
fn push_short(out: &mut Vec<u8>, payload: &[u8]) {
    let width = payload.iter().rposition(|b| *b != 0).map_or(0, |i| i + 1);
    // At most 32, the widest item the reader returns.
    #[allow(clippy::cast_possible_truncation)]
    out.push(width as u8);
    out.extend_from_slice(&payload[..width]);
}

/// The short form of a signed action, from the kernel's own encoding.
///
/// # Errors
///
/// [`PostError`] when the bytes are not such an encoding, or the action
/// holds a key of a length the ledger never admits.
pub fn post_signed_action(cbe: &[u8]) -> Result<Vec<u8>, PostError> {
    let split = cbe
        .len()
        .checked_sub(TRAILER_BYTES)
        .ok_or(PostError::Malformed)?;
    let (action, trailer) = cbe.split_at(split);
    let mut out = Vec::with_capacity(action.len());

    let mut trailer = Reader(trailer);
    push_short(&mut out, trailer.number(TAG_UINT, 8)?);
    trailer.uint()?; // the nonce
    out.extend_from_slice(trailer.bytes(SIGNATURE_BYTES)?);

    let mut action = Reader(action);
    let kind = action.uint()?;
    out.push(u8::try_from(kind).map_err(|_| PostError::UnknownKind(kind))?);
    if ROOM_KINDS.contains(&kind) {
        out.extend_from_slice(room_fields(kind, &mut action)?);
        return if action.0.is_empty() {
            Ok(out)
        } else {
            Err(PostError::Malformed)
        };
    }
    for field in fields(kind).ok_or(PostError::UnknownKind(kind))? {
        match *field {
            Field::Uint => push_short(&mut out, action.number(TAG_UINT, 8)?),
            Field::Amount => push_short(&mut out, action.number(TAG_AMOUNT, 32)?),
            Field::Key(lengths) => {
                let key = action.any_bytes()?;
                let length = u8::try_from(key.len()).map_err(|_| PostError::Malformed)?;
                if !lengths.contains(&length) {
                    return Err(PostError::Malformed);
                }
                out.push(length);
                out.extend_from_slice(key);
            }
            Field::Address => out.extend_from_slice(action.bytes(ADDRESS_BYTES)?),
            Field::Policy => out.extend_from_slice(action.take(action.0.len())?),
        }
    }
    if action.0.is_empty() {
        Ok(out)
    } else {
        Err(PostError::Malformed)
    }
}
