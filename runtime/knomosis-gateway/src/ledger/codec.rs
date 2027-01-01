// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! CBE decoder for `Event` payloads.
//!
//! ## Wire format
//!
//! Each `Event` payload is encoded as:
//!
//! ```text
//!   tag-as-uint (9 bytes; CBE-encoded u64)
//!   field 1 ... field N (one CBE-encoded value each)
//! ```
//!
//! Field types use the same CBE primitives as
//! `knomosis-action/src/encoding.rs`:
//!
//!   * `u64` / `Nat` field → 9 bytes (`0x00` tag + 8-byte LE u64).
//!   * `Amount` field → 33 bytes (`0x06` tag + 32-byte LE integer).
//!   * Byte string → variable (`0x02` tag + 8-byte LE length +
//!     payload).
//!   * `EthAddress` → 29 bytes (encoded as a 20-byte byte string).
//!
//! The authority is Lean's `Encoding/Event.lean`;
//! `tests/cross_stack_lean_event.rs` pins this decoder to it byte for
//! byte.
//!
//! ## CBE constants
//!
//! These constants mirror `knomosis-action/src/encoding.rs`:

use knomosis_amount::AMOUNT_BYTES;
use knomosis_indexer::cells::encode_count;

use crate::ledger::agent::{Agent, AgentAction, Allowance, AllowanceTerms, Shares, TradeLimits};
use crate::ledger::deal::{
    Deal, DealAction, DealId, JuryPool, JuryRound, Place, Side, Terms, SIZE_LIMIT,
};
use crate::ledger::event::{Amount, EthAddress, Event};
use crate::ledger::room::{Charter, Choice, Effect, Outcome, Proposal, Room, RoomAction, VoteRule};
use crate::ledger::swap::{Pool, Round, RoundRecord, SwapAction};

/// CBE tag byte for an unsigned integer.  Matches Lean's
/// `Encoding.CBOR.cbeTagUint`.
pub const CBE_TAG_UINT: u8 = 0x00;

/// CBE tag byte for a value-carrying amount.  Matches Lean's
/// `Encoding.CBOR.cbeTagAmount`.  Distinct from [`CBE_TAG_UINT`] so a
/// widened amount field can never alias an adjacent identifier field
/// in a concatenated layout.
pub const CBE_TAG_AMOUNT: u8 = 0x06;

/// CBE tag byte for a byte string.  Matches Lean's
/// `Encoding.CBOR.cbeTagBytes`.
pub const CBE_TAG_BYTES: u8 = 0x02;

/// CBE type tag of an array, which an optional value is: of none or one.
pub const CBE_TAG_ARRAY: u8 = 0x04;

/// Length of a CBE uint head (1-byte tag + 8-byte LE u64).
pub const HEAD_LEN: usize = 9;

/// Length of a CBE amount head (1-byte tag + 32-byte LE integer).
pub const AMOUNT_HEAD_LEN: usize = 1 + AMOUNT_BYTES;

/// 20-byte byte string is the standard EthAddress encoding (head
/// + 20 payload bytes = 29 bytes total).
pub const ETH_ADDRESS_BYTES: usize = 20;

/// Hard ceiling on decoded byte-string length.  Defends against a
/// malformed payload claiming a length larger than the buffer can
/// supply (the underlying decoder also bounds-checks, but a hard
/// cap surfaces unreasonable lengths as typed errors rather than
/// allocating gigabytes).
pub const HARD_MAX_BYTE_STRING_LEN: u64 = 1024 * 1024;

/// Decoder errors.
#[derive(Debug, thiserror::Error, Eq, PartialEq)]
pub enum DecodeError {
    /// The payload is shorter than the next field requires.
    /// `expected` and `available` give the caller enough detail
    /// to diagnose the malformation (e.g. "encoder produced a
    /// short buffer" vs "wire format truncated mid-field").
    #[error("truncated payload at offset {offset}: expected {expected} bytes, only {available} available")]
    Truncated {
        /// Byte offset at which the truncation was detected.
        offset: usize,
        /// Bytes the next field needs.
        expected: usize,
        /// Bytes actually available.
        available: usize,
    },
    /// A CBE head's tag byte did not match the expected tag.
    #[error(
        "invalid CBE head at offset {offset}: expected tag 0x{expected:02x}, got 0x{actual:02x}"
    )]
    BadHeadTag {
        /// Byte offset of the offending tag.
        offset: usize,
        /// Tag the decoder was expecting.
        expected: u8,
        /// Tag actually read.
        actual: u8,
    },
    /// A byte-string field declared a length exceeding
    /// `HARD_MAX_BYTE_STRING_LEN`.
    #[error("byte-string length {len} at offset {offset} exceeds hard cap {cap}")]
    ByteStringTooLong {
        /// Byte offset of the offending length prefix.
        offset: usize,
        /// Declared length.
        len: u64,
        /// Configured ceiling.
        cap: u64,
    },
    /// The payload's leading constructor tag did not match any
    /// known Event variant.
    #[error("unknown Event constructor tag: {tag}")]
    UnknownTag {
        /// The offending tag value.
        tag: u64,
    },
    /// After fully parsing an event, the buffer had unexpected
    /// trailing bytes.  Indicates an encoder bug or a corrupted
    /// payload.
    #[error("event payload has {trailing} trailing bytes after fully parsed event")]
    TrailingBytes {
        /// Number of unconsumed trailing bytes.
        trailing: usize,
    },
    /// A field that names one of a few cases named none of them.
    #[error("value {value} at offset {offset} names no case")]
    BadCase {
        /// Byte offset of the offending head.
        offset: usize,
        /// The value read.
        value: u64,
    },
    /// An amount is larger than what a deal or a jury pool can hold.
    #[error("the amount at offset {offset} is more than a deal can hold")]
    AmountTooLarge {
        /// Byte offset of the offending head.
        offset: usize,
    },
    /// A byte-string was expected to be exactly N bytes long
    /// (e.g. `EthAddress` is always 20 bytes); the declared
    /// length was different.
    #[error("expected exactly {expected}-byte byte string at offset {offset}, got {actual}")]
    BadByteStringLength {
        /// Byte offset of the offending byte-string head.
        offset: usize,
        /// Expected length.
        expected: usize,
        /// Actual declared length.
        actual: u64,
    },
}

/// A cursor that walks a byte buffer in a forward-only fashion,
/// surfacing typed errors on truncation / tag mismatch.
struct Cursor<'a> {
    bytes: &'a [u8],
    offset: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, offset: 0 }
    }

    /// Remaining bytes from the current offset onward.
    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.offset)
    }

    /// Read `n` bytes and advance.
    ///
    /// **Overflow safety.**  We use `checked_add` for the end
    /// offset to defend against `self.offset + n` wrapping on
    /// pathological inputs (e.g., `self.offset == usize::MAX`).
    /// In practice `read_bytes` is only reached after a
    /// `remaining() >= n` check, so the wrap is unreachable, but
    /// defending at the slice-index boundary is cheap.
    fn read_bytes(&mut self, n: usize) -> Result<&'a [u8], DecodeError> {
        let available = self.remaining();
        if available < n {
            return Err(DecodeError::Truncated {
                offset: self.offset,
                expected: n,
                available,
            });
        }
        let end = self.offset.checked_add(n).ok_or(DecodeError::Truncated {
            offset: self.offset,
            expected: n,
            available,
        })?;
        let out = &self.bytes[self.offset..end];
        self.offset = end;
        Ok(out)
    }

    /// Read one CBE head.  Returns the (tag, n) pair.
    fn read_head_raw(&mut self) -> Result<(u8, u64), DecodeError> {
        let buf = self.read_bytes(HEAD_LEN)?;
        let tag = buf[0];
        let mut n_buf = [0u8; 8];
        n_buf.copy_from_slice(&buf[1..9]);
        let n = u64::from_le_bytes(n_buf);
        Ok((tag, n))
    }

    /// Read a CBE uint head (tag 0x00).  Returns the embedded
    /// u64 value.
    fn read_uint(&mut self) -> Result<u64, DecodeError> {
        let head_offset = self.offset;
        let (tag, n) = self.read_head_raw()?;
        if tag != CBE_TAG_UINT {
            return Err(DecodeError::BadHeadTag {
                offset: head_offset,
                expected: CBE_TAG_UINT,
                actual: tag,
            });
        }
        Ok(n)
    }

    /// Read a CBE amount head (tag 0x06 + 32-byte LE value).
    ///
    /// The head is 33 bytes (1 tag + 32 LE) because Lean's is: the
    /// width is the EVM word, so no value the L1 can hold is one the
    /// head cannot carry.  `Amount` is the 256-bit `knomosis-amount`
    /// type here and `Nat < 2^256` on Lean's side, so every payload
    /// decodes losslessly.
    ///
    /// Rejects the uint tag rather than accepting either width — one
    /// logical value must have exactly one byte form, or the state
    /// root it feeds stops binding.
    fn read_amount(&mut self) -> Result<Amount, DecodeError> {
        let head_offset = self.offset;
        let buf = self.read_bytes(AMOUNT_HEAD_LEN)?;
        let tag = buf[0];
        if tag != CBE_TAG_AMOUNT {
            return Err(DecodeError::BadHeadTag {
                offset: head_offset,
                expected: CBE_TAG_AMOUNT,
                actual: tag,
            });
        }
        // Every 32-byte payload denotes a valid amount, which is why
        // this path has no error branch: the retired `u128` reader had
        // to reject a value whose high half was non-zero, and that
        // rejection is exactly what the widening removes.
        let mut le = [0u8; AMOUNT_BYTES];
        le.copy_from_slice(&buf[1..AMOUNT_HEAD_LEN]);
        Ok(Amount::from_le_bytes(le))
    }

    /// Read a CBE byte string (tag 0x02 + 8-byte LE length +
    /// payload).
    fn read_byte_string(&mut self) -> Result<Vec<u8>, DecodeError> {
        let head_offset = self.offset;
        let (tag, len) = self.read_head_raw()?;
        if tag != CBE_TAG_BYTES {
            return Err(DecodeError::BadHeadTag {
                offset: head_offset,
                expected: CBE_TAG_BYTES,
                actual: tag,
            });
        }
        if len > HARD_MAX_BYTE_STRING_LEN {
            return Err(DecodeError::ByteStringTooLong {
                offset: head_offset,
                len,
                cap: HARD_MAX_BYTE_STRING_LEN,
            });
        }
        let len_usize = usize::try_from(len).map_err(|_| DecodeError::ByteStringTooLong {
            offset: head_offset,
            len,
            cap: HARD_MAX_BYTE_STRING_LEN,
        })?;
        let payload = self.read_bytes(len_usize)?;
        Ok(payload.to_vec())
    }

    /// Read a CBE byte string whose declared length must be
    /// exactly `expected`.  Used for fixed-width fields like
    /// `EthAddress` (20 bytes).
    fn read_byte_string_exact(&mut self, expected: usize) -> Result<Vec<u8>, DecodeError> {
        let head_offset = self.offset;
        let (tag, len) = self.read_head_raw()?;
        if tag != CBE_TAG_BYTES {
            return Err(DecodeError::BadHeadTag {
                offset: head_offset,
                expected: CBE_TAG_BYTES,
                actual: tag,
            });
        }
        if len != expected as u64 {
            return Err(DecodeError::BadByteStringLength {
                offset: head_offset,
                expected,
                actual: len,
            });
        }
        let payload = self.read_bytes(expected)?;
        Ok(payload.to_vec())
    }

    /// Read an EthAddress (20-byte fixed-width byte string).
    fn read_eth_address(&mut self) -> Result<EthAddress, DecodeError> {
        let payload = self.read_byte_string_exact(ETH_ADDRESS_BYTES)?;
        let mut out = [0u8; 20];
        out.copy_from_slice(&payload);
        Ok(out)
    }

    /// Read a uint that names one of `cases`, by position.
    fn read_case<T: Copy>(&mut self, cases: &[T]) -> Result<T, DecodeError> {
        let offset = self.offset;
        let value = self.read_uint()?;
        usize::try_from(value)
            .ok()
            .and_then(|i| cases.get(i).copied())
            .ok_or(DecodeError::BadCase { offset, value })
    }

    fn read_vote_rule(&mut self) -> Result<VoteRule, DecodeError> {
        Ok(VoteRule {
            quorum_bps: self.read_uint()?,
            threshold_bps: self.read_uint()?,
            min_approvals: self.read_uint()?,
            window: self.read_uint()?,
            delay: self.read_uint()?,
            grace: self.read_uint()?,
        })
    }

    fn read_hash(&mut self) -> Result<[u8; 32], DecodeError> {
        let mut hash = [0u8; 32];
        hash.copy_from_slice(&self.read_byte_string_exact(32)?);
        Ok(hash)
    }

    fn read_charter(&mut self) -> Result<Charter, DecodeError> {
        Ok(Charter {
            charter_hash: self.read_hash()?,
            exit_address: self.read_eth_address()?,
            charter_rule: self.read_vote_rule()?,
            payout_rule: self.read_vote_rule()?,
        })
    }

    fn read_effect(&mut self) -> Result<Effect, DecodeError> {
        Ok(match self.read_case(&[0, 1, 2, 3, 4, 5, 6])? {
            0 => Effect::Charter(self.read_charter()?),
            1 => Effect::Officers {
                registrar: self.read_uint()?,
                steward: self.read_uint()?,
            },
            2 => Effect::Payout {
                resource: self.read_uint()?,
                recipient: self.read_uint()?,
                amount: self.read_amount()?,
            },
            3 => Effect::Deal(self.read_terms()?),
            4 => Effect::Agent {
                account: self.read_uint()?,
                trades: self.read_trade_limits()?,
            },
            5 => Effect::Allowance {
                number: self.read_uint()?,
                terms: self.read_allowance_terms()?,
            },
            _ => Effect::Shares {
                resource: self.read_uint()?,
                each: self.read_amount()?,
                count: self.read_uint()?,
                window: self.read_uint()?,
            },
        })
    }

    fn read_trade_limits(&mut self) -> Result<TradeLimits, DecodeError> {
        Ok(TradeLimits {
            most_eth: self.read_amount()?,
            most_bold: self.read_amount()?,
            keep_eth: self.read_amount()?,
            keep_bold: self.read_amount()?,
            interval: self.read_uint()?,
        })
    }

    fn read_allowance_terms(&mut self) -> Result<AllowanceTerms, DecodeError> {
        Ok(AllowanceTerms {
            resource: self.read_uint()?,
            recipient: self.read_uint()?,
            per_payment: self.read_amount()?,
            per_period: self.read_amount()?,
            period: self.read_uint()?,
            last: self.read_uint()?,
        })
    }

    /// Read the fields of the agent event with this tag, 43 to 47.
    fn read_agent_event(&mut self, tag: u64) -> Result<Event, DecodeError> {
        let signer = self.read_uint()?;
        let room = self.read_uint()?;
        let action = match tag {
            43 => AgentAction::Spend {
                allowance: self.read_uint()?,
                resource: self.read_uint()?,
                recipient: self.read_uint()?,
                amount: self.read_amount()?,
            },
            44 => AgentAction::Trade {
                round: self.read_uint()?,
                from_resource: self.read_uint()?,
                amount: self.read_amount()?,
                min_amount_out: self.read_amount()?,
            },
            45 => AgentAction::Pause {
                paused: self.read_case(&[false, true])?,
            },
            46 => AgentAction::PayShare {
                member: self.read_uint()?,
                resource: self.read_uint()?,
                amount: self.read_amount()?,
            },
            _ => AgentAction::ReturnShares {
                resource: self.read_uint()?,
                amount: self.read_amount()?,
            },
        };
        Ok(Event::Agent {
            signer,
            room,
            action,
        })
    }

    /// Read the fields of the room event with this tag, 25 to 30.
    fn read_room_event(&mut self, tag: u64) -> Result<Event, DecodeError> {
        let signer = self.read_uint()?;
        let room = self.read_uint()?;
        let first = self.read_uint()?;
        let action = match tag {
            25 => RoomAction::Open {
                registrar: first,
                steward: self.read_uint()?,
                charter: self.read_charter()?,
            },
            26 => RoomAction::SetRole {
                actor: first,
                member: self.read_case(&[false, true])?,
            },
            27 => RoomAction::Propose {
                proposal: first,
                effect: self.read_effect()?,
            },
            28 => RoomAction::CastVote {
                proposal: first,
                choice: self.read_case(&[Choice::Approve, Choice::Reject, Choice::Abstain])?,
            },
            29 => RoomAction::CancelProposal { proposal: first },
            _ => RoomAction::Enact {
                proposal: first,
                effect: self.read_effect()?,
            },
        };
        Ok(Event::Room {
            signer,
            room,
            action,
        })
    }

    fn read_round(&mut self) -> Result<Round, DecodeError> {
        Ok(Round {
            eth_reserve: self.read_amount()?,
            bold_reserve: self.read_amount()?,
            eth_in: self.read_amount()?,
            bold_in: self.read_amount()?,
        })
    }

    /// Read the fields of the swap event with this tag, 33 or 34.
    fn read_swap_event(&mut self, tag: u64) -> Result<Event, DecodeError> {
        let signer = self.read_uint()?;
        let round = self.read_uint()?;
        let from_resource = self.read_uint()?;
        let action = if tag == 33 {
            SwapAction::Order {
                round,
                from_resource,
                amount: self.read_amount()?,
                min_amount_out: self.read_amount()?,
            }
        } else {
            SwapAction::Settle {
                round,
                from_resource,
                account: self.read_uint()?,
                amount_out: self.read_amount()?,
            }
        };
        Ok(Event::Swap { signer, action })
    }

    /// Read an optional value: how many there are, then it.
    fn read_option<T>(
        &mut self,
        read: impl FnOnce(&mut Self) -> Result<T, DecodeError>,
    ) -> Result<Option<T>, DecodeError> {
        let offset = self.offset;
        match self.read_head_raw()? {
            (CBE_TAG_ARRAY, 0) => Ok(None),
            (CBE_TAG_ARRAY, 1) => read(self).map(Some),
            (CBE_TAG_ARRAY, value) => Err(DecodeError::BadCase { offset, value }),
            (actual, _) => Err(DecodeError::BadHeadTag {
                offset,
                expected: CBE_TAG_ARRAY,
                actual,
            }),
        }
    }

    /// Read an amount that a deal holds, which is at most `limit`.
    fn read_held(&mut self, limit: u128) -> Result<u128, DecodeError> {
        let offset = self.offset;
        let amount = self.read_amount()?.to_u128();
        amount
            .filter(|a| *a <= limit)
            .ok_or(DecodeError::AmountTooLarge { offset })
    }

    fn read_small(&mut self) -> Result<u128, DecodeError> {
        self.read_held(SIZE_LIMIT - 1)
    }

    /// Read an offer: 0 for none, and one more than it otherwise.
    fn read_offer(&mut self) -> Result<Option<u128>, DecodeError> {
        Ok(self.read_held(SIZE_LIMIT)?.checked_sub(1))
    }

    fn read_side(&mut self) -> Result<Side, DecodeError> {
        self.read_case(&[Side::Payer, Side::Payee])
    }

    fn read_deal_id(&mut self) -> Result<DealId, DecodeError> {
        Ok((self.read_uint()?, self.read_uint()?))
    }

    fn read_terms(&mut self) -> Result<Terms, DecodeError> {
        Ok(Terms {
            agreement: self.read_hash()?,
            resource: self.read_uint()?,
            payer: self.read_uint()?,
            agent: self.read_uint()?,
            payee: self.read_uint()?,
            pool: self.read_uint()?,
            amount: self.read_small()?,
            fallback: self.read_small()?,
            last: self.read_uint()?,
            min_pay: self.read_small()?,
        })
    }

    fn read_jury_round(&mut self) -> Result<JuryRound, DecodeError> {
        Ok(JuryRound {
            start: self.read_uint()?,
            for_payer: self.read_uint()?,
            for_payee: self.read_uint()?,
            decided: self.read_option(|c| Ok((c.read_uint()?, c.read_side()?)))?,
        })
    }

    /// Read the fields of the deal event with this tag, 35 to 42.
    fn read_deal_event(&mut self, tag: u64) -> Result<Event, DecodeError> {
        let signer = self.read_uint()?;
        let action = match tag {
            35 => DealAction::OpenPool {
                pool: self.read_uint()?,
                resource: self.read_uint()?,
                max_deal: self.read_small()?,
            },
            36 => DealAction::SetPlace {
                pool: self.read_uint()?,
                place: self.read_uint()?,
                juror: self.read_uint()?,
            },
            37 => DealAction::Open {
                number: self.read_uint()?,
                terms: self.read_terms()?,
            },
            38 => DealAction::Accept {
                deal: self.read_deal_id()?,
            },
            39 => DealAction::Offer {
                deal: self.read_deal_id()?,
                share: self.read_amount()?,
                file: self.read_hash()?,
                resource: self.read_uint()?,
                deposit: self.read_amount()?,
            },
            40 => DealAction::Ballot {
                deal: self.read_deal_id()?,
                pool: self.read_uint()?,
                on_appeal: self.read_case(&[false, true])?,
                seat: self.read_uint()?,
                place: self.read_uint()?,
                period: self.read_uint()?,
                random: self.read_uint()?,
                choice: self.read_side()?,
                resource: self.read_uint()?,
                pay: self.read_amount()?,
            },
            41 => DealAction::Appeal {
                deal: self.read_deal_id()?,
                resource: self.read_uint()?,
                bond: self.read_amount()?,
            },
            _ => DealAction::Close {
                deal: self.read_deal_id()?,
                resource: self.read_uint()?,
                payee: self.read_uint()?,
                appellant: self.read_uint()?,
                to_payer: self.read_amount()?,
                to_payee: self.read_amount()?,
                to_appellant: self.read_amount()?,
            },
        };
        Ok(Event::Deal { signer, action })
    }
}

/// Decode a whole buffer with `read`, refusing trailing bytes.
fn decode_all<'a, T>(
    bytes: &'a [u8],
    read: impl FnOnce(&mut Cursor<'a>) -> Result<T, DecodeError>,
) -> Result<T, DecodeError> {
    let mut cursor = Cursor::new(bytes);
    let value = read(&mut cursor)?;
    match cursor.remaining() {
        0 => Ok(value),
        trailing => Err(DecodeError::TrailingBytes { trailing }),
    }
}

/// Decode the kernel's bytes for a room.
///
/// # Errors
///
/// See [`DecodeError`].
pub fn decode_room(bytes: &[u8]) -> Result<Room, DecodeError> {
    decode_all(bytes, |c| {
        let registrar = c.read_uint()?;
        let steward = c.read_uint()?;
        let charter_hash = c.read_hash()?;
        let exit_address = c.read_eth_address()?;
        let members = c.read_uint()?;
        Ok(Room {
            registrar,
            steward,
            charter: Charter {
                charter_hash,
                exit_address,
                charter_rule: c.read_vote_rule()?,
                payout_rule: c.read_vote_rule()?,
            },
            members,
        })
    })
}

/// Decode the kernel's bytes for a proposal.
///
/// # Errors
///
/// See [`DecodeError`].
pub fn decode_proposal(bytes: &[u8]) -> Result<Proposal, DecodeError> {
    decode_all(bytes, |c| {
        Ok(Proposal {
            effect: c.read_effect()?,
            rule: c.read_vote_rule()?,
            opened: c.read_uint()?,
            electorate: c.read_uint()?,
            approve: c.read_uint()?,
            reject: c.read_uint()?,
            abstain: c.read_uint()?,
            outcome: c.read_case(&[Outcome::Pending, Outcome::Enacted, Outcome::Cancelled])?,
        })
    })
}

/// Decode the kernel's bytes for the swap pool.
///
/// # Errors
///
/// See [`DecodeError`].
pub fn decode_pool(bytes: &[u8]) -> Result<Pool, DecodeError> {
    decode_all(bytes, |c| {
        Ok(Pool {
            number: c.read_uint()?,
            round: c.read_round()?,
            owed_eth: c.read_amount()?,
            owed_bold: c.read_amount()?,
        })
    })
}

/// Decode the kernel's bytes for a swap round.
///
/// # Errors
///
/// See [`DecodeError`].
pub fn decode_round(bytes: &[u8]) -> Result<RoundRecord, DecodeError> {
    decode_all(bytes, |c| {
        Ok(RoundRecord {
            round: c.read_round()?,
            orders: c.read_uint()?,
        })
    })
}

/// Decode the kernel's bytes for a jury pool.
///
/// # Errors
///
/// See [`DecodeError`].
pub fn decode_jury_pool(bytes: &[u8]) -> Result<JuryPool, DecodeError> {
    decode_all(bytes, |c| {
        Ok(JuryPool {
            keeper: c.read_uint()?,
            places: c.read_uint()?,
            resource: c.read_uint()?,
            max_deal: c.read_small()?,
        })
    })
}

/// Decode the kernel's bytes for a place in a jury pool.
///
/// # Errors
///
/// See [`DecodeError`].
pub fn decode_place(bytes: &[u8]) -> Result<Place, DecodeError> {
    decode_all(bytes, |c| {
        Ok(Place {
            actor: c.read_uint()?,
            since: c.read_uint()?,
            left: c.read_option(Cursor::read_uint)?,
            removed: c.read_option(Cursor::read_uint)?,
        })
    })
}

/// Decode the kernel's bytes for a ballot: the side a juror picked.
///
/// # Errors
///
/// The bytes are not one side.
pub fn decode_side(bytes: &[u8]) -> Result<Side, DecodeError> {
    decode_all(bytes, Cursor::read_side)
}

/// Decode the kernel's bytes for a deal.
///
/// # Errors
///
/// See [`DecodeError`].
pub fn decode_deal(bytes: &[u8]) -> Result<Deal, DecodeError> {
    decode_all(bytes, |c| {
        Ok(Deal {
            terms: c.read_terms()?,
            opened: c.read_uint()?,
            places: c.read_uint()?,
            accepted: c.read_case(&[false, true])?,
            by_payer: c.read_offer()?,
            by_payee: c.read_offer()?,
            offered: c.read_uint()?,
            first: c.read_option(Cursor::read_jury_round)?,
            appeal: c.read_option(|c| Ok((c.read_jury_round()?, c.read_uint()?)))?,
        })
    })
}

/// Decode the kernel's bytes for a room's agent.
///
/// # Errors
///
/// See [`DecodeError`].
pub fn decode_agent(bytes: &[u8]) -> Result<Agent, DecodeError> {
    decode_all(bytes, |c| {
        Ok(Agent {
            account: c.read_uint()?,
            paused: c.read_case(&[false, true])?,
            trades: c.read_trade_limits()?,
            traded: c.read_uint()?,
        })
    })
}

/// Decode the kernel's bytes for a budget.
///
/// # Errors
///
/// See [`DecodeError`].
pub fn decode_allowance(bytes: &[u8]) -> Result<Allowance, DecodeError> {
    decode_all(bytes, |c| {
        Ok(Allowance {
            terms: c.read_allowance_terms()?,
            since: c.read_uint()?,
            number: c.read_uint()?,
            spent: c.read_amount()?,
        })
    })
}

/// Decode the kernel's bytes for a payment to all members.
///
/// # Errors
///
/// See [`DecodeError`].
pub fn decode_shares(bytes: &[u8]) -> Result<Shares, DecodeError> {
    decode_all(bytes, |c| {
        Ok(Shares {
            proposal: c.read_uint()?,
            resource: c.read_uint()?,
            each: c.read_amount()?,
            opened: c.read_uint()?,
            left: c.read_uint()?,
            last: c.read_uint()?,
        })
    })
}

/// Decode an event from its CBE-encoded payload.
///
/// # Errors
///
/// Returns a typed [`DecodeError`] on truncation, bad tag,
/// out-of-range length, or trailing bytes.
pub fn decode_event(payload: &[u8]) -> Result<Event, DecodeError> {
    let mut cursor = Cursor::new(payload);
    let tag = cursor.read_uint()?;
    let event = match tag {
        0 => Event::BalanceChanged {
            resource: cursor.read_uint()?,
            actor: cursor.read_uint()?,
            old_value: cursor.read_amount()?,
            new_value: cursor.read_amount()?,
        },
        1 => Event::NonceAdvanced {
            actor: cursor.read_uint()?,
            old_nonce: cursor.read_uint()?,
            new_nonce: cursor.read_uint()?,
        },
        2 => Event::IdentityRegistered {
            actor: cursor.read_uint()?,
            key: cursor.read_byte_string()?,
        },
        3 => Event::IdentityRevoked {
            actor: cursor.read_uint()?,
        },
        4 => Event::TimeRecorded {
            time: cursor.read_uint()?,
        },
        9 => Event::WithdrawalRequested {
            resource: cursor.read_uint()?,
            sender: cursor.read_uint()?,
            amount: cursor.read_amount()?,
            recipient_l1: cursor.read_eth_address()?,
            withdrawal_id: cursor.read_uint()?,
        },
        10 => Event::DepositCredited {
            resource: cursor.read_uint()?,
            recipient: cursor.read_uint()?,
            amount: cursor.read_amount()?,
            deposit_id: cursor.read_uint()?,
        },
        11 => Event::LocalPolicyDeclared {
            actor: cursor.read_uint()?,
            policy: cursor.read_byte_string()?,
        },
        12 => Event::LocalPolicyRevoked {
            actor: cursor.read_uint()?,
        },
        16 => Event::DepositWithFeeCredited {
            recipient: cursor.read_uint()?,
            user_amount: cursor.read_amount()?,
            pool_amount: cursor.read_amount()?,
            units: cursor.read_uint()?,
            deposit_id: cursor.read_uint()?,
        },
        17 => Event::ActionBudgetTopUp {
            recipient: cursor.read_uint()?,
            signer: cursor.read_uint()?,
            units: cursor.read_uint()?,
            amount: cursor.read_amount()?,
        },
        20 => Event::BudgetConsumed {
            actor: cursor.read_uint()?,
            amount: cursor.read_uint()?,
        },
        24 => Event::ReserveSeeded {
            resource: cursor.read_uint()?,
            amount: cursor.read_amount()?,
            reserve_actor: cursor.read_uint()?,
            deposit_id: cursor.read_uint()?,
        },
        25..=30 => cursor.read_room_event(tag)?,
        31 => Event::PosterPaid {
            poster: cursor.read_uint()?,
            units: cursor.read_uint()?,
        },
        32 => Event::BudgetSold {
            seller: cursor.read_uint()?,
            units: cursor.read_uint()?,
            amount: cursor.read_amount()?,
        },
        33 | 34 => cursor.read_swap_event(tag)?,
        35..=42 => cursor.read_deal_event(tag)?,
        43..=47 => cursor.read_agent_event(tag)?,
        other => return Err(DecodeError::UnknownTag { tag: other }),
    };
    // Reject trailing bytes — the encoder is supposed to produce a
    // self-delimiting frame.
    if cursor.remaining() != 0 {
        return Err(DecodeError::TrailingBytes {
            trailing: cursor.remaining(),
        });
    }
    Ok(event)
}

/// Encode a CBE uint head into `out`.  Internal helper for
/// `encode_event` and the integration tests.
fn write_uint(out: &mut Vec<u8>, n: u64) {
    out.push(CBE_TAG_UINT);
    out.extend_from_slice(&n.to_le_bytes());
}

/// Encode a CBE amount head (tag 0x06 + 32-byte LE value) into `out`.
///
/// The payload is the full [`AMOUNT_BYTES`]-byte little-endian value.
/// Since the encoder and the decoder now share `Amount`'s range, the
/// encoder cannot produce a value its own decoder would reject -- and
/// unlike the retired `u128` form, it does not have to zero-fill a
/// high half it could never populate.
fn write_amount_head(out: &mut Vec<u8>, n: Amount) {
    out.push(CBE_TAG_AMOUNT);
    out.extend_from_slice(&n.to_le_bytes());
}

/// Encode a CBE byte string into `out`.
fn write_byte_string(out: &mut Vec<u8>, payload: &[u8]) {
    out.push(CBE_TAG_BYTES);
    out.extend_from_slice(&(payload.len() as u64).to_le_bytes());
    out.extend_from_slice(payload);
}

/// Encode an `Amount` into `out` on the 33-byte (1 tag + 32 LE)
/// amount head.
///
/// Lossless for every 256-bit `Amount`.  The earlier form narrowed to `u64`
/// and silently dropped the high 64 bits, which is what made two
/// states differing by `2^64` encode identically.
fn write_amount(out: &mut Vec<u8>, amount: Amount) {
    write_amount_head(out, amount);
}

/// Encode an EthAddress into `out` (as a 20-byte byte string).
fn write_eth_address(out: &mut Vec<u8>, addr: &EthAddress) {
    write_byte_string(out, addr);
}

fn write_vote_rule(out: &mut Vec<u8>, rule: &VoteRule) {
    for n in [
        rule.quorum_bps,
        rule.threshold_bps,
        rule.min_approvals,
        rule.window,
        rule.delay,
        rule.grace,
    ] {
        write_uint(out, n);
    }
}

fn write_charter(out: &mut Vec<u8>, charter: &Charter) {
    write_byte_string(out, &charter.charter_hash);
    write_eth_address(out, &charter.exit_address);
    write_vote_rule(out, &charter.charter_rule);
    write_vote_rule(out, &charter.payout_rule);
}

fn write_effect(out: &mut Vec<u8>, effect: &Effect) {
    match effect {
        Effect::Charter(charter) => {
            write_uint(out, 0);
            write_charter(out, charter);
        }
        Effect::Officers { registrar, steward } => {
            write_uint(out, 1);
            write_uint(out, *registrar);
            write_uint(out, *steward);
        }
        Effect::Payout {
            resource,
            recipient,
            amount,
        } => {
            write_uint(out, 2);
            write_uint(out, *resource);
            write_uint(out, *recipient);
            write_amount(out, *amount);
        }
        Effect::Deal(terms) => {
            write_uint(out, 3);
            write_terms(out, terms);
        }
        Effect::Agent { account, trades } => {
            write_uint(out, 4);
            write_uint(out, *account);
            write_trade_limits(out, trades);
        }
        Effect::Allowance { number, terms } => {
            write_uint(out, 5);
            write_uint(out, *number);
            write_allowance_terms(out, terms);
        }
        Effect::Shares {
            resource,
            each,
            count,
            window,
        } => {
            write_uint(out, 6);
            write_uint(out, *resource);
            write_amount(out, *each);
            write_uint(out, *count);
            write_uint(out, *window);
        }
    }
}

fn write_trade_limits(out: &mut Vec<u8>, trades: &TradeLimits) {
    for amount in [
        trades.most_eth,
        trades.most_bold,
        trades.keep_eth,
        trades.keep_bold,
    ] {
        write_amount(out, amount);
    }
    write_uint(out, trades.interval);
}

fn write_allowance_terms(out: &mut Vec<u8>, terms: &AllowanceTerms) {
    write_uint(out, terms.resource);
    write_uint(out, terms.recipient);
    write_amount(out, terms.per_payment);
    write_amount(out, terms.per_period);
    write_uint(out, terms.period);
    write_uint(out, terms.last);
}

fn write_agent_action(out: &mut Vec<u8>, action: &AgentAction) {
    match *action {
        AgentAction::Spend {
            allowance,
            resource,
            recipient,
            amount,
        } => {
            for n in [allowance, resource, recipient] {
                write_uint(out, n);
            }
            write_amount(out, amount);
        }
        AgentAction::Trade {
            round,
            from_resource,
            amount,
            min_amount_out,
        } => {
            write_uint(out, round);
            write_uint(out, from_resource);
            write_amount(out, amount);
            write_amount(out, min_amount_out);
        }
        AgentAction::Pause { paused } => write_uint(out, u64::from(paused)),
        AgentAction::PayShare {
            member,
            resource,
            amount,
        } => {
            write_uint(out, member);
            write_uint(out, resource);
            write_amount(out, amount);
        }
        AgentAction::ReturnShares { resource, amount } => {
            write_uint(out, resource);
            write_amount(out, amount);
        }
    }
}

fn write_option<T>(out: &mut Vec<u8>, value: Option<T>, write: impl FnOnce(&mut Vec<u8>, T)) {
    out.push(CBE_TAG_ARRAY);
    out.extend_from_slice(&u64::from(value.is_some()).to_le_bytes());
    if let Some(value) = value {
        write(out, value);
    }
}

fn write_deal_id(out: &mut Vec<u8>, (payer, number): DealId) {
    write_uint(out, payer);
    write_uint(out, number);
}

fn write_terms(out: &mut Vec<u8>, terms: &Terms) {
    write_byte_string(out, &terms.agreement);
    for n in [
        terms.resource,
        terms.payer,
        terms.agent,
        terms.payee,
        terms.pool,
    ] {
        write_uint(out, n);
    }
    write_amount(out, terms.amount.into());
    write_amount(out, terms.fallback.into());
    write_uint(out, terms.last);
    write_amount(out, terms.min_pay.into());
}

fn write_jury_round(out: &mut Vec<u8>, round: &JuryRound) {
    for n in [round.start, round.for_payer, round.for_payee] {
        write_uint(out, n);
    }
    write_option(out, round.decided, |out, (turn, side)| {
        write_uint(out, turn);
        write_uint(out, side as u64);
    });
}

fn write_deal_action(out: &mut Vec<u8>, action: &DealAction) {
    match *action {
        DealAction::OpenPool {
            pool,
            resource,
            max_deal,
        } => {
            write_uint(out, pool);
            write_uint(out, resource);
            write_amount(out, max_deal.into());
        }
        DealAction::SetPlace { pool, place, juror } => {
            write_uint(out, pool);
            write_uint(out, place);
            write_uint(out, juror);
        }
        DealAction::Open { number, ref terms } => {
            write_uint(out, number);
            write_terms(out, terms);
        }
        DealAction::Accept { deal } => write_deal_id(out, deal),
        DealAction::Offer {
            deal,
            share,
            ref file,
            resource,
            deposit,
        } => {
            write_deal_id(out, deal);
            write_amount(out, share);
            write_byte_string(out, file);
            write_uint(out, resource);
            write_amount(out, deposit);
        }
        DealAction::Ballot {
            deal,
            pool,
            on_appeal,
            seat,
            place,
            period,
            random,
            choice,
            resource,
            pay,
        } => {
            write_deal_id(out, deal);
            for n in [
                pool,
                u64::from(on_appeal),
                seat,
                place,
                period,
                random,
                choice as u64,
                resource,
            ] {
                write_uint(out, n);
            }
            write_amount(out, pay);
        }
        DealAction::Appeal {
            deal,
            resource,
            bond,
        } => {
            write_deal_id(out, deal);
            write_uint(out, resource);
            write_amount(out, bond);
        }
        DealAction::Close {
            deal,
            resource,
            payee,
            appellant,
            to_payer,
            to_payee,
            to_appellant,
        } => {
            write_deal_id(out, deal);
            for n in [resource, payee, appellant] {
                write_uint(out, n);
            }
            for amount in [to_payer, to_payee, to_appellant] {
                write_amount(out, amount);
            }
        }
    }
}

fn write_room_action(out: &mut Vec<u8>, action: &RoomAction) {
    match action {
        RoomAction::Open {
            registrar,
            steward,
            charter,
        } => {
            write_uint(out, *registrar);
            write_uint(out, *steward);
            write_charter(out, charter);
        }
        RoomAction::SetRole { actor, member } => {
            write_uint(out, *actor);
            write_uint(out, u64::from(*member));
        }
        RoomAction::Propose { proposal, effect } | RoomAction::Enact { proposal, effect } => {
            write_uint(out, *proposal);
            write_effect(out, effect);
        }
        RoomAction::CastVote { proposal, choice } => {
            write_uint(out, *proposal);
            write_uint(out, *choice as u64);
        }
        RoomAction::CancelProposal { proposal } => write_uint(out, *proposal),
    }
}

fn write_round(out: &mut Vec<u8>, round: &Round) {
    for amount in [
        round.eth_reserve,
        round.bold_reserve,
        round.eth_in,
        round.bold_in,
    ] {
        write_amount(out, amount);
    }
}

fn write_swap_action(out: &mut Vec<u8>, action: &SwapAction) {
    match *action {
        SwapAction::Order {
            round,
            from_resource,
            amount,
            min_amount_out,
        } => {
            write_uint(out, round);
            write_uint(out, from_resource);
            write_amount(out, amount);
            write_amount(out, min_amount_out);
        }
        SwapAction::Settle {
            round,
            from_resource,
            account,
            amount_out,
        } => {
            write_uint(out, round);
            write_uint(out, from_resource);
            write_uint(out, account);
            write_amount(out, amount_out);
        }
    }
}

/// The kernel's bytes for the swap pool.  Inverse of [`decode_pool`].
#[must_use]
pub fn encode_pool(pool: &Pool) -> Vec<u8> {
    let mut out = Vec::new();
    write_uint(&mut out, pool.number);
    write_round(&mut out, &pool.round);
    write_amount(&mut out, pool.owed_eth);
    write_amount(&mut out, pool.owed_bold);
    out
}

/// The kernel's bytes for a swap round.  Inverse of [`decode_round`].
#[must_use]
pub fn encode_round(record: &RoundRecord) -> Vec<u8> {
    let mut out = Vec::new();
    write_round(&mut out, &record.round);
    write_uint(&mut out, record.orders);
    out
}

/// The kernel's bytes for a room.  Inverse of [`decode_room`].
#[must_use]
pub fn encode_room(room: &Room) -> Vec<u8> {
    let mut out = Vec::new();
    write_uint(&mut out, room.registrar);
    write_uint(&mut out, room.steward);
    write_byte_string(&mut out, &room.charter.charter_hash);
    write_eth_address(&mut out, &room.charter.exit_address);
    write_uint(&mut out, room.members);
    write_vote_rule(&mut out, &room.charter.charter_rule);
    write_vote_rule(&mut out, &room.charter.payout_rule);
    out
}

/// The kernel's bytes for a proposal.  Inverse of [`decode_proposal`].
#[must_use]
pub fn encode_proposal(proposal: &Proposal) -> Vec<u8> {
    let mut out = Vec::new();
    write_effect(&mut out, &proposal.effect);
    write_vote_rule(&mut out, &proposal.rule);
    for n in [
        proposal.opened,
        proposal.electorate,
        proposal.approve,
        proposal.reject,
        proposal.abstain,
        proposal.outcome as u64,
    ] {
        write_uint(&mut out, n);
    }
    out
}

/// The kernel's bytes for a jury pool.  Inverse of [`decode_jury_pool`].
#[must_use]
pub fn encode_jury_pool(pool: &JuryPool) -> Vec<u8> {
    let mut out = Vec::new();
    write_uint(&mut out, pool.keeper);
    write_uint(&mut out, pool.places);
    write_uint(&mut out, pool.resource);
    write_amount(&mut out, pool.max_deal.into());
    out
}

/// The kernel's bytes for a place.  Inverse of [`decode_place`].
#[must_use]
pub fn encode_place(place: &Place) -> Vec<u8> {
    let mut out = Vec::new();
    write_uint(&mut out, place.actor);
    write_uint(&mut out, place.since);
    write_option(&mut out, place.left, write_uint);
    write_option(&mut out, place.removed, write_uint);
    out
}

/// The kernel's bytes for a ballot.
#[must_use]
pub fn encode_side(side: Side) -> Vec<u8> {
    encode_count(side as u64)
}

/// The kernel's bytes for a deal.  Inverse of [`decode_deal`].
#[must_use]
pub fn encode_deal(deal: &Deal) -> Vec<u8> {
    let mut out = Vec::new();
    write_terms(&mut out, &deal.terms);
    for n in [deal.opened, deal.places, u64::from(deal.accepted)] {
        write_uint(&mut out, n);
    }
    for offer in [deal.by_payer, deal.by_payee] {
        write_amount(&mut out, offer.map_or(0, |x| x + 1).into());
    }
    write_uint(&mut out, deal.offered);
    write_option(&mut out, deal.first, |out, round| {
        write_jury_round(out, &round);
    });
    write_option(&mut out, deal.appeal, |out, (round, appellant)| {
        write_jury_round(out, &round);
        write_uint(out, appellant);
    });
    out
}

/// The kernel's bytes for a room's agent.  Inverse of [`decode_agent`].
#[must_use]
pub fn encode_agent(agent: &Agent) -> Vec<u8> {
    let mut out = Vec::new();
    write_uint(&mut out, agent.account);
    write_uint(&mut out, u64::from(agent.paused));
    write_trade_limits(&mut out, &agent.trades);
    write_uint(&mut out, agent.traded);
    out
}

/// The kernel's bytes for a budget.  Inverse of [`decode_allowance`].
#[must_use]
pub fn encode_allowance(allowance: &Allowance) -> Vec<u8> {
    let mut out = Vec::new();
    write_allowance_terms(&mut out, &allowance.terms);
    write_uint(&mut out, allowance.since);
    write_uint(&mut out, allowance.number);
    write_amount(&mut out, allowance.spent);
    out
}

/// The kernel's bytes for a payment to all members.  Inverse of
/// [`decode_shares`].
#[must_use]
pub fn encode_shares(shares: &Shares) -> Vec<u8> {
    let mut out = Vec::new();
    write_uint(&mut out, shares.proposal);
    write_uint(&mut out, shares.resource);
    write_amount(&mut out, shares.each);
    for n in [shares.opened, shares.left, shares.last] {
        write_uint(&mut out, n);
    }
    out
}

/// Re-encode an event back to bytes.  Inverse of [`decode_event`].
///
/// **Public** because it is cross-checked **byte-for-byte** against the
/// Lean-side `Encoding.Event.encode` authority (the `instEncodableEvent`
/// instance in `LegalKernel/Encoding/Event.lean`): the
/// `tests/cross_stack_lean_event.rs` pin decodes every entry of the
/// Lean-generated `event_cbe.json` fixture and asserts
/// `encode_event` reproduces the exact Lean bytes — the same mechanism by
/// which `knomosis-action` cross-checks its `encode_action` against
/// `Encoding.Action.encode`.
#[must_use]
#[allow(clippy::too_many_lines)] // a flat table
pub fn encode_event(event: &Event) -> Vec<u8> {
    let mut out = Vec::new();
    write_uint(&mut out, u64::from(event.tag()));
    match event {
        Event::BalanceChanged {
            resource,
            actor,
            old_value,
            new_value,
        } => {
            write_uint(&mut out, *resource);
            write_uint(&mut out, *actor);
            write_amount(&mut out, *old_value);
            write_amount(&mut out, *new_value);
        }
        Event::NonceAdvanced {
            actor,
            old_nonce,
            new_nonce,
        } => {
            write_uint(&mut out, *actor);
            write_uint(&mut out, *old_nonce);
            write_uint(&mut out, *new_nonce);
        }
        Event::IdentityRegistered { actor, key } => {
            write_uint(&mut out, *actor);
            write_byte_string(&mut out, key);
        }
        Event::IdentityRevoked { actor } | Event::LocalPolicyRevoked { actor } => {
            write_uint(&mut out, *actor);
        }
        Event::TimeRecorded { time } => {
            write_uint(&mut out, *time);
        }
        Event::WithdrawalRequested {
            resource,
            sender,
            amount,
            recipient_l1,
            withdrawal_id,
        } => {
            write_uint(&mut out, *resource);
            write_uint(&mut out, *sender);
            write_amount(&mut out, *amount);
            write_eth_address(&mut out, recipient_l1);
            write_uint(&mut out, *withdrawal_id);
        }
        Event::DepositCredited {
            resource,
            recipient,
            amount,
            deposit_id,
        } => {
            write_uint(&mut out, *resource);
            write_uint(&mut out, *recipient);
            write_amount(&mut out, *amount);
            write_uint(&mut out, *deposit_id);
        }
        Event::LocalPolicyDeclared { actor, policy } => {
            write_uint(&mut out, *actor);
            write_byte_string(&mut out, policy);
        }
        Event::DepositWithFeeCredited {
            recipient,
            user_amount,
            pool_amount,
            units,
            deposit_id,
        } => {
            write_uint(&mut out, *recipient);
            write_amount(&mut out, *user_amount);
            write_amount(&mut out, *pool_amount);
            write_uint(&mut out, *units);
            write_uint(&mut out, *deposit_id);
        }
        Event::ActionBudgetTopUp {
            recipient,
            signer,
            units,
            amount,
        } => {
            write_uint(&mut out, *recipient);
            write_uint(&mut out, *signer);
            write_uint(&mut out, *units);
            write_amount(&mut out, *amount);
        }
        Event::BudgetConsumed { actor, amount } => {
            write_uint(&mut out, *actor);
            write_uint(&mut out, *amount);
        }
        Event::ReserveSeeded {
            resource,
            amount,
            reserve_actor,
            deposit_id,
        } => {
            write_uint(&mut out, *resource);
            write_amount(&mut out, *amount);
            write_uint(&mut out, *reserve_actor);
            write_uint(&mut out, *deposit_id);
        }
        Event::Room {
            signer,
            room,
            action,
        } => {
            write_uint(&mut out, *signer);
            write_uint(&mut out, *room);
            write_room_action(&mut out, action);
        }
        Event::Swap { signer, action } => {
            write_uint(&mut out, *signer);
            write_swap_action(&mut out, action);
        }
        Event::Deal { signer, action } => {
            write_uint(&mut out, *signer);
            write_deal_action(&mut out, action);
        }
        Event::Agent {
            signer,
            room,
            action,
        } => {
            write_uint(&mut out, *signer);
            write_uint(&mut out, *room);
            write_agent_action(&mut out, action);
        }
        Event::PosterPaid { poster, units } => {
            write_uint(&mut out, *poster);
            write_uint(&mut out, *units);
        }
        Event::BudgetSold {
            seller,
            units,
            amount,
        } => {
            write_uint(&mut out, *seller);
            write_uint(&mut out, *units);
            write_amount(&mut out, *amount);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{
        decode_event, encode_event, DecodeError, CBE_TAG_AMOUNT, CBE_TAG_UINT,
        HARD_MAX_BYTE_STRING_LEN,
    };
    use crate::ledger::event::Event;
    use knomosis_amount::Amount;

    /// Constants pinned (no silent drift).
    /// Round-trip: every tag.
    /// Round-trip: `DepositWithFeeCredited` (tag 16).
    /// Round-trip: `ActionBudgetTopUp` (tag 17).
    /// Round-trip: `PosterPaid` (tag 31) and `BudgetSold` (tag 32).
    /// Round-trip: `BudgetConsumed` (GP tag 20, GP.6.4).
    /// Workstream SB tag 24: `ReserveSeeded` round-trips.
    /// GP tag-20 wire-layout: `BudgetConsumed` has 2 fields × 9
    /// bytes = 18 bytes + 9 tag-head = 27 bytes total.  Pin the
    /// byte layout against the Lean encoder.
    /// Tag-16 wire layout: the two ETH amounts ride the 33-byte amount
    /// head, everything else the 9-byte uint head — 102 bytes.
    /// Tag-17 wire layout: recipient, signer, units, then the amount —
    /// 69 bytes.
    /// A retired tag is refused like a never-assigned one.
    #[test]
    fn retired_tags_rejected() {
        for tag in [5u64, 6, 7, 13, 14, 15, 18, 19, 21, 22] {
            let mut bytes = vec![CBE_TAG_UINT];
            bytes.extend_from_slice(&tag.to_le_bytes());
            bytes.extend_from_slice(&[0u8; 128]);
            assert!(
                matches!(decode_event(&bytes), Err(DecodeError::UnknownTag { tag: t }) if t == tag)
            );
        }
    }

    /// Empty payload → Truncated at offset 0.
    #[test]
    fn empty_payload_truncated() {
        match decode_event(&[]) {
            Err(DecodeError::Truncated { offset, .. }) => assert_eq!(offset, 0),
            other => panic!("expected Truncated, got {other:?}"),
        }
    }

    /// Trailing bytes after a valid event → TrailingBytes.
    #[test]
    fn trailing_bytes_rejected() {
        let e = Event::IdentityRevoked { actor: 1 };
        let mut bytes = encode_event(&e);
        bytes.push(0xAA);
        bytes.push(0xBB);
        match decode_event(&bytes) {
            Err(DecodeError::TrailingBytes { trailing }) => assert_eq!(trailing, 2),
            other => panic!("expected TrailingBytes, got {other:?}"),
        }
    }

    /// Unknown tag.
    #[test]
    fn unknown_tag_rejected() {
        // Encode tag = 99 (unknown).
        let mut bytes = Vec::new();
        bytes.push(0x00); // CBE uint tag
        bytes.extend_from_slice(&99u64.to_le_bytes());
        match decode_event(&bytes) {
            Err(DecodeError::UnknownTag { tag }) => assert_eq!(tag, 99),
            other => panic!("expected UnknownTag, got {other:?}"),
        }
    }

    /// Bad head tag (using 0x03 instead of 0x00 for the
    /// constructor index head).
    #[test]
    fn bad_head_tag_rejected() {
        let mut bytes = Vec::new();
        bytes.push(0x03); // wrong tag (should be 0x00 for uint)
        bytes.extend_from_slice(&0u64.to_le_bytes());
        match decode_event(&bytes) {
            Err(DecodeError::BadHeadTag {
                offset,
                expected,
                actual,
            }) => {
                assert_eq!(offset, 0);
                assert_eq!(expected, 0x00);
                assert_eq!(actual, 0x03);
            }
            other => panic!("expected BadHeadTag, got {other:?}"),
        }
    }

    /// Mid-payload truncation.
    #[test]
    fn truncated_mid_payload() {
        let e = Event::BalanceChanged {
            resource: 1,
            actor: 2,
            old_value: Amount::from_u64(3),
            new_value: Amount::from_u64(4),
        };
        let bytes = encode_event(&e);
        // Truncate the last byte.
        let truncated = &bytes[..bytes.len() - 1];
        match decode_event(truncated) {
            Err(DecodeError::Truncated { .. }) => {}
            other => panic!("expected Truncated, got {other:?}"),
        }
    }

    /// Byte-string-too-long rejected.
    #[test]
    fn byte_string_too_long_rejected() {
        // Construct: tag=2 (IdentityRegistered), actor=0, key with
        // declared length exceeding the cap.
        let mut bytes = Vec::new();
        // Constructor tag = 2.
        bytes.push(0x00);
        bytes.extend_from_slice(&2u64.to_le_bytes());
        // actor = 0.
        bytes.push(0x00);
        bytes.extend_from_slice(&0u64.to_le_bytes());
        // key byte-string head: tag=0x02, length = HARD_MAX + 1.
        bytes.push(0x02);
        bytes.extend_from_slice(&(HARD_MAX_BYTE_STRING_LEN + 1).to_le_bytes());
        // (No payload — we never reach the read because the head's
        // length check fires first.)
        match decode_event(&bytes) {
            Err(DecodeError::ByteStringTooLong { .. }) => {}
            other => panic!("expected ByteStringTooLong, got {other:?}"),
        }
    }

    /// EthAddress with wrong length → BadByteStringLength.
    #[test]
    fn eth_address_wrong_length_rejected() {
        // Construct a WithdrawalRequested-shaped prefix with the
        // EthAddress field's length set to 21 instead of 20.
        let mut bytes = Vec::new();
        bytes.push(0x00); // tag-head start
        bytes.extend_from_slice(&9u64.to_le_bytes()); // tag=9
                                                      // resource + sender on the uint head.
        for n in [1u64, 2] {
            bytes.push(CBE_TAG_UINT);
            bytes.extend_from_slice(&n.to_le_bytes());
        }
        // amount on the (33-byte) amount head: tag + 32 LE body.
        bytes.push(CBE_TAG_AMOUNT);
        bytes.extend_from_slice(&3u128.to_le_bytes());
        bytes.extend_from_slice(&[0u8; 16]);
        // recipient_l1: 21-byte byte string (one off).
        bytes.push(0x02);
        bytes.extend_from_slice(&21u64.to_le_bytes());
        bytes.extend_from_slice(&[0u8; 21]);
        // withdrawal_id (uint).
        bytes.push(0x00);
        bytes.extend_from_slice(&42u64.to_le_bytes());
        match decode_event(&bytes) {
            Err(DecodeError::BadByteStringLength {
                expected, actual, ..
            }) => {
                assert_eq!(expected, 20);
                assert_eq!(actual, 21);
            }
            other => panic!("expected BadByteStringLength, got {other:?}"),
        }
    }

    /// `encode_event` is deterministic (same event always
    /// produces the same bytes).
    /// Encoding a `BalanceChanged` produces the expected layout
    /// byte-for-byte.  Pins the wire format.
    /// A balance above `2^64` round-trips.  This is the value the
    /// 8-byte head truncated, and the reason the amount head exists.
    /// A value-carrying field written on the narrow uint head is
    /// rejected rather than read as its low 64 bits.
    #[test]
    fn balance_on_narrow_head_is_rejected() {
        let mut bytes = encode_event(&Event::BalanceChanged {
            resource: 1,
            actor: 2,
            old_value: Amount::from_u64(3),
            new_value: Amount::from_u64(4),
        });
        // Rewrite old_value as a 9-byte uint head, shortening the frame.
        bytes.truncate(27);
        bytes.push(CBE_TAG_UINT);
        bytes.extend_from_slice(&3u64.to_le_bytes());
        bytes.push(CBE_TAG_AMOUNT);
        bytes.extend_from_slice(&4u128.to_le_bytes());
        // The high half, so the frame is long enough for the decoder to
        // REACH the tag check.  Without it `read_amount` would run out
        // of bytes first and report `UnexpectedEnd`, and the test would
        // pass for the wrong reason.
        bytes.extend_from_slice(&[0u8; 16]);
        assert!(matches!(
            decode_event(&bytes),
            Err(DecodeError::BadHeadTag {
                expected: CBE_TAG_AMOUNT,
                ..
            })
        ));
    }

    /// Decoder rejects every invalid input without panicking.
    /// Smoke test over a few adversarial byte patterns.
    #[test]
    fn decoder_does_not_panic_on_random_input() {
        let patterns: &[&[u8]] = &[
            &[],
            &[0x00],
            &[0xFF; 100],
            &[0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF],
            &[0xFF; 1024],
        ];
        for p in patterns {
            // Either Ok or Err — never panic.
            let _ = decode_event(p);
        }
    }
}
