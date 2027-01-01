// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The frames of `docs/abi.md` §8.2.
//!
//! They run between a client and `knomosis serve`, and from the program that
//! follows L1 through `knomosis-host` to it.

use std::io::{Read, Write};
use std::net::TcpStream;
use std::time::{Duration, Instant};

/// The longest request frame the kernel reads (Lean `maxRequestBytes`).
pub const MAX_REQUEST_BYTES: usize = 512 * 1024;

/// The longest reply a client accepts: more than a full turn's blobs in hex.
pub const MAX_REPLY_BYTES: usize = 1024 * 1024;

/// The first byte of the request to run an action, whose bytes follow.
pub const SUBMIT: u8 = 0;

/// What a request came to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Status {
    /// The action is accepted and logged, or the question answered.
    Ok,
    /// The action is not admissible, or the question has no answer.
    Refused,
    /// The request, or the action in it, does not decode.
    Malformed,
    /// Not now, but later.  No action can be placed, whatever it says,
    /// because no turn is open or the open one is full, or it has to be
    /// relayed.  Or the events asked
    /// for are being worked out.
    Busy,
}

impl Status {
    /// Every status, at its byte.
    const ALL: [Self; 4] = [Self::Ok, Self::Refused, Self::Malformed, Self::Busy];
}

/// The kernel's reply: a status, and the answer or the reason.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Reply {
    /// What the request came to.
    pub status: Status,
    /// The answer, or the reason there is none.
    pub text: String,
}

/// Why there is no reply.
#[derive(Debug, thiserror::Error)]
pub enum WireError {
    /// The other end closed, or could not be reached.
    #[error(transparent)]
    Io(#[from] std::io::Error),
    /// The other end sent bytes that are not a reply.
    #[error("not a reply: {0}")]
    Protocol(&'static str),
}

/// An entry of L1's inbox in the turn it runs in.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InboxEntry {
    /// Its first slot.
    pub slot: u32,
    /// The account it acts for.
    pub account: u64,
    /// The action in its short form, or whatever else the caller queued.
    pub action: Vec<u8>,
}

/// What a blob or more has for a turn.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PostedSlots {
    /// The first slot.
    pub first: u32,
    /// The slots' field elements, as the blobs have them, from the start of
    /// the first blob on: [`SLOT_BYTES`] for each slot.
    pub elements: Vec<u8>,
}

impl PostedSlots {
    /// Append the first slot and the number of slots.
    fn write_head(&self, out: &mut Vec<u8>) {
        // A turn has 3,272 slots.
        let slots = u32::try_from(self.elements.len() / SLOT_BYTES).unwrap_or(u32::MAX);
        out.extend_from_slice(&u64::from(self.first).to_be_bytes());
        out.extend_from_slice(&slots.to_be_bytes());
    }
}

/// What fixes the price of a turn's posted slots, and who is paid for them.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PostingFees {
    /// How many slots the posting has.  Zero if there is none yet: each
    /// action then costs what it would if the posting ended with it.
    pub slots: u32,
    /// The account of whoever posts, or 0.
    pub poster: u64,
    /// The gas that recording it took on L1.  As long as there is no posting,
    /// what earlier ones took stands in for it.
    pub gas: u64,
    /// The base fee of the posting's block, in wei.  As long as there is no
    /// posting, that of the block that opened the turn stands in for it.
    pub base_fee: u64,
    /// The same for blob gas.
    pub blob_base_fee: u64,
}

impl PostingFees {
    /// What an action costs its signer in a posting of nothing else, to the
    /// unit for one of one slot: 1.1 times the posting's own cost, in units of
    /// a gwei.  The ledger's price is Lean's `PostingCost.rates`; this is for
    /// advice to those who sign.
    #[must_use]
    pub fn alone(&self) -> u64 {
        // And of a blob.
        let cost = u128::from(self.gas) * u128::from(self.base_fee)
            + 131_072 * u128::from(self.blob_base_fee);
        u64::try_from((11 * cost).div_ceil(10_000_000_000).max(1)).unwrap_or(u64::MAX)
    }
}

/// The bytes of a slot's four field elements.
pub const SLOT_BYTES: usize = 4 * 32;

/// Users' signed actions that somebody relayed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelayedSlots {
    /// The slots they fill, and what those hold.
    pub posted: PostedSlots,
    /// What fixes their price, but for the fee, and who is paid for them.
    pub fees: PostingFees,
    /// What the inbox took for their place, in wei.
    pub place_fee: u128,
}

/// What L1 has of a turn, for the log to follow.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FollowRequest {
    /// The turn.
    pub turn: u64,
    /// The first slot this says nothing about.
    pub stop: u32,
    /// How many seconds more actions may be submitted behind it.
    pub lease: u32,
    /// What the posted slots cost.
    pub fees: PostingFees,
    /// What L1 drew for the turn's period and those before it that a ballot
    /// may name: each period with the lowest 8 bytes of its draw.
    pub draws: Vec<(u64, u64)>,
    /// The queue's entries and the deposits, in the order of their slots.
    pub entries: Vec<InboxEntry>,
    /// The batches relayed behind them, in the same order.
    pub relayed: Vec<RelayedSlots>,
    /// What was posted behind them.
    pub posted: Option<PostedSlots>,
}

impl FollowRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 2;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        self.frame(Self::KIND, self.lease)
    }

    /// The turn behind a kind, with a number where the lease goes.
    fn frame(&self, kind: u8, number: u32) -> Vec<u8> {
        let mut out = vec![kind];
        out.extend_from_slice(&self.turn.to_be_bytes());
        out.extend_from_slice(&self.stop.to_be_bytes());
        out.extend_from_slice(&number.to_be_bytes());
        out.extend_from_slice(&self.fees.slots.to_be_bytes());
        for number in [
            self.fees.poster,
            self.fees.gas,
            self.fees.base_fee,
            self.fees.blob_base_fee,
        ] {
            out.extend_from_slice(&number.to_be_bytes());
        }
        // The kernel refuses more than 32.
        let count = u32::try_from(self.draws.len()).unwrap_or(u32::MAX);
        out.extend_from_slice(&count.to_be_bytes());
        for (period, random) in &self.draws {
            out.extend_from_slice(&period.to_be_bytes());
            out.extend_from_slice(&random.to_be_bytes());
        }
        for entry in &self.entries {
            // An action L1 takes is at most 17 slots long.
            let length = u32::try_from(entry.action.len()).unwrap_or(u32::MAX);
            out.push(1);
            out.extend_from_slice(&u64::from(entry.slot).to_be_bytes());
            out.extend_from_slice(&entry.account.to_be_bytes());
            out.extend_from_slice(&length.to_be_bytes());
            out.extend_from_slice(&entry.action);
        }
        for RelayedSlots {
            posted,
            fees,
            place_fee,
        } in &self.relayed
        {
            out.push(2);
            posted.write_head(&mut out);
            for number in [fees.poster, fees.gas, fees.base_fee, fees.blob_base_fee] {
                out.extend_from_slice(&number.to_be_bytes());
            }
            out.extend_from_slice(&place_fee.to_be_bytes());
            out.extend_from_slice(&posted.elements);
        }
        if let Some(posted) = &self.posted {
            out.push(0);
            posted.write_head(&mut out);
            out.extend_from_slice(&posted.elements);
        }
        out
    }
}

/// The word that L1 has finalised what it has of every turn before this one,
/// so that the log never drops an entry of them again.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SettleRequest {
    /// The first turn that may still change.  Turn 0 only asks where the log
    /// stands.
    pub turn: u64,
}

impl SettleRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 4;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.turn.to_be_bytes());
        out
    }
}

/// The word that L1 has settled the claims of the first `periods` periods, so
/// that nobody will send a [`StepsRequest`] about them.  The kernel then drops
/// the states that it kept for that, and answers a [`WithdrawalRequest`] from
/// the state after them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ConfirmedRequest {
    /// How many periods have settled claims.
    pub periods: u64,
}

impl ConfirmedRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 13;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.periods.to_be_bytes());
        out
    }
}

/// The kind of request that asks whether the action behind it would run now.  The
/// text of an [`Status::Ok`] is its conditions as JSON.
pub const OUTLOOK: u8 = 17;

/// The question which call has L1 pay a withdrawal.  The text of an
/// [`Status::Ok`] is the call in hex; the question is refused while no settled
/// period has the withdrawal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WithdrawalRequest {
    /// The withdrawal's number.
    pub id: u64,
}

impl WithdrawalRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 14;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.id.to_be_bytes());
        out
    }
}

/// The question which withdrawals L1 cannot take back any more, from the one
/// with the number `first` on.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MadeRequest {
    /// The first withdrawal's number.
    pub first: u64,
}

/// A withdrawal as `KnomosisBridge` takes it: six words of its ABI.
pub type WithdrawalWords = [u8; 192];

impl MadeRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 15;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.first.to_be_bytes());
        out
    }

    /// Read the text of an [`Status::Ok`] reply: the next withdrawals, one
    /// number after the other.  There may be more unless it has none.
    ///
    /// # Errors
    ///
    /// The text is something else.
    pub fn read_answer(text: &str) -> Result<Vec<WithdrawalWords>, WireError> {
        let bytes = hex::decode(text).map_err(|_| WireError::Protocol("not hex"))?;
        bytes
            .chunks(size_of::<WithdrawalWords>())
            .map(TryInto::try_into)
            .collect::<Result<_, _>>()
            .map_err(|_| WireError::Protocol("not withdrawals"))
    }
}

/// The question what a closed chain owes an account and its owner.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwedRequest {
    /// The account, or 0 for none.
    pub account: u64,
    /// How many payments to leave out, because an earlier answer had them.
    pub skipped: u64,
    /// The address that has it.  For a room's account it says nothing.
    pub owner: [u8; 20],
    /// The deposits the inbox has for the account, in turns that are not
    /// settled: the turn, the slot there and the action.
    pub deposits: Vec<(u64, u32, Vec<u8>)>,
}

/// A payment that somebody can have of `KnomosisBridge`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Payment {
    /// What it is for: a balance, the budget, an order, a deal or a deposit.
    pub what: String,
    /// The resource.
    pub resource: u64,
    /// The amount, in decimal digits.
    pub amount: String,
    /// The call that has it paid.
    pub call: Vec<u8>,
}

impl OwedRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 16;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.account.to_be_bytes());
        out.extend_from_slice(&self.skipped.to_be_bytes());
        out.extend_from_slice(&self.owner);
        for (turn, first, action) in &self.deposits {
            out.extend_from_slice(&turn.to_be_bytes());
            out.extend_from_slice(&u64::from(*first).to_be_bytes());
            write_action(&mut out, action);
        }
        out
    }

    /// Read the text of an [`Status::Ok`] reply: the root of the last settled
    /// state, and the next payments that it owes.  There may be more unless it
    /// has none.
    ///
    /// # Errors
    ///
    /// The text is something else.
    pub fn read_answer(text: &str) -> Result<([u8; 32], Vec<Payment>), WireError> {
        let read = || {
            let mut lines = text.split('\n');
            let root = hex::decode(lines.next()?).ok()?.try_into().ok()?;
            let payments = lines.map(|line| {
                let mut words = line.split(' ');
                let payment = Payment {
                    what: words.next()?.to_owned(),
                    resource: words.next()?.parse().ok()?,
                    amount: words.next()?.to_owned(),
                    call: hex::decode(words.next()?).ok()?,
                };
                let is_number = payment.amount.bytes().all(|byte| byte.is_ascii_digit());
                (is_number && words.next().is_none()).then_some(payment)
            });
            Some((root, payments.collect::<Option<_>>()?))
        };
        read().ok_or(WireError::Protocol("not what is owed"))
    }
}

/// The question what the holder of a turn posts.  The answer's text is the
/// slots' field elements, in hex, to the end of the last action.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PostingRequest {
    /// The turn.
    pub turn: u64,
    /// The holder's first slot: the one after the entries of the inbox.
    pub first: u32,
    /// How many slots of the posting to leave out.
    pub used: u32,
}

impl PostingRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 3;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.turn.to_be_bytes());
        out.extend_from_slice(&self.first.to_be_bytes());
        out.extend_from_slice(&self.used.to_be_bytes());
        out
    }
}

/// The question which of some signed actions would run in a batch relayed
/// now, at the price they would have together.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelayRequest<'a> {
    /// The turn that the batch would run in.
    pub turn: u64,
    /// How many turns it waits for room.
    pub waits: u64,
    /// What fixes its price but for the place, and who is paid.
    pub fees: PostingFees,
    /// The actions, CBE-encoded.
    pub actions: Vec<&'a [u8]>,
}

impl RelayRequest<'_> {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 9;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        for number in [
            self.turn,
            self.waits,
            self.fees.poster,
            self.fees.gas,
            self.fees.base_fee,
            self.fees.blob_base_fee,
        ] {
            out.extend_from_slice(&number.to_be_bytes());
        }
        for action in &self.actions {
            write_action(&mut out, action);
        }
        out
    }
}

/// The kernel's answer to a [`RelayRequest`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Relayable {
    /// Which of the actions, in ascending order.
    pub chosen: Vec<usize>,
    /// The batch: their slots' field elements.
    pub elements: Vec<u8>,
}

impl Relayable {
    /// Read the text of an [`Status::Ok`] reply.
    ///
    /// # Errors
    ///
    /// The text is something else.
    pub fn parse(text: &str) -> Result<Self, WireError> {
        let read = || {
            let mut words: Vec<&str> = text.split(' ').collect();
            let elements = hex::decode(words.pop()?).ok()?;
            let chosen = words.iter().map(|n| n.parse().ok());
            Some(Self {
                chosen: chosen.collect::<Option<_>>()?,
                elements,
            })
        };
        read().ok_or(WireError::Protocol("not a batch"))
    }
}

/// A state root as a claim on L1 has it.
pub type ClaimedRoot = [u8; 32];

/// The question which roots a true claim has for a turn that the log has
/// followed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RootsRequest {
    /// The turn.
    pub turn: u64,
}

impl RootsRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 11;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.turn.to_be_bytes());
        out
    }

    /// Read the text of an [`Status::Ok`] reply: the root before the turn and
    /// the ones after each of its segments.
    ///
    /// # Errors
    ///
    /// The text is something else.
    pub fn read_answer(text: &str) -> Result<Vec<ClaimedRoot>, WireError> {
        text.split(' ')
            .map(|root| hex::decode(root).ok()?.try_into().ok())
            .collect::<Option<_>>()
            .ok_or(WireError::Protocol("not a turn's roots"))
    }
}

/// The question what the refuter on L1 asks to see of the state for a segment
/// of a turn that the log has followed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StepsRequest<'a> {
    /// The segment's number in the turn.
    pub segment: u32,
    /// The whole turn.  Its lease says nothing here.
    pub turn: &'a FollowRequest,
}

impl StepsRequest<'_> {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 12;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        self.turn.frame(Self::KIND, self.segment)
    }
}

/// The kernel's answer to a [`StepsRequest`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SegmentSteps {
    /// The deployment's policy table, encoded.
    pub policy_table: Vec<u8>,
    /// For each action that a dispute can settle its slot of the turn, and
    /// its cells with their proof as an ABI-encoded `KnomosisRefuter.Step`.
    pub steps: Vec<(u32, Vec<u8>)>,
}

impl SegmentSteps {
    /// Read the text of an [`Status::Ok`] reply.
    ///
    /// # Errors
    ///
    /// The text is something else.
    pub fn parse(text: &str) -> Result<Self, WireError> {
        let step = |line: &str| {
            let (slot, step) = line.split_once(' ')?;
            Some((slot.parse().ok()?, hex::decode(step).ok()?))
        };
        let read = || {
            let mut lines = text.split('\n');
            Some(Self {
                policy_table: hex::decode(lines.next()?).ok()?,
                steps: lines.map(step).collect::<Option<_>>()?,
            })
        };
        read().ok_or(WireError::Protocol("not a segment's steps"))
    }
}

/// Append an action behind its length.
pub(crate) fn write_action(out: &mut Vec<u8>, action: &[u8]) {
    // At most as long as a request.
    let length = u32::try_from(action.len()).unwrap_or(u32::MAX);
    out.extend_from_slice(&length.to_be_bytes());
    out.extend_from_slice(action);
}

/// A point of the log: how many entries come before it, and the hash of the
/// last of them, which stands for all of them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LogPoint {
    /// How many entries come before it.
    pub count: u64,
    /// The hash of the last of them; zero if there is none.
    pub hash: [u8; 32],
}

/// The question what events the next entries of the log have.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EventsRequest {
    /// From the first entry at this position or a later one on, or from the
    /// first that is not final if that comes before.
    Start(u64),
    /// Behind this point, if the log still has it.  If not, from the first
    /// entry that is not final.
    Behind(LogPoint),
}

impl EventsRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 5;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        match self {
            Self::Start(position) => out.extend_from_slice(&position.to_be_bytes()),
            Self::Behind(point) => {
                out.extend_from_slice(&point.count.to_be_bytes());
                out.extend_from_slice(&point.hash);
            }
        }
        out
    }
}

/// A log entry's events, and the cells it changed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoggedEvents {
    /// The entry's position on L1's list.
    pub position: u64,
    /// The entry's hash.
    pub hash: [u8; 32],
    /// The CBE bytes of its events.
    pub events: Vec<Vec<u8>>,
    /// The cells of the ledger's state that it changed, each its key (Lean
    /// `cellKeyPreimage`) and its new value.
    pub cells: Vec<Vec<u8>>,
}

/// The kernel's answer to an [`EventsRequest`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Events {
    /// The point before the entries: the one asked for, unless the log has
    /// other entries before it now.
    pub behind: LogPoint,
    /// Every entry before this position is final.
    pub settled: u64,
    /// The next entries, at most [`MAX_EVENT_ENTRIES`] of them.
    pub entries: Vec<LoggedEvents>,
}

/// The most entries that one [`Events`] has (Lean `eventEntries`).  With
/// fewer it has all there are.
pub const MAX_EVENT_ENTRIES: usize = 64;

impl Events {
    /// The point behind the entries.
    #[must_use]
    pub fn end(&self) -> LogPoint {
        self.entries.last().map_or(self.behind, |last| LogPoint {
            count: self.behind.count + self.entries.len() as u64,
            hash: last.hash,
        })
    }

    /// Read the text of an [`Status::Ok`] reply.
    ///
    /// # Errors
    ///
    /// The text is something else.
    pub fn parse(text: &str) -> Result<Self, WireError> {
        Self::read(text).ok_or(WireError::Protocol("not a list of events"))
    }

    fn read(text: &str) -> Option<Self> {
        let hash = |text: &str| hex::decode(text).ok()?.try_into().ok();
        let mut lines = text.split('\n').map(|line| line.split(' '));
        let mut words = lines.next()?;
        let count = words.next()?.parse().ok()?;
        let settled = words.next()?.parse().ok()?;
        let behind = LogPoint {
            count,
            hash: hash(words.next()?)?,
        };
        let list = |text: &str| -> Option<Vec<Vec<u8>>> {
            let items = text.split(',').filter(|_| !text.is_empty());
            items.map(|item| hex::decode(item).ok()).collect()
        };
        let entry = |mut words: std::str::Split<'_, char>| {
            Some(LoggedEvents {
                position: words.next()?.parse().ok()?,
                hash: hash(words.next()?)?,
                events: list(words.next()?)?,
                cells: list(words.next()?)?,
            })
        };
        Some(Self {
            behind,
            settled,
            entries: lines.map(entry).collect::<Option<_>>()?,
        })
    }
}

/// The kernel's answer to a [`FollowRequest`], a [`SettleRequest`] or a
/// [`ConfirmedRequest`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Followed {
    /// The turn the kernel wants next.  It is earlier than the one after
    /// the turn sent if the log does not reach that far.
    pub next: u64,
    /// The first turn that is not settled.  Following an earlier one does
    /// nothing.
    pub settled: u64,
    /// How many entries the log has.
    pub entries: u64,
}

impl Followed {
    /// Read the text of an [`Status::Ok`] reply.
    ///
    /// # Errors
    ///
    /// The text is not three numbers.
    pub fn parse(text: &str) -> Result<Self, WireError> {
        let numbers: Option<Vec<u64>> = text.split(' ').map(|n| n.parse().ok()).collect();
        let Some(&[next, settled, entries]) = numbers.as_deref() else {
            return Err(WireError::Protocol("not two turns and a count"));
        };
        Ok(Self {
            next,
            settled,
            entries,
        })
    }
}

/// Write a frame.
fn write_frame(to: &mut impl Write, parts: &[&[u8]]) -> std::io::Result<()> {
    let length: usize = parts.iter().map(|part| part.len()).sum();
    let length = u32::try_from(length)
        .map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "frame too long"))?;
    let mut frame = length.to_be_bytes().to_vec();
    for part in parts {
        frame.extend_from_slice(part);
    }
    to.write_all(&frame)?;
    to.flush()
}

/// Send a request.
///
/// # Errors
///
/// The other end is gone.
pub fn write_request(to: &mut impl Write, payload: &[u8]) -> std::io::Result<()> {
    write_frame(to, &[payload])
}

/// Send a reply.
///
/// # Errors
///
/// The other end is gone.
pub fn write_reply(to: &mut impl Write, reply: &Reply) -> std::io::Result<()> {
    // The bytes are the positions in `ALL`, which the test pins.
    write_frame(to, &[&[reply.status as u8], reply.text.as_bytes()])
}

/// Read a frame's length.
fn read_length(from: &mut impl Read) -> std::io::Result<usize> {
    let mut length = [0; 4];
    from.read_exact(&mut length)?;
    Ok(u32::from_be_bytes(length) as usize)
}

/// A connection to another machine for one message, which has to be over by a
/// deadline.  A socket's own timeouts begin anew with every byte, so whoever
/// sends or takes one at a time could go on for ever.
#[derive(Debug)]
pub struct Until<'a> {
    stream: &'a TcpStream,
    deadline: Instant,
}

impl<'a> Until<'a> {
    /// The connection, for as long as `time`.
    #[must_use]
    pub fn new(stream: &'a TcpStream, time: Duration) -> Self {
        Self {
            stream,
            deadline: Instant::now() + time,
        }
    }

    fn left(&self) -> std::io::Result<Option<Duration>> {
        let left = self.deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(std::io::ErrorKind::TimedOut.into());
        }
        Ok(Some(left))
    }
}

impl Read for Until<'_> {
    fn read(&mut self, bytes: &mut [u8]) -> std::io::Result<usize> {
        self.stream.set_read_timeout(self.left()?)?;
        self.stream.read(bytes)
    }
}

impl Write for Until<'_> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.stream.set_write_timeout(self.left()?)?;
        self.stream.write(bytes)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.stream.flush()
    }
}

/// Read a request's payload.
///
/// # Errors
///
/// The other end is gone, or claims a frame longer than `limit`.
pub fn read_request(from: &mut impl Read, limit: usize) -> std::io::Result<Vec<u8>> {
    let length = read_length(from)?;
    if length > limit {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "request too long",
        ));
    }
    let mut payload = vec![0; length];
    from.read_exact(&mut payload)?;
    Ok(payload)
}

/// Read a reply whose body may be anything.
pub(crate) fn read_reply_bytes(from: &mut impl Read) -> Result<(Status, Vec<u8>), WireError> {
    let length = read_length(from)?;
    if length == 0 || length > MAX_REPLY_BYTES {
        return Err(WireError::Protocol("impossible length"));
    }
    let mut body = vec![0; length];
    from.read_exact(&mut body)?;
    let status = *Status::ALL
        .get(usize::from(body.remove(0)))
        .ok_or(WireError::Protocol("unknown status"))?;
    Ok((status, body))
}

/// Read a reply.
///
/// # Errors
///
/// See [`WireError`].
pub fn read_reply(from: &mut impl Read) -> Result<Reply, WireError> {
    let (status, body) = read_reply_bytes(from)?;
    let text = String::from_utf8(body).map_err(|_| WireError::Protocol("not UTF-8"))?;
    Ok(Reply { status, text })
}

#[cfg(test)]
mod tests {
    use super::{
        read_reply, read_request, write_reply, write_request, ConfirmedRequest, Events,
        EventsRequest, FollowRequest, Followed, LogPoint, LoggedEvents, MadeRequest, OwedRequest,
        Payment, PostingRequest, RelayRequest, Reply, RootsRequest, SegmentSteps, SettleRequest,
        Status, StepsRequest, Until, WireError, WithdrawalRequest, MAX_REQUEST_BYTES, SUBMIT,
    };
    use crate::peers::{HolderRequest, PromisesRequest, PublishRequest, WaitingRequest};
    use std::io::{Read, Write};
    use std::net::TcpStream;
    use std::time::{Duration, Instant};

    /// The example of `docs/planning/slot_price_design.md` §3, a blob at a
    /// gwei, a fraction of a unit, and the least there is.
    #[test]
    fn what_an_action_alone_costs() {
        let alone = |base_fee, blob_base_fee| {
            super::PostingFees {
                gas: 80_000,
                base_fee,
                blob_base_fee,
                ..super::PostingFees::default()
            }
            .alone()
        };
        assert_eq!(alone(1_000_000_000, 0), 88_000);
        assert_eq!(alone(0, 1_000_000_000), 144_180);
        assert_eq!(alone(0, 0), 1);
    }

    /// What is written is read back, and each status has the byte of
    /// `docs/abi.md` §8.2.
    #[test]
    fn frames_read_back() {
        for (byte, status) in (0..).zip(Status::ALL) {
            let reply = Reply {
                status,
                text: "why".to_owned(),
            };
            let mut frame = Vec::new();
            write_reply(&mut frame, &reply).unwrap();
            assert_eq!(frame, [0, 0, 0, 4, byte, b'w', b'h', b'y']);
            assert_eq!(read_reply(&mut &frame[..]).unwrap(), reply);
        }
        let mut frame = Vec::new();
        write_request(&mut frame, b"abc").unwrap();
        assert_eq!(
            read_request(&mut &frame[..], MAX_REQUEST_BYTES).unwrap(),
            b"abc"
        );
    }

    /// A length no frame has, and a status there is not, are refused before
    /// anything is read for them.
    #[test]
    fn impossible_frames_are_refused() {
        let too_long = u32::try_from(MAX_REQUEST_BYTES + 1).unwrap().to_be_bytes();
        assert!(read_request(&mut &too_long[..], MAX_REQUEST_BYTES).is_err());
        for frame in [&[0, 0, 0, 0][..], &[1, 0, 0, 0], &[0, 0, 0, 1, 4]] {
            assert!(matches!(
                read_reply(&mut &frame[..]),
                Err(WireError::Protocol(_))
            ));
        }
    }

    /// The answer is three numbers and nothing else.
    #[test]
    fn followed_reads_three_numbers() {
        let followed = Followed::parse("7 4 1200").unwrap();
        assert_eq!(
            (followed.next, followed.settled, followed.entries),
            (7, 4, 1200)
        );
        for text in ["", "7", "7 4", "7 4 x", "7 4 1 2"] {
            assert!(Followed::parse(text).is_err(), "{text}");
        }
    }

    /// A list of events reads back whole or not at all.
    #[test]
    fn events_read_by_line() {
        let (zero, one) = ("00".repeat(32), "01".repeat(32));
        let empty = Events::parse(&format!("3 3272 {zero}")).unwrap();
        assert_eq!(
            (empty.behind.count, empty.settled, empty.entries.len()),
            (3, 3272, 0)
        );
        assert_eq!(empty.end(), empty.behind);
        let two = Events::parse(&format!("3 0 {zero}\n7 {one} 0a,0b0c 0d\n9 {zero}  ")).unwrap();
        let first = LoggedEvents {
            position: 7,
            hash: [1; 32],
            events: vec![vec![10], vec![11, 12]],
            cells: vec![vec![13]],
        };
        assert_eq!(two.entries[0], first);
        assert!(two.entries[1].events.is_empty() && two.entries[1].cells.is_empty());
        assert_eq!(
            two.end(),
            LogPoint {
                count: 5,
                hash: [0; 32]
            }
        );
        for text in [
            String::new(),
            "3 0".to_owned(),
            "3 0 00".to_owned(),
            format!("3 0 {zero}\n"),
            format!("3 0 {zero}\n7 {one}"),
            format!("3 0 {zero}\n7 {one} 0a"),
            format!("3 0 {zero}\n7 {one} 0a 0"),
        ] {
            assert!(Events::parse(&text).is_err(), "{text}");
        }
    }

    /// A deadline is for the whole message, however slowly its bytes come.
    #[test]
    fn a_trickle_ends_at_the_deadline() {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        let slow = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            while stream.write_all(&[0]).is_ok() {
                std::thread::sleep(Duration::from_millis(10));
            }
        });
        let stream = TcpStream::connect(address).unwrap();
        let begun = Instant::now();
        let mut message = [0; 4096];
        let mut until = Until::new(&stream, Duration::from_millis(200));
        assert!(until.read_exact(&mut message).is_err());
        assert!(until.write(&[0]).is_err());
        assert!(begun.elapsed() < Duration::from_secs(5));
        drop(stream);
        slow.join().unwrap();
    }

    /// The host's `--l1-socket` takes the kernel's requests and its own.
    #[test]
    fn every_request_has_its_own_number() {
        let kinds = [
            SUBMIT,
            FollowRequest::KIND,
            PostingRequest::KIND,
            SettleRequest::KIND,
            EventsRequest::KIND,
            PromisesRequest::KIND,
            PublishRequest::KIND,
            HolderRequest::KIND,
            RelayRequest::KIND,
            WaitingRequest::KIND,
            RootsRequest::KIND,
            StepsRequest::KIND,
            ConfirmedRequest::KIND,
            WithdrawalRequest::KIND,
            MadeRequest::KIND,
            OwedRequest::KIND,
        ];
        assert_eq!(
            kinds,
            [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
        );
    }

    #[test]
    fn what_is_owed() {
        let request = OwedRequest {
            account: 258,
            skipped: 5,
            owner: [7; 20],
            deposits: vec![(3, 4, vec![13, 0])],
        };
        let mut payload = vec![16, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 5];
        payload.extend([7; 20]);
        payload.extend([0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 4]);
        payload.extend([0, 0, 0, 2, 13, 0]);
        assert_eq!(request.payload(), payload);

        let root = "01".repeat(32);
        let read = |text: &str| OwedRequest::read_answer(text);
        assert_eq!(read(&root).unwrap(), ([1; 32], vec![]));
        let payment = Payment {
            what: "balance".into(),
            resource: 1,
            amount: "25".into(),
            call: vec![10, 11],
        };
        let one = read(&format!("{root}\nbalance 1 25 0a0b")).unwrap();
        assert_eq!(one, ([1; 32], vec![payment]));
        for line in [
            "",
            "balance 1 25",
            "balance 1 x 0a",
            "balance 1 2 0a b",
            "a 1 2 0",
        ] {
            assert!(read(&format!("{root}\n{line}")).is_err(), "{line}");
        }
        assert!(read("01").is_err());
    }

    /// A question about a segment is the turn's list under another kind, with
    /// the segment where the lease was.
    #[test]
    fn a_segment_goes_with_its_turn() {
        let mut turn = FollowRequest {
            turn: 7,
            stop: 3272,
            lease: 60,
            fees: super::PostingFees::default(),
            draws: vec![(1, 5)],
            entries: Vec::new(),
            relayed: Vec::new(),
            posted: None,
        };
        let asked = StepsRequest {
            segment: 3,
            turn: &turn,
        };
        let asked = asked.payload();
        turn.lease = 3;
        let same = turn.payload();
        assert_eq!((asked[0], same[0]), (12, 2));
        assert_eq!(asked[1..], same[1..]);
    }

    /// The answers about a turn read back whole or not at all.
    #[test]
    fn a_turn_is_judged_by_line() {
        assert_eq!(
            RootsRequest { turn: 258 }.payload(),
            [11, 0, 0, 0, 0, 0, 0, 1, 2]
        );
        assert_eq!(
            ConfirmedRequest { periods: 258 }.payload(),
            [13, 0, 0, 0, 0, 0, 0, 1, 2]
        );
        assert_eq!(
            WithdrawalRequest { id: 258 }.payload(),
            [14, 0, 0, 0, 0, 0, 0, 1, 2]
        );
        let (zero, one) = ("00".repeat(32), "01".repeat(32));
        let roots = RootsRequest::read_answer(&format!("{zero} {one}"));
        assert_eq!(roots.unwrap(), [[0; 32], [1; 32]]);
        for text in ["", "00", &format!("{zero} "), &format!("{zero}\n{one}")] {
            assert!(RootsRequest::read_answer(text).is_err(), "{text}");
        }

        let none = SegmentSteps::parse("0102").unwrap();
        assert_eq!((none.policy_table, none.steps), (vec![1, 2], vec![]));
        let two = SegmentSteps::parse("0102\n8 0a\n11 0b0c").unwrap();
        assert_eq!(two.steps, [(8, vec![10]), (11, vec![11, 12])]);
        for text in ["0", "0102\n", "0102\n8", "0102\n8 0", "0102\nx 0a"] {
            assert!(SegmentSteps::parse(text).is_err(), "{text}");
        }
    }
}
