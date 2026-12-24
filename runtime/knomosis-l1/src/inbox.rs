// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What `KnomosisInbox` has logged for a turn.
//!
//! `tests/inbox_log.rs` holds [`Entry::decode`] and [`follow_request`] to
//! the logs and requests Lean writes; the contract is held to the same logs.

use std::sync::LazyLock;

use knomosis_kernel_process::wire::{FollowRequest, InboxEntry};
use serde_json::json;
use sha3::{Digest, Keccak256};

use crate::rpc::{bytes, quantity, shown, L1Error, Rpc};

/// L1 blocks in a turn (`ClaimClock.TURN_BLOCKS`).
pub const TURN_BLOCKS: u64 = 30;

/// L1 blocks an entry waits at least for its turn to open
/// (`KnomosisInbox.DELAY_BLOCKS`).
pub const DELAY_BLOCKS: u64 = 64;

/// How many turns ahead an entry can be placed
/// (`KnomosisInbox.HORIZON_TURNS`).
pub const HORIZON_TURNS: u64 = 60;

/// Slots in a segment: the queue's part of a turn and the deposits' part
/// each end at a multiple of it (`ClaimClock.SEGMENT_SLOTS`).
const SEGMENT_SLOTS: u32 = 8;

/// Turns in a period, which L1's randomness is drawn for
/// (`ClaimClock.PERIOD_TURNS`).
pub const PERIOD_TURNS: u64 = 60;

/// A 32-byte word of a log.
pub type Word = [u8; 32];

/// An address on L1.
pub type Address = [u8; 20];

fn keccak(text: &str) -> Word {
    Keccak256::digest(text.as_bytes()).into()
}

/// A number as a word.
#[must_use]
pub fn word(n: u64) -> Word {
    let mut word = [0; 32];
    word[24..].copy_from_slice(&n.to_be_bytes());
    word
}

/// The data that calls a function: `signature` names it with its types.
#[must_use]
pub fn call_data(signature: &str, arguments: &[Word]) -> Vec<u8> {
    let mut data = keccak(signature)[..4].to_vec();
    data.extend(arguments.concat());
    data
}

/// The first topics of the logs that carry an entry: the queue's and the
/// deposits'.
pub static TOPICS: LazyLock<[Word; 2]> = LazyLock::new(|| {
    ["Queued", "Deposited"].map(|event| {
        keccak(&format!(
            "{event}(uint256,uint64,(uint256,uint256,uint256,uint64,bytes32),bytes)"
        ))
    })
});

/// An entry as L1 logs it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Entry {
    /// Whether it is the bridge's record of a deposit.
    pub is_deposit: bool,
    /// The turn it runs in.
    pub turn: u64,
    /// Its first slot, counted from the start of the queue's part or the
    /// deposits'.
    pub first: u32,
    /// How many slots it takes.
    pub slots: u32,
    /// The account it acts for.
    pub account: u64,
    /// The action's bytes.
    pub action: Vec<u8>,
}

/// A number that has to fit.
fn number<T: TryFrom<u64>>(word: &[u8]) -> Option<T> {
    let (high, low) = word.split_at_checked(24)?;
    if high.iter().any(|byte| *byte != 0) {
        return None;
    }
    T::try_from(u64::from_be_bytes(low.try_into().ok()?)).ok()
}

impl Entry {
    /// Read an entry from a log's topics and data.
    #[must_use]
    pub fn decode(topics: &[Word], data: &[u8]) -> Option<Self> {
        let [event, turn, _] = topics else {
            return None;
        };
        let word = |i: usize| data.get(32 * i..32 * i + 32);
        let entry = Self {
            is_deposit: TOPICS.iter().position(|topic| topic == event)? == 1,
            turn: number(word(0)?)?,
            first: number(word(1)?)?,
            slots: number(word(2)?)?,
            account: number(word(3)?)?,
            action: {
                let length = usize::try_from(number::<u32>(word(6)?)?).ok()?;
                data.get(7 * 32..)?.get(..length)?.to_vec()
            },
        };
        // The offset of the bytes behind the entry's five words and itself.
        (number::<u64>(word(5)?)? == 6 * 32 && number(turn) == Some(entry.turn)).then_some(entry)
    }
}

/// Where the entries of one part of a turn begin, from `start` on, and where
/// the part ends.  L1 places each right behind the one before it, so a gap
/// means that a log is missing.
fn place(
    mut entries: Vec<Entry>,
    start: u32,
    placed: &mut Vec<InboxEntry>,
) -> Result<u32, L1Error> {
    entries.sort_by_key(|entry| entry.first);
    let mut used = 0u32;
    for entry in entries {
        if entry.first != used {
            return Err(L1Error::Answer("every entry of the turn"));
        }
        placed.push(InboxEntry {
            slot: start + used,
            account: entry.account,
            action: entry.action,
        });
        used = used.saturating_add(entry.slots);
    }
    used.checked_next_multiple_of(SEGMENT_SLOTS)
        .and_then(|used| start.checked_add(used))
        .ok_or(L1Error::Answer("a turn's entries"))
}

/// The request that has the ledger follow `turn`, whose entries are these:
/// the queue's come first, then the deposits.
///
/// # Errors
///
/// An entry is missing or of another turn.
pub fn follow_request(
    turn: u64,
    lease: u32,
    entries: Vec<Entry>,
) -> Result<FollowRequest, L1Error> {
    if entries.iter().any(|entry| entry.turn != turn) {
        return Err(L1Error::Answer("the turn's entries"));
    }
    let (deposits, queue): (Vec<_>, Vec<_>) =
        entries.into_iter().partition(|entry| entry.is_deposit);
    let mut placed = Vec::new();
    let queue_end = place(queue, 0, &mut placed)?;
    let stop = place(deposits, queue_end, &mut placed)?;
    Ok(FollowRequest {
        turn,
        stop,
        lease,
        entries: placed,
    })
}

/// The contract, as a node shows it.
#[derive(Clone, Debug)]
pub struct Inbox {
    pub(crate) rpc: Rpc,
    pub(crate) address: Address,
    /// The contract that says who holds a turn.
    seats: Address,
    /// The block that turn 0 opens in.
    start: u64,
}

/// What a view of a contract answers.
fn view(rpc: &Rpc, to: &Address, signature: &str, arguments: &[Word]) -> Result<Word, L1Error> {
    let call = json!({"to": shown(to), "data": shown(&call_data(signature, arguments))});
    bytes(&rpc.call("eth_call", &json!([call, "latest"]))?)
        .and_then(|answer| answer.try_into().ok())
        .ok_or(L1Error::Answer("a contract's"))
}

/// The address in a word.
fn address(word: Word) -> Option<Address> {
    let (high, low) = word.split_at(12);
    high.iter()
        .all(|byte| *byte == 0)
        .then(|| low.try_into().ok())?
}

impl Inbox {
    /// The inbox at `address`.
    ///
    /// # Errors
    ///
    /// The node does not answer, or there is no inbox there.
    pub fn open(rpc: Rpc, inbox: Address) -> Result<Self, L1Error> {
        let start = number(&view(&rpc, &inbox, "START()", &[])?)
            .ok_or(L1Error::Answer("an inbox's first block"))?;
        let seats = address(view(&rpc, &inbox, "SEATS()", &[])?)
            .ok_or(L1Error::Answer("an inbox's seats"))?;
        Ok(Self {
            rpc,
            address: inbox,
            seats,
            start,
        })
    }

    /// The node's newest block, counted from the opening of turn 0.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn head(&self) -> Result<u64, L1Error> {
        let head = quantity(&self.rpc.call("eth_blockNumber", &json!([]))?)
            .ok_or(L1Error::Answer("a block number"))?;
        Ok(head.saturating_sub(self.start))
    }

    /// The randomness of a period, which is zero as long as nobody has drawn
    /// it.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn draw(&self, period: u64) -> Result<Word, L1Error> {
        view(&self.rpc, &self.address, "drawOf(uint256)", &[word(period)])
    }

    /// Who may post in a turn, or the address 0.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn holder(&self, turn: u64) -> Result<Address, L1Error> {
        let draw = self.draw(turn / PERIOD_TURNS)?;
        let holder = view(
            &self.rpc,
            &self.seats,
            "holder(uint256,uint256)",
            &[word(turn), draw],
        )?;
        address(holder).ok_or(L1Error::Answer("a turn's holder"))
    }

    /// How many slots a turn has: its entries', and its holder's once those
    /// are posted.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn slots(&self, turn: u64) -> Result<u64, L1Error> {
        number(&view(
            &self.rpc,
            &self.address,
            "slots(uint256)",
            &[word(turn)],
        )?)
        .ok_or(L1Error::Answer("a turn's slots"))
    }

    /// The entries of `turn`, which has opened.
    ///
    /// # Errors
    ///
    /// The node does not answer, or not with an inbox's logs.
    pub fn entries(&self, turn: u64) -> Result<Vec<Entry>, L1Error> {
        // The blocks that can place an entry in the turn.
        let Some(last) = (turn * TURN_BLOCKS).checked_sub(DELAY_BLOCKS) else {
            return Ok(Vec::new());
        };
        let first = turn.saturating_sub(HORIZON_TURNS) * TURN_BLOCKS;
        let address = shown(&self.address);
        let events: Vec<_> = TOPICS.iter().map(|topic| shown(topic)).collect();
        let filter = json!([{
            "address": address,
            "fromBlock": format!("{:#x}", self.start + first),
            "toBlock": format!("{:#x}", self.start + last),
            "topics": [events, shown(&word(turn))],
        }]);
        self.rpc
            .call("eth_getLogs", &filter)?
            .as_array()
            .and_then(|logs| {
                logs.iter()
                    .map(|log| {
                        // A node that ignores the filter is not one to follow.
                        if !log["address"].as_str()?.eq_ignore_ascii_case(&address) {
                            return None;
                        }
                        let topics: Option<Vec<Word>> = log["topics"]
                            .as_array()?
                            .iter()
                            .map(|topic| bytes(topic)?.try_into().ok())
                            .collect();
                        Entry::decode(&topics?, &bytes(&log["data"])?)
                    })
                    .collect()
            })
            .ok_or(L1Error::Answer("an inbox's logs"))
    }
}
