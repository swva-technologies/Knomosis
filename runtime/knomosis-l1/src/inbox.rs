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

use std::collections::BTreeMap;
use std::net::SocketAddr;
use std::ops::Range;
use std::sync::LazyLock;

use knomosis_kernel_process::peers::Promise;
use knomosis_kernel_process::wire::{
    FollowRequest, InboxEntry, PostedSlots, PostingFees, RelayedSlots,
};
use serde_json::{json, Value};
use sha3::{Digest, Keccak256};

use crate::abi;
use crate::header::header;
use crate::rpc::{bytes, quantity, L1Error, Rpc};

/// L1 blocks in a turn (`ClaimClock.TURN_BLOCKS`).
pub const TURN_BLOCKS: u64 = 30;

/// L1 blocks an entry waits at least for its turn to open
/// (`KnomosisInbox.DELAY_BLOCKS`).
pub const DELAY_BLOCKS: u64 = 64;

/// How many turns ahead an entry can be placed
/// (`KnomosisInbox.HORIZON_TURNS`).
pub const HORIZON_TURNS: u64 = 60;

/// L1 blocks from a turn's opening to its closing
/// (`ClaimClock.turnCloses`).
pub const CLOSING_BLOCKS: u64 = 55;

/// Slots in a turn (`ClaimClock.TURN_SLOTS`).
pub const TURN_SLOTS: u32 = 3272;

/// Slots in a segment: the queue's part of a turn and the deposits' part
/// each end at a multiple of it (`ClaimClock.SEGMENT_SLOTS`).
pub const SEGMENT_SLOTS: u32 = 4;

/// Turns in a period, which L1's randomness is drawn for
/// (`ClaimClock.PERIOD_TURNS`).
pub const PERIOD_TURNS: u64 = 60;

/// The oldest draw a ballot may name, in periods before its own
/// (`ClaimClock.DRAW_PERIODS`).
const DRAW_PERIODS: u64 = 48;

/// The block of a period whose randomness is drawn for the next one
/// (`ClaimClock.DRAW_BLOCK`).
pub const DRAW_BLOCK: u64 = 300;

/// A 32-byte word of a log.
pub type Word = [u8; 32];

/// An address on L1.
pub type Address = [u8; 20];

pub(crate) fn keccak(text: &str) -> Word {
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

/// The first topics of the logs that carry an entry with its action: the
/// queue's and the deposits'.
pub static TOPICS: LazyLock<[Word; 2]> = LazyLock::new(|| {
    ["Queued", "Deposited"].map(|event| {
        keccak(&format!(
            "{event}(uint256,uint64,(uint256,uint256,uint256,uint64,bytes32),bytes)"
        ))
    })
});

/// The first topic of the log of a posting.
pub static POSTED: LazyLock<Word> = LazyLock::new(|| {
    keccak("Posted(uint256,(uint256,uint256,uint256,uint64,bytes32[],uint256,uint256,uint256,bytes32))")
});

/// The first topic of the log of a relayed batch.
pub static RELAYED: LazyLock<Word> = LazyLock::new(|| {
    keccak(
        "Relayed(uint256,(uint256,uint256,uint256,uint64,bytes32,uint256,uint256,uint256,uint256))",
    )
});

/// The first topic of the log of what was drawn for a period.
pub static DRAWN: LazyLock<Word> = LazyLock::new(|| keccak("Drawn(uint256,uint256)"));

/// A batch that somebody relayed, as L1 logs it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Relay {
    /// The turn it runs in.
    pub turn: u64,
    /// Its first slot, counted from the start of the relayed batches' part.
    pub first: u32,
    /// How many slots it has, and what they cost but for their place.
    pub fees: PostingFees,
    /// The versioned hash of its blob.
    pub blob: Word,
    /// What the inbox took for its place, in wei.
    pub place_fee: u128,
    /// L1's record of it, whose hash the inbox keeps.
    pub record: Vec<u8>,
}

impl Relay {
    /// Read a batch from a log's topics and data.
    #[must_use]
    pub fn decode(topics: &[Word], data: &[u8]) -> Option<Self> {
        let [event, turn] = topics else {
            return None;
        };
        let word = |i: usize| data.get(32 * i..32 * i + 32);
        let (high, place_fee) = word(8)?.split_at(16);
        let relay = Self {
            turn: number(word(0)?)?,
            first: number(word(1)?)?,
            fees: PostingFees {
                slots: number(word(2)?)?,
                poster: number(word(3)?)?,
                gas: number(word(5)?)?,
                base_fee: number(word(6)?)?,
                blob_base_fee: number(word(7)?)?,
            },
            blob: word(4)?.try_into().ok()?,
            place_fee: u128::from_be_bytes(place_fee.try_into().ok()?),
            record: data.to_vec(),
        };
        let as_logged =
            *event == *RELAYED && number(turn) == Some(relay.turn) && high.iter().all(|b| *b == 0);
        as_logged.then_some(relay)
    }
}

/// What the holder of a turn posted, as L1 logs it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Posting {
    /// The turn.
    pub turn: u64,
    /// Its first slot: the one behind the turn's entries.
    pub first: u32,
    /// How many slots it has, whose posting costs so much.
    pub fees: PostingFees,
    /// The versioned hashes of its blobs.
    pub blobs: Vec<Word>,
    /// L1's record of it, whose hash the inbox keeps.
    pub record: Vec<u8>,
}

impl Posting {
    /// Read a posting from a log's topics and data.
    #[must_use]
    pub fn decode(topics: &[Word], data: &[u8]) -> Option<Self> {
        let [event, turn] = topics else {
            return None;
        };
        let word = |i: usize| data.get(32 * i..32 * i + 32);
        // The words are the offset of the struct, its nine fields, and the
        // blobs' hashes behind their number.
        let count = usize::from(number::<u8>(word(10)?)?);
        let posting = Self {
            turn: number(word(1)?)?,
            first: number(word(2)?)?,
            fees: PostingFees {
                slots: number(word(3)?)?,
                poster: number(word(4)?)?,
                gas: number(word(6)?)?,
                base_fee: number(word(7)?)?,
                blob_base_fee: number(word(8)?)?,
            },
            blobs: (11..11 + count)
                .map(|i| word(i)?.try_into().ok())
                .collect::<Option<_>>()?,
            record: data.to_vec(),
        };
        let as_logged = *event == *POSTED
            && number(turn) == Some(posting.turn)
            && number::<u64>(word(0)?)? == 32
            && number::<u64>(word(5)?)? == 9 * 32;
        as_logged.then_some(posting)
    }
}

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
    /// L1's record of it, whose hash the inbox keeps.
    pub record: Vec<u8>,
}

/// A number that has to fit.
pub(crate) fn number<T: TryFrom<u64>>(word: &[u8]) -> Option<T> {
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
            record: data.get(..5 * 32)?.to_vec(),
        };
        // The offset of the bytes behind the entry's five words and itself.
        (number::<u64>(word(5)?)? == 6 * 32 && number(turn) == Some(entry.turn)).then_some(entry)
    }
}

/// As many slots, filled up to whole segments.
fn whole_segments(slots: u32) -> Option<u32> {
    slots.checked_next_multiple_of(SEGMENT_SLOTS)
}

/// What L1's inbox has of a turn, each at its first slot there, and what is
/// known of the blobs.
pub(crate) struct Layout<B> {
    /// The queue's entries, then the deposits.
    pub(crate) entries: Vec<(u32, Entry)>,
    /// The relayed batches behind them.
    pub(crate) relays: Vec<(u32, Relay, B)>,
    /// The slot behind all of them.
    pub(crate) stop: u32,
}

/// Where the entries of one part of a turn begin, from `start` on, and where
/// the part ends.  L1 places each right behind the one before it, so a gap
/// means that a log is missing.
fn place(
    mut entries: Vec<Entry>,
    start: u32,
    placed: &mut Vec<(u32, Entry)>,
) -> Result<u32, L1Error> {
    entries.sort_by_key(|entry| entry.first);
    let mut used = 0u32;
    for entry in entries {
        if entry.first != used {
            return Err(L1Error::Answer("every entry of the turn"));
        }
        let slots = entry.slots;
        placed.push((start + used, entry));
        used = used.saturating_add(slots);
    }
    whole_segments(used)
        .and_then(|used| start.checked_add(used))
        .ok_or(L1Error::Answer("a turn's entries"))
}

impl<B> Layout<B> {
    /// Put the entries of `turn` and the batches relayed to it in their
    /// places: the queue's come first, then the deposits, then the batches.
    pub(crate) fn new(
        turn: u64,
        entries: Vec<Entry>,
        mut relays: Vec<(Relay, B)>,
    ) -> Result<Self, L1Error> {
        if entries.iter().any(|entry| entry.turn != turn)
            || relays.iter().any(|(relay, _)| relay.turn != turn)
        {
            return Err(L1Error::Answer("the turn's entries"));
        }
        let (deposits, queue): (Vec<_>, Vec<_>) =
            entries.into_iter().partition(|entry| entry.is_deposit);
        let mut entries = Vec::new();
        let queue_end = place(queue, 0, &mut entries)?;
        let start = place(deposits, queue_end, &mut entries)?;
        let mut stop = start;
        let mut placed = Vec::new();
        relays.sort_by_key(|(relay, _)| relay.first);
        for (relay, blob) in relays {
            if start.checked_add(relay.first) != Some(stop) {
                return Err(L1Error::Answer("every relayed batch of the turn"));
            }
            let end = whole_segments(relay.fees.slots)
                .and_then(|slots| stop.checked_add(slots))
                .ok_or(L1Error::Answer("a relayed batch's slots"))?;
            placed.push((stop, relay, blob));
            stop = end;
        }
        Ok(Self {
            entries,
            relays: placed,
            stop,
        })
    }
}

/// The request that has the ledger follow `turn`, whose entries are these.
/// Each relayed batch comes with its slots' field elements.  The draws are
/// those that [`Draws::of_turn`] reads.
///
/// # Errors
///
/// An entry or a batch is missing or of another turn.
pub fn follow_request(
    turn: u64,
    lease: u32,
    fees: PostingFees,
    draws: Vec<(u64, u64)>,
    entries: Vec<Entry>,
    relays: Vec<(Relay, Vec<u8>)>,
) -> Result<FollowRequest, L1Error> {
    let layout = Layout::new(turn, entries, relays)?;
    let entry = |(slot, entry): (u32, Entry)| InboxEntry {
        slot,
        account: entry.account,
        action: entry.action,
    };
    let batch = |(first, relay, elements): (u32, Relay, Vec<u8>)| RelayedSlots {
        posted: PostedSlots { first, elements },
        fees: relay.fees,
        place_fee: relay.place_fee,
    };
    Ok(FollowRequest {
        turn,
        stop: layout.stop,
        lease,
        fees,
        draws,
        entries: layout.entries.into_iter().map(entry).collect(),
        relayed: layout.relays.into_iter().map(batch).collect(),
        posted: None,
    })
}

/// What L1 drew, as its logs say: the inbox itself forgets old draws, and a
/// node that catches up needs them.
#[derive(Debug, Default)]
pub struct Draws {
    /// The blocks whose logs are read for good.
    read: Range<u64>,
    /// What they have, by period.
    kept: BTreeMap<u64, u64>,
}

impl Draws {
    /// The draws that an entry of `turn`, which has opened, may name: each
    /// period with the lowest 8 bytes of its draw.  Blocks before
    /// `settled` are final, and are not read twice.
    ///
    /// # Errors
    ///
    /// The node does not answer, or not with an inbox's logs.
    pub fn of_turn(
        &mut self,
        inbox: &Inbox,
        turn: u64,
        settled: u64,
    ) -> Result<Vec<(u64, u64)>, L1Error> {
        const PERIOD_BLOCKS: u64 = PERIOD_TURNS * TURN_BLOCKS;
        let now = turn / PERIOD_TURNS;
        // L1 draws for a period in the one before.
        let (oldest, end) = ((now + 1).saturating_sub(DRAW_PERIODS), now * PERIOD_BLOCKS);
        let first = oldest.saturating_sub(1) * PERIOD_BLOCKS;
        if first < self.read.start || self.read.end < first {
            self.read = first..first;
            self.kept.clear();
        }
        let mut draws = self.kept.clone();
        if self.read.end < end {
            let found = inbox.draws(self.read.end..end)?;
            self.read.end = end.min(settled).max(self.read.end);
            for [block, period, random] in found {
                draws.insert(period, random);
                if block < self.read.end {
                    self.kept.insert(period, random);
                }
            }
        }
        Ok(draws
            .split_off(&oldest)
            .into_iter()
            .filter(|(p, _)| *p <= now)
            .collect())
    }
}

/// The contract, as a node shows it.
#[derive(Clone, Debug)]
pub struct Inbox {
    pub(crate) rpc: Rpc,
    pub(crate) address: Address,
    /// The contract that says who holds a turn.
    seats: Address,
    /// The contract that settles claims, and says whether postings are paused.
    pub(crate) claims: Address,
    /// The block that turn 0 opens in.
    pub(crate) start: u64,
    /// The chain's id.
    pub(crate) chain_id: u64,
}

/// What a view of a contract answers.
pub(crate) fn view_bytes(
    rpc: &Rpc,
    to: &Address,
    signature: &str,
    arguments: &[Word],
) -> Result<Vec<u8>, L1Error> {
    rpc.eth_call(to, &call_data(signature, arguments))
}

/// What a view that returns one word answers.
pub(crate) fn view(
    rpc: &Rpc,
    to: &Address,
    signature: &str,
    arguments: &[Word],
) -> Result<Word, L1Error> {
    view_bytes(rpc, to, signature, arguments)?
        .try_into()
        .map_err(|_| L1Error::Answer("a contract's"))
}

/// The amount in a word, if a `u128` holds it.
pub(crate) fn amount(word: &[u8]) -> Option<u128> {
    let (high, low) = word.split_at_checked(16)?;
    high.iter()
        .all(|byte| *byte == 0)
        .then(|| low.try_into().ok().map(u128::from_be_bytes))?
}

/// An address as a word.
pub(crate) fn address_word(address: &Address) -> Word {
    let mut word = [0; 32];
    word[12..].copy_from_slice(address);
    word
}

/// What a holder signs to promise something in a turn
/// (`KnomosisSequencerBond.promiseHash`), for the contract `bond`.
#[must_use]
pub fn promise_message(chain_id: u64, bond: &Address, turn: u64, promise: &Promise) -> Vec<u8> {
    let hash = |words: &[Word]| Word::from(Keccak256::digest(words.concat()));
    let domain = hash(&[
        keccak(
            "EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)",
        ),
        keccak("Knomosis sequencer"),
        keccak("1"),
        word(chain_id),
        address_word(bond),
    ]);
    let body = hash(&[
        keccak("Promise(uint256 turn,bytes32 opening,uint32 first,uint32 slots,bytes32 content)"),
        word(turn),
        promise.opening,
        word(promise.first.into()),
        word(promise.slots().into()),
        Keccak256::digest(&promise.elements).into(),
    ]);
    [&[0x19, 0x01], &domain[..], &body[..]].concat()
}

/// The address in a word.
pub(crate) fn address(word: Word) -> Option<Address> {
    let (high, low) = word.split_at(12);
    high.iter()
        .all(|byte| *byte == 0)
        .then(|| low.try_into().ok())?
}

/// Reads an address's 40 hex digits, with or without `0x`.
#[must_use]
pub fn read_address(text: &str) -> Option<Address> {
    hex::decode(text.strip_prefix("0x").unwrap_or(text))
        .ok()?
        .try_into()
        .ok()
}

/// What a wallet has to ask L1's inbox.  Nothing on L2 says which account an
/// address has: the owner can have any key sign for it.  Nor does it say what
/// L1 drew, which a juror's ballot names, or until when deposits are taken.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InboxReader {
    /// The node to ask.
    pub rpc: Rpc,
    /// The inbox.
    pub inbox: Address,
}

impl InboxReader {
    /// The account of `owner`, or `None` while it has none.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn of(&self, owner: &Address) -> Result<Option<u64>, L1Error> {
        let owner = [address_word(owner)];
        let account = view(&self.rpc, &self.inbox, "accountOf(address)", &owner)?;
        let account = number(&account).ok_or(L1Error::Answer("an account"))?;
        Ok(Some(account).filter(|account| *account != 0))
    }

    /// What L1 drew for a period, its lowest 8 bytes, or `None` while nobody
    /// has recorded it.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn draw(&self, period: u64) -> Result<Option<u64>, L1Error> {
        let draw = view(&self.rpc, &self.inbox, "drawOf(uint256)", &[word(period)])?;
        Ok((draw != [0; 32]).then(|| lowest(&draw)))
    }

    /// When the bridge takes its last deposit, in Unix seconds.  It was fixed
    /// when the deployment was made.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn deposits_end(&self) -> Result<u64, L1Error> {
        let bridge = bridge_of(&self.rpc, &self.inbox)?;
        number(&view(&self.rpc, &bridge, "depositsEnd()", &[])?).ok_or(L1Error::Answer("a time"))
    }
}

/// The bridge that puts deposits in an inbox.
fn bridge_of(rpc: &Rpc, inbox: &Address) -> Result<Address, L1Error> {
    address(view(rpc, inbox, "BRIDGE()", &[])?).ok_or(L1Error::Answer("an inbox's bridge"))
}

/// The number that a draw stands for in a ballot.
fn lowest(draw: &Word) -> u64 {
    draw[24..].iter().fold(0, |n, b| n << 8 | u64::from(*b))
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
        let contract = |name| {
            address(view(&rpc, &inbox, name, &[])?).ok_or(L1Error::Answer("an inbox's contract"))
        };
        let (seats, claims) = (contract("SEATS()")?, contract("CHAIN()")?);
        let chain_id = rpc.number("eth_chainId")?;
        Ok(Self {
            rpc,
            address: inbox,
            seats,
            claims,
            start,
            chain_id,
        })
    }

    /// The bridge that puts deposits in it.
    pub(crate) fn bridge(&self) -> Result<Address, L1Error> {
        bridge_of(&self.rpc, &self.address)
    }

    /// The node's newest block, counted from the opening of turn 0.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn head(&self) -> Result<u64, L1Error> {
        Ok(self
            .rpc
            .number("eth_blockNumber")?
            .saturating_sub(self.start))
    }

    /// The newest block that L1 has finalised, counted in the same way.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn finalised(&self) -> Result<u64, L1Error> {
        let block = self
            .rpc
            .call("eth_getBlockByNumber", &json!(["finalized", false]))?;
        let number = quantity(&block["number"]).ok_or(L1Error::Answer("a block"))?;
        Ok(number.saturating_sub(self.start))
    }

    /// The first period whose claims have not settled.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn marker(&self) -> Result<u64, L1Error> {
        number(&view(&self.rpc, &self.claims, "marker()", &[])?).ok_or(L1Error::Answer("a period"))
    }

    /// What that was in the newest block that L1 has finalised, so that every
    /// period before it has settled for good.
    pub(crate) fn final_marker(&self) -> Result<u64, L1Error> {
        let marker = self
            .rpc
            .final_call(&self.claims, &call_data("marker()", &[]))?;
        number(&marker).ok_or(L1Error::Answer("a period"))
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
        // Nobody may while the claims are far behind.
        if view(&self.rpc, &self.claims, "paused(uint256)", &[word(turn)])? != [0; 32] {
            return Ok([0; 20]);
        }
        let draw = self.draw(turn / PERIOD_TURNS)?;
        let holder = view(
            &self.rpc,
            &self.seats,
            "holder(uint256,uint256)",
            &[word(turn), draw],
        )?;
        address(holder).ok_or(L1Error::Answer("a turn's holder"))
    }

    /// Where the owner of a seat says that its node is.
    ///
    /// # Errors
    ///
    /// The L1 node does not answer.
    pub fn node(&self, owner: &Address) -> Result<Option<SocketAddr>, L1Error> {
        let owner = [address_word(owner)];
        let answer = view_bytes(&self.rpc, &self.seats, "nodes(address)", &owner)?;
        // The offset of the text, its length and its bytes.
        let text = || {
            let length = usize::try_from(number::<u32>(answer.get(32..64)?)?).ok()?;
            std::str::from_utf8(answer.get(64..)?.get(..length)?).ok()
        };
        // An owner may write anything there.
        Ok(text().and_then(|text| text.parse().ok()))
    }

    /// What the holder of a turn signs to promise something in it.
    #[must_use]
    pub fn promise_message(&self, turn: u64, promise: &Promise) -> Vec<u8> {
        promise_message(self.chain_id, &self.seats, turn, promise)
    }

    /// The hash of the block that opened a turn.
    ///
    /// # Errors
    ///
    /// The node does not answer, or does not have the block.
    pub fn opening(&self, turn: u64) -> Result<Word, L1Error> {
        self.block_hash(turn * TURN_BLOCKS)
    }

    /// The call that draws for the period after `period`: it shows the header
    /// of the block that does.
    ///
    /// # Errors
    ///
    /// The node does not answer, or does not have the block.
    pub fn drawing(&self, period: u64) -> Result<Vec<u8>, L1Error> {
        let block = self.block(period * PERIOD_TURNS * TURN_BLOCKS + DRAW_BLOCK)?;
        let header = header(&block).ok_or(L1Error::Answer("a block's header"))?;
        let mut data = call_data("draw(bytes)", &[]);
        data.extend(abi::tuple(&[abi::bytes(&header)]));
        Ok(data)
    }

    /// A block, counted from the opening of turn 0.
    fn block(&self, number: u64) -> Result<Value, L1Error> {
        let number = format!("{:#x}", self.start + number);
        self.rpc
            .call("eth_getBlockByNumber", &json!([number, false]))
    }

    /// The hash of a block, counted from the opening of turn 0.
    pub(crate) fn block_hash(&self, number: u64) -> Result<Word, L1Error> {
        bytes(&self.block(number)?["hash"])
            .and_then(|hash| hash.try_into().ok())
            .ok_or(L1Error::Answer("a block's hash"))
    }

    /// The number of an address's account, or 0 if it has none.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn account(&self, owner: &Address) -> Result<u64, L1Error> {
        let reader = InboxReader {
            rpc: self.rpc.clone(),
            inbox: self.address,
        };
        Ok(reader.of(owner)?.unwrap_or(0))
    }

    /// The most gas that recording a batch has taken in the hours before a
    /// block, counted from the opening of turn 0, among postings or, if `event`
    /// says so, relayed batches.  If there were none it is what one takes at
    /// the prices of 2027.
    fn gas_before(&self, block: u64, event: Word) -> Result<u64, L1Error> {
        let is_relay = event == *RELAYED;
        let blocks =
            self.start + block.saturating_sub(HORIZON_TURNS * TURN_BLOCKS)..=self.start + block;
        let seen = self
            .rpc
            .logs(&self.address, &[&[event]], blocks, |_, topics, data| {
                let fees = if is_relay {
                    Relay::decode(topics, data)?.fees
                } else {
                    Posting::decode(topics, data)?.fees
                };
                Some(fees.gas)
            })?;
        let usual = if is_relay { 280_000 } else { 165_000 };
        Ok(seen.into_iter().max().unwrap_or(usual))
    }

    /// The base fee and the blob base fee of a block, counted from the opening
    /// of turn 0.
    pub(crate) fn prices_at(&self, block: u64) -> Result<[u64; 2], L1Error> {
        let block = self.start + block;
        let history = self
            .rpc
            .call("eth_feeHistory", &json!(["0x1", format!("{block:#x}"), []]))?;
        let fee = |name| quantity(&history[name][0]).ok_or(L1Error::Answer("a block's fees"));
        // A node may answer for the blocks that it has instead.
        if quantity(&history["oldestBlock"]) != Some(block) {
            return Err(L1Error::Answer("the block asked for"));
        }
        Ok([fee("baseFeePerGas")?, fee("baseFeePerBlobGas")?])
    }

    /// What a posting by `poster`, or a batch relayed by it if `event` says so,
    /// would cost at the fees of a block, counted from the opening of turn 0.
    ///
    /// # Errors
    ///
    /// The node does not answer, or does not have the block.
    pub fn fees_at(
        &self,
        block: u64,
        poster: &Address,
        event: Word,
    ) -> Result<PostingFees, L1Error> {
        let [base_fee, blob_base_fee] = self.prices_at(block)?;
        Ok(PostingFees {
            slots: 0,
            poster: self.account(poster)?,
            gas: self.gas_before(block, event)?,
            base_fee,
            blob_base_fee,
        })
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

    /// What the logs of the blocks `first` to `last`, counted from the
    /// opening of turn 0, say of `turn`.
    fn logs<T>(
        &self,
        turn: u64,
        first: u64,
        last: u64,
        events: &[Word],
        read: impl Fn(&Value, &[Word], &[u8]) -> Option<T>,
    ) -> Result<Vec<T>, L1Error> {
        let topics = [events, &[word(turn)]];
        let blocks = self.start + first..=self.start + last;
        self.rpc.logs(&self.address, &topics, blocks, read)
    }

    /// What was drawn in some blocks: the block, the period, and the lowest 8
    /// bytes of the draw.
    fn draws(&self, blocks: Range<u64>) -> Result<Vec<[u64; 3]>, L1Error> {
        let blocks = self.start + blocks.start..=self.start + blocks.end - 1;
        let read = |log: &Value, topics: &[Word], data: &[u8]| {
            let [_, period] = topics else { return None };
            let random = lowest(data.try_into().ok()?);
            Some([self.block_of(log)?, number(period)?, random])
        };
        self.rpc.logs(&self.address, &[&[*DRAWN]], blocks, read)
    }

    /// The entries of `turn`, which has opened.
    ///
    /// # Errors
    ///
    /// The node does not answer, or not with an inbox's logs.
    pub fn entries(&self, turn: u64) -> Result<Vec<Entry>, L1Error> {
        self.placed(turn, &*TOPICS, |_, topics, data| {
            Entry::decode(topics, data)
        })
    }

    /// The deposits that L1 has for the turns from `turn` on.
    pub(crate) fn deposits_from(&self, turn: u64) -> Result<Vec<Entry>, L1Error> {
        let first = self.start + turn.saturating_sub(HORIZON_TURNS) * TURN_BLOCKS;
        let blocks = first..=self.start + self.head()?;
        let mut deposits =
            self.rpc
                .logs(&self.address, &[&TOPICS[1..]], blocks, |_, topics, data| {
                    Entry::decode(topics, data)
                })?;
        deposits.retain(|deposit| turn <= deposit.turn);
        Ok(deposits)
    }

    /// The batches relayed into `turn`, which has opened, each with the block
    /// that it is in.
    ///
    /// # Errors
    ///
    /// The node does not answer, or not with an inbox's logs.
    pub fn relays(&self, turn: u64) -> Result<Vec<(u64, Relay)>, L1Error> {
        self.placed(turn, &[*RELAYED], |log, topics, data| {
            Some((self.block_of(log)?, Relay::decode(topics, data)?))
        })
    }

    /// The logs of the blocks that can place something in `turn`.
    fn placed<T>(
        &self,
        turn: u64,
        events: &[Word],
        read: impl Fn(&Value, &[Word], &[u8]) -> Option<T>,
    ) -> Result<Vec<T>, L1Error> {
        let Some(last) = (turn * TURN_BLOCKS).checked_sub(DELAY_BLOCKS) else {
            return Ok(Vec::new());
        };
        let first = turn.saturating_sub(HORIZON_TURNS) * TURN_BLOCKS;
        self.logs(turn, first, last, events, read)
    }

    /// The block a log is in, counted from the opening of turn 0.
    pub(crate) fn block_of(&self, log: &Value) -> Option<u64> {
        quantity(&log["blockNumber"])?.checked_sub(self.start)
    }

    /// Whether L1 has one of these transactions, in the newest block or before.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub(crate) fn has_any(&self, transactions: &[Value]) -> Result<bool, L1Error> {
        for hash in transactions {
            match self.rpc.call("eth_getTransactionReceipt", &json!([hash])) {
                Ok(_) => return Ok(true),
                Err(L1Error::Nothing(_)) => {}
                Err(error) => return Err(error),
            }
        }
        Ok(false)
    }

    /// Where a relayed batch of so many slots would go if the next block had
    /// it: its turn, how many turns that is after the first it could have had,
    /// and the fee at the base fee `base_fee`.
    ///
    /// # Errors
    ///
    /// The node does not answer, or no turn has room.
    pub fn relay_place(
        &self,
        slots: u32,
        head: u64,
        base_fee: u64,
    ) -> Result<(u64, u64, u128), L1Error> {
        let answer = view_bytes(
            &self.rpc,
            &self.address,
            "relayQuote(uint256,uint256)",
            &[word(slots.into()), word(base_fee)],
        )?;
        let read = || {
            let (high, fee) = answer.get(64..96)?.split_at(16);
            let turn: u64 = number(answer.get(..32)?)?;
            let due = (head + 1 + DELAY_BLOCKS).div_ceil(TURN_BLOCKS);
            let fee = u128::from_be_bytes(fee.try_into().ok()?);
            let fits = high.iter().all(|byte| *byte == 0);
            fits.then_some((turn.max(due), turn.saturating_sub(due), fee))
        };
        read().ok_or(L1Error::Answer("a place"))
    }

    /// What was posted in `turn` before the block `head`, and in which block.
    ///
    /// # Errors
    ///
    /// The node does not answer, or not with an inbox's logs.
    pub fn posting(&self, turn: u64, head: u64) -> Result<Option<(u64, Posting)>, L1Error> {
        let opening = turn * TURN_BLOCKS;
        // The block after the posting's names the beacon block of its blobs.
        let last = (opening + CLOSING_BLOCKS).min(head).saturating_sub(1);
        if last <= opening {
            return Ok(None);
        }
        let read = |log: &Value, topics: &[Word], data: &[u8]| {
            Some((self.block_of(log)?, Posting::decode(topics, data)?))
        };
        let mut found = self.logs(turn, opening, last, &[*POSTED], read)?;
        // L1 takes one for each turn.
        match found.len() {
            0 | 1 => Ok(found.pop()),
            _ => Err(L1Error::Answer("one posting for a turn")),
        }
    }

    /// The root of the beacon block that carried the block `number`, which is
    /// not the newest.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn beacon_root(&self, number: u64) -> Result<Word, L1Error> {
        let next = format!("{:#x}", self.start + number + 1);
        let block = self
            .rpc
            .call("eth_getBlockByNumber", &json!([next, false]))?;
        bytes(&block["parentBeaconBlockRoot"])
            .and_then(|root| root.try_into().ok())
            .ok_or(L1Error::Answer("a block's beacon root"))
    }
}
