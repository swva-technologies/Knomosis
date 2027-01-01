// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The claims about state roots, as `KnomosisClaimChain` has them
//! (`docs/abi.md` §15), and its calls.
//!
//! Every block is counted from the opening of turn 0, as the contract does.

use std::sync::LazyLock;

use serde_json::json;

use crate::abi::{array, bytes, tuple, words, Part};
use crate::inbox::{
    address, address_word, call_data, keccak, number, view, view_bytes, word, Address, Inbox, Word,
    CLOSING_BLOCKS, PERIOD_TURNS, TURN_BLOCKS,
};
use crate::rpc::{self, shown, L1Error};

/// A period's blocks (`ClaimClock.PERIOD_BLOCKS`).
pub const PERIOD_BLOCKS: u64 = PERIOD_TURNS * TURN_BLOCKS;

/// How long a claim stands before it can settle (`ClaimClock.STAND_BLOCKS`).
pub const STAND_BLOCKS: u64 = 50_400;

/// How long blobs are used (`ClaimClock.DATA_BLOCKS`).
pub const DATA_BLOCKS: u64 = 72_000;

/// A period can be claimed until so long after its end
/// (`ClaimClock.EXIT_BLOCKS`).
pub const EXIT_BLOCKS: u64 = 165_600;

/// A claim that is complete this soon after its period closed is paid
/// (`ClaimClock.PAID_BLOCKS`).
const PAID_BLOCKS: u64 = 600;

/// The type of a `Claim` in a function's signature.
const CLAIM: &str = "(uint256,uint256,bytes32,bytes32[],uint256,uint256,uint256)";

/// The type of a `Witness`.
const WITNESS: &str = "(uint256,bytes,(bytes,bytes)[],((uint8,uint256,uint256,bytes)[],\
                       (bytes,bytes32[],(bytes32,bytes32)[]))[])";

/// For how many periods the contract keeps a settled root
/// (`ClaimClock.RING_PERIODS`).
pub const RING_PERIODS: u64 = 176;

/// The first topic of the log of a claim.
static CLAIMED: LazyLock<Word> =
    LazyLock::new(|| keccak(&format!("Claimed(uint256,uint256,{CLAIM})")));

/// The first topic of the log of a rival.
static RIVAL: LazyLock<Word> = LazyLock::new(|| keccak("RivalShown(uint256,uint256,uint256)"));

/// The first topic of the log of a locked bond.
static LOCKED: LazyLock<Word> = LazyLock::new(|| keccak("BondLocked(uint256,address)"));

/// The block from which every turn of a period is closed
/// (`ClaimClock.periodCloses`).
#[must_use]
pub const fn period_closes(period: u64) -> u64 {
    (period + 1) * PERIOD_BLOCKS + CLOSING_BLOCKS - TURN_BLOCKS
}

/// A state root as claims have it, its last byte first (`L1Root.pack`).
fn packed(mut root: Word) -> Word {
    root.rotate_right(1);
    root
}

/// A segment of a period: a turn in it, and the segment's number in that.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Segment {
    /// The turn, counted from the period's first.
    pub turn: u32,
    /// The segment's number in the turn.
    pub index: u32,
}

impl Segment {
    /// Where the blobs of a claim have the root after it.
    #[must_use]
    pub fn place(self) -> usize {
        (u64::from(self.turn) + PERIOD_TURNS * u64::from(self.index))
            .try_into()
            .unwrap_or(usize::MAX)
    }

    fn parts(self) -> [Part; 2] {
        [self.turn, self.index].map(|n| Part::Word(word(n.into())))
    }
}

/// What somebody claims of a period.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Claim {
    /// The bond it stands under.
    pub bond: u64,
    /// The period.
    pub period: u64,
    /// The root before the period.
    pub start: Word,
    /// The versioned hashes of the blobs with the roots after its segments.
    pub blobs: Vec<Word>,
    /// The block of the first blob.
    pub oldest: u64,
    /// The block of the last one, or 0 while more may come.
    pub since: u64,
    /// The time of that block, or 0.
    pub time: u64,
}

impl Claim {
    /// Read a claim from a log's topics and data.
    fn decode(topics: &[Word], data: &[u8]) -> Option<Self> {
        let [_, bond, period] = topics else {
            return None;
        };
        let word = |i: usize| data.get(32 * i..32 * i + 32);
        // The words are the offset of the struct, its seven fields, and the
        // blobs' hashes behind their number.
        let count = usize::from(number::<u8>(word(8)?)?);
        let claim = Self {
            bond: number(word(1)?)?,
            period: number(word(2)?)?,
            start: word(3)?.try_into().ok()?,
            blobs: (9..9 + count)
                .map(|i| word(i)?.try_into().ok())
                .collect::<Option<_>>()?,
            oldest: number(word(5)?)?,
            since: number(word(6)?)?,
            time: number(word(7)?)?,
        };
        let as_logged = number(bond) == Some(claim.bond)
            && number(period) == Some(claim.period)
            && number::<u64>(word(0)?)? == 32
            && number::<u64>(word(4)?)? == 7 * 32;
        as_logged.then_some(claim)
    }

    /// Whether it is paid once its period has settled by some claim.
    pub(crate) const fn is_paid(&self) -> bool {
        self.since != 0 && self.since < period_closes(self.period) + PAID_BLOCKS
    }

    /// The struct as an argument.
    fn part(&self) -> Part {
        Part::Tail(self.tuple())
    }

    fn tuple(&self) -> Vec<u8> {
        tuple(&[
            Part::Word(word(self.bond)),
            Part::Word(word(self.period)),
            Part::Word(self.start),
            words(&self.blobs),
            Part::Word(word(self.oldest)),
            Part::Word(word(self.since)),
            Part::Word(word(self.time)),
        ])
    }
}

/// A call with arguments of any length.
fn call(signature: &str, arguments: &[Part]) -> Vec<u8> {
    [call_data(signature, &[]), tuple(arguments)].concat()
}

/// Burn the bond of a claim that starts from another root than the settled
/// one.
pub(crate) fn burn_start(claim: &Claim) -> Vec<u8> {
    call(&format!("burnStart({CLAIM})"), &[claim.part()])
}

/// Burn a bond because of the root its claim has after a segment.  `pre` and
/// `post` open the roots before and after it.
pub(crate) fn refute(
    claim: &Claim,
    at: Segment,
    pre: &[u8],
    post: &[u8],
    witness: &[u8],
) -> Vec<u8> {
    let [turn, index] = at.parts();
    call(
        &format!("refute({CLAIM},(uint256,uint256),bytes,bytes,bytes)"),
        &[
            claim.part(),
            turn,
            index,
            bytes(pre),
            bytes(post),
            bytes(witness),
        ],
    )
}

/// Show a claim against another one.  `opening` and `of_rival` open the roots
/// after the segment.
pub(crate) fn show_rival(
    claim: &Claim,
    rival: &Claim,
    at: Segment,
    opening: &[u8],
    of_rival: &[u8],
) -> Vec<u8> {
    let [turn, index] = at.parts();
    call(
        &format!("showRival({CLAIM},{CLAIM},(uint256,uint256),bytes,bytes)"),
        &[
            claim.part(),
            rival.part(),
            turn,
            index,
            bytes(opening),
            bytes(of_rival),
        ],
    )
}

/// Claim the roots in the transaction's blobs, which are all of them if
/// `is_last`.  `named` is the number and the hash of a block after the period.
pub(crate) fn claim(
    bond: u64,
    period: u64,
    start: Word,
    named: (u64, Word),
    is_last: bool,
) -> Vec<u8> {
    call_data(
        "claim(uint256,uint256,bytes32,uint256,bytes32,bool)",
        &[
            word(bond),
            word(period),
            start,
            word(named.0),
            named.1,
            word(is_last.into()),
        ],
    )
}

/// Add the transaction's blobs to a claim that waits for them.
pub(crate) fn add_blobs(claim: &Claim, is_last: bool) -> Vec<u8> {
    call(
        &format!("addBlobs({CLAIM},bool)"),
        &[claim.part(), Part::Word(word(is_last.into()))],
    )
}

/// Claim what another claim does.
pub(crate) fn join(bond: u64, other: &Claim, named: (u64, Word)) -> Vec<u8> {
    call(
        &format!("join(uint256,bytes32,{CLAIM},uint256,bytes32)"),
        &[
            Part::Word(word(bond)),
            Part::Word(other.start),
            other.part(),
            Part::Word(word(named.0)),
            Part::Word(named.1),
        ],
    )
}

/// Settle a period by a claim.  `opening` opens its last root, and `dead` are
/// the rivals to strike off.
pub(crate) fn settle(claim: &Claim, opening: &[u8], dead: &[u64]) -> Vec<u8> {
    let dead: Vec<Word> = dead.iter().map(|bond| word(*bond)).collect();
    call(
        &format!("settle({CLAIM},bytes,uint256[])"),
        &[claim.part(), bytes(opening), words(&dead)],
    )
}

/// Take the pay for claims.
pub(crate) fn collect(claims: &[&Claim]) -> Vec<u8> {
    let claims = claims.iter().map(|claim| claim.tuple()).collect();
    call(&format!("collect({CLAIM}[])"), &[array(claims)])
}

/// Settle a period in which nothing happened.
pub(crate) fn settle_empty() -> Vec<u8> {
    call_data("settleEmpty()", &[])
}

/// Have the refuter run the first slots of a segment.  `witness` is what
/// [`crate::refutation::ClosedTurn::witness`] gives.
pub(crate) fn advance(turn: u64, segment: u32, pre: Word, to: u32, witness: &[u8]) -> Vec<u8> {
    call(
        &format!("advance(uint256,uint256,bytes32,uint256,{WITNESS})"),
        &[
            Part::Word(word(turn)),
            Part::Word(word(segment.into())),
            Part::Word(pre),
            Part::Word(word(to.into())),
            // The struct itself, without its offset.
            Part::Tail(witness.get(32..).unwrap_or_default().to_vec()),
        ],
    )
}

/// A claim as it was made.
pub(crate) struct Made {
    /// The block it is in.
    pub(crate) block: u64,
    /// The transaction it was made with.
    pub(crate) transaction: Word,
    pub(crate) claim: Claim,
}

/// The contract, and the inbox that names it.
#[derive(Clone, Debug)]
pub struct ClaimChain {
    pub(crate) inbox: Inbox,
    /// The contract.
    pub(crate) address: Address,
    /// The one that runs segments.
    pub(crate) refuter: Address,
}

impl ClaimChain {
    /// The claim chain of an inbox.
    ///
    /// # Errors
    ///
    /// The node does not answer, or there is no such contract.
    pub fn open(inbox: Inbox) -> Result<Self, L1Error> {
        let chain = inbox.claims;
        let refuter = address(view(&inbox.rpc, &chain, "REFUTER()", &[])?)
            .ok_or(L1Error::Answer("a claim chain's refuter"))?;
        Ok(Self {
            address: chain,
            refuter,
            inbox,
        })
    }

    fn view(&self, signature: &str, arguments: &[Word]) -> Result<Word, L1Error> {
        view(&self.inbox.rpc, &self.address, signature, arguments)
    }

    fn number(&self, signature: &str, arguments: &[Word]) -> Result<u64, L1Error> {
        number(&self.view(signature, arguments)?).ok_or(L1Error::Answer("a number"))
    }

    /// The first period that has not settled.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn marker(&self) -> Result<u64, L1Error> {
        self.inbox.marker()
    }

    /// The first period that has not settled for good.
    pub(crate) fn final_marker(&self) -> Result<u64, L1Error> {
        self.inbox.final_marker()
    }

    /// Whether the chain is closed for good.
    pub(crate) fn is_closed(&self) -> Result<bool, L1Error> {
        Ok(self.view("closed()", &[])? != [0; 32])
    }

    /// The root after the last settled period, or that of the ledger's start.
    pub(crate) fn last_root(&self) -> Result<Word, L1Error> {
        self.view("lastStateRoot()", &[])
    }

    /// The root that settled before a period, which is not period 0.
    pub(crate) fn settled_before(&self, period: u64) -> Result<Word, L1Error> {
        self.view("confirmedStateRoot(uint256)", &[word(period - 1)])
            .map(packed)
    }

    /// Whether a bond is locked by `owner`.
    pub(crate) fn is_locked(&self, bond: u64, owner: &Address) -> Result<bool, L1Error> {
        let inbox = &self.inbox;
        let answer = view_bytes(&inbox.rpc, &self.address, "bonds(uint256)", &[word(bond)])?;
        Ok(answer.get(..32) == Some(&address_word(owner)))
    }

    /// The last bond that `owner` locked, if it is still locked.
    pub(crate) fn bond_of(&self, owner: &Address, head: u64) -> Result<Option<u64>, L1Error> {
        let topics = [&[*LOCKED][..], &[], &[address_word(owner)]];
        let blocks = self.inbox.start..=self.inbox.start + head;
        let read = |_: &_, topics: &[Word], _: &[u8]| number(topics.get(1)?);
        let bonds = self.inbox.rpc.logs(&self.address, &topics, blocks, read)?;
        match bonds.last() {
            Some(bond) if self.is_locked(*bond, owner)? => Ok(Some(*bond)),
            _ => Ok(None),
        }
    }

    /// Whether somebody still makes this claim, in this form.
    pub(crate) fn is_claim(&self, claim: &Claim) -> Result<bool, L1Error> {
        let data = call(&format!("isClaim({CLAIM})"), &[claim.part()]);
        Ok(self.inbox.rpc.eth_call(&self.address, &data)? == word(1))
    }

    /// Whether that was so in the newest block that L1 has finalised.  A claim
    /// that was final and is not made any more then is gone for good.
    pub(crate) fn was_claim(&self, claim: &Claim) -> Result<bool, L1Error> {
        let data = call(&format!("isClaim({CLAIM})"), &[claim.part()]);
        Ok(self.inbox.rpc.final_call(&self.address, &data)? == word(1))
    }

    /// The claims made in some blocks.
    pub(crate) fn claims(&self, first: u64, last: u64) -> Result<Vec<Made>, L1Error> {
        let inbox = &self.inbox;
        let blocks = inbox.start + first..=inbox.start + last;
        let read = |log: &_, topics: &[Word], data: &[u8]| {
            Some(Made {
                block: inbox.block_of(log)?,
                transaction: rpc::bytes(&log["transactionHash"])?.try_into().ok()?,
                claim: Claim::decode(topics, data)?,
            })
        };
        inbox.rpc.logs(&self.address, &[&[*CLAIMED]], blocks, read)
    }

    /// The hashes of the blobs that came with a transaction.
    pub(crate) fn blobs_with(&self, transaction: &Word) -> Result<Vec<Word>, L1Error> {
        let asked = json!([shown(transaction)]);
        let answer = self.inbox.rpc.call("eth_getTransactionByHash", &asked)?;
        // Only a transaction with blobs has the list.
        let hashes = answer["blobVersionedHashes"]
            .as_array()
            .into_iter()
            .flatten();
        hashes
            .map(|hash| rpc::bytes(hash)?.try_into().ok())
            .collect::<Option<_>>()
            .ok_or(L1Error::Answer("a transaction's blobs"))
    }

    /// The bonds of the rivals that count against a claim.
    pub(crate) fn rivals(&self, claim: &Claim, head: u64) -> Result<Vec<u64>, L1Error> {
        let (bond, period) = (word(claim.bond), word(claim.period));
        if self.number("rivalCount(uint256,uint256)", &[bond, period])? == 0 {
            return Ok(Vec::new());
        }
        let inbox = &self.inbox;
        let topics = [&[*RIVAL][..], &[bond], &[period]];
        let blocks = inbox.start + claim.since..=inbox.start + head;
        let read = |_: &_, _: &[Word], data: &[u8]| number(data);
        inbox.rpc.logs(&self.address, &topics, blocks, read)
    }

    /// Whether a rival whose bond is gone is still on a claim's list.
    pub(crate) fn can_strike(&self, claim: &Claim, rival: u64) -> Result<bool, L1Error> {
        let data = call(
            "clearRivals(uint256,uint256,uint256[])",
            &[
                Part::Word(word(claim.bond)),
                Part::Word(word(claim.period)),
                words(&[word(rival)]),
            ],
        );
        match self.inbox.rpc.eth_call(&self.address, &data) {
            Ok(_) => Ok(true),
            Err(L1Error::Refused { .. }) => Ok(false),
            Err(error) => Err(error),
        }
    }

    /// Whether anything is in a period.
    pub(crate) fn has_batch(&self, period: u64) -> Result<bool, L1Error> {
        let inbox = &self.inbox;
        let answer = view(
            &inbox.rpc,
            &inbox.address,
            "hasBatch(uint256)",
            &[word(period)],
        )?;
        Ok(answer != [0; 32])
    }

    /// Whether a period with a batch can be claimed in a block that comes
    /// soon after `head`.
    pub(crate) fn is_claimable(&self, period: u64, head: u64) -> Result<bool, L1Error> {
        let inbox = &self.inbox;
        let posted = view(
            &inbox.rpc,
            &inbox.address,
            "reposted(uint256)",
            &[word(period)],
        )?;
        let posted: u64 = number(&posted).ok_or(L1Error::Answer("a block"))?;
        let opened = period * PERIOD_BLOCKS;
        Ok(period_closes(period) <= head
            && head < posted.max(opened) + DATA_BLOCKS
            && head < opened + PERIOD_BLOCKS + EXIT_BLOCKS)
    }

    /// Whether somebody ran the first `slots` slots of a segment from `pre`.
    pub(crate) fn has_reached(
        &self,
        turn: u64,
        segment: u32,
        pre: Word,
        slots: u32,
    ) -> Result<bool, L1Error> {
        let answer = view_bytes(
            &self.inbox.rpc,
            &self.refuter,
            "reached(uint256,uint256,bytes32,uint256)",
            &[word(turn), word(segment.into()), pre, word(slots.into())],
        )?;
        Ok(answer.get(..32) == Some(&word(1)))
    }
}
