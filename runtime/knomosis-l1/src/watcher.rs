// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Whoever watches the claims about state roots, so that no false one settles.
//!
//! It compares each claim with the roots that its own kernel has.  At the
//! first segment after which a claim has another root, it has L1 run that
//! segment, which burns the claimant's bond; a claim that starts from another
//! root than the settled one is burned without that.  If the segment does not
//! fit in one transaction it goes in several, and if it does not run at all,
//! the watcher shows its own claim as a rival.  [`judge`] is Lean's `watch`,
//! of which it is proved that L1 takes what it says (`watch_burns`) and that
//! it lets nothing false through (`isTrue_of_watch_none`).
//!
//! If asked to, it also claims every period under a bond of its own, and
//! settles what can be.  L1 pays for claims that come early, and the watcher
//! collects that every other week, or at once when it does not claim any more.
//!
//! It goes only by what L1 has finalised, which costs some fifteen minutes of
//! the seven days that a claim stands.

use std::collections::BTreeMap;
use std::convert::Infallible;
use std::path::Path;
use std::time::Duration;

use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, ProofError, BLOB_BYTES};
use knomosis_kernel_process::wire::{RootsRequest, SegmentSteps, StepsRequest, WireError};

use crate::blobs::Blobs;
use crate::claims::{self, Claim, ClaimChain, Segment, PERIOD_BLOCKS, RING_PERIODS, STAND_BLOCKS};
use crate::follower::{ActError, FollowError, Host};
use crate::inbox::{Address, Inbox, Word, PERIOD_TURNS, SEGMENT_SLOTS};
use crate::refutation::ClosedTurn;
use crate::rpc::{L1Error, Rpc};
use crate::sender::{blobs_of, Call, SendError, Sender, PATIENCE_BLOCKS};

/// Field elements in a blob.
const BLOB_ELEMENTS: usize = BLOB_BYTES / 32;

/// The most data of a call: nodes take no transaction over 128 KiB.
const MAX_DATA: usize = 120_000;

/// The most gas of a transaction (EIP-7825).
const MAX_GAS: u64 = 1 << 24;

/// More gas than a claim uses.
const CLAIM_GAS: u64 = 500_000;

/// The most blobs in a transaction (EIP-7594).
const TRANSACTION_BLOBS: usize = 6;

/// How often fees are doubled at most.
const MOST_DOUBLINGS: u64 = 6;

/// How many blocks before the newest one the block is that a claim names, so
/// that L1 does not drop it easily.
const NAMED_DEPTH: u64 = 8;

/// How long the watcher lets its pay lie, in periods that have settled since.
/// A record is gone after `RING_PERIODS`, counted in claimed periods.
const COLLECT_PERIODS: u64 = 64;

/// The roots of a period that is final on L1, as the ledger has them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Truth {
    /// The root before the period.
    pub start: Word,
    /// How many segments each of its turns has.
    pub segments: Vec<u32>,
    /// What the blobs of a claim of the period hold, up to its last root.
    pub elements: Vec<Word>,
}

impl Truth {
    /// The roots of a period from those of its turns: for each turn the number
    /// of its segments, the root before it and the ones after each segment.
    #[must_use]
    pub fn new(turns: &[(u32, Vec<Word>)]) -> Option<Self> {
        let mut truth = Self {
            start: *turns.first()?.1.first()?,
            segments: turns.iter().map(|(segments, _)| *segments).collect(),
            elements: Vec::new(),
        };
        for at in truth.places() {
            let (_, roots) = turns.get(usize::try_from(at.turn).ok()?)?;
            let root = roots.get(usize::try_from(at.index).ok()? + 1)?;
            if truth.elements.len() <= at.place() {
                truth.elements.resize(at.place() + 1, [0; 32]);
            }
            truth.elements[at.place()] = *root;
        }
        Some(truth)
    }

    /// The roots of a period that is final, from the kernel behind `host`.
    pub(crate) fn read(host: &mut Host, inbox: &Inbox, period: u64) -> Result<Self, ActError> {
        let mut turns = Vec::new();
        for turn in period * PERIOD_TURNS..(period + 1) * PERIOD_TURNS {
            let text = host.ask(turn, &RootsRequest { turn }.payload())?;
            let roots = RootsRequest::read_answer(&text).map_err(FollowError::from)?;
            let segments = inbox.slots(turn)?.div_ceil(SEGMENT_SLOTS.into()).max(1);
            turns.push((segments.try_into().unwrap_or(u32::MAX), roots));
        }
        let truth = Self::new(&turns).ok_or(WireError::Protocol("not a period's roots"));
        Ok(truth.map_err(FollowError::from)?)
    }

    /// The period's segments, in the order the ledger runs them.
    fn places(&self) -> Vec<Segment> {
        let turns = (0..).zip(&self.segments);
        turns
            .flat_map(|(turn, segments)| (0..*segments).map(move |index| Segment { turn, index }))
            .collect()
    }

    /// The segment before one of the period.
    fn before(&self, at: Segment) -> Option<Segment> {
        if let Some(index) = at.index.checked_sub(1) {
            return Some(Segment { index, ..at });
        }
        let turn = at.turn.checked_sub(1)?;
        let segments = self.segments.get(usize::try_from(turn).ok()?)?;
        let index = segments.checked_sub(1)?;
        Some(Segment { turn, index })
    }

    /// The last segment of the period.
    fn last(&self) -> Option<Segment> {
        let turn = u32::try_from(self.segments.len()).ok()?;
        self.before(Segment { turn, index: 0 })
    }

    /// The first segment after which `element`, what a claim has at each
    /// place, is another root than the ledger's.
    #[must_use]
    pub fn first_false(&self, element: impl Fn(usize) -> Option<Word>) -> Option<Segment> {
        let wrong = |at: &Segment| element(at.place()) != self.elements.get(at.place()).copied();
        self.places().into_iter().find(wrong)
    }
}

/// What is false about a claim.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Falsehood {
    /// It starts from another root than the one that settled.
    Start,
    /// It has another root after this segment, and none before.
    After(Segment),
}

/// What there is to say about a claim when the periods before `marker` have
/// settled, `settled` is the root that did before the claim's period, if it is
/// known, `start` is the ledger's, and `first_false` is
/// [`Truth::first_false`].
///
/// This is `watch` in `LegalKernel/FaultProof/ClaimWatch.lean`, and
/// `tests/claim_watch.rs` holds it to that.
#[must_use]
pub fn judge(
    claim: &Claim,
    marker: u64,
    settled: Option<Word>,
    start: Word,
    first_false: Option<Segment>,
) -> Option<Falsehood> {
    let kept = claim.period == 0 || marker < claim.period + RING_PERIODS;
    if kept && settled.is_some_and(|root| root != claim.start) {
        Some(Falsehood::Start)
    } else if claim.since != 0 && marker <= claim.period && claim.start == start {
        first_false.map(Falsehood::After)
    } else {
        None
    }
}

/// What a transaction is for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Due {
    /// Burning the bond of a claim of a period.
    Burn(u64, u64),
    /// Running so many slots of a segment of a turn.
    Advance(u64, u32, u32),
    /// Showing a rival of a bond's claim of a period.
    Rival(u64, u64),
    /// Settling a period.
    Settle(u64),
    /// Claiming a period with the blobs from this one on.
    Claim(u64, usize),
    /// Taking the pay for claims, the oldest of which is of a period.
    Collect(u64),
}

/// A claim that L1 has finalised.
struct Seen {
    claim: Claim,
    /// Whether its blobs were read.
    judged: bool,
    /// The first segment with a false root, if they have one.
    first_false: Option<Segment>,
    /// Whether the log says that it is false.
    told: bool,
}

/// What a watcher does with a key.
#[derive(Debug)]
struct Party {
    sender: Sender<Due>,
    /// Where transactions go at first, so that one that comes too late costs
    /// nothing.
    private: Option<Rpc>,
    /// Whether to claim.
    claims: bool,
    /// The bond it claims under.
    bond: Option<u64>,
    /// What was sent last, and in which block first.
    sent: Option<(Due, u64)>,
    /// The most gas it puts in a transaction.
    max_gas: u64,
}

/// Whoever watches the claims.
#[derive(Debug)]
pub struct Watcher {
    chain: ClaimChain,
    blobs: Blobs,
    party: Option<Party>,
}

impl Watcher {
    /// Watch the claims about what is in an inbox, and only report the false
    /// ones.
    ///
    /// # Errors
    ///
    /// The node does not answer, or there is no claim chain.
    pub fn new(inbox: Inbox, blobs: Blobs) -> Result<Self, L1Error> {
        Ok(Self {
            chain: ClaimChain::open(inbox)?,
            blobs,
            party: None,
        })
    }

    /// Refute them with a key, whose transactions go to the node `private`
    /// first, if there is one; and claim every period too, if `claims`.
    #[must_use]
    pub fn acting(mut self, key: ActionKey, private: Option<Rpc>, claims: bool) -> Self {
        self.party = Some(Party {
            sender: Sender::new(key),
            private,
            claims,
            bond: None,
            sent: None,
            max_gas: MAX_GAS,
        });
        self
    }

    /// Put less gas in a transaction than L1 takes.
    #[must_use]
    pub fn with_max_gas(mut self, gas: u64) -> Self {
        if let Some(party) = &mut self.party {
            party.max_gas = gas.min(MAX_GAS);
        }
        self
    }

    /// Watch for ever, by the kernel behind the host's `--l1-socket`.  Whatever
    /// fails is tried again after `poll`.
    pub fn watch(mut self, socket: &Path, poll: Duration) -> ! {
        loop {
            let Err(error) = self.session(socket, poll);
            tracing::warn!(%error, "not watching claims; trying again");
            std::thread::sleep(poll);
        }
    }

    /// Watch over one connection until something fails: a round for each new
    /// block.
    fn session(&mut self, socket: &Path, poll: Duration) -> Result<Infallible, ActError> {
        let settled = self.chain.final_marker()?;
        let mut session = Session {
            watcher: self,
            host: Host::connect(socket)?,
            // A claim comes after its period, and nothing burns or pays for
            // older ones.
            read: settled.saturating_sub(RING_PERIODS) * PERIOD_BLOCKS,
            settled,
            claims: BTreeMap::new(),
            unpaid: BTreeMap::new(),
            blobs: BTreeMap::new(),
            truths: BTreeMap::new(),
        };
        loop {
            let head = session.watcher.chain.inbox.head()?;
            session.round(head)?;
            while session.watcher.chain.inbox.head()? == head {
                std::thread::sleep(poll);
            }
        }
    }
}

/// What the watcher knows of the claims that have not settled long ago.
struct Session<'a> {
    watcher: &'a mut Watcher,
    host: Host,
    /// The first block whose claims were not read.
    read: u64,
    /// The first period that has not settled for good.
    settled: u64,
    /// The claims by period and bond.
    claims: BTreeMap<(u64, u64), Seen>,
    /// The own ones that have settled and are to be paid.
    unpaid: BTreeMap<(u64, u64), Claim>,
    /// The last block that each of their blobs came with.  A claim may have
    /// the blobs of an earlier one, or bring the same ones again after beacon
    /// nodes have dropped those.
    blobs: BTreeMap<Word, u64>,
    truths: BTreeMap<u64, Truth>,
}

/// A call that may be sent, with the gas for it.
struct Ready {
    due: Due,
    to: Address,
    data: Vec<u8>,
    gas: u64,
}

impl Session<'_> {
    /// Judge what L1 has finalised, and send what is due.
    fn round(&mut self, head: u64) -> Result<(), ActError> {
        let chain = &self.watcher.chain;
        if chain.is_closed()? {
            return Ok(());
        }
        // What is read after this is no older than what is final here.
        let finalised = chain.inbox.finalised()?;
        let marker = chain.marker()?;
        // Only what is final goes for good: L1 may take back the rest.
        self.settled = chain.final_marker()?;
        self.read_claims(finalised)?;
        // What the contract has forgotten by now cannot be judged or paid.
        let is_kept = |period: u64| marker < period + RING_PERIODS;
        self.claims.retain(|(period, _), _| is_kept(*period));
        self.unpaid.retain(|(period, _), _| is_kept(*period));
        let settled = self.settled;
        self.truths.retain(|period, _| settled <= *period);

        // The kernel says which turns are final, and may be behind.
        let ready = self.host.standing()?.settled / PERIOD_TURNS;
        let keys: Vec<_> = self.claims.keys().copied().collect();
        for key in keys {
            if key.0 < ready {
                let acted = self.refute(key, marker, head);
                match unless_host(acted)? {
                    Some(true) => return Ok(()),
                    Some(false) => {}
                    None => tracing::warn!(period = key.0, bond = key.1, "claim not judged"),
                }
            }
        }
        let Some(party) = &self.watcher.party else {
            return Ok(());
        };
        let claims = party.claims;
        if claims && (self.settle(marker, ready, head)? || self.claim(marker, ready, head)?) {
            return Ok(());
        }
        let patience = if claims { COLLECT_PERIODS } else { 0 };
        self.collect(patience, head)
    }

    /// Read the claims up to a block that is final.
    fn read_claims(&mut self, finalised: u64) -> Result<(), L1Error> {
        while self.read <= finalised {
            let last = finalised.min(self.read + PERIOD_BLOCKS - 1);
            for made in self.watcher.chain.claims(self.read, last)? {
                for blob in self.watcher.chain.blobs_with(&made.transaction)? {
                    self.blobs.insert(blob, made.block);
                }
                let seen = Seen {
                    judged: false,
                    first_false: None,
                    told: false,
                    claim: made.claim,
                };
                let key = (seen.claim.period, seen.claim.bond);
                self.claims.insert(key, seen);
            }
            self.read = last + 1;
        }
        Ok(())
    }

    /// The roots of a period that is final.
    fn truth(&mut self, period: u64) -> Result<&Truth, ActError> {
        if !self.truths.contains_key(&period) {
            let truth = Truth::read(&mut self.host, &self.watcher.chain.inbox, period)?;
            self.truths.insert(period, truth);
        }
        Ok(&self.truths[&period])
    }

    /// What is false about a claim of a period that is final.
    fn judge(&mut self, key: (u64, u64), marker: u64) -> Result<Option<Falsehood>, ActError> {
        let period = key.0;
        let settled = match period {
            // The contract has the root that this ledger starts from.
            0 => Some(self.truth(0)?.start),
            _ if period <= marker => Some(self.watcher.chain.settled_before(period)?),
            _ => None,
        };
        if period < marker {
            // Its roots do not matter any more.
            let claim = &self.claims[&key].claim;
            return Ok(judge(claim, marker, settled, claim.start, None));
        }
        let start = self.truth(period)?.start;
        let seen = &self.claims[&key];
        let claim = &seen.claim;
        if !seen.judged && claim.since != 0 && claim.start == start {
            let blobs = (0..claim.blobs.len()).map(|blob| self.blob(key, blob));
            let blobs = blobs.collect::<Result<Vec<_>, _>>()?;
            let first_false = self.truths[&period].first_false(|place| {
                let blob = blobs.get(place / BLOB_ELEMENTS)?.blob();
                blob.chunks(32).nth(place % BLOB_ELEMENTS)?.try_into().ok()
            });
            if let Some(seen) = self.claims.get_mut(&key) {
                (seen.judged, seen.first_false) = (true, first_false);
            }
        }
        let seen = &self.claims[&key];
        let (claim, first_false) = (&seen.claim, seen.first_false);
        Ok(judge(claim, marker, settled, start, first_false))
    }

    /// One of the blobs of a claim.
    fn blob(&self, key: (u64, u64), blob: usize) -> Result<BlobProver, L1Error> {
        let hash = &self.claims[&key].claim.blobs[blob];
        let block = self.blobs.get(hash);
        let block = block.ok_or(L1Error::Answer("the claim that a blob came with"))?;
        let root = self.watcher.chain.inbox.beacon_root(*block)?;
        self.watcher.blobs.blob(&root, hash)
    }

    /// The opening of the root that a claim has after a segment, or `None` if
    /// it has no blob for it.
    fn opening(&self, key: (u64, u64), at: Segment) -> Result<Option<Vec<u8>>, ActError> {
        let blob = at.place() / BLOB_ELEMENTS;
        if self.claims[&key].claim.blobs.len() <= blob {
            return Ok(None);
        }
        let blob = self.blob(key, blob)?;
        Ok(Some(opened(&blob, at.place() % BLOB_ELEMENTS)?))
    }

    /// Burn the bond of a claim if that is false, and say whether something is
    /// under way.
    fn refute(&mut self, key: (u64, u64), marker: u64, head: u64) -> Result<bool, ActError> {
        let Some(falsehood) = self.judge(key, marker)? else {
            if key.0 < self.settled {
                self.keep_if_paid(key)?;
                self.claims.remove(&key);
            }
            return Ok(false);
        };
        let (period, bond) = key;
        let claim = &self.claims[&key].claim;
        if !self.watcher.chain.is_claim(claim)? {
            if !self.watcher.chain.was_claim(claim)? {
                self.claims.remove(&key);
            }
            return Ok(false);
        }
        if let Some(seen) = self.claims.get_mut(&key).filter(|seen| !seen.told) {
            seen.told = true;
            tracing::warn!(period, bond, ?falsehood, "a false claim");
        }
        if self.watcher.party.is_none() {
            return Ok(false);
        }
        let due = Due::Burn(period, bond);
        let ready = match falsehood {
            Falsehood::Start => {
                let data = claims::burn_start(&self.claims[&key].claim);
                self.watcher.ready(due, self.watcher.chain.address, data)?
            }
            Falsehood::After(at) => self.refutation(key, at)?,
        };
        if let Some(ready) = ready {
            return Ok(!self.watcher.send(ready, &[], head)?);
        }
        tracing::error!(period, bond, "L1 takes nothing against a false claim");
        Ok(false)
    }

    /// The next transaction that shows L1 a segment after which a claim has
    /// the first false root.
    fn refutation(&mut self, key: (u64, u64), at: Segment) -> Result<Option<Ready>, ActError> {
        let (period, bond) = key;
        let chain = self.watcher.chain.clone();
        let claim = self.claims[&key].claim.clone();
        let due = Due::Burn(period, bond);
        let Some(post) = self.opening(key, at)? else {
            let data = claims::refute(&claim, at, &[], &[], &[]);
            return Ok(self.watcher.ready(due, chain.address, data)?);
        };
        let truth = self.truth(period)?;
        let (before, start) = (truth.before(at), truth.start);
        let pre_root = before.map_or(start, |before| truth.elements[before.place()]);
        let pre = match before {
            Some(before) => self.opening(key, before)?.unwrap_or_default(),
            None => Vec::new(),
        };
        let turn = period * PERIOD_TURNS + u64::from(at.turn);
        let closed = ClosedTurn::read(&chain.inbox, &self.watcher.blobs, turn)?;
        let steps = StepsRequest {
            segment: at.index,
            turn: closed.request(),
        };
        let steps = self.host.ask(turn, &steps.payload())?;
        let steps = SegmentSteps::parse(&steps).map_err(FollowError::from)?;

        // Somebody may have run some of its slots.
        let mut from = SEGMENT_SLOTS - 1;
        while 0 < from && !chain.has_reached(turn, at.index, pre_root, from)? {
            from -= 1;
        }
        let whole = closed.witness(at.index, from..SEGMENT_SLOTS, &steps)?;
        let data = claims::refute(&claim, at, &pre, &post, &whole);
        if let Some(ready) = self.watcher.ready(due, chain.address, data)? {
            return Ok(Some(ready));
        }
        for to in (from + 1..SEGMENT_SLOTS).rev() {
            let some = closed.witness(at.index, from..to, &steps)?;
            let data = claims::advance(turn, at.index, pre_root, to, &some);
            let due = Due::Advance(turn, at.index, to);
            if let Some(ready) = self.watcher.ready(due, chain.refuter, data)? {
                return Ok(Some(ready));
            }
        }
        // That cannot be, but an own claim still keeps this one from settling.
        let own = self.watcher.party.as_ref().and_then(|party| party.bond);
        let own = own.map(|own| (period, own));
        let Some(own) = own.filter(|own| self.is_true(*own)) else {
            return Ok(None);
        };
        let of_own = self.opening(own, at)?.unwrap_or_default();
        let data = claims::show_rival(&claim, &self.claims[&own].claim, at, &post, &of_own);
        let due = Due::Rival(period, bond);
        Ok(self.watcher.ready(due, chain.address, data)?)
    }

    /// Whether a claim was found true.
    fn is_true(&self, key: (u64, u64)) -> bool {
        let (Some(seen), Some(truth)) = (self.claims.get(&key), self.truths.get(&key.0)) else {
            return false;
        };
        seen.judged && seen.first_false.is_none() && seen.claim.start == truth.start
    }

    /// The claims of a period that were found true.
    fn true_claims(&self, period: u64) -> Vec<(u64, u64)> {
        let of_period = self.claims.range((period, 0)..=(period, u64::MAX));
        let keys = of_period.map(|(key, _)| *key);
        keys.filter(|key| self.is_true(*key)).collect()
    }

    /// Settle the first period that is not, if that can be, and say whether it
    /// is under way.
    fn settle(&mut self, marker: u64, ready: u64, head: u64) -> Result<bool, ActError> {
        if ready <= marker {
            return Ok(false);
        }
        let chain = self.watcher.chain.clone();
        let due = Due::Settle(marker);
        if !chain.has_batch(marker)? {
            let data = claims::settle_empty();
            return self.watcher.send_if_ready(due, chain.address, data, head);
        }
        for key in self.true_claims(marker) {
            let claim = self.claims[&key].claim.clone();
            if head < claim.since + STAND_BLOCKS || !chain.is_claim(&claim)? {
                continue;
            }
            let Some(last) = self.truth(marker)?.last() else {
                continue;
            };
            let opening = self.opening(key, last)?.unwrap_or_default();
            let mut dead = Vec::new();
            for rival in chain.rivals(&claim, head)? {
                if !dead.contains(&rival) && chain.can_strike(&claim, rival)? {
                    dead.push(rival);
                }
            }
            let data = claims::settle(&claim, &opening, &dead);
            if self.watcher.send_if_ready(due, chain.address, data, head)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Claim the first period that is final and not claimed under the own
    /// bond, and say whether that is under way.
    fn claim(&mut self, marker: u64, ready: u64, head: u64) -> Result<bool, ActError> {
        let Some(bond) = self.watcher.bond(head)? else {
            return Ok(false);
        };
        let chain = self.watcher.chain.clone();
        // Whatever is not final yet is judged first.
        let recent = chain.claims(self.read, head)?;
        for period in marker..ready {
            let recent = recent.iter().map(|made| &made.claim);
            let mut recent = recent.filter(|claim| claim.period == period).rev();
            let made = recent.clone().find(|claim| claim.bond == bond);
            let made = made.or_else(|| Some(&self.claims.get(&(period, bond))?.claim));
            let waiting = made.filter(|claim| claim.since == 0).cloned();
            if waiting.is_none() && (made.is_some() || recent.next().is_some())
                || !chain.has_batch(period)?
                || !chain.is_claimable(period, head)?
            {
                continue;
            }
            let named = head - NAMED_DEPTH.min(head);
            let named = (chain.inbox.start + named, chain.inbox.block_hash(named)?);
            if waiting.is_none() {
                for key in self.true_claims(period) {
                    let data = claims::join(bond, &self.claims[&key].claim, named);
                    let due = Due::Claim(period, 0);
                    if self.watcher.send_if_ready(due, chain.address, data, head)? {
                        return Ok(true);
                    }
                }
            }
            let truth = self.truth(period)?;
            let sent = waiting.as_ref().map_or(0, |claim| claim.blobs.len());
            let left = truth.elements.chunks(BLOB_ELEMENTS).skip(sent);
            let is_last = left.len() <= TRANSACTION_BLOBS;
            let now: Vec<Word> = left.take(TRANSACTION_BLOBS).flatten().copied().collect();
            let data = match &waiting {
                None => claims::claim(bond, period, truth.start, named, is_last),
                Some(claim) => claims::add_blobs(claim, is_last),
            };
            let ready = Ready {
                due: Due::Claim(period, sent),
                to: chain.address,
                data,
                gas: CLAIM_GAS,
            };
            if !self.watcher.send(ready, &blobs_of(&now.concat())?, head)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Remember a true claim that has settled, if it is the watcher's own and
    /// L1 pays for it.
    fn keep_if_paid(&mut self, key: (u64, u64)) -> Result<(), L1Error> {
        let Some(party) = &self.watcher.party else {
            return Ok(());
        };
        let (claim, owner) = (&self.claims[&key].claim, party.sender.address());
        if claim.is_paid() && self.watcher.chain.is_locked(key.1, &owner)? {
            self.unpaid.insert(key, claim.clone());
        }
        Ok(())
    }

    /// Take the pay for the own claims that L1 would pay for now, if the oldest
    /// one has been left for `patience` periods.
    fn collect(&mut self, patience: u64, head: u64) -> Result<(), ActError> {
        let oldest = self.unpaid.first_key_value();
        if oldest.is_none_or(|((period, _), _)| self.settled <= period + patience) {
            return Ok(());
        }
        let chain = self.watcher.chain.clone();
        let (mut gone, mut due) = (Vec::new(), Vec::new());
        for (key, claim) in &self.unpaid {
            // The contract forgets a claim when it pays for it.
            if !chain.was_claim(claim)? {
                gone.push(*key);
            } else if self.watcher.can_collect(claim)? {
                due.push(*key);
            }
        }
        for key in gone {
            self.unpaid.remove(&key);
        }
        // Later rounds take what does not fit in one transaction.
        while let Some((oldest, _)) = due.first() {
            let claims: Vec<_> = due.iter().map(|key| &self.unpaid[key]).collect();
            let (oldest, data) = (Due::Collect(*oldest), claims::collect(&claims));
            if let Some(ready) = self.watcher.ready(oldest, chain.address, data)? {
                self.watcher.send(ready, &[], head)?;
                break;
            }
            due.truncate(due.len() / 2);
        }
        Ok(())
    }
}

/// The opening of an element, as the contract takes it.
fn opened(blob: &BlobProver, element: usize) -> Result<Vec<u8>, ProofError> {
    // The precompile's input begins with the hash and the point.
    Ok(blob.open_element(element)?.precompile_input()[64..].to_vec())
}

/// Log what went wrong with one claim, unless the host is gone, so that the
/// others are still judged.
fn unless_host(result: Result<bool, ActError>) -> Result<Option<bool>, ActError> {
    match result {
        Ok(acted) => Ok(Some(acted)),
        Err(ActError::Send(error)) => {
            tracing::warn!(%error, "trying again");
            Ok(None)
        }
        Err(error) => Err(error),
    }
}

impl Watcher {
    /// A call, if L1 would take it and it fits in a transaction.
    fn ready(&self, due: Due, to: Address, data: Vec<u8>) -> Result<Option<Ready>, L1Error> {
        let Some(party) = self.party.as_ref().filter(|_| data.len() <= MAX_DATA) else {
            return Ok(None);
        };
        let rpc = &self.chain.inbox.rpc;
        let gas = rpc.gas_of(&party.sender.address(), &to, 0, &data)?;
        let gas = gas.filter(|gas| *gas <= party.max_gas);
        Ok(gas.map(|gas| Ready {
            due,
            to,
            data,
            // The next block may need a little more.
            gas: (gas + gas / 8).min(MAX_GAS),
        }))
    }

    /// Send a call unless it has landed, and return whether it has.  If it has
    /// and is still due, it failed, and is sent again next time.
    fn send(&mut self, ready: Ready, blobs: &[BlobProver], head: u64) -> Result<bool, SendError> {
        let Some(party) = &mut self.party else {
            return Ok(true);
        };
        let since = match party.sent {
            Some((due, since)) if due == ready.due => since,
            _ => head,
        };
        party.sent = Some((ready.due, since));
        let doublings = (head.saturating_sub(since) / PATIENCE_BLOCKS).min(MOST_DOUBLINGS);
        let private = party.private.as_ref().filter(|_| doublings == 0);
        let call = Call {
            due: ready.due,
            to: ready.to,
            gas_limit: ready.gas,
            data: ready.data,
            value: 0,
            blobs,
        };
        let doublings = doublings.try_into().unwrap_or(0);
        let landed = party
            .sender
            .send(&self.chain.inbox, private, call, doublings)?;
        if landed {
            party.sender.forget();
            party.sent = None;
        }
        Ok(landed)
    }

    /// Whether L1 would pay for a claim now, which it does a day after the
    /// period has settled.
    fn can_collect(&self, claim: &Claim) -> Result<bool, L1Error> {
        let data = claims::collect(&[claim]);
        let ready = self.ready(Due::Collect(claim.period), self.chain.address, data)?;
        Ok(ready.is_some())
    }

    /// Send a call if L1 would take it, and say whether it is under way.
    fn send_if_ready(
        &mut self,
        due: Due,
        to: Address,
        data: Vec<u8>,
        head: u64,
    ) -> Result<bool, ActError> {
        match self.ready(due, to, data)? {
            Some(ready) => Ok(!self.send(ready, &[], head)?),
            None => Ok(false),
        }
    }

    /// The bond to claim under, which the operator has locked.
    fn bond(&mut self, head: u64) -> Result<Option<u64>, L1Error> {
        let Some(party) = &mut self.party else {
            return Ok(None);
        };
        let owner = party.sender.address();
        if let Some(bond) = party.bond {
            if self.chain.is_locked(bond, &owner)? {
                return Ok(Some(bond));
            }
        }
        let bond = self.chain.bond_of(&owner, head)?;
        if bond.is_none() {
            tracing::warn!("claiming nothing: the key's address has no bond locked");
        }
        party.bond = bond;
        Ok(bond)
    }
}
