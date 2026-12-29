// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Deals between two accounts, and the juries that settle a dispute: the
//! Rust mirror of `LegalKernel/Deals/Action.lean` and of the records in
//! `LegalKernel/Deals/State.lean`, carried by the events 35 to 42.
//!
//! The field order is the kernel's encoding order
//! (`LegalKernel/Encoding/Deals.lean`).  What a pool or a deal holds is
//! below [`SIZE_LIMIT`], so a `u128` has room for every sum here.  What an
//! action names besides can be any amount.

use sha3::{Digest, Keccak256};

use crate::event::{ActorId, Amount, ResourceId};

/// The number of a jury pool.
pub type PoolId = u64;

/// A deal's name: its payer, and the payer's number for it.
pub type DealId = (ActorId, u64);

/// No pool and no deal holds as much (Lean's `Swaps.sizeLimit`).
pub const SIZE_LIMIT: u128 = 1 << 112;

/// Turns in a day.
pub const DAY_TURNS: u64 = 240;

/// Turns in a period, for which L1 draws once.
pub const DRAW_TURNS: u64 = 60;

/// Turns to answer the other side's offer.
pub const ANSWER_TURNS: u64 = 3 * DAY_TURNS;

/// Turns that the jurors drawn first have to themselves.
pub const FIRST_SET_TURNS: u64 = 7 * DAY_TURNS;

/// Turns after which more seats open, once those are over.
pub const SPARE_TURNS: u64 = DAY_TURNS / 2;

/// Turns that a jury has to decide.
pub const JURY_TURNS: u64 = 10 * DAY_TURNS;

/// Turns between joining a pool and the first case.
pub const STANDING_TURNS: u64 = 28 * DAY_TURNS;

/// Three jurors, and fifteen on appeal.
#[must_use]
pub const fn jury_size(appeal: bool) -> u64 {
    if appeal {
        15
    } else {
        3
    }
}

/// The two sides of a deal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Side {
    /// Whoever pays, or its agent.
    Payer,
    /// Whoever is paid.
    Payee,
}

impl Side {
    /// The side across.
    #[must_use]
    pub const fn other(self) -> Self {
        match self {
            Self::Payer => Self::Payee,
            Self::Payee => Self::Payer,
        }
    }
}

/// What the two sides of a deal agree on.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Terms {
    /// The hash of the agreement.
    pub agreement: [u8; 32],
    /// What is paid.
    pub resource: ResourceId,
    /// Who pays: an account, or a room's treasury.
    pub payer: ActorId,
    /// Who acts for the payer.
    pub agent: ActorId,
    /// Who is paid.
    pub payee: ActorId,
    /// The pool whose jurors decide.
    pub pool: PoolId,
    /// The whole amount.
    pub amount: u128,
    /// The payee's part if nobody decides.
    pub fallback: u128,
    /// The turn from which that applies to a deal nobody contested.
    pub last: u64,
    /// The least that a juror of the first jury is paid.
    pub min_pay: u128,
}

impl Terms {
    /// The most that a jury of three can cost a side, which it deposits.
    #[must_use]
    pub fn deposit(&self) -> u128 {
        3 * self.min_pay.max(self.amount / 30)
    }
}

/// A pool of jurors.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct JuryPool {
    /// The account that fills the places.
    pub keeper: ActorId,
    /// How many places there are.
    pub places: u64,
    /// What its deals are paid in.
    pub resource: ResourceId,
    /// The largest deal it takes.
    pub max_deal: u128,
}

/// A place in a pool, which is one juror's for good.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Place {
    /// The juror.
    pub actor: ActorId,
    /// The turn it joined in.
    pub since: u64,
    /// The turn it left in.
    pub left: Option<u64>,
    /// The turn the keeper removed it in.
    pub removed: Option<u64>,
}

impl Place {
    /// Whether the juror may sit in a round that began in turn `start`, of a
    /// deal opened in turn `opened`.
    #[must_use]
    pub fn sits(&self, opened: u64, start: u64) -> bool {
        self.since.saturating_add(STANDING_TURNS) <= opened
            && self.removed.is_none_or(|t| opened <= t)
            && self.left.is_none_or(|t| start < t)
    }
}

/// A jury at work: the first, or the one of an appeal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct JuryRound {
    /// The turn the case or the appeal was complete in.
    pub start: u64,
    /// Votes for the payer's offer.
    pub for_payer: u64,
    /// Votes for the payee's offer.
    pub for_payee: u64,
    /// When one side had enough votes, and which.
    pub decided: Option<(u64, Side)>,
}

impl JuryRound {
    /// A new round.
    #[must_use]
    pub const fn begin(now: u64) -> Self {
        Self {
            start: now,
            for_payer: 0,
            for_payee: 0,
            decided: None,
        }
    }

    /// The votes cast.
    #[must_use]
    pub const fn cast(&self) -> u64 {
        self.for_payer.saturating_add(self.for_payee)
    }

    /// The period whose randomness draws the jurors.
    #[must_use]
    pub const fn draw_period(&self) -> u64 {
        self.start / DRAW_TURNS + 2
    }

    /// The seats open in turn `now`: one for each juror, and from the seventh
    /// day after the draw a few more each half day.
    #[must_use]
    pub const fn seats(&self, appeal: bool, now: u64) -> u64 {
        let shared = self.draw_period() * DRAW_TURNS + FIRST_SET_TURNS;
        let spares = (now.saturating_add(SPARE_TURNS)).saturating_sub(shared) / SPARE_TURNS;
        jury_size(appeal) + spares * if appeal { 3 } else { 1 }
    }

    /// The round with one more vote.  The vote that makes a majority decides.
    #[must_use]
    pub fn vote(mut self, appeal: bool, now: u64, side: Side) -> Self {
        let votes = match side {
            Side::Payer => &mut self.for_payer,
            Side::Payee => &mut self.for_payee,
        };
        *votes = votes.saturating_add(1);
        if self.decided.is_none() && jury_size(appeal) < votes.saturating_mul(2) {
            self.decided = Some((now, side));
        }
        self
    }
}

/// How a deal ends.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Outcome {
    /// The payee's part.
    pub share: u128,
    /// The side a jury rejected.
    pub loser: Option<Side>,
}

/// What closing a deal pays.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Payout {
    /// What the payer gets.
    pub to_payer: u128,
    /// What the payee gets.
    pub to_payee: u128,
    /// What the appellant gets: the rest of the bond.
    pub to_appellant: u128,
}

/// An open deal.  Both offers are the payee's part.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Deal {
    /// What the sides agreed on.
    pub terms: Terms,
    /// The turn it was opened in.
    pub opened: u64,
    /// How many places its pool had then.
    pub places: u64,
    /// The payee has accepted.
    pub accepted: bool,
    /// What the payer offers.
    pub by_payer: Option<u128>,
    /// What the payee asks.
    pub by_payee: Option<u128>,
    /// The turn of the first offer.
    pub offered: u64,
    /// The first jury.
    pub first: Option<JuryRound>,
    /// The appeal's jury, and who appealed.
    pub appeal: Option<(JuryRound, ActorId)>,
}

impl Deal {
    /// A deal nobody has accepted yet.
    #[must_use]
    pub const fn open(terms: Terms, now: u64, places: u64) -> Self {
        Self {
            terms,
            opened: now,
            places,
            accepted: false,
            by_payer: None,
            by_payee: None,
            offered: 0,
            first: None,
            appeal: None,
        }
    }

    /// What a side offers.
    #[must_use]
    pub const fn offer(&self, side: Side) -> Option<u128> {
        match side {
            Side::Payer => self.by_payer,
            Side::Payee => self.by_payee,
        }
    }

    /// The side an account acts for.
    #[must_use]
    pub fn side_of(&self, account: ActorId) -> Option<Side> {
        if account == self.terms.agent {
            Some(Side::Payer)
        } else if account == self.terms.payee {
            Some(Side::Payee)
        } else {
            None
        }
    }

    /// The jury that sits now, and whether it is the appeal's.
    #[must_use]
    pub fn jury(&self) -> Option<(bool, JuryRound)> {
        let appeal = self.appeal.map(|(round, _)| (true, round));
        appeal.or(self.first.map(|round| (false, round)))
    }

    /// The place drawn for a seat of the first jury or of the appeal's, from
    /// the draw of the round's [`JuryRound::draw_period`].  `None` of a pool
    /// that had no places.
    #[must_use]
    pub fn drawn(&self, random: u64, number: u64, appeal: bool, seat: u64) -> Option<u64> {
        let mut hash = Keccak256::new();
        for n in [random, self.terms.payer, number, u64::from(appeal), seat] {
            hash.update([crate::decoder::CBE_TAG_UINT]);
            hash.update(n.to_le_bytes());
        }
        let places = u128::from(self.places);
        hash.finalize()
            .iter()
            .try_fold(0, |n: u128, b| {
                (n * 256 + u128::from(*b)).checked_rem(places)
            })
            .and_then(|n| n.try_into().ok())
    }

    /// How far the offers are apart.
    fn gap(&self) -> u128 {
        let [asked, offered] = [self.by_payee, self.by_payer].map(Option::unwrap_or_default);
        asked.saturating_sub(offered)
    }

    /// What a juror of the first jury gets: a thirtieth of the gap, so three
    /// get a tenth.
    #[must_use]
    pub fn pay(&self) -> u128 {
        self.terms.min_pay.max(self.gap() / 30)
    }

    /// What an appeal costs at most.
    #[must_use]
    pub fn bond(&self) -> u128 {
        7 * self.pay()
    }

    /// What a juror gets.  Those of an appeal share its bond.
    #[must_use]
    pub fn juror_pay(&self, appeal: bool) -> u128 {
        if appeal {
            self.bond() / u128::from(jury_size(true))
        } else {
            self.pay()
        }
    }

    /// The outcome if a jury picks `winner`'s offer.
    fn rule(&self, winner: Side) -> Outcome {
        Outcome {
            share: self.offer(winner).unwrap_or_default(),
            loser: Some(winner.other()),
        }
    }

    /// How the deal ends, once that is final in turn `now`.
    #[must_use]
    pub fn outcome(&self, now: u64) -> Option<Outcome> {
        let after = |turn: u64, wait: u64| turn.saturating_add(wait) <= now;
        let settled = |share| Outcome { share, loser: None };
        let fallback = if self.accepted {
            self.terms.fallback
        } else {
            0
        };
        let Some(first) = self.first else {
            return match (self.by_payer, self.by_payee) {
                (None, None) => (self.terms.last <= now).then_some(settled(fallback)),
                (Some(x), None) | (None, Some(x)) => {
                    after(self.offered, ANSWER_TURNS).then_some(settled(x))
                }
                (Some(b), Some(a)) => Some(settled(u128::midpoint(a, b))),
            };
        };
        let Some((turn, winner)) = first.decided else {
            return after(first.start, JURY_TURNS).then_some(settled(self.terms.fallback));
        };
        match self.appeal {
            None => after(turn, DAY_TURNS).then_some(self.rule(winner)),
            Some((second, _)) => match second.decided {
                // The other jurors may still vote for a day, and are paid.
                Some((turn, winner)) => (after(turn, DAY_TURNS)
                    || second.cast() >= jury_size(true)
                    || after(second.start, JURY_TURNS))
                .then_some(self.rule(winner)),
                None => after(second.start, JURY_TURNS).then_some(self.rule(winner)),
            },
        }
    }

    /// How the deal ends if a side gives it up now, which it can as long as no
    /// jury sits: the payer takes the payee's offer, or pays everything; the
    /// payee takes the payer's, or nothing.
    #[must_use]
    pub fn give_up(&self, side: Side) -> Option<Outcome> {
        let share = match side {
            Side::Payer if !self.accepted => 0,
            Side::Payer => self.by_payee.unwrap_or(self.terms.amount),
            Side::Payee => self.by_payer.unwrap_or_default(),
        };
        let loser = None;
        self.first.is_none().then_some(Outcome { share, loser })
    }

    /// Who gets what is left of the bond.
    #[must_use]
    pub fn appellant(&self) -> ActorId {
        self.appeal.map_or(self.terms.payee, |(_, account)| account)
    }

    /// What closing the deal with this outcome pays.
    #[must_use]
    pub fn payout(&self, outcome: &Outcome) -> Payout {
        let fee = self.pay() * u128::from(self.first.map_or(0, |r| r.cast()));
        let owes = |side| match outcome.loser {
            Some(loser) if loser == side => fee,
            Some(_) => 0,
            None if side == Side::Payee => fee / 2,
            None => fee - fee / 2,
        };
        let deposit = self.terms.deposit();
        let payee_deposit = self.by_payee.map_or(0, |_| deposit);
        Payout {
            to_payer: (self.terms.amount.saturating_sub(outcome.share) + deposit)
                .saturating_sub(owes(Side::Payer)),
            to_payee: (outcome.share + payee_deposit).saturating_sub(owes(Side::Payee)),
            to_appellant: self.appeal.map_or(0, |(round, _)| {
                self.bond()
                    .saturating_sub(self.juror_pay(true) * u128::from(round.cast()))
            }),
        }
    }

    /// The deal after a side's offer.  The second offer begins the case,
    /// unless the offers are no further apart than a jury costs.
    #[must_use]
    pub fn after_offer(mut self, side: Side, now: u64, share: u128) -> Self {
        match side {
            Side::Payer => self.by_payer = Some(share),
            Side::Payee => self.by_payee = Some(share),
        }
        if self.offer(side.other()).is_none() {
            self.offered = now;
        } else if self.gap() > 3 * self.terms.min_pay {
            self.first = Some(JuryRound::begin(now));
        }
        self
    }
}

/// One of the eight things an account may do about deals.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DealAction {
    /// Open a pool of jurors, which the signer keeps.
    OpenPool {
        /// The pool.
        pool: PoolId,
        /// What its deals are paid in.
        resource: ResourceId,
        /// The largest deal it takes.
        max_deal: u128,
    },
    /// Give the next place to a juror.
    SetPlace {
        /// The pool.
        pool: PoolId,
        /// The place.
        place: u64,
        /// The juror, or 0 where the one who has it leaves or is removed.
        juror: ActorId,
    },
    /// Open the signer's deal, and pay the amount and a deposit into court.
    Open {
        /// The signer's number for it.
        number: u64,
        /// The terms.
        terms: Terms,
    },
    /// The payee accepts.
    Accept {
        /// The deal.
        deal: DealId,
    },
    /// A side files its split.
    Offer {
        /// The deal.
        deal: DealId,
        /// The payee's part.
        share: Amount,
        /// The hash of the side's file.
        file: [u8; 32],
        /// The deal's resource.
        resource: ResourceId,
        /// What the side deposits.
        deposit: Amount,
    },
    /// The juror drawn for a seat votes, and is paid.
    Ballot {
        /// The deal.
        deal: DealId,
        /// Its pool.
        pool: PoolId,
        /// Whether the seat is in the appeal's jury.
        on_appeal: bool,
        /// The seat.
        seat: u64,
        /// The juror's place.
        place: u64,
        /// The period whose draw gave the seat to the place.
        period: u64,
        /// What L1 drew for it.
        random: u64,
        /// Whose offer the juror picks.
        choice: Side,
        /// The deal's resource.
        resource: ResourceId,
        /// What the juror is paid.
        pay: Amount,
    },
    /// The side that lost asks fifteen others.
    Appeal {
        /// The deal.
        deal: DealId,
        /// The deal's resource.
        resource: ResourceId,
        /// What the side pays for the jury.
        bond: Amount,
    },
    /// End the deal, and pay both sides and the appellant.
    Close {
        /// The deal.
        deal: DealId,
        /// The deal's resource.
        resource: ResourceId,
        /// The payee.
        payee: ActorId,
        /// Who gets the rest of the bond.
        appellant: ActorId,
        /// What the payer gets.
        to_payer: Amount,
        /// What the payee gets.
        to_payee: Amount,
        /// What the appellant gets.
        to_appellant: Amount,
    },
}

impl DealAction {
    /// The tag of the event that records this action.
    #[must_use]
    pub const fn event_tag(&self) -> u8 {
        match self {
            Self::OpenPool { .. } => 35,
            Self::SetPlace { .. } => 36,
            Self::Open { .. } => 37,
            Self::Accept { .. } => 38,
            Self::Offer { .. } => 39,
            Self::Ballot { .. } => 40,
            Self::Appeal { .. } => 41,
            Self::Close { .. } => 42,
        }
    }

    /// The resource that moves, if one does.
    #[must_use]
    pub const fn resource(&self) -> Option<ResourceId> {
        match self {
            Self::OpenPool { .. } | Self::SetPlace { .. } | Self::Accept { .. } => None,
            Self::Open { terms, .. } => Some(terms.resource),
            Self::Offer { resource, .. }
            | Self::Ballot { resource, .. }
            | Self::Appeal { resource, .. }
            | Self::Close { resource, .. } => Some(*resource),
        }
    }
}
