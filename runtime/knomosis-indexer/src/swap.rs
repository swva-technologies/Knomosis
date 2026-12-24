// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Swap rounds: the Rust mirror of `LegalKernel/Swaps/Action.lean` and of
//! the records in `LegalKernel/Swaps/State.lean`, carried by the events 33
//! and 34.
//!
//! The field order is the kernel's encoding order
//! (`LegalKernel/Encoding/Swaps.lean`).

use crate::event::{ActorId, Amount, ResourceId, RESOURCE_ID_ETH};

/// The number of a round: the turn it starts in, halved.
pub type RoundId = u64;

/// The account that holds the pool (Lean's `Bridge.ammReserveActor`).
pub const RESERVE_ACTOR: ActorId = 3;

/// The part of [`BPS_DENOMINATOR`] that an order is paid: the fee is 0.30%.
const PAID_BPS: Amount = Amount::from_u64(9970);

/// The whole that [`PAID_BPS`] is a part of.
const BPS_DENOMINATOR: Amount = Amount::from_u64(10_000);

/// The round a turn belongs to.
#[must_use]
pub const fn round_of(turn: u64) -> RoundId {
    turn / 2
}

/// The resource an order that pays in `from_resource` is paid in.
#[must_use]
pub const fn paid_in(from_resource: ResourceId) -> ResourceId {
    if from_resource == RESOURCE_ID_ETH {
        1
    } else {
        RESOURCE_ID_ETH
    }
}

/// What a round has collected, over the reserves it started from.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Round {
    /// The pool's ETH when the round started.
    pub eth_reserve: Amount,
    /// The pool's BOLD when the round started.
    pub bold_reserve: Amount,
    /// The ETH its orders paid in.
    pub eth_in: Amount,
    /// The BOLD its orders paid in.
    pub bold_in: Amount,
}

impl Round {
    /// The round's price is `bold / eth`, in BOLD for one ETH: each side's
    /// reserve and twice what was paid in.  `None` past 256 bits, which no
    /// round of the kernel reaches.
    fn price(&self) -> Option<(Amount, Amount)> {
        let twice = |a: Amount| a.checked_add(a);
        Some((
            self.bold_reserve.checked_add(twice(self.bold_in)?)?,
            self.eth_reserve.checked_add(twice(self.eth_in)?)?,
        ))
    }

    /// What an order of `amount` is paid at the round's price, less the fee.
    /// `None` past 256 bits, which no round of the kernel reaches.
    #[must_use]
    pub fn out(&self, from_resource: ResourceId, amount: Amount) -> Option<Amount> {
        let (bold, eth) = self.price()?;
        let (num, den) = if from_resource == RESOURCE_ID_ETH {
            (bold, eth)
        } else {
            (eth, bold)
        };
        if den.is_zero() {
            return Some(Amount::ZERO);
        }
        amount
            .checked_mul(num)?
            .checked_mul(PAID_BPS)?
            .checked_div(den.checked_mul(BPS_DENOMINATOR)?)
    }

    /// Add `amount`, paid in `from_resource`.  `None` past 256 bits.
    #[must_use]
    pub fn pay_in(mut self, from_resource: ResourceId, amount: Amount) -> Option<Self> {
        let side = if from_resource == RESOURCE_ID_ETH {
            &mut self.eth_in
        } else {
            &mut self.bold_in
        };
        *side = side.checked_add(amount)?;
        Some(self)
    }
}

/// The pool: its last round, and what it owes for finished ones.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Pool {
    /// The last round that had an order.
    pub number: RoundId,
    /// What that round has collected; all zero once it is closed.
    pub round: Round,
    /// The ETH that finished rounds still owe.
    pub owed_eth: Amount,
    /// The BOLD that finished rounds still owe.
    pub owed_bold: Amount,
}

impl Pool {
    /// The pool with its last round closed: what the round owes is owed, and
    /// nothing is left of it.  `None` past 256 bits.
    fn close(self) -> Option<Self> {
        let Self { round, .. } = self;
        Some(Self {
            number: self.number,
            round: Round::default(),
            owed_eth: self.owed_eth.checked_add(round.out(1, round.bold_in)?)?,
            owed_bold: self
                .owed_bold
                .checked_add(round.out(RESOURCE_ID_ETH, round.eth_in)?)?,
        })
    }

    /// `last`, the pool if it ever had an order, with round `number` running.
    /// A new round trades against what the reserve holds and does not owe.
    /// `None` for a round before its last.
    #[must_use]
    pub fn running(last: Option<Self>, number: RoundId, eth: Amount, bold: Amount) -> Option<Self> {
        match last {
            Some(pool) if pool.number == number => return Some(pool),
            Some(pool) if pool.number > number => return None,
            _ => {}
        }
        let closed = last.unwrap_or_default().close()?;
        Some(Self {
            number,
            round: Round {
                eth_reserve: eth.saturating_sub(closed.owed_eth),
                bold_reserve: bold.saturating_sub(closed.owed_bold),
                ..Round::default()
            },
            ..closed
        })
    }

    /// The pool once it has paid `out` for an order of round `number` that
    /// paid in `from_resource`.  `None` if it does not owe as much.
    #[must_use]
    pub fn pay(self, number: RoundId, from_resource: ResourceId, out: Amount) -> Option<Self> {
        let mut pool = if self.number == number {
            self.close()?
        } else {
            self
        };
        let owed = if from_resource == RESOURCE_ID_ETH {
            &mut pool.owed_bold
        } else {
            &mut pool.owed_eth
        };
        *owed = owed.checked_sub(out)?;
        Some(pool)
    }
}

/// A round, kept until its last order is paid.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RoundRecord {
    /// What it collected.
    pub round: Round,
    /// How many of its orders are unpaid.
    pub orders: u64,
}

/// One of the two things an account may do with the pool.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SwapAction {
    /// Pay into the running round.
    Order {
        /// The running round.
        round: RoundId,
        /// The resource paid in.
        from_resource: ResourceId,
        /// How much of it.
        amount: Amount,
        /// The least the order accepts of the other resource.
        min_amount_out: Amount,
    },
    /// Pay an account what its order of a finished round gets.
    Settle {
        /// The finished round.
        round: RoundId,
        /// The resource the order paid in.
        from_resource: ResourceId,
        /// Whose order it is.
        account: ActorId,
        /// What it gets of the other resource.
        amount_out: Amount,
    },
}

impl SwapAction {
    /// The tag of the event that records this action.
    #[must_use]
    pub const fn event_tag(&self) -> u8 {
        match self {
            Self::Order { .. } => 33,
            Self::Settle { .. } => 34,
        }
    }

    /// The resource that moves.
    #[must_use]
    pub const fn resource(&self) -> ResourceId {
        match self {
            Self::Order { from_resource, .. } => *from_resource,
            Self::Settle { from_resource, .. } => paid_in(*from_resource),
        }
    }
}
