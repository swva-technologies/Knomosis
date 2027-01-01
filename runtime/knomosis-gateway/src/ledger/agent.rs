// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What is done under a room's votes: by its agent, by its steward, and to
//! pay its members.  The Rust mirror of `LegalKernel/Agents/`, carried by the
//! events 43 to 47.
//!
//! The field order is the kernel's encoding order
//! (`LegalKernel/Encoding/Agents.lean`).

use crate::ledger::event::{ActorId, Amount, ResourceId};
use crate::ledger::room::ProposalId;
use crate::ledger::swap::RoundId;

/// How a room's agent may trade.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TradeLimits {
    /// The most ETH one trade sells.
    pub most_eth: Amount,
    /// The most BOLD one trade sells.
    pub most_bold: Amount,
    /// The ETH a trade must leave in the treasury.
    pub keep_eth: Amount,
    /// The BOLD a trade must leave.
    pub keep_bold: Amount,
    /// Turns from one trade to the next.
    pub interval: u64,
}

/// Who acts for a room, as the kernel holds it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Agent {
    /// The account whose signature is the agent's.
    pub account: ActorId,
    /// Whether the steward has stopped it.
    pub paused: bool,
    /// How it may trade.
    pub trades: TradeLimits,
    /// The turn it last traded in; 0 before.
    pub traded: u64,
}

/// What a budget allows.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AllowanceTerms {
    /// What it pays in.
    pub resource: ResourceId,
    /// The only account it pays; 0 for anyone.
    pub recipient: ActorId,
    /// The most one payment moves.
    pub per_payment: Amount,
    /// The most that the payments of a period move together.
    pub per_period: Amount,
    /// Turns in a period.
    pub period: u64,
    /// The last turn it pays in.
    pub last: u64,
}

/// A budget, as the kernel holds it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Allowance {
    /// What it allows.
    pub terms: AllowanceTerms,
    /// The turn its vote was enacted in, from which its periods are counted.
    pub since: u64,
    /// The period that `spent` is about.
    pub number: u64,
    /// What was paid in that period.
    pub spent: Amount,
}

impl Allowance {
    /// What it still pays in turn `now`.
    #[must_use]
    pub fn left(&self, now: u64) -> Amount {
        let Some(period) = now.wrapping_sub(self.since).checked_div(self.terms.period) else {
            return Amount::ZERO;
        };
        if self.terms.last < now {
            Amount::ZERO
        } else if period == self.number {
            self.terms.per_period.saturating_sub(self.spent)
        } else {
            self.terms.per_period
        }
    }
}

/// A payment to all members, as the kernel holds it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Shares {
    /// The proposal it was voted by.
    pub proposal: ProposalId,
    /// What is paid.
    pub resource: ResourceId,
    /// One member's share.
    pub each: Amount,
    /// The turn the proposal opened in: who was a member before gets one.
    pub opened: u64,
    /// Shares not paid yet.
    pub left: u64,
    /// The last turn a share is paid in.
    pub last: u64,
}

/// One of the five things done under a room's votes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AgentAction {
    /// The agent pays from a budget.
    Spend {
        /// The budget's number.
        allowance: u64,
        /// What is paid.
        resource: ResourceId,
        /// To whom.
        recipient: ActorId,
        /// How much.
        amount: Amount,
    },
    /// The agent orders in a swap round for the treasury.
    Trade {
        /// The running round.
        round: RoundId,
        /// The resource paid in.
        from_resource: ResourceId,
        /// How much of it.
        amount: Amount,
        /// The least it accepts of the other resource.
        min_amount_out: Amount,
    },
    /// The steward stops the agent, or lets it go on.
    Pause {
        /// Whether it is stopped from now on.
        paused: bool,
    },
    /// A member's share is paid to it.
    PayShare {
        /// The member.
        member: ActorId,
        /// What is paid.
        resource: ResourceId,
        /// How much.
        amount: Amount,
    },
    /// What nobody took in time goes back to the treasury.
    ReturnShares {
        /// What goes back.
        resource: ResourceId,
        /// How much.
        amount: Amount,
    },
}

impl AgentAction {
    /// The tag of the event that records this action.
    #[must_use]
    pub const fn event_tag(&self) -> u8 {
        match self {
            Self::Spend { .. } => 43,
            Self::Trade { .. } => 44,
            Self::Pause { .. } => 45,
            Self::PayShare { .. } => 46,
            Self::ReturnShares { .. } => 47,
        }
    }

    /// The resource that moves, if one does.
    #[must_use]
    pub const fn resource(&self) -> Option<ResourceId> {
        match *self {
            Self::Spend { resource, .. }
            | Self::Trade {
                from_resource: resource,
                ..
            }
            | Self::PayShare { resource, .. }
            | Self::ReturnShares { resource, .. } => Some(resource),
            Self::Pause { .. } => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Allowance, AllowanceTerms};
    use knomosis_amount::Amount;

    #[test]
    fn a_budget_starts_afresh_each_period_and_ends() {
        let n = Amount::from_u64;
        let budget = Allowance {
            terms: AllowanceTerms {
                resource: 1,
                recipient: 0,
                per_payment: n(5),
                per_period: n(20),
                period: 10,
                last: 130,
            },
            since: 100,
            number: 1,
            spent: n(7),
        };
        let left = [109, 110, 119, 120, 130, 131].map(|now| budget.left(now));
        assert_eq!(left, [20, 13, 13, 20, 20, 0].map(n));
    }
}
