// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What an account may do to a governed room: the Rust mirror of
//! `LegalKernel/Governance/Action.lean`, carried by the events 25 to 30.
//!
//! The field order is the kernel's encoding order
//! (`LegalKernel/Encoding/Governance.lean`).

use crate::ledger::agent::{AllowanceTerms, TradeLimits};
use crate::ledger::deal::Terms;
use crate::ledger::event::{ActorId, Amount, EthAddress, ResourceId};

/// The number of a room.
pub type RoomId = u64;

/// The bit that makes a room's number the account of its treasury (Lean's
/// `Governance.firstTreasury`).
pub const TREASURY_BIT: u64 = 1 << 63;

/// The number of a proposal in its room.
pub type ProposalId = u64;

/// How a vote is decided.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VoteRule {
    /// The share of the members who must vote, in basis points.
    pub quorum_bps: u64,
    /// The share of approvals to exceed, in basis points.
    pub threshold_bps: u64,
    /// The least number of approvals.
    pub min_approvals: u64,
    /// Turns the vote stays open.
    pub window: u64,
    /// Turns between the end of the vote and the first enactment.
    pub delay: u64,
    /// Turns in which it may be enacted.
    pub grace: u64,
}

/// What a room writes of itself: its charter and its two rules.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Charter {
    /// The hash of the charter's text.
    pub charter_hash: [u8; 32],
    /// Where the treasury goes if the chain can never settle again.
    pub exit_address: EthAddress,
    /// The rule for charter and officer proposals.
    pub charter_rule: VoteRule,
    /// The rule for payouts.
    pub payout_rule: VoteRule,
}

/// What a proposal does when it is enacted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Effect {
    /// Replace the charter, the exit address and both rules.
    Charter(Charter),
    /// Replace the registrar and the steward.
    Officers {
        /// The account that admits members.
        registrar: ActorId,
        /// The account that may cancel proposals.
        steward: ActorId,
    },
    /// Pay from the room's treasury.
    Payout {
        /// What is paid.
        resource: ResourceId,
        /// To whom.
        recipient: ActorId,
        /// How much.
        amount: Amount,
    },
    /// Open a deal that the room's treasury pays.
    Deal(Terms),
    /// Appoint the agent that acts for the room.
    Agent {
        /// The account whose signature is the agent's; 0 for none.
        account: ActorId,
        /// How it may trade.
        trades: TradeLimits,
    },
    /// Set a budget.
    Allowance {
        /// The budget's number.
        number: u64,
        /// What it allows.
        terms: AllowanceTerms,
    },
    /// Pay every member the same.
    Shares {
        /// What is paid.
        resource: ResourceId,
        /// One member's share.
        each: Amount,
        /// How many shares are set aside.
        count: u64,
        /// Turns in which a share is paid.
        window: u64,
    },
}

/// A vote.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Choice {
    /// For.
    Approve,
    /// Against.
    Reject,
    /// Counted toward the quorum only.
    Abstain,
}

/// Where a proposal stands.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Outcome {
    /// Open, or closed and not acted on.
    Pending,
    /// Its effect has been applied.
    Enacted,
    /// The steward cancelled it.
    Cancelled,
}

/// A room, as the kernel holds it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Room {
    /// The account that admits members.
    pub registrar: ActorId,
    /// The account that may cancel proposals.
    pub steward: ActorId,
    /// The charter and the rules.
    pub charter: Charter,
    /// How many members it has now.
    pub members: u64,
}

/// A proposal with its tally, as the kernel holds it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Proposal {
    /// What enacting it does.
    pub effect: Effect,
    /// The rule in force when it opened.
    pub rule: VoteRule,
    /// The turn it opened in.
    pub opened: u64,
    /// How many members the room had then.
    pub electorate: u64,
    /// Votes for.
    pub approve: u64,
    /// Votes against.
    pub reject: u64,
    /// Abstentions.
    pub abstain: u64,
    /// Where it stands.
    pub outcome: Outcome,
}

/// One of the six things an account may do to a room.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoomAction {
    /// Open the room, with no members.
    Open {
        /// The account that admits members.
        registrar: ActorId,
        /// The account that may cancel proposals.
        steward: ActorId,
        /// The charter and the rules.
        charter: Charter,
    },
    /// Admit an account, or remove it.
    SetRole {
        /// The account.
        actor: ActorId,
        /// Whether it is a member from now on.
        member: bool,
    },
    /// Open a proposal.
    Propose {
        /// The proposal's number.
        proposal: ProposalId,
        /// What it would do.
        effect: Effect,
    },
    /// Vote on a proposal.
    CastVote {
        /// The proposal's number.
        proposal: ProposalId,
        /// The vote.
        choice: Choice,
    },
    /// Stop a proposal.
    CancelProposal {
        /// The proposal's number.
        proposal: ProposalId,
    },
    /// Apply a passed proposal's effect.
    Enact {
        /// The proposal's number.
        proposal: ProposalId,
        /// What it did.
        effect: Effect,
    },
}

impl RoomAction {
    /// The tag of the event that records this action.
    #[must_use]
    pub const fn event_tag(&self) -> u8 {
        match self {
            Self::Open { .. } => 25,
            Self::SetRole { .. } => 26,
            Self::Propose { .. } => 27,
            Self::CastVote { .. } => 28,
            Self::CancelProposal { .. } => 29,
            Self::Enact { .. } => 30,
        }
    }
}
