// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The per-deployment budget policy flags (Workstream GP.6.2).
//!
//! Budget admission is decided by the Lean kernel alone
//! (`apply_bridge_admissible_with_budget`, reached through
//! [`crate::kernel::command::CommandKernel`]).  The host keeps no
//! budget ledger and re-implements no part of the gate: an exhausted
//! budget comes back from the `knomosis` binary as the wire-stable
//! `InsufficientBudget` reason (`docs/abi.md` §10.2.2).
//!
//! What remains here is the flag type: [`BudgetPolicy`] is what
//! [`crate::config`] parses from `--budget-policy bounded
//! --free-tier N --action-cost C --current-epoch E` and what
//! `CommandKernel::with_budget_policy` forwards to the binary, where
//! it becomes Lean's `BudgetPolicy.mkBounded`.

/// The per-deployment budget mode, as the host forwards it to the
/// `knomosis` binary.  Lean's `BudgetPolicy` (`Authority/Nonce.lean`)
/// has one constructor, `bounded`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BudgetPolicy {
    /// Enforce per-actor epoch budgets.  `free_tier` is the per-epoch
    /// budget floor a normalised cell is raised to; `action_cost` is
    /// the per-action debit (clamped to `>= 1` by
    /// [`BudgetPolicy::mk_bounded`], as Lean's `BudgetPolicy.mkBounded`
    /// does); `current_epoch` is the base epoch index.
    Bounded {
        /// Per-epoch budget floor (the free tier).
        free_tier: u64,
        /// Per-action budget debit (always `>= 1`).
        action_cost: u64,
        /// Current epoch index.
        current_epoch: u64,
    },
}

impl BudgetPolicy {
    /// Smart constructor for the bounded mode.  Clamps `action_cost`
    /// to at least `1`, as Lean's `BudgetPolicy.mkBounded`
    /// (`max actionCost 1`) does: a zero per-action cost would let an
    /// actor spam for free.
    #[must_use]
    pub fn mk_bounded(free_tier: u64, action_cost: u64, current_epoch: u64) -> Self {
        Self::Bounded {
            free_tier,
            action_cost: action_cost.max(1),
            current_epoch,
        }
    }

    /// The free-tier floor for this policy.
    #[must_use]
    pub fn free_tier(self) -> u64 {
        match self {
            Self::Bounded { free_tier, .. } => free_tier,
        }
    }

    /// The per-action cost for this policy.
    #[must_use]
    pub fn action_cost(self) -> u64 {
        match self {
            Self::Bounded { action_cost, .. } => action_cost,
        }
    }

    /// The current epoch index for this policy.
    #[must_use]
    pub fn current_epoch(self) -> u64 {
        match self {
            Self::Bounded { current_epoch, .. } => current_epoch,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::BudgetPolicy;

    /// `mk_bounded` clamps a zero action cost to 1 and keeps the rest.
    #[test]
    fn mk_bounded_clamps_action_cost() {
        let p = BudgetPolicy::mk_bounded(5, 0, 3);
        assert_eq!(p.free_tier(), 5);
        assert_eq!(p.action_cost(), 1);
        assert_eq!(p.current_epoch(), 3);
        assert_eq!(BudgetPolicy::mk_bounded(5, 7, 3).action_cost(), 7);
    }
}
