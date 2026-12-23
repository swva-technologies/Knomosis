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
//! [`crate::kernel::persistent::PersistentKernel`]).  The host keeps no
//! budget ledger and re-implements no part of the gate: an exhausted
//! budget comes back from the `knomosis` binary as the wire-stable
//! `InsufficientBudget` reason (`docs/abi.md` §10.2.2).
//!
//! What remains here is the flag type: [`BudgetPolicy`] is what
//! [`crate::config`] parses from `--budget-policy bounded
//! --free-tier N --action-cost C --current-epoch E --epoch-length L`
//! and what
//! [`crate::kernel::persistent::KernelSettings`] forwards to the binary,
//! where it becomes Lean's `BudgetPolicy.mkBounded`.

/// The per-deployment budget mode, as the host forwards it to the
/// `knomosis` binary.  Lean's `BudgetPolicy` (`Authority/Nonce.lean`)
/// has one constructor, `bounded`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BudgetPolicy {
    /// Enforce per-actor epoch budgets.  `free_tier` is the per-epoch
    /// budget floor a normalised cell is raised to; `action_cost` is
    /// the per-action debit (clamped to `>= 1` by
    /// [`BudgetPolicy::mk_bounded`], as Lean's `BudgetPolicy.mkBounded`
    /// does); `current_epoch` is the genesis epoch index; `epoch_length`
    /// is the number of admitted actions per epoch (`0` keeps the epoch
    /// fixed).
    Bounded {
        /// Per-epoch budget floor (the free tier).
        free_tier: u64,
        /// Per-action budget debit (always `>= 1`).
        action_cost: u64,
        /// Current epoch index.
        current_epoch: u64,
        /// Admitted actions per epoch (`0` = no advancement).
        epoch_length: u64,
    },
}

impl BudgetPolicy {
    /// Smart constructor for the bounded mode.  Clamps `action_cost`
    /// to at least `1`, as Lean's `BudgetPolicy.mkBounded`
    /// (`max actionCost 1`) does: a zero per-action cost would let an
    /// actor spam for free.
    #[must_use]
    pub fn mk_bounded(
        free_tier: u64,
        action_cost: u64,
        current_epoch: u64,
        epoch_length: u64,
    ) -> Self {
        Self::Bounded {
            free_tier,
            action_cost: action_cost.max(1),
            current_epoch,
            epoch_length,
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

    /// The epoch length for this policy.
    #[must_use]
    pub fn epoch_length(self) -> u64 {
        match self {
            Self::Bounded { epoch_length, .. } => epoch_length,
        }
    }
}

/// The deployment's budget price list (GP.9.1 refunds, CB.6 pricing),
/// mirroring Lean's `Authority.BudgetPricing`.  Per gas leg (ETH at
/// resource 0, BOLD at resource 1): the refund rate a
/// `claimBudgetRefund` is pinned to (`0` = refunds off), the mint price
/// floor every top-up pays per budget unit (at least `1`), and the cap
/// on one refund's payout (`0` admits no refund).  The host forwards it
/// to the `knomosis` binary, which does the authoritative gating and
/// pins it per log in the `<log>.budgetpricingcfg` sidecar.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BudgetPricing {
    /// `--wei-per-budget-unit-eth`: ETH-leg refund rate.
    pub refund_rate_eth: u64,
    /// `--wei-per-budget-unit-bold`: BOLD-leg refund rate.
    pub refund_rate_bold: u64,
    /// `--budget-unit-price-eth`: ETH-leg mint price per budget unit.
    pub mint_price_eth: u64,
    /// `--budget-unit-price-bold`: BOLD-leg mint price per budget unit.
    pub mint_price_bold: u64,
    /// `--max-refund-per-action-eth`: ETH-leg cap on one refund's payout.
    pub refund_cap_eth: u64,
    /// `--max-refund-per-action-bold`: BOLD-leg cap on one refund's payout.
    pub refund_cap_bold: u64,
}

impl Default for BudgetPricing {
    /// The binary's default: refunds off, price 1 on both legs, no cap.
    fn default() -> Self {
        Self {
            refund_rate_eth: 0,
            refund_rate_bold: 0,
            mint_price_eth: 1,
            mint_price_bold: 1,
            refund_cap_eth: 0,
            refund_cap_bold: 0,
        }
    }
}

impl BudgetPricing {
    /// The `knomosis` CLI flags carrying this price list, in order.
    #[must_use]
    pub fn flags(&self) -> [(&'static str, u64); 6] {
        [
            ("--wei-per-budget-unit-eth", self.refund_rate_eth),
            ("--wei-per-budget-unit-bold", self.refund_rate_bold),
            ("--budget-unit-price-eth", self.mint_price_eth),
            ("--budget-unit-price-bold", self.mint_price_bold),
            ("--max-refund-per-action-eth", self.refund_cap_eth),
            ("--max-refund-per-action-bold", self.refund_cap_bold),
        ]
    }
}

#[cfg(test)]
mod tests {
    use super::{BudgetPolicy, BudgetPricing};

    /// The default price list matches the binary's: refunds off, price 1.
    #[test]
    fn budget_pricing_default_matches_binary() {
        let p = BudgetPricing::default();
        assert_eq!(p.mint_price_eth, 1);
        assert_eq!(p.mint_price_bold, 1);
        assert_eq!(p.refund_rate_eth + p.refund_rate_bold, 0);
        assert_eq!(p.refund_cap_eth + p.refund_cap_bold, 0);
        assert_eq!(p.flags().len(), 6);
    }

    /// `mk_bounded` clamps a zero action cost to 1 and keeps the rest.
    #[test]
    fn mk_bounded_clamps_action_cost() {
        let p = BudgetPolicy::mk_bounded(5, 0, 3, 4);
        assert_eq!(p.free_tier(), 5);
        assert_eq!(p.action_cost(), 1);
        assert_eq!(p.current_epoch(), 3);
        assert_eq!(p.epoch_length(), 4);
        assert_eq!(BudgetPolicy::mk_bounded(5, 7, 3, 4).action_cost(), 7);
    }
}
