-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Authority.BudgetPricing — the deployment's budget price list

Genesis Plan §6.10 (gas pool and action budgets), remediation plan
unit CB.6.  Action budget is the L2's spam-admission control: every
non-bridge action consumes budget, and budget is bought from the gas
pool with gas on one of the two blessed legs (ETH at resource `0`,
BOLD at resource `1`).  The admission gate prices that purchase and
the refund that sells budget back against one deployment-wide price
list, this structure:

* `mintPrice` (the CLI's `--budget-unit-price-eth` / `-bold`): the least
  gas, in the leg's smallest unit, a top-up pays per budget unit it
  mints.  At least `1` on both legs, enforced by the structure's proof
  fields, so a mint is always proportional to gas paid.  Before CB.6
  the only price link was the refund round-trip check, which is
  `budgetIncrement × 0 ≤ gasAmount` at the default refund rate `0`: one
  wei minted the per-action maximum of 10^6 units.
* `refundRate` (`--wei-per-budget-unit-eth` / `-bold`): what a
  `claimBudgetRefund` pays per retired unit.  `0` disables refunds on
  that leg.
* `refundCap` (`--max-refund-per-action-eth` / `-bold`): the most one
  refund action may pay out on the leg.  Together with the gas-pool
  authority caps this bounds the pool's total outflow per admitted
  action (`Bridge.pool_drain_bounded_on_runtime_trace`).  `0` admits no
  refund at all, so enabling refunds needs an explicit cap.

The defaults are refunds off, price `1` on both legs: the most a
default deployment admits is one budget unit per wei.

Off the two blessed legs every rate and cap reads `0` and the price
reads `1`; the gates pin both top-ups and refunds to the blessed legs,
so those values are never consulted on an admitted action.
-/

import LegalKernel.Kernel
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace Authority

/-- The deployment's budget price list (CB.6): refund rates, the
    per-unit mint price floor and the per-action refund cap, one value
    per blessed gas leg.  `mintPriceEth_pos` / `mintPriceBold_pos` make
    a zero price unrepresentable. -/
structure BudgetPricing where
  /-- ETH-leg (resource `0`) refund rate, wei per retired budget unit
      (`0` = refunds disabled on ETH). -/
  refundRateEth : Nat := 0
  /-- BOLD-leg (resource `1`) refund rate (`0` = refunds disabled on
      BOLD). -/
  refundRateBold : Nat := 0
  /-- ETH-leg mint price: the least wei a top-up pays per budget unit. -/
  mintPriceEth : Nat := 1
  /-- BOLD-leg mint price: the least BOLD-wei a top-up pays per unit. -/
  mintPriceBold : Nat := 1
  /-- ETH-leg cap on one refund action's payout, in wei. -/
  refundCapEth : Nat := 0
  /-- BOLD-leg cap on one refund action's payout. -/
  refundCapBold : Nat := 0
  /-- The ETH-leg mint price is positive. -/
  mintPriceEth_pos : 1 ≤ mintPriceEth := by decide
  /-- The BOLD-leg mint price is positive. -/
  mintPriceBold_pos : 1 ≤ mintPriceBold := by decide
  /-- At most one leg pays refunds (CB.6, the one-refund-leg rule): a
      budget unit is one scalar, so with refunds on both legs a unit
      bought on the cheaper leg could be refunded on the dearer one. -/
  refund_single_leg : refundRateEth = 0 ∨ refundRateBold = 0 := by decide

namespace BudgetPricing

/-- The six configured numbers, in the order the sidecar and the CLI
    list them.  Two price lists are equal exactly when these agree
    (`ext_fields`). -/
def fields (p : BudgetPricing) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (p.refundRateEth, p.refundRateBold, p.mintPriceEth, p.mintPriceBold,
   p.refundCapEth, p.refundCapBold)

/-- Two price lists with the same configured numbers are equal (the
    proof fields are propositions). -/
@[api] theorem ext_fields {p q : BudgetPricing} (h : p.fields = q.fields) : p = q := by
  cases p; cases q
  simp only [fields, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  subst h1 h2 h3 h4 h5 h6
  rfl

instance : DecidableEq BudgetPricing := fun p q =>
  if h : p.fields = q.fields then isTrue (ext_fields h)
  else isFalse (fun hpq => h (hpq ▸ rfl))

instance : Repr BudgetPricing where
  reprPrec p _ :=
    s!"BudgetPricing(refund {p.refundRateEth}/{p.refundRateBold}, \
       price {p.mintPriceEth}/{p.mintPriceBold}, \
       cap {p.refundCapEth}/{p.refundCapBold})"

/-- The default: refunds off, price `1` on both legs, no refund cap. -/
def disabled : BudgetPricing := {}

/-- Pick a leg's value: ETH at resource `0`, BOLD at resource `1`,
    `off` elsewhere. -/
def atLeg (eth bold off : Nat) (r : ResourceId) : Nat :=
  if r = 0 then eth else if r = 1 then bold else off

/-- Refund rate at resource `r` (`0` off the blessed legs). -/
def refundRate (p : BudgetPricing) (r : ResourceId) : Nat :=
  atLeg p.refundRateEth p.refundRateBold 0 r

/-- Mint price per budget unit at resource `r` (`1` off the blessed
    legs, so it is positive everywhere). -/
def mintPrice (p : BudgetPricing) (r : ResourceId) : Nat :=
  atLeg p.mintPriceEth p.mintPriceBold 1 r

/-- Cap on one refund action's payout at resource `r` (`0` off the
    blessed legs). -/
def refundCap (p : BudgetPricing) (r : ResourceId) : Nat :=
  atLeg p.refundCapEth p.refundCapBold 0 r

/-- The mint price is positive at every resource: no configuration
    lets a top-up mint budget for free. -/
@[api] theorem mintPrice_pos (p : BudgetPricing) (r : ResourceId) :
    1 ≤ p.mintPrice r := by
  unfold mintPrice atLeg
  split
  · exact p.mintPriceEth_pos
  · split
    · exact p.mintPriceBold_pos
    · exact Nat.le_refl 1

/-- Refunds are on: some leg has a positive refund rate. -/
def refundsOn (p : BudgetPricing) : Prop := 1 ≤ p.refundRateEth ∨ 1 ≤ p.refundRateBold

instance (p : BudgetPricing) : Decidable p.refundsOn := by
  unfold refundsOn; exact inferInstance

/-- The legs a top-up may pay on: any leg while refunds are off, only
    the refund leg while they are on (CB.6, the one-refund-leg rule). -/
def topUpLegAllowed (p : BudgetPricing) (r : ResourceId) : Prop :=
  ¬ p.refundsOn ∨ 1 ≤ p.refundRate r

instance (p : BudgetPricing) (r : ResourceId) : Decidable (p.topUpLegAllowed r) := by
  unfold topUpLegAllowed; exact inferInstance

/-- **One refund leg.**  Two resources that both carry a positive refund
    rate are the same resource: refunds are paid on one leg only. -/
@[api] theorem refundRate_pos_unique (p : BudgetPricing) {a b : ResourceId}
    (ha : 1 ≤ p.refundRate a) (hb : 1 ≤ p.refundRate b) : a = b := by
  unfold refundRate atLeg at ha hb
  have hs := p.refund_single_leg
  by_cases a0 : a = 0 <;> by_cases a1 : a = 1 <;> by_cases b0 : b = 0 <;>
    by_cases b1 : b = 1 <;> simp_all <;> omega

/-- Build a price list from the six CLI values, refusing a zero mint
    price or refunds on both legs.  The error names the flags. -/
def ofFlags (refundEth refundBold priceEth priceBold capEth capBold : Nat) :
    Except String BudgetPricing :=
  if hE : 1 ≤ priceEth then
    if hB : 1 ≤ priceBold then
      if hL : refundEth = 0 ∨ refundBold = 0 then
        .ok { refundRateEth := refundEth, refundRateBold := refundBold,
              mintPriceEth := priceEth, mintPriceBold := priceBold,
              refundCapEth := capEth, refundCapBold := capBold,
              mintPriceEth_pos := hE, mintPriceBold_pos := hB,
              refund_single_leg := hL }
      else .error "refunds may be enabled on one leg only: set at most one of \
        --wei-per-budget-unit-eth and --wei-per-budget-unit-bold"
    else .error "--budget-unit-price-bold must be at least 1"
  else .error "--budget-unit-price-eth must be at least 1"

/-- `ofFlags` returns exactly the numbers it was given. -/
@[api] theorem ofFlags_fields {a b c d e f : Nat} {p : BudgetPricing}
    (h : ofFlags a b c d e f = .ok p) : p.fields = (a, b, c, d, e, f) := by
  unfold ofFlags at h
  split at h
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  · cases h

end BudgetPricing

end Authority
end LegalKernel
