-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.CanonicalBounds: the width bounds an
`ExtendedState` keeps, and what they say about a cell (Genesis Plan
§15B; remediation plan BD.2a and BD.3).

An encoder writes a field through a head of fixed width, so a decoder
recovers the field only when it fits.  `ExtendedState.CanonicalBounds`
says that every field does, and the lemmas after it read the bound off
the value a cell holds.

This module is non-TCB.
-/

import LegalKernel.Authority.Nonce
import LegalKernel.Bridge.State
import LegalKernel.Encoding.State

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding

/-- Every field of an `ExtendedState` fits the width its encoding
    gives it.  Reached states keep these bounds
    (`Runtime.canonicalBounds_of_runtimeReachable`). -/
structure ExtendedState.CanonicalBounds (es : ExtendedState) : Prop where
  /-- Each inner balance fits the 33-byte amount head's `2^256`
      range — the width of an EVM word, and the same ceiling
      `Laws.maxAmount` enforces as a precondition conjunct on every
      crediting law.  Not the `2^64` an identifier field would impose:
      a wei-denominated balance crosses `2^64` at ~18.45 ETH.  This
      field is DISCHARGED rather than assumed, by
      `FaultProof.canonicalBounds_base_amt_of_reachable`. -/
  base_amt : ∀ p ∈ es.base.balances.toList, ∀ q ∈ p.2.toList, q.2 < 256 ^ 32
  /-- Each per-actor nonce value fits. -/
  nonces_val : ∀ p ∈ es.nonces.next.toList, p.2 < 256 ^ 8
  /-- Each per-actor public-key byte size fits. -/
  registry_size : ∀ p ∈ es.registry.toList, p.2.size < 256 ^ 8
  /-- Each per-actor policy satisfies `fieldsBounded`. -/
  lp_pol : ∀ p ∈ es.localPolicies.toList, LocalPolicy.fieldsBounded p.2
  /-- Each per-deposit-id fits. -/
  bs_cons_id : ∀ p ∈ es.bridge.consumed.toList, p.1 < 256 ^ 8
  /-- Each deposit record's fields fit. -/
  bs_cons_rec : ∀ p ∈ es.bridge.consumed.toList,
                p.2.resource.toNat < 256 ^ 8 ∧ p.2.userAmount < 256 ^ 32 ∧
                p.2.poolAmount < 256 ^ 32 ∧ p.2.budgetGrant < 256 ^ 8
  /-- Each per-withdrawal-id fits. -/
  bs_pend_id : ∀ p ∈ es.bridge.pending.toList, p.1 < 256 ^ 8
  /-- Each pending withdrawal's fields fit. -/
  bs_pend_wd : ∀ p ∈ es.bridge.pending.toList,
               p.2.resource.toNat < 256 ^ 8 ∧
               p.2.amount < 256 ^ 32 ∧
               p.2.l2LogIndex < 256 ^ 8 ∧
               p.2.wdId < 256 ^ 8
  /-- The bridge nextWdId fits. -/
  bs_nxt : es.bridge.nextWdId < 256 ^ 8
  /-- GP.11.8: BOLD TVL cap fits. -/
  bs_tvlCap : es.bridge.boldTvlCap < 256 ^ 32
  /-- GP.11.8: BOLD total locked value fits. -/
  bs_totalLocked : es.bridge.boldTotalLockedValue < 256 ^ 32
  /-- Each per-actor budget's epoch and balance fit. -/
  eb_val : ∀ p ∈ es.epochBudgets.toList,
           p.2.lastSeenEpoch < 256 ^ 8 ∧ p.2.budgetBalance < 256 ^ 8
  /-- The budget policy's four scalars fit, and its per-action cost is
      at least one.

      The `1 ≤ actionCost` conjunct is not a width bound and is not
      decoration: `BudgetPolicy.mkBounded` clamps the cost to that
      floor and `BudgetPolicy.decode` rejects a zero, so a policy with
      `actionCost = 0` is one no deployment can hold and no encoding
      round-trips.  A zero-cost policy would also make the admission
      budget gate vacuous, which is the reason the clamp exists. -/
  bp_val : ∀ ft ac ce el, es.budgetPolicy = .bounded ft ac ce el →
           ft < 256 ^ 8 ∧ ac < 256 ^ 8 ∧ ce < 256 ^ 8 ∧ el < 256 ^ 8 ∧ 1 ≤ ac

/-! ### Reading the bounds off a cell

`CanonicalBounds` is stated over the sub-state maps' pair lists,
because that is the form the encoders consume.  A cell reader reaches
a value through `getElem?` with a default, so every consumer would
otherwise repeat the same membership translation — and the
`none` branches, where the default supplies the bound, are easy to get
subtly wrong.  These do it once. -/

/-- A balance read through `getBalance` fits the amount head, absent
    entries included: the default is `0`. -/
theorem getBalance_lt_of_canonicalBounds (es : ExtendedState)
    (r : ResourceId) (a : ActorId) (h : ExtendedState.CanonicalBounds es) :
    LegalKernel.getBalance es.base r a < 256 ^ 32 := by
  unfold LegalKernel.getBalance
  match h_outer : es.base.balances[r]? with
  | none    => exact Nat.pow_pos (by decide)
  | some bm =>
    show bm[a]?.getD 0 < 256 ^ 32
    match h_inner : bm[a]? with
    | none   => exact Nat.pow_pos (by decide)
    | some v =>
      simp only [Option.getD_some]
      exact h.base_amt (r, bm) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h_outer)
        (a, v) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h_inner)

/-- A nonce read through `expectsNonce` fits the uint head. -/
theorem expectsNonce_lt_of_canonicalBounds (es : ExtendedState) (a : ActorId)
    (h : ExtendedState.CanonicalBounds es) :
    Authority.expectsNonce es a < 256 ^ 8 := by
  unfold Authority.expectsNonce
  match h_n : es.nonces.next[a]? with
  | none   => exact Nat.pow_pos (by decide)
  | some n =>
    show (some n).getD 0 < 256 ^ 8
    simp only [Option.getD_some]
    exact h.nonces_val (a, n) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h_n)

/-- A live registry key's size fits. -/
theorem registry_size_lt_of_canonicalBounds (es : ExtendedState) (a : ActorId)
    (pk : Authority.PublicKey) (h_r : es.registry[a]? = some pk)
    (h : ExtendedState.CanonicalBounds es) : pk.size < 256 ^ 8 :=
  h.registry_size (a, pk) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h_r)

/-- A live local policy's fields are bounded. -/
theorem localPolicy_bounded_of_canonicalBounds (es : ExtendedState) (a : ActorId)
    (p : Authority.LocalPolicy) (h_p : es.localPolicies[a]? = some p)
    (h : ExtendedState.CanonicalBounds es) : LocalPolicy.fieldsBounded p :=
  h.lp_pol (a, p) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h_p)

/-- A live consumed-deposit record's fields are bounded. -/
theorem depositRecord_bounded_of_canonicalBounds (es : ExtendedState)
    (d : Bridge.DepositId) (rec : Bridge.DepositRecord)
    (h_d : es.bridge.consumed[d]? = some rec)
    (h : ExtendedState.CanonicalBounds es) :
    rec.resource.toNat < 256 ^ 8 ∧ rec.userAmount < 256 ^ 32 ∧
      rec.poolAmount < 256 ^ 32 ∧ rec.budgetGrant < 256 ^ 8 :=
  h.bs_cons_rec (d, rec) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h_d)

/-- A live pending withdrawal's fields are bounded. -/
theorem pendingWithdrawal_bounded_of_canonicalBounds (es : ExtendedState)
    (w : Bridge.WithdrawalId) (pw : Bridge.PendingWithdrawal)
    (h_w : es.bridge.pending[w]? = some pw)
    (h : ExtendedState.CanonicalBounds es) :
    pw.resource.toNat < 256 ^ 8 ∧ pw.amount < 256 ^ 32 ∧
      pw.l2LogIndex < 256 ^ 8 ∧ pw.wdId < 256 ^ 8 :=
  h.bs_pend_wd (w, pw) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h_w)

/-- An actor's epoch budget is bounded, absent entries included: the
    default `ActorBudget.empty` is all zeros. -/
theorem actorBudget_bounded_of_canonicalBounds (es : ExtendedState) (a : ActorId)
    (h : ExtendedState.CanonicalBounds es) :
    (es.epochBudgets[a]?.getD Authority.ActorBudget.empty).lastSeenEpoch < 256 ^ 8 ∧
      (es.epochBudgets[a]?.getD Authority.ActorBudget.empty).budgetBalance < 256 ^ 8 := by
  match h_b : es.epochBudgets[a]? with
  | none   =>
    exact ⟨Nat.pow_pos (by decide), Nat.pow_pos (by decide)⟩
  | some b =>
    simp only [Option.getD_some]
    exact h.eb_val (a, b) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h_b)

end FaultProof
end LegalKernel
