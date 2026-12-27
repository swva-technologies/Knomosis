-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.SignedLimits: what a signer's limits promise
(Genesis Plan §15E.5; `docs/planning/slot_price_design.md` §4).

A signed action names the most it may cost and the last turn it may run
in.  The price of a slot is only known when a turn is posted, so without
the first a user would sign a blank cheque; and without the second an
action refused for its price could run days later.

* `charge_le_signed_max`: an action that runs takes no more of its
  signer's budget than the signer agreed to;
* `past_limits_is_noop`: a dearer or later one changes nothing, so its
  nonce is free for another.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.Runtime.L1Deposits

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Bridge LegalKernel.Governance LegalKernel.FaultProof

/-- **Nobody pays more than they signed for.**  What an action that runs
    leaves of its signer's budget is at least what the signer had, and what
    the action bought, less the signed limit and the units the action itself
    sells. -/
@[headline "SQ" "Nobody pays more than they signed for"]
theorem charge_le_signed_max (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat)
    (st : SignedAction) (terms : Terms)
    (h : runtimeStep cfg es idx (st.toLedger terms) = .ok es') :
    es.budgets.balance st.signer + budgetCreditTo st.action st.signer ≤
      es'.budgets.balance st.signer + st.limits.maxCharge.toNat + budgetSold st.action := by
  obtain ⟨h_adm, h_apply⟩ := (runtimeStep_ok_iff ..).mp h
  obtain ⟨_, _, h_limits, budgets, h_next, _, _, _, _, _, _, rfl⟩ :=
    apply_bridge_admissible_with_budget_eq_some_iff.mp h_apply
  have h_moves := budget_changes_only_by_grant_or_charge h_next st.signer
  simp only [limitsGate, SignedAction.toLedger, Bool.and_eq_true, decide_eq_true_eq] at h_limits
  simp only [budgetChargeTo, SignedAction.toLedger, LedgerAction.terms, ite_true] at h_moves
  show _ ≤ budgets.balance st.signer + _ + _
  have := h_limits.1.1
  omega

/-- **Past its limits an action does nothing**: one that would cost more
    than its signer agreed to, or that comes after its last turn, leaves the
    whole state as it was, its nonce included. -/
@[headline "SQ" "Past its limits an action does nothing"]
theorem past_limits_is_noop (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat)
    (st : SignedAction) (terms : Terms)
    (h : st.limits.maxCharge.toNat < terms.charge ∨ st.limits.lastTurn < turnOf idx) :
    runOrSkip cfg es idx (st.toLedger terms) = es := by
  unfold runOrSkip
  split
  · next es' h_ok =>
    obtain ⟨_, h_apply⟩ := (runtimeStep_ok_iff ..).mp h_ok
    obtain ⟨_, _, h_limits, _⟩ := apply_bridge_admissible_with_budget_eq_some_iff.mp h_apply
    simp only [limitsGate, SignedAction.toLedger, Bool.and_eq_true, decide_eq_true_eq] at h_limits
    rcases h with h | h
    · exact absurd h_limits.1.1 (Nat.not_le.mpr h)
    · exact absurd h_limits.1.2 (UInt64.not_le.mpr h)
  · rfl

end LegalKernel.Runtime
