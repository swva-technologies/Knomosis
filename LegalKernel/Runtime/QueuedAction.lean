-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Runtime.Step
import LegalKernel.Meta.Attributes

/-!
LegalKernel.Runtime.QueuedAction — what the runtime asks of an action from
the L1 inbox, and what a disabled key can still do (remediation plan DA.6a,
Genesis Plan §15B).

An owner whose key was stolen replaces it through the inbox.  That has to
work whatever the thief does with the key: neither the nonce, which the
thief can move, nor the budget, which the thief can spend, may stand in the
way.
-/

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Bridge

/-- **A queued action neither reads nor uses a nonce.**  With any other
    nonces in the state the runtime gives the same answer, and the state it
    gives differs in the nonces alone. -/
@[headline "DA" "A queued action ignores nonces"]
theorem queued_ignores_nonce (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat)
    (action : Action) (signer : ActorId) (nonces : NonceState) :
    runtimeStep cfg { es with nonces := nonces } idx ⟨action, signer, .queued⟩ =
      (runtimeStep cfg es idx ⟨action, signer, .queued⟩).map fun es' =>
        { es' with nonces := nonces } := by
  -- Each gate reads the same fields on both sides.
  have h_adm : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId
      { es with nonces := nonces } ⟨action, signer, .queued⟩ ↔
      BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es
        ⟨action, signer, .queued⟩ := Iff.rfl
  unfold runtimeStep
  by_cases h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es
      ⟨action, signer, .queued⟩
  · rw [dite_eq_left h, dite_eq_left (h_adm.mpr h)]
    rw [show apply_bridge_admissible_with_budget cfg.verify cfg.policy cfg.deploymentId
        { es with nonces := nonces } ⟨action, signer, .queued⟩ idx (h_adm.mpr h) =
        (apply_bridge_admissible_with_budget cfg.verify cfg.policy cfg.deploymentId
          es ⟨action, signer, .queued⟩ idx h).map fun es' => { es' with nonces := nonces } from ?_]
    · cases apply_bridge_admissible_with_budget cfg.verify cfg.policy cfg.deploymentId
        es ⟨action, signer, .queued⟩ idx h with
      | some _ => rfl
      | none =>
        dsimp only [Option.map]
        cases nextGovernance (Governance.turnOf idx) action signer es.governance <;>
          cases nextSwaps (Governance.turnOf idx) action signer es.base es.swaps <;>
          cases nextDeals (Governance.turnOf idx) action signer es.deals <;> rfl
    · unfold apply_bridge_admissible_with_budget
      rw [show (widthGate ⟨action, signer, .queued⟩ { es with nonces := nonces } &&
        topUpGate action signer { es with nonces := nonces }) =
        (widthGate ⟨action, signer, .queued⟩ es && topUpGate action signer es) from rfl]
      split
      · cases nextBudgets (LedgerAction.terms ⟨action, signer, .queued⟩) action signer
            es.budgets with
        | none => rfl
        | some _ => cases nextGovernance (Governance.turnOf idx) action signer es.governance <;>
            cases nextSwaps (Governance.turnOf idx) action signer es.base es.swaps <;>
            cases nextDeals (Governance.turnOf idx) action signer es.deals <;> rfl
      · rfl
  · rw [dite_eq_right h, dite_eq_right (mt h_adm.mp h)]
    rfl

/-- **A queued action needs no budget.**  One that runs still runs when
    any budget is smaller, an empty one included, and it changes a budget
    only by what the action itself buys or sells.  Only selling budget
    needs budget: the units sold. -/
@[headline "DA" "A queued action needs no budget"]
theorem queued_needs_no_budget (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat)
    (action : Action) (signer : ActorId)
    (h : runtimeStep cfg es idx ⟨action, signer, .queued⟩ = .ok es') :
    (∀ a, es'.budgets.balance a + budgetChargeTo (budgetSold action) signer a =
        es.budgets.balance a + budgetCreditTo action a) ∧
      ∀ budgets : BudgetState, (∀ a, budgets.balance a ≤ es.budgets.balance a) →
        budgetSold action ≤ budgets.balance signer →
        ∃ es'', runtimeStep cfg { es with budgets := budgets } idx ⟨action, signer, .queued⟩ =
          .ok es'' := by
  obtain ⟨h_adm, h_apply⟩ := (runtimeStep_ok_iff ..).mp h
  obtain ⟨h_width, h_topUp, _, _, h_next, _, h_gov, _, h_swaps, _, h_deals, rfl⟩ :=
    apply_bridge_admissible_with_budget_eq_some_iff.mp h_apply
  refine ⟨fun a => ?_, fun budgets h_le h_sold => ?_⟩
  · have := budget_changes_only_by_grant_or_charge h_next a
    have h_free : (⟨action, signer, .queued⟩ : LedgerAction).terms.payTo a = 0 := ite_self 0
    rw [h_free] at this
    simpa [LedgerAction.terms, budgetChargeTo] using this
  · have h_width' : widthGate ⟨action, signer, .queued⟩ { es with budgets := budgets } = true := by
      unfold widthGate widthGateAt budgetCreditFits at h_width ⊢
      simp only [LedgerAction.terms, BEq.rfl, Bool.true_or, Bool.and_true, Bool.and_eq_true]
        at h_width ⊢
      refine ⟨h_width.1, ?_⟩
      have h_fits := h_width.2
      revert h_fits
      split
      · next actor units _ =>
        intro h
        have h := of_decide_eq_true h
        have := h_le actor
        exact decide_eq_true (by omega)
      · exact fun h => h
    obtain ⟨budgets', h_next'⟩ : ∃ b, nextBudgets {} action signer budgets = some b := by
      rw [← Option.isSome_iff_exists, Option.isSome_iff_ne_none, ne_eq, nextBudgets_eq_none_iff]
      show ¬ _ < 0 + budgetSold action
      omega
    exact ⟨_, (runtimeStep_ok_iff ..).mpr ⟨h_adm,
      apply_bridge_admissible_with_budget_eq_some_iff.mpr
        ⟨h_width', h_topUp, rfl, _, h_next', _, h_gov, _, h_swaps, _, h_deals, rfl⟩⟩⟩

/-- **A disabled key signs nothing.**  While the registry holds the empty key
    for an account, the runtime refuses every signed action of it, whatever
    the verifier says of the signature. -/
@[headline "DA" "A disabled key signs nothing"]
theorem disabled_key_never_signs (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat)
    (st : SignedAction) (terms : Terms) (key : PublicKey) (h_key : es.registry[st.signer]? = some key)
    (h_empty : key.size = 0) :
    runtimeStep cfg es idx (st.toLedger terms) = .error .notAdmissible := by
  unfold runtimeStep
  rw [dite_eq_right]
  intro h
  obtain ⟨_, key', h_key', h_size, _⟩ := h.toAdmissibleWith.2.1
  rw [show es.registry[st.signer]? = some key' from h_key'] at h_key
  cases h_key
  exact h_size h_empty

end LegalKernel.Runtime
