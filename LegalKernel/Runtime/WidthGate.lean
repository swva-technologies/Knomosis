-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.ProductionApply
import LegalKernel.Encoding.SignedAction
import LegalKernel.Runtime.Step
import LegalKernel.Meta.Attributes

/-!
# A write past its head is refused (Genesis Plan §8.8.2, plan unit BD.2a)

The state root commits to fixed-width encodings, so a field that
overflows its head loses its high bits and two states can share a
root.  `Authority.widthGate` refuses such an action.  This module
proves what the refusal means where it matters:

  * `runtimeStep_refused_of_width`: the runtime returns
    `budgetRejected` or `notAdmissible`, never a state;
  * `runtimeFold_skips_crossing`: a submission stream that contains the
    action reaches the state it reaches without it, so the crossing
    write is a no-op;
  * `runtimeFold_skips_oversized`: so is an action that encodes past
    `Encoding.MAX_SIGNED_ACTION_BYTES`;
  * `FaultProof.stepFunction_of_crossing`: the adjudicated step is a
    no-op too, so a sequencer that publishes a root including the write
    loses the dispute;
  * `runtimeStep_budgetsFit` and `runtimeStep_nextWdId_fits`: every
    accepted step keeps the two accumulating fields, the budgets
    and the withdrawal counter, under their 8-byte heads.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge

/-! ## Refusal -/

/-- An accepted step passed the width gate. -/
@[api] theorem widthGate_of_runtimeStep_ok (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : LedgerAction) (hok : runtimeStep cfg es idx st = .ok es') :
    widthGate st.action es = true := by
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).mp hok
  exact (apply_bridge_admissible_with_budget_eq_some_iff.mp happ).1

/-- An accepted action's fields fit the encodings that carry them. -/
theorem fieldsBounded_of_runtimeStep_ok {cfg : RuntimeConfig} {es es' : ExtendedState}
    {idx : Nat} {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') :
    Encoding.Action.fieldsBounded st.action := by
  have h := widthGate_of_runtimeStep_ok cfg es es' idx st hok
  simp only [widthGate, widthGateAt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

/-- An action the width gate refuses never produces a state. -/
@[api] theorem runtimeStep_refused_of_width (cfg : RuntimeConfig) (es : ExtendedState)
    (idx : Nat) (st : LedgerAction)
    (hcross : widthGate st.action es = false) :
    ∃ e, runtimeStep cfg es idx st = .error e := by
  cases hstep : runtimeStep cfg es idx st with
  | error e => exact ⟨e, rfl⟩
  | ok es' =>
    have := widthGate_of_runtimeStep_ok cfg es es' idx st hstep
    rw [hcross] at this
    cases this

/-- **A crossing write is a no-op.**  Submitting an action that would
    push a field past its head leaves the replay exactly where it was:
    same state, same log index, and nothing logged. -/
@[api] theorem runtimeFold_skips_crossing (cfg : RuntimeConfig) (p : ReplayPoint)
    (st : LedgerAction) (rest : List LedgerAction)
    (hcross : widthGate st.action p.state = false) :
    runtimeFold cfg p (st :: rest) = runtimeFold cfg p rest ∧
      runtimeFoldLogged cfg p (st :: rest) = runtimeFoldLogged cfg p rest := by
  obtain ⟨e, he⟩ := runtimeStep_refused_of_width cfg p.state p.idx st hcross
  constructor
  · simp only [runtimeFold, he]
  · simp only [runtimeFoldLogged, he]

/-- **An oversized action is a no-op**: one that encodes past
    `MAX_SIGNED_ACTION_BYTES` cannot have passed the width gate, so a
    stream that holds it reaches the state it reaches without it. -/
@[api] theorem runtimeFold_skips_oversized (cfg : RuntimeConfig) (p : ReplayPoint)
    (st : SignedAction) (rest : List LedgerAction)
    (hsig : st.sig.size = wireSignatureSize)
    (hsize : Encoding.MAX_SIGNED_ACTION_BYTES
      < (Encoding.Encodable.encode (T := SignedAction) st).length) :
    runtimeFold cfg p (st :: rest) = runtimeFold cfg p rest ∧
      runtimeFoldLogged cfg p (st :: rest) = runtimeFoldLogged cfg p rest := by
  refine runtimeFold_skips_crossing cfg p st rest ?_
  show widthGate st.action p.state = false
  cases hgate : widthGate st.action p.state with
  | false => rfl
  | true =>
    exact absurd (Encoding.signedAction_encode_length_le st _ hgate hsig)
      (Nat.not_le_of_lt hsize)

/-! ## Preservation -/

/-- Every budget fits its 8-byte head. -/
def BudgetsFit (b : BudgetState) : Prop :=
  ∀ a : ActorId, b.balance a < 256 ^ 8

/-- **An accepted step keeps every budget under its head.**  Strategy: a
    budget moves by its credit less its charge
    (`budget_changes_only_by_grant_or_charge`), and the width gate
    checked that the credited one still fits. -/
@[api] theorem runtimeStep_budgetsFit (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : LedgerAction) (hfit : BudgetsFit es.budgets)
    (hok : runtimeStep cfg es idx st = .ok es') :
    BudgetsFit es'.budgets := by
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).mp hok
  obtain ⟨hgate, _, b, hb, _, _, rfl⟩ := apply_bridge_admissible_with_budget_eq_some_iff.mp happ
  intro a
  have hmove := budget_changes_only_by_grant_or_charge hb a
  have hcredit : es.budgets.balance a + budgetCreditTo st.action a < 256 ^ 8 := by
    simp only [widthGate, widthGateAt, Bool.and_eq_true] at hgate
    have hfits := hgate.2
    unfold budgetCreditFits at hfits
    unfold budgetCreditTo
    cases hc : budgetCredit st.action with
    | none => exact hfit a
    | some p =>
      rw [hc] at hfits
      dsimp only at hfits ⊢
      split
      · rename_i ha; rw [← ha]; exact of_decide_eq_true hfits
      · exact hfit a
  show b.balance a < 256 ^ 8
  omega

/-- **An accepted step keeps the withdrawal counter under its head.** -/
@[api] theorem runtimeStep_nextWdId_fits (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : LedgerAction) (hfit : es.bridge.nextWdId < 256 ^ 8)
    (hok : runtimeStep cfg es idx st = .ok es') :
    es'.bridge.nextWdId < 256 ^ 8 := by
  have hgate := widthGate_of_runtimeStep_ok cfg es es' idx st hok
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).mp hok
  rw [apply_bridge_admissible_with_budget_eq_with_budgets happ]
  have hbr : es.bridge = es.bridge := rfl
  show (applyActionToBridgeState es.bridge st.action idx).nextWdId
    < 256 ^ 8
  have hwd : withdrawalIdFits st.action es.bridge.nextWdId = true := by
    unfold widthGate widthGateAt at hgate
    simp only [Bool.and_eq_true] at hgate
    exact hgate.1.2
  unfold withdrawalIdFits at hwd
  rw [hbr] at hwd ⊢
  cases hact : st.action <;> rw [hact] at hwd <;>
    first
      | exact hfit
      | exact of_decide_eq_true hwd

end Runtime
end LegalKernel
