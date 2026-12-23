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
    accepted step keeps the two accumulating fields, the epoch budgets
    and the withdrawal counter, under their 8-byte heads.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge

/-! ## Refusal -/

/-- An accepted step passed the width gate at the state the runtime
    evaluated it in. -/
@[api] theorem widthGate_of_runtimeStep_ok (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction) (hok : runtimeStep cfg es idx st = .ok es') :
    widthGate st.action st.signer (es.withAdvancedEpoch idx) = true := by
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).mp hok
  unfold apply_bridge_admissible_with_budget at happ
  cases hpol : (es.withAdvancedEpoch idx).budgetPolicy with
  | bounded freeTier actionCost currentEpoch epochLength =>
    rw [hpol] at happ
    exact (of_guard_eq_some happ).1

/-- An accepted action's fields fit the encodings that carry them. -/
theorem fieldsBounded_of_runtimeStep_ok {cfg : RuntimeConfig} {es es' : ExtendedState}
    {idx : Nat} {st : SignedAction} (hok : runtimeStep cfg es idx st = .ok es') :
    Encoding.Action.fieldsBounded st.action := by
  have h := widthGate_of_runtimeStep_ok cfg es es' idx st hok
  simp only [widthGate, widthGateAt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

/-- An action the width gate refuses never produces a state. -/
@[api] theorem runtimeStep_refused_of_width (cfg : RuntimeConfig) (es : ExtendedState)
    (idx : Nat) (st : SignedAction)
    (hcross : widthGate st.action st.signer (es.withAdvancedEpoch idx) = false) :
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
    (st : SignedAction) (rest : List SignedAction)
    (hcross : widthGate st.action st.signer (p.state.withAdvancedEpoch p.idx) = false) :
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
    (st : SignedAction) (rest : List SignedAction)
    (hsig : st.sig.size = wireSignatureSize)
    (hsize : Encoding.MAX_SIGNED_ACTION_BYTES
      < (Encoding.Encodable.encode (T := SignedAction) st).length) :
    runtimeFold cfg p (st :: rest) = runtimeFold cfg p rest ∧
      runtimeFoldLogged cfg p (st :: rest) = runtimeFoldLogged cfg p rest := by
  refine runtimeFold_skips_crossing cfg p st rest ?_
  cases hgate : widthGate st.action st.signer (p.state.withAdvancedEpoch p.idx) with
  | false => rfl
  | true =>
    exact absurd (Encoding.signedAction_encode_length_le st _ hgate hsig)
      (Nat.not_le_of_lt hsize)

/-! ## Preservation -/

/-- Every stored budget balance fits its 8-byte head. -/
def BudgetsFit (ebs : EpochBudgetState) : Prop :=
  ∀ (a : ActorId) (b : ActorBudget), ebs[a]? = some b → b.budgetBalance < 256 ^ 8

/-- In a fitting table, the budget the gate meters against fits too,
    provided the free tier does. -/
private theorem currentBudget_fits (ebs : EpochBudgetState) (a : ActorId) (now ft : Nat)
    (hfit : BudgetsFit ebs) (hft : ft < 256 ^ 8) :
    ebs.currentBudget a now ft < 256 ^ 8 := by
  have hcell : (ebs[a]?.getD ActorBudget.empty).budgetBalance < 256 ^ 8 := by
    cases hc : ebs[a]? with
    | none => simp
    | some b => exact hfit a b hc
  unfold EpochBudgetState.currentBudget ActorBudget.normalise
  split
  · exact Nat.max_lt.mpr ⟨hcell, hft⟩
  · exact hcell

/-- Writing one fitting cell keeps the table fitting. -/
private theorem budgetsFit_insert (ebs : EpochBudgetState) (a : ActorId) (b : ActorBudget)
    (hfit : BudgetsFit ebs) (hb : b.budgetBalance < 256 ^ 8) :
    BudgetsFit (ebs.insert a b) := by
  intro a' b' hget
  by_cases h : a = a'
  · subst h
    rw [RBMap.find?_insert_self] at hget
    cases hget
    exact hb
  · rw [RBMap.find?_insert_other _ a a' _ h] at hget
    exact hfit a' b' hget

/-- A top-up whose credited balance fits keeps the table fitting. -/
private theorem budgetsFit_topUp (ebs : EpochBudgetState) (a : ActorId) (now ft n : Nat)
    (hfit : BudgetsFit ebs) (hn : ebs.currentBudget a now ft + n < 256 ^ 8) :
    BudgetsFit (ebs.topUp a now ft n) :=
  budgetsFit_insert ebs a _ hfit hn

/-- A consume only lowers a balance, so it keeps the table fitting and
    raises nobody's budget. -/
private theorem consume_fits (ebs ebs' : EpochBudgetState) (a : ActorId) (now ft cost : Nat)
    (hfit : BudgetsFit ebs) (hft : ft < 256 ^ 8)
    (hc : ebs.consume a now ft cost = some ebs') :
    BudgetsFit ebs' ∧
      ∀ a', ebs'.currentBudget a' now ft ≤ ebs.currentBudget a' now ft := by
  constructor
  · unfold EpochBudgetState.consume at hc
    cases hcell : (ebs[a]?.getD ActorBudget.empty).consume now ft cost with
    | none => rw [hcell] at hc; cases hc
    | some b' =>
      rw [hcell] at hc
      cases hc
      refine budgetsFit_insert ebs a b' hfit ?_
      rw [ActorBudget.consume_some_budgetBalance _ now ft cost b' hcell]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (currentBudget_fits ebs a now ft hfit hft)
  · intro a'
    by_cases h : a = a'
    · subst h
      rw [EpochBudgetState.currentBudget_after_consume_self ebs a now ft cost ebs' hc]
      exact Nat.sub_le _ _
    · rw [EpochBudgetState.currentBudget_after_consume_other ebs a a' now ft cost ebs' hc h]
      exact Nat.le_refl _

/-- A grant the width gate passed keeps the table fitting, measured
    against any table whose budgets are no larger than the state's. -/
private theorem budgetGrant_fits (es : ExtendedState) (action : Action) (signer : ActorId)
    (ebs : EpochBudgetState) (freeTier actionCost currentEpoch epochLength : Nat)
    (hpol : es.budgetPolicy = .bounded freeTier actionCost currentEpoch epochLength)
    (hgate : widthGate action signer es = true) (hfit : BudgetsFit ebs)
    (hle : ∀ a, ebs.currentBudget a currentEpoch freeTier
      ≤ es.epochBudgets.currentBudget a currentEpoch freeTier) :
    BudgetsFit (FaultProof.budgetGrant signer action freeTier currentEpoch ebs) := by
  have hcredit : budgetCreditFits action signer es.budgetPolicy
      (fun a => es.epochBudgets[a]?.getD ActorBudget.empty) = true := by
    unfold widthGate widthGateAt at hgate
    simp only [Bool.and_eq_true] at hgate
    exact hgate.2
  unfold budgetCreditFits at hcredit
  rw [hpol] at hcredit
  cases action <;>
    first
      | exact hfit
      | exact budgetsFit_topUp ebs _ currentEpoch freeTier _ hfit
          (Nat.lt_of_le_of_lt (Nat.add_le_add_right (hle _) _) (of_decide_eq_true hcredit))

/-- **An accepted step keeps every epoch budget under its head.**  The
    free tier is a genesis value no action writes, so its bound is a
    genesis obligation. -/
@[api] theorem runtimeStep_budgetsFit (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction) (freeTier actionCost currentEpoch epochLength : Nat)
    (hpol : (es.withAdvancedEpoch idx).budgetPolicy
      = .bounded freeTier actionCost currentEpoch epochLength)
    (hft : freeTier < 256 ^ 8) (hfit : BudgetsFit es.epochBudgets)
    (hok : runtimeStep cfg es idx st = .ok es') :
    BudgetsFit es'.epochBudgets := by
  have hgate := widthGate_of_runtimeStep_ok cfg es es' idx st hok
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).mp hok
  have hfitEff : BudgetsFit (es.withAdvancedEpoch idx).epochBudgets := hfit
  rw [FaultProof.apply_bridge_admissible_with_budget_eq] at happ
  split at happ
  · cases happ
    unfold FaultProof.productionApplyBudget
    rw [hpol]
    dsimp only
    split
    · exact budgetGrant_fits _ _ _ _ _ _ _ _ hpol hgate hfitEff (fun _ => Nat.le_refl _)
    · split
      · -- The gate has already checked that the consume succeeds.
        rename_i hadm hb _ hnone
        unfold FaultProof.budgetGateAdmits at hadm
        rw [hpol] at hadm
        simp [hb, hnone] at hadm
      · rename_i ebs' hc
        obtain ⟨hfit', hle⟩ := consume_fits _ ebs' _ _ _ _ hfitEff hft hc
        exact budgetGrant_fits _ _ _ _ _ _ _ _ hpol hgate hfit' hle
  · cases happ

/-- **An accepted step keeps the withdrawal counter under its head.** -/
@[api] theorem runtimeStep_nextWdId_fits (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction) (hfit : es.bridge.nextWdId < 256 ^ 8)
    (hok : runtimeStep cfg es idx st = .ok es') :
    es'.bridge.nextWdId < 256 ^ 8 := by
  have hgate := widthGate_of_runtimeStep_ok cfg es es' idx st hok
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).mp hok
  rw [(apply_bridge_admissible_with_budget_base_bridge_eq _ _ _ _ _ _ h happ).2]
  have hbr : (es.withAdvancedEpoch idx).bridge = es.bridge := rfl
  show (applyActionToBridgeState (es.withAdvancedEpoch idx).bridge st.action idx).nextWdId
    < 256 ^ 8
  have hwd : withdrawalIdFits st.action (es.withAdvancedEpoch idx).bridge.nextWdId = true := by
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
