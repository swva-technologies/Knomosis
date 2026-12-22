-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.ProductionApply — a total, production-faithful
semantic core for the fault-proof layer.

## Why this exists

The runtime advances state through
`Bridge.apply_bridge_admissible_with_budget`, whose bridge leg records
consumed deposits and appends pending withdrawals.  The published
root follows it, so the fault-proof layer and the dispute pipeline
refer to this module's functions.

The production stepper cannot be the reference directly because it is
*guarded*: `apply_bridge_admissible_with` takes a
`BridgeAdmissibleWith` witness, so it is not a total function of
`(state, action)`.  `productionApply` is the total function it
computes, and `apply_bridge_admissible_with_eq_productionApply` proves
the two agree wherever the guarded form is defined.

## Scope

Both legs are covered.  The bridge leg is `productionApply`.  The
budget leg — `apply_bridge_admissible_with_budget`'s `epochBudgets`
grant and consume — is `productionApplyBudget`, split from the
five-gate admission predicate `budgetGateAdmits` because the guarded
entry point returns `Option ExtendedState` and a step VM needs the
computation, not the gate: by the time a bisection game reaches a
single step, admission already happened on L2 and the dispute is
over what the state became.  `apply_bridge_admissible_with_budget_eq`
composes the two back into the guarded entry point.

`stepFunction` puts the epoch advance in front, and `stepReplay`
folds it along a log.  `Runtime.stepReplay_runtimeFoldLogged`
(`Runtime/Reachable.lean`) proves that the fold over what the runtime
logged is the runtime's state.
-/

import LegalKernel.Bridge.Admissible
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge

/-! ## The kernel/authority leg -/

/-- The kernel/authority leg of a step, with no admissibility witness:
    the kernel step, the signer's nonce advance, and the registry and
    local-policy effects.  `step_impl` is a no-op when the precondition
    fails, so an inadmissible action leaves the balances alone.  Bridge
    and budget effects belong to `productionApplyBudget`. -/
def kernelCoreApply (es : ExtendedState) (st : SignedAction) : ExtendedState :=
  let stepped := advanceNonce
    { es with base := step_impl es.base (Action.toTransition st.action st.signer) } st.signer
  { stepped with
      registry := applyActionToRegistry stepped.registry st.action
    , localPolicies := applyActionToLocalPolicies stepped.localPolicies st.signer st.action }

/-- The guarded stepper's kernel/authority leg is `kernelCoreApply`. -/
theorem apply_admissible_with_eq_kernelCoreApply
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (h : AdmissibleWith verify P d es st) :
    apply_admissible_with verify P d es st h = kernelCoreApply es st := rfl

/-! ## The production state advance, as a total function -/

/-- What the runtime's bridge-aware entry point computes, without
    the admissibility witness.

    `apply_bridge_admissible_with` is
    `apply_admissible_with` followed by the bridge-state effect;
    this is the same composition with the guarded call replaced by
    the total `kernelCoreApply` it equals. -/
def productionApply (es : ExtendedState) (st : SignedAction)
    (l2LogIndex : Nat) : ExtendedState :=
  let es' := kernelCoreApply es st
  { es' with bridge := applyActionToBridgeState es.bridge st.action l2LogIndex }

/-- **The total core is faithful.**  Wherever the guarded production
    stepper is defined, it computes exactly `productionApply`.

    This is what lets the fault-proof layer re-anchor on the
    production advance without carrying an admissibility witness
    into the step VM. -/
theorem apply_bridge_admissible_with_eq_productionApply
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (deploymentId : ByteArray)
    (es : ExtendedState) (st : SignedAction) (l2LogIndex : Nat)
    (h : BridgeAdmissibleWith verify P deploymentId es st) :
    apply_bridge_admissible_with verify P deploymentId es st l2LogIndex h =
      productionApply es st l2LogIndex := by
  unfold apply_bridge_admissible_with productionApply
  rw [apply_admissible_with_eq_kernelCoreApply]

/-! ## The budget leg

`apply_bridge_admissible_with_budget` is the entry point the runtime
actually calls (`Runtime/Loop.lean:220`, `:558`).  On top of the
bridge-aware advance it mutates `epochBudgets`: a grant for the three
budget-granting actions, and a consume for every signer except
`bridgeActor`.  It returns `Option ExtendedState` because six
admission gates can refuse — which is exactly why its total form has
to separate "what it computes when it admits" from "whether it
admits".

`productionApplyBudget` is the former.  `budgetGateAdmits` is the
latter, and the two compose back into the guarded entry point by
`apply_bridge_admissible_with_budget_eq`.  The step VM needs the
computation, not the gate: by the time the bisection game reaches a
single step, admission already happened on L2 and the dispute is
over what the state became. -/

/-- The epoch-budget grant leg: the three actions that mint budget,
    and the identity for every other action. -/
def budgetGrant (signer : ActorId) (action : Action)
    (freeTier currentEpoch : Nat) (ebs : EpochBudgetState) : EpochBudgetState :=
  match action with
  | .depositWithFee _ recipient _ _ _ g _ _ =>
      ebs.topUp recipient currentEpoch freeTier g
  | .topUpActionBudget _ _ inc _ =>
      ebs.topUp signer currentEpoch freeTier inc
  | .topUpActionBudgetFor recipient _ _ inc _ =>
      ebs.topUp recipient currentEpoch freeTier inc
  | _ => ebs

/-- Whether the six admission gates plus the consume succeed.  Split
    out from the computation because the step VM needs what the
    advance produces, not whether admission would have allowed it —
    admission already happened on L2. -/
def budgetGateAdmits (es : ExtendedState) (st : SignedAction)
    (pricing : BudgetPricing) : Bool :=
  match es.budgetPolicy with
  | .bounded freeTier actionCost currentEpoch _ =>
      widthGate st.action st.signer es &&
      topUpActionBudget_gasCheck st.action st.signer es &&
      depositWithFee_signerCheck st.action st.signer &&
      topUpActionBudgetFor_gate st.action st.signer es &&
      topUpPriceCheck st.action pricing &&
      claimBudgetRefund_gate st.action st.signer es pricing &&
      (st.signer = bridgeActor ||
        (EpochBudgetState.consume es.epochBudgets st.signer currentEpoch freeTier
          (actionCost + refundConsumeExtra st.action)).isSome)

/-- What the runtime's budget-aware entry point computes when it
    admits: the bridge-aware advance, then the consume (skipped for
    `bridgeActor`), then the grant. -/
def productionApplyBudget (es : ExtendedState) (st : SignedAction)
    (l2LogIndex : Nat) : ExtendedState :=
  match es.budgetPolicy with
  | .bounded freeTier actionCost currentEpoch _ =>
      let applied := productionApply es st l2LogIndex
      if st.signer = bridgeActor then
        { applied with
            epochBudgets :=
              budgetGrant st.signer st.action freeTier currentEpoch es.epochBudgets }
      else
        match EpochBudgetState.consume es.epochBudgets st.signer currentEpoch freeTier
                (actionCost + refundConsumeExtra st.action) with
        | none      => applied
        | some ebs' =>
            { applied with
                epochBudgets :=
                  budgetGrant st.signer st.action freeTier currentEpoch ebs' }

/-- **The budget-aware core is faithful.**  Wherever the guarded
    entry point admits, it returns exactly `productionApplyBudget`;
    wherever it refuses, `budgetGateAdmits` is false.

    This is the shape the step VM needs: one total function for the
    computation, one decidable predicate for the gate, and a proof
    that together they are the production entry point. -/
@[headline_owed "B-3" "Production-faithful semantic core" "AD.2b"]
theorem apply_bridge_admissible_with_budget_eq
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (l2LogIndex : Nat)
    (h : BridgeAdmissibleWith verify P d es st)
    (pricing : BudgetPricing) :
    apply_bridge_admissible_with_budget verify P d es st l2LogIndex h pricing =
      (if budgetGateAdmits es st pricing then
         some (productionApplyBudget es st l2LogIndex)
       else none) := by
  unfold apply_bridge_admissible_with_budget budgetGateAdmits productionApplyBudget
  cases _h_pol : es.budgetPolicy with
  | bounded freeTier actionCost currentEpoch epochLength =>
    -- Peel the six gates in order; each false arm is `none` on both
    -- sides, and the surviving arm splits on the bridgeActor
    -- exemption and then on the consume.
    by_cases g₀ : widthGate st.action st.signer es
    case neg => simp [g₀]
    by_cases g₁ : topUpActionBudget_gasCheck st.action st.signer es
    case neg => simp [g₀, g₁]
    by_cases g₂ : depositWithFee_signerCheck st.action st.signer
    case neg => simp [g₀, g₁, g₂]
    by_cases g₃ : topUpActionBudgetFor_gate st.action st.signer es
    case neg => simp [g₀, g₁, g₂, g₃]
    by_cases g₄ : topUpPriceCheck st.action pricing
    case neg => simp [g₀, g₁, g₂, g₃, g₄]
    by_cases g₅ : claimBudgetRefund_gate st.action st.signer es pricing
    case neg => simp [g₀, g₁, g₂, g₃, g₄, g₅]
    simp only [g₀, g₁, g₂, g₃, g₄, g₅, Bool.true_and, Bool.and_true]
    by_cases hb : st.signer = bridgeActor
    · simp only [hb, if_pos, decide_true, Bool.true_or]
      rw [apply_bridge_admissible_with_eq_productionApply]
      simp only [budgetGrant]
      cases st.action <;> rfl
    · cases h_c : EpochBudgetState.consume es.epochBudgets st.signer currentEpoch
                    freeTier (actionCost + refundConsumeExtra st.action) with
      | none   => simp [hb]
      | some _ =>
        simp only [hb, decide_false, Bool.false_or, Option.isSome_some]
        rw [apply_bridge_admissible_with_eq_productionApply]
        simp only [budgetGrant]
        cases st.action <;> rfl

/-- The bridge sub-state after one production advance: the bridge leg's
    effect, which the budget leg leaves alone. -/
theorem productionApplyBudget_bridge
    (es : ExtendedState) (st : SignedAction) (l2LogIndex : Nat) :
    (productionApplyBudget es st l2LogIndex).bridge
      = applyActionToBridgeState es.bridge st.action l2LogIndex := by
  unfold productionApplyBudget productionApply
  -- Only `epochBudgets` differs between the three branches; the
  -- bridge field is written once, before any of them.  The consume is
  -- a match on a non-constructor, so generalise it rather than
  -- hoping for iota.
  cases h_pol : es.budgetPolicy with
  | bounded freeTier actionCost currentEpoch epochLength =>
    simp only []
    by_cases h : st.signer = bridgeActor
    · simp only [if_pos h]
    · simp only [if_neg h]
      cases _hc : EpochBudgetState.consume es.epochBudgets st.signer currentEpoch
                    freeTier (actionCost + refundConsumeExtra st.action) with
      | none   => simp only []
      | some _ => simp only []

/-! ## The adjudicated step -/

/-- **One step of the chain**: the epoch advance for log index
    `l2LogIndex`, then the production advance.  An action that would
    push a field past its fixed-width head leaves the state alone, as
    the runtime's refusal does.  This is the function the runtime
    computes when it accepts (`Runtime.runtimeStep_ok_eq`) and the one
    the terminal step adjudicates. -/
def stepFunction (es : ExtendedState) (st : SignedAction) (l2LogIndex : Nat) :
    ExtendedState :=
  let es₀ := es.withAdvancedEpoch l2LogIndex
  if widthGate st.action st.signer es₀ then productionApplyBudget es₀ st l2LogIndex else es

/-- Where the width gate passes, the step is the production advance. -/
theorem stepFunction_of_width {es : ExtendedState} {st : SignedAction} {idx : Nat}
    (h : widthGate st.action st.signer (es.withAdvancedEpoch idx) = true) :
    stepFunction es st idx = productionApplyBudget (es.withAdvancedEpoch idx) st idx :=
  if_pos h

/-- **Where it refuses, the step is a no-op.** -/
@[api] theorem stepFunction_of_crossing {es : ExtendedState} {st : SignedAction} {idx : Nat}
    (h : widthGate st.action st.signer (es.withAdvancedEpoch idx) = false) :
    stepFunction es st idx = es :=
  if_neg (by simp [h])

/-- The budget gates open with the width gate. -/
theorem widthGate_of_budgetGateAdmits {es : ExtendedState} {st : SignedAction}
    {pricing : BudgetPricing} (h : budgetGateAdmits es st pricing = true) :
    widthGate st.action st.signer es = true := by
  unfold budgetGateAdmits at h
  cases hp : es.budgetPolicy
  rw [hp] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

/-- `stepFunction` along the log entries from index `idx`, checking
    nothing.  The dispute pipeline replays with it, because it judges
    logs whose admissibility is the question. -/
def stepReplay (es : ExtendedState) (idx : Nat) : List SignedAction → ExtendedState
  | []         => es
  | st :: rest => stepReplay (stepFunction es st idx) (idx + 1) rest

end FaultProof
end LegalKernel
