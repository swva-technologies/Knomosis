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
root follows it, so the fault-proof layer refers to this module's
functions.

The production stepper cannot be the reference directly because it is
*guarded*: `apply_bridge_admissible_with` takes a
`BridgeAdmissibleWith` witness, so it is not a total function of
`(state, action)`.  `productionApply` is the total function it
computes, and `apply_bridge_admissible_with_eq_productionApply` proves
the two agree wherever the guarded form is defined.

## Scope

Both legs are covered.  The bridge leg is `productionApply`.  The
budget leg, the credit and the charge of `Authority.nextBudgets`, is
`productionApplyBudget`, split from the
admission predicate `stepGatesAdmit` because the guarded
entry point returns `Option ExtendedState` and a step VM needs the
computation, not the gate: admission is a verdict of its own
(`VerifierAdmission.lean`).  `apply_bridge_admissible_with_budget_eq`
composes the two back into the guarded entry point.

`stepFunction` is the step a refutation re-runs.
-/

import LegalKernel.Bridge.Admissible
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Governance
open LegalKernel.Bridge

/-! ## The kernel/authority leg -/

/-- The kernel/authority leg of a step, with no admissibility witness:
    the kernel step, the use of the signer's nonce, and the registry and
    local-policy effects.  `step_impl` is a no-op when the precondition
    fails, so an inadmissible action leaves the balances alone.  Bridge
    and budget effects belong to `productionApplyBudget`. -/
def kernelCoreApply (es : ExtendedState) (st : LedgerAction) : ExtendedState :=
  let stepped := st.useNonce
    { es with base := step_impl es.base (Action.toTransition st.action st.signer) }
  { stepped with
      registry := applyActionToRegistry stepped.registry st.action
    , localPolicies := applyActionToLocalPolicies stepped.localPolicies st.signer st.action }

/-- The guarded stepper's kernel/authority leg is `kernelCoreApply`. -/
theorem apply_admissible_with_eq_kernelCoreApply
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : LedgerAction) (h : AdmissibleWith verify P d es st) :
    apply_admissible_with verify P d es st h = kernelCoreApply es st := rfl

/-! ## The production state advance, as a total function -/

/-- What the runtime's bridge-aware entry point computes, without
    the admissibility witness.

    `apply_bridge_admissible_with` is
    `apply_admissible_with` followed by the bridge-state effect;
    this is the same composition with the guarded call replaced by
    the total `kernelCoreApply` it equals. -/
def productionApply (es : ExtendedState) (st : LedgerAction)
    (position : Nat) : ExtendedState :=
  let es' := kernelCoreApply es st
  { es' with bridge := applyActionToBridgeState es.bridge st.action position }

/-- **The total core is faithful.**  Wherever the guarded production
    stepper is defined, it computes exactly `productionApply`.

    This is what lets the fault-proof layer re-anchor on the
    production advance without carrying an admissibility witness
    into the step VM. -/
theorem apply_bridge_admissible_with_eq_productionApply
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (deploymentId : ByteArray)
    (es : ExtendedState) (st : LedgerAction) (position : Nat)
    (h : BridgeAdmissibleWith verify P deploymentId es st) :
    apply_bridge_admissible_with verify P deploymentId es st position h =
      productionApply es st position := by
  unfold apply_bridge_admissible_with productionApply
  rw [apply_admissible_with_eq_kernelCoreApply]

/-! ## The budget leg

`apply_bridge_admissible_with_budget` is the entry point the runtime
calls.  On top of the bridge-aware advance it stores the new budgets
and rooms, and it returns `Option ExtendedState` because the gates can refuse.
`productionApplyBudget` is what it computes when it admits and
`stepGatesAdmit` is whether it does;
`apply_bridge_admissible_with_budget_eq` composes the two back.  The
step VM needs the computation, not the gate: admission is a verdict of
its own (`VerifierAdmission.lean`). -/

/-- Whether the width gate, the top-up gate and the signer's limits pass,
    the signer can pay, and the rooms, the swap rounds and the deals agree. -/
def stepGatesAdmit (es : ExtendedState) (st : LedgerAction) (position : Nat) : Bool :=
  widthGate st es && topUpGate st.action st.signer es && limitsGate st (turnOf position) &&
    (nextBudgets st.terms st.action st.signer es.budgets).isSome &&
    (nextGovernance (turnOf position) st.action st.signer es.governance).isSome &&
    (nextSwaps (turnOf position) st.action st.signer es.base es.swaps).isSome &&
    (nextDeals (turnOf position) st.action st.signer es.deals).isSome

/-- What the runtime's budget-aware entry point computes when it
    admits: the bridge-aware advance, the new budgets, rooms, swap rounds and
    deals.  Whatever refuses stays as it was. -/
def productionApplyBudget (es : ExtendedState) (st : LedgerAction)
    (position : Nat) : ExtendedState :=
  { productionApply es st position with
      budgets := (nextBudgets st.terms st.action st.signer es.budgets).getD es.budgets
      governance := (nextGovernance (turnOf position) st.action st.signer es.governance).getD
        es.governance
      swaps := (nextSwaps (turnOf position) st.action st.signer es.base es.swaps).getD es.swaps
      deals := (nextDeals (turnOf position) st.action st.signer es.deals).getD es.deals }

/-- **The budget-aware core is faithful.**  Wherever the guarded
    entry point admits, it returns exactly `productionApplyBudget`;
    wherever it refuses, `stepGatesAdmit` is false.

    This is the shape the step VM needs: one total function for the
    computation, one decidable predicate for the gate, and a proof
    that together they are the production entry point. -/
@[headline "B-3" "Production-faithful semantic core"]
theorem apply_bridge_admissible_with_budget_eq
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : LedgerAction) (position : Nat)
    (h : BridgeAdmissibleWith verify P d es st) :
    apply_bridge_admissible_with_budget verify P d es st position h =
      (if stepGatesAdmit es st position then
         some (productionApplyBudget es st position)
       else none) := by
  unfold apply_bridge_admissible_with_budget stepGatesAdmit productionApplyBudget
  rw [apply_bridge_admissible_with_eq_productionApply]
  cases widthGate st es && topUpGate st.action st.signer es && limitsGate st (turnOf position) <;>
    cases nextBudgets st.terms st.action st.signer es.budgets <;>
    cases nextGovernance (turnOf position) st.action st.signer es.governance <;>
    cases nextSwaps (turnOf position) st.action st.signer es.base es.swaps <;>
    cases nextDeals (turnOf position) st.action st.signer es.deals <;> rfl

/-- The bridge sub-state after one production advance: the bridge leg's
    effect, which the budget leg leaves alone. -/
theorem productionApplyBudget_bridge
    (es : ExtendedState) (st : LedgerAction) (position : Nat) :
    (productionApplyBudget es st position).bridge
      = applyActionToBridgeState es.bridge st.action position := rfl

/-! ## The adjudicated step -/

/-- **One step of the chain**: the production advance.  An action that
    would push a field past its fixed-width head leaves the state alone,
    as the runtime's refusal does.  This is the function the runtime
    computes when it accepts (`Runtime.runtimeStep_ok_eq`) and the one
    the terminal step adjudicates. -/
def stepFunction (es : ExtendedState) (st : LedgerAction) (position : Nat) :
    ExtendedState :=
  if widthGate st es then productionApplyBudget es st position else es

/-- Where the width gate passes, the step is the production advance. -/
theorem stepFunction_of_width {es : ExtendedState} {st : LedgerAction} {idx : Nat}
    (h : widthGate st es = true) :
    stepFunction es st idx = productionApplyBudget es st idx :=
  ite_eq_left h

/-- **Where it refuses, the step is a no-op.** -/
@[api] theorem stepFunction_of_crossing {es : ExtendedState} {st : LedgerAction} {idx : Nat}
    (h : widthGate st es = false) :
    stepFunction es st idx = es :=
  ite_eq_right (by simp [h])

/-- The step's gates open with the width gate. -/
theorem widthGate_of_stepGatesAdmit {es : ExtendedState} {st : LedgerAction}
    {idx : Nat} (h : stepGatesAdmit es st idx = true) :
    widthGate st es = true := by
  simp only [stepGatesAdmit, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

end FaultProof
end LegalKernel
