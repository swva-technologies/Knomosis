-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.SignedAction
import LegalKernel.Encoding.Action

/-!
LegalKernel.Authority.BudgetGate: what an action does to the action
budgets, and the two gates in front of it (Genesis Plan §15E).

* `nextBudgets` credits what the action buys, then charges the signer.
  The credit comes first so that an empty budget can always be refilled
  by a top-up that covers its own cost.
* `topUpGate` refuses a top-up that nobody pays for (the gas pool
  paying itself) or that the recipient did not allow.
* `widthGate` refuses an action that would push a state field past the
  fixed-width head it is encoded with.

This module is **not** part of the trusted computing base.
-/

namespace LegalKernel
namespace Authority

/-! ## What an action does to the budgets -/

/-- The actor and the units an action buys budget for.  A deposit's fee
    buys one unit for each whole gwei the gas pool keeps, so the swap
    pool's share buys none. -/
def budgetCredit : Action → Option (ActorId × Nat)
  | .depositWithFee recipient _ poolAmount _ seedAmount =>
      some (recipient, (poolAmount - seedAmount) / weiPerBudgetUnit)
  | .topUpActionBudget recipient units => some (recipient, units)
  | _ => none

/-- The units an action credits to one actor. -/
def budgetCreditTo (action : Action) (a : ActorId) : Nat :=
  match budgetCredit action with
  | some (target, units) => if target = a then units else 0
  | none => 0

/-- What an action charges one actor: `cost` to its signer.  The bridge
    actor is exempt, because its actions are paid for on L1. -/
def budgetChargeTo (cost : Nat) (signer a : ActorId) : Nat :=
  if signer = a ∧ signer ≠ Bridge.bridgeActor then cost else 0

/-- The budgets with the action's purchase credited. -/
def creditBudgets (action : Action) (b : BudgetState) : BudgetState :=
  match budgetCredit action with
  | some (target, units) => b.credit target units
  | none => b

/-- **The budgets after one action**: the purchase is credited, then the
    signer is charged; `none` when the signer cannot pay. -/
def nextBudgets (cost : Nat) (action : Action) (signer : ActorId) (b : BudgetState) :
    Option BudgetState :=
  if signer = Bridge.bridgeActor then some (creditBudgets action b)
  else (creditBudgets action b).charge signer cost

/-- Crediting read at one actor. -/
theorem balance_creditBudgets (action : Action) (b : BudgetState) (a : ActorId) :
    (creditBudgets action b).balance a = b.balance a + budgetCreditTo action a := by
  unfold creditBudgets budgetCreditTo
  cases budgetCredit action with
  | none => rfl
  | some p => exact BudgetState.balance_credit b p.1 a p.2

/-- **A budget changes only when it is bought or spent**: over one
    action every actor's budget moves by exactly what the action credits
    it and what it charges it. -/
@[api] theorem budget_changes_only_by_grant_or_charge {cost : Nat} {action : Action}
    {signer : ActorId} {b b' : BudgetState} (h : nextBudgets cost action signer b = some b')
    (a : ActorId) :
    b'.balance a + budgetChargeTo cost signer a = b.balance a + budgetCreditTo action a := by
  unfold nextBudgets at h
  unfold budgetChargeTo
  split at h
  · rename_i hs
    cases h
    simp [hs, balance_creditBudgets]
  · rename_i hs
    have hc := (BudgetState.balance_charge h a).2
    rw [balance_creditBudgets] at hc
    simp only [hs, ne_eq, not_false_eq_true, and_true]
    exact hc

/-- An action is refused for its cost exactly when a signer other than
    the bridge holds less than the cost, its own purchase counted. -/
theorem nextBudgets_eq_none_iff (cost : Nat) (action : Action) (signer : ActorId)
    (b : BudgetState) :
    nextBudgets cost action signer b = none ↔
      signer ≠ Bridge.bridgeActor ∧ b.balance signer + budgetCreditTo action signer < cost := by
  unfold nextBudgets BudgetState.charge
  rw [balance_creditBudgets]
  split
  · simp_all
  · split <;> simp_all

/-- **A top-up is never stranded**: one that buys its own cost passes
    from any budget, an empty one included. -/
@[api] theorem topUp_never_stranded (cost units : Nat) (signer : ActorId) (b : BudgetState)
    (h : cost ≤ units) :
    (nextBudgets cost (.topUpActionBudget signer units) signer b).isSome := by
  rw [Option.isSome_iff_ne_none, ne_eq, nextBudgets_eq_none_iff]
  simp only [budgetCreditTo, budgetCredit, if_true]
  omega

/-- What an action adds to the sum of all budgets. -/
def budgetCreditTotal (action : Action) : Nat :=
  ((budgetCredit action).map Prod.snd).getD 0

/-- The sum of all budgets grows by at most what the action bought. -/
theorem total_nextBudgets_le {cost : Nat} {action : Action} {signer : ActorId}
    {b b' : BudgetState} (h : nextBudgets cost action signer b = some b') :
    b'.total ≤ b.total + budgetCreditTotal action := by
  have hc : (creditBudgets action b).total = b.total + budgetCreditTotal action := by
    unfold creditBudgets budgetCreditTotal
    cases budgetCredit action with
    | none => rfl
    | some p => exact BudgetState.total_credit b p.1 p.2
  unfold nextBudgets at h
  split at h
  · cases h; omega
  · have := BudgetState.total_charge h; omega

/-! ## The top-up gate -/

/-- Whether `recipient`'s local policy lets `signer` top its budget up:
    some `allowTopUpFrom` clause lists the signer.  No clause, no
    consent. -/
def delegatedTopUpConsentBool
    (es : ExtendedState) (recipient signer : ActorId) : Bool :=
  (es.localPolicies.lookup recipient).clauses.any (fun c =>
    match c with
    | .allowTopUpFrom delegates => decide (signer ∈ delegates)
    | _                         => false)

/-- `delegatedTopUpConsentBool` in words: the recipient declared an
    `allowTopUpFrom` clause that lists the signer. -/
theorem delegatedTopUpConsentBool_iff
    (es : ExtendedState) (recipient signer : ActorId) :
    delegatedTopUpConsentBool es recipient signer = true ↔
    ∃ delegates, LocalPolicyClause.allowTopUpFrom delegates ∈
                  (es.localPolicies.lookup recipient).clauses ∧
                  signer ∈ delegates := by
  unfold delegatedTopUpConsentBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc_mem, hc_eq⟩
    cases c with
    | allowTopUpFrom d => exact ⟨d, hc_mem, of_decide_eq_true hc_eq⟩
    | denyTags _ => simp at hc_eq
    | requireRecipientIn _ _ => simp at hc_eq
    | capAmount _ _ => simp at hc_eq
  · rintro ⟨delegates, hmem, hsigner⟩
    exact ⟨.allowTopUpFrom delegates, hmem, by simp [hsigner]⟩

/-- **The top-up gate.**  The gas pool may not buy budget, because it
    would be paying itself.  A recipient other than the signer must have
    allowed the signer.  That the payment is affordable is the
    precondition of the transfer the action runs. -/
def topUpGate (action : Action) (signer : ActorId) (es : ExtendedState) : Bool :=
  match action with
  | .topUpActionBudget recipient _ =>
      decide (signer ≠ Bridge.gasPoolActor) &&
        (decide (recipient = signer) || delegatedTopUpConsentBool es recipient signer)
  | _ => true

/-! ## The width gate

Every cell the state root commits to is encoded under a fixed-width
head, and a head that overflows drops high bits, so two states could
share a root.  The gate below refuses, before anything is applied, an
action that would push a field past its head.  It sits with the budget
gates rather than among the `BridgeAdmissibleWith` conjuncts because
those are checked by the sequencer alone, while the terminal step
evaluates this one too: `FaultProof.stepFunction` leaves the state alone
where it refuses, so a sequencer that skips the check loses the
dispute. -/

/-- The credited budget still fits its 8-byte head.  Reads the credited
    actor's budget alone. -/
def budgetCreditFits (action : Action) (budgetOf : ActorId → Nat) : Bool :=
  match budgetCredit action with
  | some (actor, units) => decide (budgetOf actor + units < 256 ^ 8)
  | none => true

/-- A registered key has the one length the verifier accepts.  An actor may
    also replace its key with the empty one: no signature is good under it
    (`Authentic`), so the actor then acts through the L1 inbox alone. -/
def registeredKeyFits (action : Action) : Bool :=
  match action with
  | .registerIdentity _ pk => decide (pk.size = compressedKeySize)
  | .replaceKey _ pk => decide (pk.size = compressedKeySize ∨ pk.size = 0)
  | _ => true

/-- The withdrawal counter still fits its 8-byte head after the bump. -/
def withdrawalIdFits (action : Action) (nextWdId : Nat) : Bool :=
  match action with
  | .withdraw _ _ _ _ => decide (nextWdId + 1 < 256 ^ 8)
  | _ => true

/-- The width gate, from the values it reads: the withdrawal counter
    and the credited actor's budget.  The terminal step evaluates it on
    the cells its bundle opens. -/
def widthGateAt (action : Action) (nextWdId : Nat) (budgetOf : ActorId → Nat) : Bool :=
  decide (Encoding.Action.fieldsBounded action) &&
  registeredKeyFits action &&
  withdrawalIdFits action nextWdId &&
  budgetCreditFits action budgetOf

/-- **The width gate**: every field the action writes stays under the
    head it is encoded with. -/
def widthGate (action : Action) (es : ExtendedState) : Bool :=
  widthGateAt action es.bridge.nextWdId es.budgets.balance

end Authority
end LegalKernel
