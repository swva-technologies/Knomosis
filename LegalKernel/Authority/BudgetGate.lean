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
* `limitsGate` refuses an action that costs more than its signer agreed to
  or comes too late.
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

/-- The units of its signer's budget that an action sells. -/
def budgetSold : Action → Nat
  | .sellBudget units => units
  | _ => 0

/-- What leaves one actor's budget: `charge` leaves the signer's. -/
def budgetChargeTo (charge : Nat) (signer a : ActorId) : Nat :=
  if signer = a then charge else 0

/-- The budgets with the action's purchase credited. -/
def creditBudgets (action : Action) (b : BudgetState) : BudgetState :=
  match budgetCredit action with
  | some (target, units) => b.credit target units
  | none => b

/-- **The budgets after one action**: the purchase is credited, the signer is
    charged and loses what it sells, and whoever posted the action is paid;
    `none` when the signer has less than that. -/
def nextBudgets (terms : Terms) (action : Action) (signer : ActorId) (b : BudgetState) :
    Option BudgetState :=
  ((creditBudgets action b).charge signer (terms.charge + budgetSold action)).map
    (·.credit terms.poster terms.pay)

/-- Crediting read at one actor. -/
theorem balance_creditBudgets (action : Action) (b : BudgetState) (a : ActorId) :
    (creditBudgets action b).balance a = b.balance a + budgetCreditTo action a := by
  unfold creditBudgets budgetCreditTo
  cases budgetCredit action with
  | none => rfl
  | some p => exact BudgetState.balance_credit b p.1 a p.2

/-- **A budget changes only when it is bought, spent, sold or earned**: over
    one action every actor's budget moves by exactly what the action credits
    it, what it charges it or sells of it and what it pays it for posting. -/
@[api] theorem budget_changes_only_by_grant_or_charge {terms : Terms} {action : Action}
    {signer : ActorId} {b b' : BudgetState} (h : nextBudgets terms action signer b = some b')
    (a : ActorId) :
    b'.balance a + budgetChargeTo (terms.charge + budgetSold action) signer a =
      b.balance a + budgetCreditTo action a + terms.payTo a := by
  obtain ⟨charged, h_charge, rfl⟩ := Option.map_eq_some_iff.mp h
  have hc := (BudgetState.balance_charge h_charge a).2
  rw [balance_creditBudgets] at hc
  rw [BudgetState.balance_credit]
  unfold budgetChargeTo Terms.payTo
  omega

/-- An action is refused for its budget exactly when its signer holds less
    than it takes, its own purchase counted. -/
theorem nextBudgets_eq_none_iff (terms : Terms) (action : Action) (signer : ActorId)
    (b : BudgetState) :
    nextBudgets terms action signer b = none ↔
      b.balance signer + budgetCreditTo action signer < terms.charge + budgetSold action := by
  unfold nextBudgets BudgetState.charge
  rw [balance_creditBudgets]
  split <;> simp_all

/-- **A top-up is never stranded**: one that buys its own charge passes
    from any budget, an empty one included. -/
@[api] theorem topUp_never_stranded (terms : Terms) (units : Nat) (signer : ActorId)
    (b : BudgetState) (h : terms.charge ≤ units) :
    (nextBudgets terms (.topUpActionBudget signer units) signer b).isSome := by
  rw [Option.isSome_iff_ne_none, ne_eq, nextBudgets_eq_none_iff]
  simp only [budgetCreditTo, budgetCredit, budgetSold, ite_true]
  omega

/-- What an action adds to the sum of all budgets. -/
def budgetCreditTotal (action : Action) : Nat :=
  ((budgetCredit action).map Prod.snd).getD 0

/-- **The sum of all budgets** moves by what the action bought or sold, what
    its signer paid and what its poster earned. -/
theorem total_nextBudgets {terms : Terms} {action : Action} {signer : ActorId}
    {b b' : BudgetState} (h : nextBudgets terms action signer b = some b') :
    b'.total + (terms.charge + budgetSold action) = b.total + budgetCreditTotal action + terms.pay := by
  have hc : (creditBudgets action b).total = b.total + budgetCreditTotal action := by
    unfold creditBudgets budgetCreditTotal
    cases budgetCredit action with
    | none => rfl
    | some p => exact BudgetState.total_credit b p.1 p.2
  obtain ⟨charged, h_charge, rfl⟩ := Option.map_eq_some_iff.mp h
  have := BudgetState.total_charge h_charge
  rw [BudgetState.total_credit]
  omega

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

/-! ## The signer's limits -/

/-- **The limits gate**: the action costs no more than its signer agreed to,
    runs in time, and is in a relayed batch if the signer asked for one.  A
    queued action has no limits, its caller has paid on L1, and neither
    has a deposit. -/
def limitsGate (st : LedgerAction) (turn : Governance.Turn) : Bool :=
  match st.origin with
  | .signed _ _ terms limits =>
    decide (terms.charge ≤ limits.maxCharge.toNat) && decide (turn ≤ limits.lastTurn) &&
      (terms.relayed || !limits.relayOnly)
  | .queued | .deposited => true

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

/-- The credited budgets still fit their 8-byte heads: the one the action
    buys for, and the poster's.  Reads those two budgets alone. -/
def budgetCreditFits (st : LedgerAction) (budgetOf : ActorId → Nat) : Bool :=
  let fits (a : ActorId) : Bool :=
    decide (budgetOf a + budgetCreditTo st.action a + st.terms.payTo a < 256 ^ 8)
  (match budgetCredit st.action with
    | some (target, _) => fits target
    | none => true) && (st.terms.pay == 0 || fits st.terms.poster)

/-- It reads the credited actor's budget and the poster's, and no other. -/
theorem budgetCreditFits_congr {st : LedgerAction} {f g : ActorId → Nat}
    (h_credited : ∀ target units, budgetCredit st.action = some (target, units) →
      f target = g target)
    (h_poster : f st.terms.poster = g st.terms.poster) :
    budgetCreditFits st f = budgetCreditFits st g := by
  unfold budgetCreditFits
  cases h_c : budgetCredit st.action with
  | none => simp only [h_poster]
  | some p => simp only [h_poster, h_credited p.1 p.2 h_c]

/-- Where it holds, no actor's credits push a budget past its head. -/
theorem budget_lt_of_fits {st : LedgerAction} {budgetOf : ActorId → Nat}
    (h : budgetCreditFits st budgetOf = true) (a : ActorId) (h_a : budgetOf a < 256 ^ 8) :
    budgetOf a + budgetCreditTo st.action a + st.terms.payTo a < 256 ^ 8 := by
  simp only [budgetCreditFits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h_target, h_poster⟩ := h
  by_cases h_paid : st.terms.payTo a = 0
  · rw [h_paid]
    cases h_c : budgetCredit st.action with
    | none => simpa [budgetCreditTo, h_c] using h_a
    | some p =>
      by_cases h_eq : p.1 = a
      · rw [h_c] at h_target
        have := of_decide_eq_true h_target
        rw [h_eq] at this; omega
      · simpa [budgetCreditTo, h_c, h_eq] using h_a
  · have h_eq : st.terms.poster = a := Decidable.byContradiction fun h => h_paid (ite_eq_right h)
    rcases h_poster with h_zero | h_fits
    · exact absurd (by simp [Terms.payTo, h_zero]) h_paid
    · rw [h_eq] at h_fits; exact of_decide_eq_true h_fits

/-- A registered key has the one length the verifier accepts.  An actor may
    also replace its key with the empty one: no signature is good under it
    (`Authentic`), so the actor then acts through the L1 inbox alone. -/
def registeredKeyFits (action : Action) : Bool :=
  match action with
  | .replaceKey _ pk => decide (pk.size = compressedKeySize ∨ pk.size = 0)
  | _ => true

/-- The bridge's counters still fit their 8-byte heads after the step.  A
    deposit that is admitted has the number the other counter has. -/
def countersFit (action : Action) (nextWdId : Nat) : Bool :=
  match action with
  | .withdraw _ _ _ _ _ => decide (nextWdId + 1 < 256 ^ 8)
  | .deposit _ _ _ d | .depositWithFee _ _ _ d _ => decide (d + 1 < 256 ^ 8)
  | _ => true

/-- The width gate, from the values it reads: the withdrawal counter
    and the credited actors' budgets.  The terminal step evaluates it on
    the cells its bundle opens. -/
def widthGateAt (st : LedgerAction) (nextWdId : Nat) (budgetOf : ActorId → Nat) : Bool :=
  decide (Encoding.Action.fieldsBounded st.action) &&
  registeredKeyFits st.action &&
  countersFit st.action nextWdId &&
  budgetCreditFits st budgetOf

/-- **The width gate**: every field the action writes stays under the
    head it is encoded with. -/
def widthGate (st : LedgerAction) (es : ExtendedState) : Bool :=
  widthGateAt st es.bridge.nextWdId es.budgets.balance

end Authority
end LegalKernel
