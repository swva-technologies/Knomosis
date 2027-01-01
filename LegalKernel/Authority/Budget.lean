-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Kernel
import LegalKernel.RBMapLemmas

/-!
LegalKernel.Authority.Budget: the action budgets (Genesis Plan §15E).

An actor pays for actions with action budget: prepaid ETH, one unit to
the gwei.  A budget is one number.  A deposit's fee and a top-up raise
it, an action lowers it, and nothing else moves it.  An absent entry is
a zero budget.
-/

open Std

namespace LegalKernel
namespace Authority

/-- The wei of ETH behind one budget unit: one gwei.  The gas pool
    receives this much for every unit credited. -/
def weiPerBudgetUnit : Nat := 1000000000

/-- Every actor's unspent action budget. -/
abbrev BudgetState := TreeMap ActorId Nat compare

namespace BudgetState

/-- No actor holds a budget. -/
def empty : BudgetState := ∅

/-- An actor's unspent budget; `0` when absent. -/
def balance (b : BudgetState) (a : ActorId) : Nat := b[a]?.getD 0

/-- The sum of every actor's unspent budget. -/
def total (b : BudgetState) : Nat := RBMap.sumValues b

/-- Add `units` to `a`'s budget. -/
def credit (b : BudgetState) (a : ActorId) (units : Nat) : BudgetState :=
  b.insert a (b.balance a + units)

/-- Take `cost` from `a`'s budget; `none` when it holds less. -/
def charge (b : BudgetState) (a : ActorId) (cost : Nat) : Option BudgetState :=
  if cost ≤ b.balance a then some (b.insert a (b.balance a - cost)) else none

/-- Reading back one written entry. -/
theorem balance_insert (b : BudgetState) (a a' : ActorId) (v : Nat) :
    balance (b.insert a v) a' = if a = a' then v else b.balance a' := by
  unfold balance
  by_cases h : a = a'
  · subst h; rw [RBMap.find?_insert_self]; simp
  · rw [RBMap.find?_insert_other _ a a' _ h]; simp [h]

/-- Every budget is under a positive bound its entries are under. -/
theorem balance_lt {b : BudgetState} {n : Nat} (hn : 0 < n) (h : ∀ p ∈ b.toList, p.2 < n)
    (a : ActorId) : b.balance a < n := by
  unfold balance
  cases hg : b[a]? with
  | none => exact hn
  | some v => exact h (a, v) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hg)

/-- A credit raises the named actor's budget and no other. -/
theorem balance_credit (b : BudgetState) (a a' : ActorId) (units : Nat) :
    (b.credit a units).balance a' = b.balance a' + if a = a' then units else 0 := by
  unfold credit
  rw [balance_insert]
  by_cases h : a = a'
  · subst h; simp
  · simp [h]

/-- A charge that succeeds was affordable, lowers the named actor's
    budget by the cost, and touches no other. -/
theorem balance_charge {b b' : BudgetState} {a : ActorId} {cost : Nat}
    (h : b.charge a cost = some b') (a' : ActorId) :
    cost ≤ b.balance a ∧ b'.balance a' + (if a = a' then cost else 0) = b.balance a' := by
  unfold charge at h
  split at h
  · rename_i hle
    cases h
    refine ⟨hle, ?_⟩
    rw [balance_insert]
    by_cases h : a = a'
    · subst h; simp [Nat.sub_add_cancel hle]
    · simp [h]
  · cases h

/-- Writing one entry moves the total by that entry's change. -/
theorem total_insert (b : BudgetState) (a : ActorId) (v : Nat) :
    total (b.insert a v) + b.balance a = b.total + v := by
  unfold total balance
  cases h : b[a]? with
  | none =>
    have hn : ¬ a ∈ b := by
      intro hm
      rw [TreeMap.getElem?_eq_some_getElem hm] at h
      cases h
    simp [RBMap.sumValues_insert_absent b a v hn]
  | some old => exact RBMap.sumValues_insert_present b a old v h

/-- Nobody has more than everybody. -/
theorem balance_le_total (b : BudgetState) (a : ActorId) : b.balance a ≤ b.total := by
  have := total_insert b a 0
  omega

/-- A credit raises the total by its units. -/
theorem total_credit (b : BudgetState) (a : ActorId) (units : Nat) :
    (b.credit a units).total = b.total + units := by
  have h := total_insert b a (b.balance a + units)
  unfold credit
  omega

/-- A charge lowers the total by its cost. -/
theorem total_charge {b b' : BudgetState} {a : ActorId} {cost : Nat}
    (h : b.charge a cost = some b') : b'.total + cost = b.total := by
  unfold charge at h
  split at h
  · rename_i hle
    cases h
    have h := total_insert b a (b.balance a - cost)
    omega
  · cases h

end BudgetState

end Authority
end LegalKernel
