-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.AgreeBudget

/-!
Knomosis.StepVMRoot.Opening: the opened cells of the call data, read as the
specification reads a bundle (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

variable {ctx : CallContext} {o : U256} {n : Nat} {tag : Nat → CellTag} {read : CellValueReader}

/-- **The opened cells**: cell `i` is `tag i`, all are different, and `read` finds their values and no others. -/
structure Opening (ctx : CallContext) (o : U256) (n : Nat) (tag : Nat → CellTag) (read : CellValueReader) : Prop where
  /-- What the call data says. -/
  raw : ∀ i < n, rawAt ctx o i = rawOf (tag i)
  /-- Its key fits. -/
  bounded : ∀ i < n, (tag i).KeyBounded
  /-- None is opened twice. -/
  distinct : ∀ i < n, ∀ j < n, tag i = tag j → i = j
  /-- Its value. -/
  value : ∀ i < n, read (tag i) = some ⟨(valueAt ctx o i).toArray⟩
  /-- Of the others there is none. -/
  absent : ∀ t, (∀ i < n, tag i ≠ t) → read t = none

/-- The bundle's reader is one. -/
theorem opening_of {pf : U256} (h1 : ∀ i < n, rawAt ctx o i = rawOf (tag i)) (h2 : ∀ i < n, (tag i).KeyBounded)
    (h3 : ((List.range n).map tag).Nodup) : Opening ctx o n tag (bundleValueAt (bundleOf ctx o pf n tag)) :=
  ⟨h1, h2, fun _ hi _ hj e => List.inj_on_of_nodup_map h3 (List.mem_range.2 hi) (List.mem_range.2 hj) e,
    fun _ hi => bundle_value h3 hi, fun t ht => bundle_none fun h => by
      obtain ⟨i, hi, e⟩ := List.mem_map.1 h
      exact ht i (List.mem_range.1 hi) e⟩

/-- Which cell it is. -/
theorem Opening.is (h : Opening ctx o n tag read) {t : CellTag} (ht : t.KeyBounded) {i : Nat} (hi : i < n) :
    Is ctx o (rawOf t).1 (rawOf t).2.1 (rawOf t).2.2 i ↔ tag i = t := by
  rw [is_iff, h.raw i hi]
  exact ⟨rawOf_inj (h.bounded i hi) ht, fun e => e ▸ rfl⟩

/-- A search finds it. -/
theorem Opening.first (h : Opening ctx o n tag read) {t : CellTag} (ht : t.KeyBounded) {i : Nat} :
    First ctx o n (rawOf t).1 (rawOf t).2.1 (rawOf t).2.2 i ↔ i < n ∧ tag i = t := by
  constructor
  · rintro ⟨hi, h1, -⟩
    exact ⟨hi, (h.is ht hi).1 h1⟩
  · rintro ⟨hi, h1⟩
    refine ⟨hi, (h.is ht hi).2 h1, fun j hj h2 => ?_⟩
    have := h.distinct _ (by omega) _ hi (((h.is ht (by omega)).1 h2).trans h1.symm)
    omega

/-- What a cell is opened with. -/
theorem Opening.read_iff (h : Opening ctx o n tag read) {t : CellTag} {v : ByteArray} :
    read t = some v ↔ ∃ i < n, tag i = t ∧ v = ⟨(valueAt ctx o i).toArray⟩ := by
  constructor
  · intro e
    by_cases hx : ∃ i < n, tag i = t
    · obtain ⟨i, hi, rfl⟩ := hx
      exact ⟨i, hi, rfl, Option.some.inj (e.symm.trans (h.value i hi))⟩
    · exact nomatch (h.absent t fun i hi c => hx ⟨i, hi, c⟩).symm.trans e
  · rintro ⟨i, hi, rfl, rfl⟩
    exact h.value i hi

/-- An account's budget has a key that fits. -/
theorem budget_bounded (u : ActorId) : (CellTag.budget u).KeyBounded := CellTag.keyBounded_of_bridge nofun nofun

/-- A balance's too. -/
theorem balance_bounded (r : ResourceId) (u : ActorId) : (CellTag.balance r u).KeyBounded := CellTag.keyBounded_of_bridge nofun nofun

/-- **An opened budget.** -/
theorem Opening.budget (h : Opening ctx o n tag read) {u : ActorId} {c : Nat} :
    BudgetHeld ctx o n u.toNat c ↔ (read (.budget u)).bind decodeNatCellValue = some c := by
  constructor
  · rintro ⟨i, h1, h2⟩
    obtain ⟨hi, e⟩ := (h.first (budget_bounded u)).1 h1
    rw [← e, h.value i hi]; exact h2
  · intro e
    obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨i, hi, e', rfl⟩ := h.read_iff.1 h1
    exact ⟨i, (h.first (budget_bounded u)).2 ⟨hi, e'⟩, h2⟩

/-- **An opened balance.** -/
theorem Opening.balance (h : Opening ctx o n tag read) {r : ResourceId} {u : ActorId} {c : Nat} :
    HeldBalance ctx o n r.toNat.toU256 u.toNat.toU256 c ↔
      (read (.balance r u)).bind (fun v => amountOf v.data.toList) = some c := by
  constructor
  · rintro ⟨i, h1, h2⟩
    obtain ⟨hi, e⟩ := (h.first (balance_bounded r u)).1 h1
    rw [← e, h.value i hi]; exact h2
  · intro e
    obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨i, hi, e', rfl⟩ := h.read_iff.1 h1
    exact ⟨i, (h.first (balance_bounded r u)).2 ⟨hi, e'⟩, h2⟩

/-- What the gate counts of an opened budget. -/
theorem Opening.counted (h : Opening ctx o n tag read) {u : ActorId} {v : Nat} (hv : BudgetIs ctx o n u.toNat v) :
    v = ((read (.budget u)).bind decodeNatCellValue).getD 0 := by
  obtain ⟨i, h1, rfl⟩ := hv
  obtain ⟨hi, e⟩ := (h.first (budget_bounded u)).1 h1
  rw [← e, h.value i hi]; rfl

end Knomosis.StepVMRoot
