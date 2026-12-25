-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Plan

/-!
Knomosis.StepVMRoot.Fits: `StepPlan._writesFit`, from the deployed bytes: whether
what an action writes fits its cells (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {f : Nat} {d : U256}
  {xs : List UInt8}

/-! ### Yes and no -/

/-- The word of a yes or no. -/
abbrev yes (p : Prop) [Decidable p] : U256 := Nat.toU256 (if p then 1 else 0)

/-- No is zero. -/
theorem yes_eq_zero {p : Prop} [Decidable p] : yes p = 0 ↔ ¬ p := by
  by_cases h : p <;> simp only [yes, h, ↓reduceIte] <;> decide +kernel

/-- The other answer. -/
theorem yes_not {p : Prop} [Decidable p] : (yes p).eqCheck 0 = yes (¬ p) := by
  by_cases h : p <;> simp only [yes, h, ↓reduceIte, not_true_eq_false, not_false_eq_true] <;>
    decide +kernel

/-- Less. -/
theorem yes_lt {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    a.toU256.ltCheck b.toU256 = yes (a < b) := by
  simp only [yes, U256.ltCheck, U256.lt_iff_toNat_lt_toNat, toNat_word ha, toNat_word hb]
  split <;> decide +kernel

/-- More. -/
theorem yes_gt {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    a.toU256.gtCheck b.toU256 = yes (b < a) := yes_lt hb ha

/-- The same. -/
theorem yes_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    a.toU256.eqCheck b.toU256 = yes (a = b) := by
  have h : a.toU256 = b.toU256 ↔ a = b :=
    ⟨fun h => by rw [← toNat_word ha, h, toNat_word hb], fun h => h ▸ rfl⟩
  simp only [yes, U256.eqCheck, h]
  split <;> decide +kernel

/-- One answer if two questions are the same. -/
theorem yes_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : yes p = yes q := by
  simp only [yes, h]

/-! ### The kinds with a rule -/

/-- The kind's byte. -/
theorem kind_byte {k : Nat} (hk : k < 256) : (Nat.toU256 255).and k.toU256 = k.toU256 := by
  rw [word_and_comm]; exact kind_word (by rwa [toNat_word (by omega)])

/-- The kind's byte. -/
theorem kind_byte' {k : Nat} (hk : k < 256) : k.toU256.and (Nat.toU256 255) = k.toU256 := by
  rw [word_and_comm]; exact kind_byte hk

/-- Whether an action is a room's. -/
theorem isRoom_enter {k : Nat} {ret : U256} (hk : k < 256) :
    Enter prog ctx 147 ⟨k.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨yes (26 ≤ k ∧ k ≤ 31) :: s, m⟩) := by
  steps [code 147, kind_byte hk, yes_lt (show k < 2 ^ 256 by omega) (show 26 < 2 ^ 256 by omega),
    yes_gt (show k < 2 ^ 256 by omega) (show 31 < 2 ^ 256 by omega), yes_not, yes_eq_zero]
  split
  · next h => rw [yes_congr (show ¬ k < 26 ↔ (26 ≤ k ∧ k ≤ 31) by omega)]
  · next h => rw [yes_congr (show ¬ 31 < k ↔ (26 ≤ k ∧ k ≤ 31) by omega)]

section

variable {o n : U256} {ret : U256}

/-- A new key: empty, or a compressed one behind its head. -/
theorem fits_key (hl : xs.length < 2 ^ 32) :
    Enter prog ctx 232 ⟨Nat.toU256 4 :: d :: xs.length.toU256 :: o :: n :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨yes (xs.length = 41 ∨ xs.length = 8) :: s, m⟩) := by
  have hl : xs.length < 2 ^ 256 := by omega
  steps_lit [code 232, yes_eq hl (show 41 < 2 ^ 256 by omega), yes_eq hl (show 8 < 2 ^ 256 by omega),
    yes_not, yes_eq_zero]
  split
  · next h => rw [yes_congr (show xs.length = 41 ↔ (xs.length = 41 ∨ xs.length = 8) by omega)]
  · next h => rw [yes_congr (show xs.length = 8 ↔ (xs.length = 41 ∨ xs.length = 8) by omega)]

/-- A policy no longer than allowed. -/
theorem fits_policy (hl : xs.length < 2 ^ 32) :
    Enter prog ctx 232 ⟨Nat.toU256 15 :: d :: xs.length.toU256 :: o :: n :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨yes (xs.length ≤ 1024) :: s, m⟩) := by
  have hl : xs.length < 2 ^ 256 := by omega
  steps_lit [code 232, yes_lt (show 1024 < 2 ^ 256 by omega) hl, yes_not, Nat.not_lt]

/-- A deposit: the recipient's balance and its fee together. -/
theorem fits_deposit {amt pool : Nat} (h : BytesIn ctx d xs)
    (h1 : Has xs 8 (uint256BE amt).data.toList) (b1 : amt < 2 ^ 256)
    (h2 : Has xs 40 (uint256BE pool).data.toList) (b2 : pool < 2 ^ 256) :
    Enter prog ctx 232 ⟨Nat.toU256 19 :: d :: xs.length.toU256 :: o :: n :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨yes (amt + pool < 2 ^ 256) :: s, m⟩) := by
  have e : (amt.toU256 + pool.toU256).ltCheck amt.toU256 = yes (¬ amt + pool < 2 ^ 256) := by
    simp only [yes, U256.ltCheck, U256.lt_iff_toNat_lt_toNat, U256.toNat_add, toNat_word b1,
      toNat_word b2, Nat.lowBits_eq]
    simp only [show ((amt + pool) % 2 ^ 256 < amt) ↔ ¬ amt + pool < 2 ^ 256 by omega]
    split <;> decide +kernel
  steps_lit [code 232, code 63, isRoom_enter (show 19 < 256 by omega), yes_eq_zero,
    show ¬ (26 ≤ 19 ∧ 19 ≤ 31) by omega, not_false_eq_true, field32_8 h h1 b1,
    field32_40 h h2 b2, e, yes_not, not_not]

/-- An action whose writes always fit. -/
theorem fits_plain {k : Nat} (hk : k < 256) (h4 : k ≠ 4) (h14 : k ≠ 14) (h15 : k ≠ 15) (h19 : k ≠ 19)
    (hr : ¬ (26 ≤ k ∧ k ≤ 31)) :
    Enter prog ctx 232 ⟨k.toU256 :: d :: xs.length.toU256 :: o :: n :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 1 :: s, m⟩) := by
  have e {j : Nat} (hj : j < 256) (h : k ≠ j) : k.toU256.eqCheck j.toU256 = Nat.toU256 0 := by
    rw [yes_eq (by omega) (by omega), yes, ite_eq_right h]
  have e' : (Nat.toU256 19).eqCheck k.toU256 = Nat.toU256 0 := by
    rw [yes_eq (by omega) (by omega), yes, ite_eq_right h19.symm]
  steps_lit [code 232, code 63, isRoom_enter hk, kind_byte hk, kind_byte' hk, e (j := 4) (by omega) h4,
    e (j := 14) (by omega) h14, e (j := 15) (by omega) h15, e', yes_eq_zero, hr]

/-- A withdrawal: there is a number for the next one. -/
theorem fits_withdraw {c p : Nat} (hc : c < 2 ^ 63) (hf : Free m p)
    (hcd : ctx.calldata.length < 2 ^ 32) (hp : p + 2 ^ 32 + 128 < 2 ^ 64)
    (hr : (¬ ∀ i < c, Fine ctx o i) → ∀ u, Q (.reverted u))
    (h0 : (∀ i < c, kindAt ctx o i ≠ Nat.toU256 6) → Q (.returned ⟨Nat.toU256 1 :: s, m⟩))
    (hz : ∀ i < c, kindAt ctx o i = Nat.toU256 6 → (∀ j < i, kindAt ctx o j ≠ Nat.toU256 6) →
      decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = none → ∀ u, Q (.reverted u))
    (h1 : ∀ i < c, kindAt ctx o i = Nat.toU256 6 → (∀ j < i, kindAt ctx o j ≠ Nat.toU256 6) →
      ∀ m' p' v, Grown m m' p p' → p' ≤ p + 2 ^ 32 + 64 → v < 2 ^ 64 →
      decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = some v →
      Q (.returned ⟨yes (v < 2 ^ 64 - 1) :: s, m'⟩)) :
    Enter prog ctx 232 ⟨Nat.toU256 14 :: d :: xs.length.toU256 :: o :: c.toU256 :: ret :: s, m⟩ Q := by
  have e {v : Nat} (hv : v < 2 ^ 256) : v.toU256.ltCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) =
      yes (v < 2 ^ 64 - 1) := by
    simp only [yes, U256.ltCheck, U256.lt_iff_toNat_lt_toNat, toNat_word hv,
      show (Nat.toU256 1 <<< 64 - Nat.toU256 1).toNat = 2 ^ 64 - 1 by decide +kernel]
    split <;> decide +kernel
  steps_lit [code 232]
  refine nextId_enter hc hf hcd hp ?_ ?_ ?_ ?_
  · intro h u; steps [hr h u]
  · intro h; steps [e (show 0 < 2 ^ 256 by omega)]; exact h0 h
  · intro i hi h h' hv u; steps [hz i hi h h' hv u]
  · intro i hi h h' m' p' v g hp' hv hd
    steps [e (show v < 2 ^ 256 by omega)]
    exact h1 i hi h h' m' p' v g hp' hv hd

end

end Knomosis.StepVMRoot
