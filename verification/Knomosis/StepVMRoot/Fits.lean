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

variable {e3 e4 : U256}

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {f : Nat} {d : U256}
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
  rw [word_and_comm]; exact low_byte (by rwa [toNat_word (by omega)])

/-- The kind's byte. -/
theorem kind_byte' {k : Nat} (hk : k < 256) : k.toU256.and (Nat.toU256 255) = k.toU256 := by
  rw [word_and_comm]; exact kind_byte hk

/-- Whether an action is a deal's. -/
theorem isDeal_enter {k : Nat} {ret : U256} (hk : k < 256) :
    Enter prog ctx 180 ⟨k.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨yes (35 ≤ k ∧ k ≤ 42) :: s, m⟩) := by
  steps [code 180, kind_byte hk, yes_lt (show k < 2 ^ 256 by omega) (show 35 < 2 ^ 256 by omega),
    yes_gt (show k < 2 ^ 256 by omega) (show 42 < 2 ^ 256 by omega), yes_not, yes_eq_zero]
  split
  · next h => rw [yes_congr (show ¬ k < 35 ↔ (35 ≤ k ∧ k ≤ 42) by omega)]
  · next h => rw [yes_congr (show ¬ 42 < k ↔ (35 ≤ k ∧ k ≤ 42) by omega)]

section

variable {o n : U256} {ret : U256}

/-- A new key: empty, or a compressed one behind its head. -/
theorem fits_key (hl : xs.length < 2 ^ 32) :
    Enter prog ctx 233 ⟨Nat.toU256 4 :: d :: xs.length.toU256 :: e3 :: e4 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨yes (xs.length = 41 ∨ xs.length = 8) :: s, m⟩) := by
  have hl : xs.length < 2 ^ 256 := by omega
  steps_lit [code 233, yes_eq hl (show 41 < 2 ^ 256 by omega), yes_eq hl (show 8 < 2 ^ 256 by omega),
    yes_not, yes_eq_zero]
  split
  · next h => rw [yes_congr (show xs.length = 41 ↔ (xs.length = 41 ∨ xs.length = 8) by omega)]
  · next h => rw [yes_congr (show xs.length = 8 ↔ (xs.length = 41 ∨ xs.length = 8) by omega)]

/-- A policy no longer than allowed. -/
theorem fits_policy (hl : xs.length < 2 ^ 32) :
    Enter prog ctx 233 ⟨Nat.toU256 15 :: d :: xs.length.toU256 :: e3 :: e4 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨yes (xs.length ≤ 1024) :: s, m⟩) := by
  have hl : xs.length < 2 ^ 256 := by omega
  steps_lit [code 233, yes_lt (show 1024 < 2 ^ 256 by omega) hl, yes_not, Nat.not_lt]

/-- An action whose writes always fit. -/
theorem fits_plain {k : Nat} (hk : k < 256) (h4 : k ≠ 4) (h13 : k ≠ 13) (h14 : k ≠ 14) (h15 : k ≠ 15) (h19 : k ≠ 19) :
    Enter prog ctx 233 ⟨k.toU256 :: d :: xs.length.toU256 :: e3 :: e4 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 1 :: s, m⟩) := by
  have e {j : Nat} (hj : j < 256) (h : k ≠ j) : k.toU256.eqCheck j.toU256 = Nat.toU256 0 := by
    rw [yes_eq (by omega) (by omega), yes, ite_eq_right h]
  have e' : (Nat.toU256 19).eqCheck k.toU256 = Nat.toU256 0 := by
    rw [yes_eq (by omega) (by omega), yes, ite_eq_right h19.symm]
  steps_lit [code 233, kind_byte hk, kind_byte' hk, e (j := 4) (by omega) h4, e (j := 13) (by omega) h13,
    e (j := 14) (by omega) h14, e (j := 15) (by omega) h15, e (j := 19) (by omega) h19, e', code 59, code 60, yes_eq_zero, yes_not]

set_option maxRecDepth 4000 in
/-- **An action that uses a number of its own**: there is one left, and the rest of what it writes
fits. -/
theorem fits_numbered {k K c p : Nat} {P : Prop} [Decidable P] (hk : k = 13 ∧ K = 4 ∨ k = 14 ∧ K = 6 ∨ k = 19 ∧ K = 4)
    (hc : c < 2 ^ 63) (hf : Free m p) (hcd : ctx.calldata.length < 2 ^ 32) (hp : p + 2 ^ 32 + 128 < 2 ^ 64)
    (hP : ∀ {Q : Res → Prop} {M : Memory} {ret : U256} {s : List U256},
      Enter prog ctx 61 ⟨Nat.toU256 0 :: Nat.toU256 0 :: k.toU256 :: d :: xs.length.toU256 :: ret :: s, M⟩ Q ↔ Q (.returned ⟨yes P :: s, M⟩))
    (hr : (¬ ∀ i < c, Fine ctx o i) → ∀ u, Q (.reverted u))
    (h0 : (∀ i < c, kindAt ctx o i ≠ K.toU256) → Q (.returned ⟨yes P :: s, m⟩))
    (hz : ∀ i < c, kindAt ctx o i = K.toU256 → (∀ j < i, kindAt ctx o j ≠ K.toU256) →
      decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = none → ∀ u, Q (.reverted u))
    (h1 : ∀ i < c, kindAt ctx o i = K.toU256 → (∀ j < i, kindAt ctx o j ≠ K.toU256) →
      ∀ m' p' v, Grown m m' p p' → p' ≤ p + 2 ^ 32 + 64 → v < 2 ^ 64 →
      decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = some v →
      Q (.returned ⟨yes (v < 2 ^ 64 - 1 ∧ P) :: s, m'⟩)) :
    Enter prog ctx 233 ⟨k.toU256 :: d :: xs.length.toU256 :: o :: c.toU256 :: ret :: s, m⟩ Q := by
  have e {v : Nat} (hv : v < 2 ^ 256) : v.toU256.eqCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) =
      yes (v = 2 ^ 64 - 1) := by
    rw [mask64, yes_eq hv (by omega)]
  have last {v : Nat} {M : Memory} (hv : v < 2 ^ 64) (hQ : Q (.returned ⟨yes (v < 2 ^ 64 - 1 ∧ P) :: s, M⟩)) :
      if v = 2 ^ 64 - 1 then Q (.returned ⟨Nat.toU256 0 :: s, M⟩) else Q (.returned ⟨yes P :: s, M⟩) := by
    split
    · next h => rwa [yes, ite_eq_right (by omega)] at hQ
    · next h => rwa [yes_congr (show (v < 2 ^ 64 - 1 ∧ P) ↔ P from ⟨And.right, fun h' => ⟨by omega, h'⟩⟩)] at hQ
  have h0' := fun (h : ∀ i < c, kindAt ctx o i ≠ K.toU256) => last (v := 0) (M := m) (by omega) (by rw [yes_congr (show (0 < 2 ^ 64 - 1 ∧ P) ↔ P from ⟨And.right, fun h' => ⟨by omega, h'⟩⟩)]; exact h0 h)
  have h1' := fun i hi h h' m' p' v g hp' (hv : v < 2 ^ 64) hd => last hv (h1 i hi h h' m' p' v g hp' hv hd)
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    steps_lit [code 233, code 59, code 60, yes_eq_zero, yes_not]
    refine counter_enter (by omega) hc hf hcd hp (fun h u => ?_) (fun h => ?_) (fun i hi h h' hv u => ?_)
      fun i hi h h' m' p' v g hp' hv hd => ?_
    · steps [hr h u]
    · steps [e (show 0 < 2 ^ 256 by omega), yes_eq_zero, hP, code 62]; exact h0' h
    · steps [hz i hi h h' hv u]
    · steps [e (show v < 2 ^ 256 by omega), yes_eq_zero, hP, code 62]
      have := h1' i hi h h' m' p' v g hp' hv hd
      first | exact this | (rw [ite_not]; exact this)

/-- Nothing else to fit. -/
theorem rest_plain {k : Nat} (hk : k = 13 ∨ k = 14) :
    Enter prog ctx 61 ⟨Nat.toU256 0 :: Nat.toU256 0 :: k.toU256 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨yes True :: s, m⟩) := by
  rcases hk with rfl | rfl <;> steps_lit [code 61, yes, ite_true]

/-- The recipient's balance and the deposit's fee together. -/
theorem rest_deposit {amt pool : Nat} (h : BytesIn ctx d xs)
    (h1 : Has xs 8 (uint256BE amt).data.toList) (b1 : amt < 2 ^ 256)
    (h2 : Has xs 40 (uint256BE pool).data.toList) (b2 : pool < 2 ^ 256) :
    Enter prog ctx 61 ⟨Nat.toU256 0 :: Nat.toU256 0 :: Nat.toU256 19 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨yes (amt + pool < 2 ^ 256) :: s, m⟩) := by
  have e : (amt.toU256 + pool.toU256).ltCheck amt.toU256 = yes (¬ amt + pool < 2 ^ 256) := by
    simp only [yes, U256.ltCheck, U256.lt_iff_toNat_lt_toNat, U256.toNat_add, toNat_word b1,
      toNat_word b2, Nat.lowBits_eq]
    simp only [show ((amt + pool) % 2 ^ 256 < amt) ↔ ¬ amt + pool < 2 ^ 256 by omega]
    split <;> decide +kernel
  steps_lit [code 61, field32_8 h h1 b1, field32_40 h h2 b2, e, yes_not, not_not]

end

end Knomosis.StepVMRoot
