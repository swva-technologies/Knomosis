-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Jaune.WordBits
import Knomosis.Evm.Ends

/-!
Knomosis.Evm.Bits: words that are permutations of another word's bits, and
the lowest set bit (MV.1b).

`Src x w s` says where the bits of `w` come from.  It is found by walking
through the expression that computes `w`, and evaluated bit by bit.
-/

namespace Knomosis.Evm

open Jaune

/-- Bit `i` of `w` is set exactly when `x` has one of the bits of the mask `s i`. -/
def Src (x w : U256) (s : Nat → Nat) : Prop :=
  ∀ i < 256, w.toNat.testBit i = ((s i &&& x.toNat) != 0)

/-- A word meets a union where it meets one of the two. -/
theorem and_ne (a b x : Nat) : ((a ||| b) &&& x != 0) = ((a &&& x != 0) || (b &&& x != 0)) := by
  rw [Nat.and_or_distrib_right, Bool.eq_iff_iff]
  simp [Nat.or_eq_zero_iff, Classical.or_iff_not_imp_left]

/-- A word meets a power of two in one bit. -/
theorem pow_and_ne (i x : Nat) : ((2 ^ i &&& x) != 0) = x.testBit i := by
  cases h : x.testBit i with
  | true =>
    simp only [bne_iff_ne]
    intro h0
    have := congrArg (·.testBit i) h0
    simp [h] at this
  | false =>
    simp only [bne_eq_false_iff_eq]
    refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases hj : i = j
    · subst hj; simp [h]
    · simp [Nat.testBit_two_pow_of_ne hj]

/-- Each bit of the word comes from itself. -/
theorem Src.var (x : U256) : Src x x (2 ^ ·) := by
  intro i _
  exact (pow_and_ne i _).symm

/-- `OR` has the sources of both. -/
theorem Src.or {x a b : U256} {s t} (ha : Src x a s) (hb : Src x b t) :
    Src x (U256.or a b) (fun i => s i ||| t i) := by
  intro i hi
  rw [U256.toNat_or, Nat.testBit_or, ha i hi, hb i hi, and_ne]

/-- `AND` with a constant drops the sources it masks. -/
theorem Src.and {x a c : U256} {s} (ha : Src x a s) :
    Src x (U256.and a c) (fun i => if c.toNat.testBit i then s i else 0) := by
  intro i hi
  rw [U256.toNat_and, Nat.testBit_and, ha i hi]
  dsimp only
  cases h : c.toNat.testBit i <;> simp

/-- A right shift moves the sources down. -/
theorem Src.shr {x a : U256} {s} (k : Nat) (ha : Src x a s) :
    Src x (a >>> k) (fun i => if i + k < 256 then s (i + k) else 0) := by
  intro i hi
  rw [U256.toNat_shiftRight, Nat.testBit_shiftRight]
  dsimp only
  split
  · rw [Nat.add_comm, ha _ ‹_›]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; simp

/-- A left shift moves the sources up. -/
theorem Src.shl {x a : U256} {s} (k : Nat) (ha : Src x a s) :
    Src x (a <<< k) (fun i => if k ≤ i then s (i - k) else 0) := by
  intro i hi
  rw [U256.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  dsimp only
  split <;> simp_all
  exact ha _ (by omega)

/-- Where a word's bits come from determines it. -/
theorem Src.perm {x w : U256} {s : Nat → Nat} (h : Src x w s) (π : Nat → Nat)
    (hs : ∀ i < 256, s i = 2 ^ π i) : ∀ i < 256, w.toNat.testBit i = x.toNat.testBit (π i) := by
  intro i hi
  rw [h i hi, hs i hi, pow_and_ne]

/-- `&&&` of two numbers, a bit at a time. -/
theorem and_double (a b x y : Nat) (hx : x < 2) (hy : y < 2) :
    (2 * a + x) &&& (2 * b + y) = 2 * (a &&& b) + (x &&& y) := by
  have hxy : x &&& y < 2 := Nat.and_lt_two_pow (n := 1) x (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
      simp [Nat.testBit_zero, Nat.add_mod]
  | succ i =>
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      show (2 * a + x) / 2 = a by omega, show (2 * b + y) / 2 = b by omega,
      show (2 * (a &&& b) + (x &&& y)) / 2 = a &&& b by omega, Nat.testBit_and]

/-- A number and its complement do not meet. -/
theorem compl_and (w q : Nat) (h : q < 2 ^ w) : (2 ^ w - (q + 1)) &&& q = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_succ h, Nat.zero_testBit]
  cases q.testBit i <;> simp

/-- A word and its negation meet in its lowest set bit. -/
theorem lowbit : ∀ (w n : Nat), n ≠ 0 → n < 2 ^ w →
    ∃ k < w, n.testBit k = true ∧ (∀ j < k, n.testBit j = false) ∧ (2 ^ w - n) &&& n = 2 ^ k := by
  intro w
  induction w with
  | zero => intro n h0 h1; omega
  | succ w ih =>
    intro n h0 h1
    rw [Nat.pow_succ] at h1 ⊢
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨k, hk, hb, hl, he⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨k + 1, by omega, by rw [Nat.testBit_succ]; exact hb, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simp [Nat.testBit_zero, h]
        | succ j => rw [Nat.testBit_succ]; exact hl j (by omega)
      · have := and_double (2 ^ w - n / 2) (n / 2) 0 0 (by omega) (by omega)
        rw [show 2 ^ w * 2 - n = 2 * (2 ^ w - n / 2) + 0 by omega]
        conv_lhs => rw [show n = 2 * (n / 2) + 0 by omega]
        rw [show (2 * (n / 2) + 0) / 2 = n / 2 by omega, this, he, Nat.pow_succ]; simp; omega
    · refine ⟨0, by omega, by simp [Nat.testBit_zero, h], by omega, ?_⟩
      have := and_double (2 ^ w - (n / 2 + 1)) (n / 2) 1 1 (by omega) (by omega)
      rw [show 2 ^ w * 2 - n = 2 * (2 ^ w - (n / 2 + 1)) + 1 by omega]
      conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
      rw [show (2 * (n / 2) + 1) / 2 = n / 2 by omega, this, compl_and _ _ (by omega)]; rfl
/-! ### Words of numerals -/

/-- A word is its value's. -/
theorem eq_word {x : U256} {n : Nat} (h : x.toNat = n) : x = n.toU256 := by
  rw [← h, toU256_toNat]

/-- The word of zero. -/
theorem word_zero : Nat.toU256 0 = (0 : U256) := by decide +kernel

/-- One less, as the compiler writes it. -/
theorem word_pred (k : Nat) : ~~~ (Nat.toU256 0) + Nat.toU256 (k + 1) = Nat.toU256 k := by
  apply U256.toNat_inj
  rw [show ~~~ (Nat.toU256 0) = Nat.toU256 (2 ^ 256 - 1) by decide +kernel, U256.toNat_add,
    U256.toNat_toU256, U256.toNat_toU256, U256.toNat_toU256]
  show ((2 ^ 256 - 1) % 2 ^ 256 + (k + 1) % 2 ^ 256) % 2 ^ 256 = k % 2 ^ 256
  omega

/-- The same, with the sum the other way round. -/
theorem word_pred' (k : Nat) : Nat.toU256 (k + 1) + ~~~ (Nat.toU256 0) = Nat.toU256 k := by
  rw [← word_pred k]
  exact U256.toNat_inj _ _ (by rw [U256.toNat_add, U256.toNat_add, Nat.add_comm])

/-- A left shift of a small word, as a product. -/
theorem word_shl {a k : Nat} (ha : a * 2 ^ k < 2 ^ 256) :
    Nat.toU256 a <<< k = Nat.toU256 (2 ^ k * a) := by
  have := Nat.two_pow_pos k
  have h : a < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a this) ha
  refine eq_word ?_
  rw [U256.toNat_shiftLeft, toNat_word h, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt ha, Nat.mul_comm]

/-- A numeral's word shifted right. -/
theorem word_shr {a k : Nat} (ha : a < 2 ^ 256) : Nat.toU256 a >>> k = Nat.toU256 (a >>> k) :=
  eq_word (by rw [U256.toNat_shiftRight, toNat_word ha])

/-- A difference is zero when the two are the same. -/
theorem word_sub_eq_zero {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    Nat.toU256 a - Nat.toU256 b = 0 ↔ a = b := by
  constructor
  · intro h
    have h := congrArg U256.toNat h
    rw [U256.toNat_sub, toNat_word ha, toNat_word hb, Nat.lowBits_eq] at h
    change _ = 0 at h
    omega
  · rintro rfl
    apply U256.toNat_inj
    rw [U256.toNat_sub, toNat_word ha, Nat.lowBits_eq]
    change _ = 0
    omega

/-- A difference is zero when its sides are equal. -/
theorem sub_eq_zero_iff {x y : U256} : x - y = 0 ↔ x = y := by
  have h := word_sub_eq_zero (U256.toNat_lt x) (U256.toNat_lt y)
  rw [← eq_word (x := x) rfl, ← eq_word (x := y) rfl] at h
  exact h.trans ⟨U256.toNat_inj x y, congrArg _⟩

/-- The code's `and` takes its operands in either order. -/
theorem word_and_comm (x y : U256) : U256.and x y = U256.and y x :=
  U256.toNat_inj _ _ (by rw [U256.toNat_and, U256.toNat_and, Nat.and_comm])

/-- The start of the 32-byte block that a byte is in. -/
theorem and_block {a w : Nat} (hw : 5 ≤ w) (ha : a < 2 ^ w) :
    (2 ^ w - 32) &&& a = 32 * (a / 32) := by
  have hm : 2 ^ w - 32 = 2 ^ 5 * (2 ^ (w - 5) - 1) := by
    rw [Nat.mul_sub, ← Nat.pow_add, Nat.add_sub_cancel' hw]; rfl
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, hm,
    show 32 * (a / 32) = 2 ^ 5 * (a / 2 ^ 5) from rfl, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : 5 ≤ i
  · rw [show i - 5 + 5 = i by omega]
    by_cases h' : i < w
    · simp [h, show i - 5 < w - 5 by omega]
    · rw [Nat.testBit_lt_two_pow
        (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))]; simp
  · simp [h]

/-- The code's test of one bit. -/
theorem word_bit (w : U256) (o : Nat) :
    (w >>> o).and (Nat.toU256 1) = Nat.toU256 (w.toNat.testBit o).toNat := by
  apply eq_word
  rw [U256.toNat_and, U256.toNat_shiftRight, toNat_word (by omega), Nat.and_one_is_mod,
    Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ o) with e | e <;> simp [e]

/-- The low bits of a small word. -/
theorem word_and_mask {g k : Nat} (h : g < 2 ^ 256) (hk : k ≤ 256) :
    (Nat.toU256 g).and (Nat.toU256 (2 ^ k - 1)) = Nat.toU256 (g % 2 ^ k) := by
  have := Nat.pow_le_pow_right (show 0 < 2 by omega) hk
  have := Nat.two_pow_pos k
  exact eq_word (by rw [U256.toNat_and, toNat_word h, toNat_word (by omega),
    Nat.and_two_pow_sub_one_eq_mod])

/-- An index's place in its word. -/
theorem word_and_255 {g : Nat} (h : g < 2 ^ 256) :
    (Nat.toU256 g).and (Nat.toU256 0xff) = Nat.toU256 (g % 256) := by
  apply eq_word
  rw [U256.toNat_and, toNat_word h, toNat_word (by omega), show 0xff = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- A number that fits `k` bits, as Solidity checks a multiplication by a power of two. -/
theorem fits {x k : Nat} (hx : x < 2 ^ k) (hk : k < 256) :
    x.toU256 - (x.toU256).and (Nat.toU256 1 <<< k - Nat.toU256 1) = 0 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ k < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hk
  have h : (x.toU256).and (Nat.toU256 1 <<< k - Nat.toU256 1) = x.toU256 := by
    refine eq_word ?_
    rw [word_shl (by omega), U256.toNat_and, U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq,
      show (2 ^ 256 + 2 ^ k * 1 - 1) % 2 ^ 256 = 2 ^ k - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  rw [h]
  refine eq_word ?_
  rw [U256.toNat_sub, Nat.lowBits_eq, toNat_word (by omega)]
  exact show (2 ^ 256 + x - x) % 2 ^ 256 = 0 by omega

end Knomosis.Evm
