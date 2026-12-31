-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Functions

/-!
Knomosis.Blob.Powers: the loops that raise a scalar to a power (MV.2b).

`BlobDomain.pow` is inlined four times, and each copy is a loop of its own.
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {setup : ByteArray} {s : List U256}

/-- The test of the lowest bit. -/
theorem odd_test {e : Nat} (h : e < 2 ^ 256) :
    (e.toU256.and (Nat.toU256 1)).eqCheck (Nat.toU256 1) = 0 ↔ e % 2 = 0 := by
  rw [U256.eqCheck_eq_zero_iff, show e.toU256.and (Nat.toU256 1) = (e % 2).toU256 from eq_word (by
    rw [U256.toNat_and, toNat_word h, toNat_word (by omega)]; exact Nat.and_one_is_mod e), ne_eq, word_inj (by omega) (by omega)]
  omega

/-- Half of a number. -/
theorem half_word {e : Nat} (h : e < 2 ^ 256) : e.toU256 >>> 1 = (e / 2).toU256 := by
  refine eq_word ?_
  rw [U256.toNat_shiftRight, toNat_word h, Nat.shiftRight_eq_div_pow]

/-- One step of the power. -/
theorem pow_half (a b : Scalar) (e : Nat) : (if e % 2 = 0 then a else a * b) * (b * b) ^ (e / 2) = a * b ^ e := by
  conv_rhs => rw [← Nat.div_add_mod e 2, pow_add, pow_mul, sq]
  split
  · next h => rw [h, pow_zero, mul_one]
  · next h => rw [show e % 2 = 1 by omega, pow_one, mul_assoc, mul_comm b]

/-- **The power loop** for the first point of a cell. -/
theorem power_42 (P : Placed im ctx setup) {z0 z1 z2 z3 z4 z5 : U256} : ∀ (k e : Nat) (a b : Scalar) (m : Memory), e < 2 ^ k → k ≤ 64 →
    (∀ M b', Scratch m M → Ends (prog im) ctx t_0621_c42 ⟨b' :: Nat.toU256 0 :: z0 :: z1 :: z2 :: z3 :: z4 :: z5 :: sw (a * b ^ e) :: s, M⟩ Q) →
    Enter (prog im) ctx 42 ⟨e.toU256 :: sw b :: e.toU256 :: z0 :: z1 :: z2 :: z3 :: z4 :: z5 :: sw a :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro e a b m he _ h
    obtain rfl : e = 0 := by omega
    have := h m (sw b) .refl
    rw [pow_zero, mul_one] at this
    rw [fn 42 t_061c_c42]
    steps_in [t_061c_c42, show (Nat.toU256 0 = (0 : U256)) from word_zero]
    exact this
  | succ k ih =>
    intro e a b m he hk h
    have hp : 2 ^ (k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
    by_cases h0 : e = 0
    · subst h0
      have := h m (sw b) .refl
      rw [pow_zero, mul_one] at this
      rw [fn 42 t_061c_c42]
      steps_in [t_061c_c42, show (Nat.toU256 0 = (0 : U256)) from word_zero]
      exact this
    · have hne : ¬ e.toU256 = (0 : U256) := by rw [← word_zero, word_inj (by omega) (by omega)]; exact h0
      have go := fun M (hM : Scratch m M) => ih (e / 2) (if e % 2 = 0 then a else a * b) (b * b) M (by omega) (by omega)
        fun M' b' hM' => by rw [pow_half]; exact h M' b' (hM.trans hM')
      by_cases h2 : e % 2 = 0
      · rw [ite_eq_left h2] at go
        rw [fn 42 t_061c_c42]
        steps_in [t_061c_c42, t_08db_c42, t_0902_c42, t_08e6_c11, fn 11 t_08e6_c11, hne, odd_test (e := e) (by omega), h2, P.order, mulmod_eq, cast_sw, half_word (e := e) (by omega)]
        exact go _ (by simp only [scratch_extend, scratch_word, Scratch.refl])
      · rw [ite_eq_right h2] at go
        rw [fn 42 t_061c_c42]
        steps_in [t_061c_c42, t_08db_c42, t_0902_c42, t_08e6_c11, fn 11 t_08e6_c11, hne, odd_test (e := e) (by omega), h2, P.order, mulmod_eq, cast_sw, half_word (e := e) (by omega)]
        exact go _ (by simp only [scratch_extend, scratch_word, Scratch.refl])

/-- **The power loop** for its inverse. -/
theorem power_41 (P : Placed im ctx setup) {z0 : U256} : ∀ (k e : Nat) (a b : Scalar) (m : Memory), e < 2 ^ k → k ≤ 64 →
    (∀ M b', Scratch m M → Ends (prog im) ctx t_069e_c41 ⟨b' :: Nat.toU256 0 :: z0 :: sw (a * b ^ e) :: s, M⟩ Q) →
    Enter (prog im) ctx 41 ⟨e.toU256 :: sw b :: e.toU256 :: z0 :: sw a :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro e a b m he _ h
    obtain rfl : e = 0 := by omega
    have := h m (sw b) .refl
    rw [pow_zero, mul_one] at this
    rw [fn 41 t_0699_c41]
    steps_in [t_0699_c41, show (Nat.toU256 0 = (0 : U256)) from word_zero]
    exact this
  | succ k ih =>
    intro e a b m he hk h
    have hp : 2 ^ (k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
    by_cases h0 : e = 0
    · subst h0
      have := h m (sw b) .refl
      rw [pow_zero, mul_one] at this
      rw [fn 41 t_0699_c41]
      steps_in [t_0699_c41, show (Nat.toU256 0 = (0 : U256)) from word_zero]
      exact this
    · have hne : ¬ e.toU256 = (0 : U256) := by rw [← word_zero, word_inj (by omega) (by omega)]; exact h0
      have go := fun M (hM : Scratch m M) => ih (e / 2) (if e % 2 = 0 then a else a * b) (b * b) M (by omega) (by omega)
        fun M' b' hM' => by rw [pow_half]; exact h M' b' (hM.trans hM')
      by_cases h2 : e % 2 = 0
      · rw [ite_eq_left h2] at go
        rw [fn 41 t_0699_c41]
        steps_in [t_0699_c41, t_0899_c41, t_08c0_c41, t_08a4_c10, fn 10 t_08a4_c10, hne, odd_test (e := e) (by omega), h2, P.order, mulmod_eq, cast_sw, half_word (e := e) (by omega)]
        exact go _ (by simp only [scratch_extend, scratch_word, Scratch.refl])
      · rw [ite_eq_right h2] at go
        rw [fn 41 t_0699_c41]
        steps_in [t_0699_c41, t_0899_c41, t_08c0_c41, t_08a4_c10, fn 10 t_08a4_c10, hne, odd_test (e := e) (by omega), h2, P.order, mulmod_eq, cast_sw, half_word (e := e) (by omega)]
        exact go _ (by simp only [scratch_extend, scratch_word, Scratch.refl])

/-- **The power loop** for its 64th power. -/
theorem power_40 (P : Placed im ctx setup) {z0 z1 z2 z3 z4 z5 z6 : U256} : ∀ (k e : Nat) (a b : Scalar) (m : Memory), e < 2 ^ k → k ≤ 64 →
    (∀ M b', Scratch m M → Ends (prog im) ctx t_0747_c40 ⟨b' :: Nat.toU256 0 :: z0 :: z1 :: z2 :: z3 :: z4 :: z5 :: z6 :: sw (a * b ^ e) :: s, M⟩ Q) →
    Enter (prog im) ctx 40 ⟨e.toU256 :: sw b :: e.toU256 :: z0 :: z1 :: z2 :: z3 :: z4 :: z5 :: z6 :: sw a :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro e a b m he _ h
    obtain rfl : e = 0 := by omega
    have := h m (sw b) .refl
    rw [pow_zero, mul_one] at this
    rw [fn 40 t_0742_c40]
    steps_in [t_0742_c40, show (Nat.toU256 0 = (0 : U256)) from word_zero]
    exact this
  | succ k ih =>
    intro e a b m he hk h
    have hp : 2 ^ (k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
    by_cases h0 : e = 0
    · subst h0
      have := h m (sw b) .refl
      rw [pow_zero, mul_one] at this
      rw [fn 40 t_0742_c40]
      steps_in [t_0742_c40, show (Nat.toU256 0 = (0 : U256)) from word_zero]
      exact this
    · have hne : ¬ e.toU256 = (0 : U256) := by rw [← word_zero, word_inj (by omega) (by omega)]; exact h0
      have go := fun M (hM : Scratch m M) => ih (e / 2) (if e % 2 = 0 then a else a * b) (b * b) M (by omega) (by omega)
        fun M' b' hM' => by rw [pow_half]; exact h M' b' (hM.trans hM')
      by_cases h2 : e % 2 = 0
      · rw [ite_eq_left h2] at go
        rw [fn 40 t_0742_c40]
        steps_in [t_0742_c40, t_0791_c40, t_07b8_c40, t_079c_c9, fn 9 t_079c_c9, hne, odd_test (e := e) (by omega), h2, P.order, mulmod_eq, cast_sw, half_word (e := e) (by omega)]
        exact go _ (by simp only [scratch_extend, scratch_word, Scratch.refl])
      · rw [ite_eq_right h2] at go
        rw [fn 40 t_0742_c40]
        steps_in [t_0742_c40, t_0791_c40, t_07b8_c40, t_079c_c9, fn 9 t_079c_c9, hne, odd_test (e := e) (by omega), h2, P.order, mulmod_eq, cast_sw, half_word (e := e) (by omega)]
        exact go _ (by simp only [scratch_extend, scratch_word, Scratch.refl])

/-- **The power loop** for the step between two twiddles. -/
theorem power_43 (P : Placed im ctx setup) {z0 z1 z2 z3 z4 : U256} : ∀ (k e : Nat) (a b : Scalar) (m : Memory), e < 2 ^ k → k ≤ 64 →
    (∀ M b', Scratch m M → Ends (prog im) ctx t_0510_c43 ⟨b' :: Nat.toU256 0 :: sw (a * b ^ e) :: z0 :: z1 :: z2 :: z3 :: z4 :: s, M⟩ Q) →
    Enter (prog im) ctx 43 ⟨e.toU256 :: sw b :: e.toU256 :: sw a :: z0 :: z1 :: z2 :: z3 :: z4 :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro e a b m he _ h
    obtain rfl : e = 0 := by omega
    have := h m (sw b) .refl
    rw [pow_zero, mul_one] at this
    rw [fn 43 t_050b_c43]
    steps_in [t_050b_c43, show (Nat.toU256 0 = (0 : U256)) from word_zero]
    exact this
  | succ k ih =>
    intro e a b m he hk h
    have hp : 2 ^ (k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
    by_cases h0 : e = 0
    · subst h0
      have := h m (sw b) .refl
      rw [pow_zero, mul_one] at this
      rw [fn 43 t_050b_c43]
      steps_in [t_050b_c43, show (Nat.toU256 0 = (0 : U256)) from word_zero]
      exact this
    · have hne : ¬ e.toU256 = (0 : U256) := by rw [← word_zero, word_inj (by omega) (by omega)]; exact h0
      have go := fun M (hM : Scratch m M) => ih (e / 2) (if e % 2 = 0 then a else a * b) (b * b) M (by omega) (by omega)
        fun M' b' hM' => by rw [pow_half]; exact h M' b' (hM.trans hM')
      by_cases h2 : e % 2 = 0
      · rw [ite_eq_left h2] at go
        rw [fn 43 t_050b_c43]
        steps_in [t_050b_c43, t_09b5_c43, t_09e2_c43, t_09c3_c12, fn 12 t_09c3_c12, hne, odd_test (e := e) (by omega), h2, P.order, mulmod_eq, cast_sw, half_word (e := e) (by omega)]
        exact go _ (by simp only [scratch_extend, scratch_word, Scratch.refl])
      · rw [ite_eq_right h2] at go
        rw [fn 43 t_050b_c43]
        steps_in [t_050b_c43, t_09b5_c43, t_09e2_c43, t_09c3_c12, fn 12 t_09c3_c12, hne, odd_test (e := e) (by omega), h2, P.order, mulmod_eq, cast_sw, half_word (e := e) (by omega)]
        exact go _ (by simp only [scratch_extend, scratch_word, Scratch.refl])

end Knomosis.Blob
