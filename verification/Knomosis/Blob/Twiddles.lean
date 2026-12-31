-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Powers

/-!
Knomosis.Blob.Twiddles: the table of the transform's roots of unity, and the
exponent of a cell's first point (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {setup : ByteArray} {s : List U256}

/-- **The table**: 32 powers of the inverse root of unity, each from the one before. -/
theorem table_enter (P : Placed im ctx setup) {a : Nat} (h32 : 32 ≤ a) (ha : a + 1024 < 2 ^ 256) {z0 z1 z3 z4 : U256} {t : Scalar} :
    ∀ (k i : Nat) (m : Memory), i + k = 32 → 0 < i → (∀ j < i, m.wordAt (a + 32 * j) = sw (t ^ j)) →
    (∀ M, Only m M a 1024 → (∀ j < 32, M.wordAt (a + 32 * j) = sw (t ^ j)) →
      Ends (prog im) ctx t_0521_c43 ⟨Nat.toU256 32 :: sw t :: z0 :: z1 :: a.toU256 :: z3 :: z4 :: s, M⟩ Q) →
    Enter (prog im) ctx 31 ⟨i.toU256 :: sw t :: z0 :: z1 :: a.toU256 :: z3 :: z4 :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro i m hi _ hw h
    obtain rfl : i = 32 := by omega
    rw [fn 31 t_0518_c43]
    steps_in [t_0518_c43, lt_zero]
    exact h m .refl hw
  | succ k ih =>
    intro i m hi h0 hw h
    have hlt : ¬ 32 ≤ i := by omega
    have hprev : i.toU256 + ~~~ Nat.toU256 0 = (i - 1).toU256 := by
      refine eq_word ?_
      rw [U256.toNat_add, toNat_word (by omega), show (~~~ Nat.toU256 0).toNat = 2 ^ 256 - 1 by decide +kernel, Nat.lowBits_eq]
      omega
    have hprev' : ~~~ Nat.toU256 0 + i.toU256 = (i - 1).toU256 := by 
      refine eq_word ?_
      rw [U256.toNat_add, toNat_word (by omega), show (~~~ Nat.toU256 0).toNat = 2 ^ 256 - 1 by decide +kernel, Nat.lowBits_eq]
      omega
    have hle : i - 1 ≤ i := by omega
    have i1 {M : Memory} {j : Nat} {r : U256} {s' : List U256} {Q' : Res → Prop} (hj : j < 32) :=
      index_enter (im := im) (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q') hj ha
    rw [fn 31 t_0518_c43]
    steps_in [t_0518_c43, lt_zero, gt_zero, hlt, hle, t_0975_c43, t_0985_c43, t_099f_c43, t_09ab_c43, hprev, hprev', i1, P.order, hw,
      mulmod_eq, cast_sw]
    rw [ite_eq_right (by rw [ite_eq_left (by omega)]; decide)]
    refine ih (i + 1) _ (by omega) (by omega) (fun j hj => ?_) fun M hM hw' => h M (Only.trans ?_ hM) hw'
    · rcases Nat.lt_or_ge j i with h1 | h1
      · steps_in []
        exact hw j h1
      · obtain rfl : j = i := by omega
        rw [wordAt_same rfl, ← pow_succ, show j - 1 + 1 = j by omega]
    · simp (disch := omega) only [only_word, only_extend, only_refl]

/-- Bit `b` of a number, as the code gets it. -/
theorem bit_word {n b : Nat} (h : n < 2 ^ 256) (hb : b < 256) :
    (n.toU256 >>> (Nat.toU256 b).toNat).and (Nat.toU256 1) = (n / 2 ^ b % 2).toU256 := by
  refine eq_word ?_
  rw [toNat_word (by omega), U256.toNat_and, U256.toNat_shiftRight, toNat_word h, toNat_word (by omega), Nat.shiftRight_eq_div_pow]
  exact Nat.and_one_is_mod _

theorem rev_lt (k : Nat) : ∀ n, rev k n < 2 ^ k := by
  induction k with
  | zero => intro n; exact Nat.one_pos
  | succ k ih => intro n; have := ih (n % 2 ^ k); rw [rev, pow_succ]; omega

theorem rev_mod (k n : Nat) : rev k (n % 2 ^ k) = rev k n := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [rev, rev, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ k)), pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- **The exponent** of a cell's first point: its number's bits, reversed one by one. -/
theorem exponent_enter {c : Nat} (hc : c < 2 ^ 58) : ∀ (k b : Nat) (m : Memory), b + k = 12 →
    Ends (prog im) ctx t_05f4_c39 ⟨c.toU256 :: Nat.toU256 12 :: (rev 12 (64 * c)).toU256 :: s, m⟩ Q →
    Enter (prog im) ctx 39 ⟨c.toU256 :: b.toU256 :: (rev b (64 * c)).toU256 :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro b m hb h
    obtain rfl : b = 12 := by omega
    rw [fn 39 t_05eb_c39]
    steps_in [t_05eb_c39, lt_zero]
    exact h
  | succ k ih =>
    intro b m hb h
    have hlt : ¬ 12 ≤ b := by omega
    rw [fn 39 t_05eb_c39]
    steps_in [t_05eb_c39, lt_zero, hlt, t_091d_c39]
    rw [ite_eq_right (by rw [ite_eq_left (by omega)]; decide)]
    have h1 := rev_lt b (64 * c)
    have h2 : 2 ^ b ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (Nat.toU256 (rev b (64 * c)) <<< 1).or ((Nat.toU256 c <<< 6 >>> b).and (Nat.toU256 1)) =
        (rev (b + 1) (64 * c)).toU256 := by
      refine eq_word ?_
      rw [word_shl (by omega), rev, rev_mod, U256.toNat_or, U256.toNat_and, U256.toNat_shiftRight, U256.toNat_shiftLeft, toNat_word (by omega),
        toNat_word (by omega), toNat_word (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show c * 2 ^ 6 = 64 * c by omega, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.and_one_is_mod, Nat.two_pow_add_eq_or_of_lt (i := 1) (by omega)]
    rw [h3]
    exact ih (b + 1) m (by omega) h

end Knomosis.Blob
