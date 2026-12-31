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
Knomosis.Blob.Transform: the loops of `CellOpening._interpolate`, which turn
the elements of a cell into the coefficients of its polynomial (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {setup : ByteArray} {s : List U256} {m : Memory} {a A : Nat}
  {z1 z2 z3 z4 z5 x0 x1 f g : U256}

/-- Both tests hold. -/
theorem yes_and {p q : Prop} [Decidable p] [Decidable q] : (yes p).and (yes q) = yes (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [yes, hp, hq, and_true, and_false, ite_true, ite_false] <;> decide +kernel

/-- A word is less than the order. -/
theorem lt_order (x : U256) : x.ltCheck orderWord = yes (x.toNat < order) := by
  simp only [yes, U256.ltCheck, U256.lt_iff_toNat_lt_toNat, show orderWord.toNat = order from toNat_word (by decide)]
  split <;> rfl

/-- The first `k` words are scalars. -/
def Below (w : ℕ → U256) (k : ℕ) : Prop := ∀ n < k, (w n).toNat < order

instance {w : ℕ → U256} {k : ℕ} : Decidable (Below w k) := inferInstanceAs (Decidable (∀ n < k, _))

/-- The words from `a` on are the scalars `v`. -/
def Row64 (m : Memory) (a : Nat) (v : ℕ → Scalar) : Prop := ∀ n < 64, ((m.wordAt (a + 32 * n)).toNat : Scalar) = v n

/-- They are written as numbers below the order. -/
def Exact64 (m : Memory) (a : Nat) (v : ℕ → Scalar) : Prop := ∀ n < 64, m.wordAt (a + 32 * n) = sw (v n)

/-- The table of the roots. -/
def Table32 (m : Memory) (a : Nat) : Prop := ∀ j < 32, m.wordAt (a + 32 * j) = sw (twiddle ^ j)

/-- **The elements of a cell**, copied and tested. -/
theorem copy_enter (P : Placed im ctx setup) {o : Nat} (h32 : 32 ≤ a) (ha : a + 2048 < 2 ^ 256) (ho : o + 2048 < 2 ^ 256) :
    ∀ (k i : Nat) (m : Memory), i + k = 64 → (∀ n < i, m.wordAt (a + 32 * n) = wordOf ctx (o + 32 * n)) →
    (∀ M, Only m M a 2048 → (∀ n < 64, M.wordAt (a + 32 * n) = wordOf ctx (o + 32 * n)) →
      Ends (prog im) ctx t_06bd_c38 ⟨Nat.toU256 2048 :: o.toU256 :: a.toU256 :: f :: g ::
        yes (Below (fun n => wordOf ctx (o + 32 * n)) 64) :: z1 :: z2 :: z3 :: z4 :: Nat.toU256 2048 :: s, M⟩ Q) →
    Enter (prog im) ctx 38 ⟨(32 * i).toU256 :: o.toU256 :: a.toU256 :: f :: g ::
        yes (Below (fun n => wordOf ctx (o + 32 * n)) i) :: z1 :: z2 :: z3 :: z4 :: Nat.toU256 2048 :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro i m hi hw h
    obtain rfl : i = 64 := by omega
    rw [fn 38 t_06b5_c38]
    steps_in [t_06b5_c38, lt_zero]
    exact h m .refl hw
  | succ k ih =>
    intro i m hi hw h
    have hlt : ¬ 2048 ≤ 32 * i := by omega
    have hread : Bytes.toU256 (ctx.calldata.sliceD (o + 32 * i) 32 0) = wordOf ctx (o + 32 * i) := rfl
    have hall : ((wordOf ctx (o + 32 * i)).toNat < order ∧ Below (fun n => wordOf ctx (o + 32 * n)) i) ↔
        Below (fun n => wordOf ctx (o + 32 * n)) (i + 1) := by
      rw [Below, Below, Nat.forall_lt_succ_right, and_comm]
    rw [fn 38 t_06b5_c38]
    steps_in [t_06b5_c38, lt_zero, hlt, t_0875_c38, P.order, hread, lt_order, yes_and, yes_congr hall]
    rw [ite_eq_right (by rw [ite_eq_left (by omega)]; decide)]
    refine ih (i + 1) _ (by omega) (fun n hn => ?_) fun M hM hr => h M (Only.trans ?_ hM) hr
    · rcases Nat.lt_or_ge n i with h1 | h1
      · rw [← hw n h1]
        simp (disch := omega) only [wordAt_other, wordAt_extend]
      · obtain rfl : n = i := by omega
        exact wordAt_same rfl
    · simp (disch := omega) only [only_word, only_extend, only_refl]

/-- **One pair** of the transform after the other, in the block at `32 * (2 ^ (s + 1) * b)`. -/
theorem pairs_enter (P : Placed im ctx setup) {y : ℕ → Scalar} {t b : Nat} (ht : t < 6) (hb : 2 ^ (t + 1) * (b + 1) ≤ 64)
    (h32 : 32 ≤ a) (hA : 32 ≤ A) (ha : a + 2048 < 2 ^ 256) (hA' : A + 1024 < 2 ^ 256) (hd : a + 2048 ≤ A ∨ A + 1024 ≤ a) :
    ∀ (k j : Nat) (m : Memory), j + k = 2 ^ t → Table32 m A → Row64 m a (mid y t b j) →
    (∀ M, Only m M a 2048 → Row64 M a (mid y t (b + 1) 0) →
      Ends (prog im) ctx t_0830_c37 ⟨(32 * 2 ^ t).toU256 :: A.toU256 :: (a + 32 * (2 ^ (t + 1) * b)).toU256 :: (2 ^ (5 - t)).toU256 ::
        (32 * 2 ^ t).toU256 :: a.toU256 :: f :: g :: z1 :: z2 :: z3 :: z4 :: z5 :: Nat.toU256 2048 :: A.toU256 :: s, M⟩ Q) →
    Enter (prog im) ctx 37 ⟨(32 * j).toU256 :: A.toU256 :: (a + 32 * (2 ^ (t + 1) * b)).toU256 :: (2 ^ (5 - t)).toU256 ::
        (32 * 2 ^ t).toU256 :: a.toU256 :: f :: g :: z1 :: z2 :: z3 :: z4 :: z5 :: Nat.toU256 2048 :: A.toU256 :: s, m⟩ Q := by
  have hL : 2 ^ t ≤ 32 := Nat.pow_le_pow_right (n := 2) (by omega) (show t ≤ 5 by omega)
  have hB : 2 ^ (t + 1) * b + 2 ^ t + 2 ^ t ≤ 64 := by rw [Nat.mul_succ] at hb; rw [pow_succ] at hb ⊢; omega
  intro k
  induction k with
  | zero =>
    intro j m hj hT hR h
    obtain rfl : j = 2 ^ t := by omega
    rw [fn 37 t_0828_c37]
    steps_in [t_0828_c37, lt_zero]
    rw [ite_eq_left (by rw [ite_eq_right (by omega)]; rfl)]
    exact h m .refl fun n hn => (hR n hn).trans (mid_block ht)
  | succ k ih =>
    intro j m hj hT hR h
    have hj' : j < 2 ^ t := by omega
    have hlt : ¬ 32 * 2 ^ t ≤ 32 * j := by omega
    have hstride : 32 * j * 2 ^ (5 - t) = 32 * (j * 2 ^ (5 - t)) := by rw [Nat.mul_assoc]
    have hin : j * 2 ^ (5 - t) < 32 := by
      calc j * 2 ^ (5 - t) < 2 ^ t * 2 ^ (5 - t) := Nat.mul_lt_mul_of_pos_right hj' (Nat.two_pow_pos _)
        _ = 2 ^ 5 := by rw [← pow_add, show t + (5 - t) = 5 by omega]
    have e1 := hR (2 ^ (t + 1) * b + j) (by omega)
    have e2 := hR (2 ^ (t + 1) * b + j + 2 ^ t) (by omega)
    have e3 := hT _ hin
    rw [mid_lower ht hj'] at e1
    rw [mid_upper ht hj'] at e2
    have hlow := mid_step_lower (y := y) (b := b) ht hj'
    have hup := mid_step_upper (y := y) (b := b) ht hj'
    have hother := fun n => mid_step (y := y) (b := b) (n := n) ht hj'
    have hroot : stageRoot (t + 1) ^ j = twiddle ^ (j * 2 ^ (5 - t)) := by
      rw [stageRoot, ← pow_mul, show 6 - (t + 1) = 5 - t by omega, Nat.mul_comm]
    rw [hroot] at hlow hup
    generalize hBB : 2 ^ (t + 1) * b = B at *
    generalize hLL : 2 ^ t = L at *
    generalize hSS : 2 ^ (5 - t) = S at *
    rw [show a + 32 * (B + j) = a + 32 * B + 32 * j by omega] at e1
    rw [show a + 32 * (B + j + L) = a + 32 * B + 32 * j + 32 * L by omega] at e2
    rw [Nat.add_comm] at e3
    rw [fn 37 t_0828_c37]
    steps_in [t_0828_c37, lt_zero, hlt, t_083b_c37, P.order, mulmod_eq, addmod_eq, cast_sw, order_sub, Nat.toU256_mul_toU256, hstride, e1, e2, e3]
    rw [ite_eq_right (by rw [ite_eq_left (by omega)]; decide)]
    refine ih (j + 1) _ (by omega) (fun n hn => ?_) (fun n hn => ?_) fun M hM hr => h M (Only.trans ?_ hM) hr
    · rw [← hT n hn]
      simp (disch := omega) only [wordAt_other, wordAt_extend]
    · by_cases h1 : n = B + j
      · rw [h1, hlow, wordAt_other (by omega), wordAt_same (by omega), cast_sw, Nat.mul_comm]
        ring
      by_cases h2 : n = B + j + L
      · rw [h2, hup, wordAt_same (by omega), cast_sw]
        ring
      rw [hother n h1 h2, ← hR n hn]
      simp (disch := omega) only [wordAt_other, wordAt_extend]
    · simp (disch := omega) only [only_word, only_extend, only_refl]

theorem at_pairs {q : St} : Ends (prog im) ctx t_0828_c36 q Q ↔ Enter (prog im) ctx 37 q Q :=
  (Enter.of (show (prog im)[37]? = some t_0828_c36 from rfl)).symm

theorem at_blocks {q : St} : Ends (prog im) ctx t_0812_c35 q Q ↔ Enter (prog im) ctx 36 q Q :=
  (Enter.of (show (prog im)[36]? = some t_0812_c35 from rfl)).symm

/-- **The blocks of a stage**, one after the other. -/
theorem blocks_enter (P : Placed im ctx setup) {y : ℕ → Scalar} {t : Nat} (ht : t < 6)
    (h32 : 32 ≤ a) (hA : 32 ≤ A) (ha : a + 2048 < 2 ^ 256) (hA' : A + 1024 < 2 ^ 256) (hd : a + 2048 ≤ A ∨ A + 1024 ≤ a) :
    ∀ (k b : Nat) (m : Memory), 2 ^ (t + 1) * b + 2 ^ (t + 1) * k = 64 → Table32 m A → Row64 m a (mid y t b 0) →
    (∀ M, Only m M a 2048 → Row64 M a (mid y (t + 1) 0 0) →
      Ends (prog im) ctx t_081c_c36 ⟨(a + 2048).toU256 :: (2 ^ (5 - t)).toU256 :: (32 * 2 ^ t).toU256 :: a.toU256 ::
        f :: g :: z1 :: z2 :: z3 :: z4 :: z5 :: Nat.toU256 2048 :: A.toU256 :: s, M⟩ Q) →
    Enter (prog im) ctx 36 ⟨(a + 32 * (2 ^ (t + 1) * b)).toU256 :: (2 ^ (5 - t)).toU256 :: (32 * 2 ^ t).toU256 :: a.toU256 ::
        f :: g :: z1 :: z2 :: z3 :: z4 :: z5 :: Nat.toU256 2048 :: A.toU256 :: s, m⟩ Q := by
  have hL : 2 ^ t ≤ 32 := Nat.pow_le_pow_right (n := 2) (by omega) (show t ≤ 5 by omega)
  intro k
  induction k with
  | zero =>
    intro b m hb hT hR h
    have hb : 2 ^ (t + 1) * b = 64 := by omega
    rw [hb, fn 36 t_0812_c36]
    steps_in [t_0812_c36, lt_zero]
    rw [ite_eq_left (by omega)]
    exact h m .refl fun n hn => (hR n hn).trans (mid_stage ht hb hn)
  | succ k ih =>
    intro b m hb hT hR h
    have hb' : 2 ^ (t + 1) * (b + 1) + 2 ^ (t + 1) * k = 64 := by rw [← hb]; ring
    have hpos := Nat.two_pow_pos (t + 1)
    have hlt : 2 ^ (t + 1) * b < 64 := by rw [Nat.mul_succ] at hb'; omega
    have hnext : a + 32 * (2 ^ (t + 1) * b) + 2 * (32 * 2 ^ t) = a + 32 * (2 ^ (t + 1) * (b + 1)) := by rw [pow_succ]; ring
    rw [fn 36 t_0812_c36]
    steps_in [t_0812_c36, lt_zero, t_0825_c36]
    rw [ite_eq_right (by omega)]
    rw [at_pairs]
    refine pairs_enter P ht (by omega) h32 hA ha hA' hd (2 ^ t) 0 m (by omega) hT hR fun M hM hr => ?_
    steps_in [t_0830_c37, word_shl]
    rw [Nat.add_comm, show 2 ^ 1 = 2 from rfl, hnext]
    refine ih (b + 1) M hb' (fun j hj => ?_) hr fun M' hM' hr' => h M' (hM.trans hM') hr'
    rw [← hT j hj, hM.wordAt (by omega) (by omega)]

/-- **The stages** of the transform. -/
theorem stages_enter (P : Placed im ctx setup) {y : ℕ → Scalar}
    (h32 : 32 ≤ a) (hA : 32 ≤ A) (ha : a + 2048 < 2 ^ 256) (hA' : A + 1024 < 2 ^ 256) (hd : a + 2048 ≤ A ∨ A + 1024 ≤ a) :
    ∀ (k t : Nat) (m : Memory), t + k = 6 → Table32 m A → Row64 m a (mid y t 0 0) →
    (∀ M, Only m M a 2048 → Row64 M a (stage y 6 0) →
      Ends (prog im) ctx t_06ca_c35 ⟨Nat.toU256 1024 :: Nat.toU256 2048 :: a.toU256 ::
        f :: g :: z1 :: z2 :: z3 :: z4 :: z5 :: Nat.toU256 2048 :: A.toU256 :: x0 :: x1 :: Nat.toU256 1024 :: s, M⟩ Q) →
    Enter (prog im) ctx 35 ⟨(32 * 2 ^ t).toU256 :: a.toU256 ::
        f :: g :: z1 :: z2 :: z3 :: z4 :: z5 :: Nat.toU256 2048 :: A.toU256 :: x0 :: x1 :: Nat.toU256 1024 :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro t m hk hT hR h
    obtain rfl : t = 6 := by omega
    rw [fn 35 t_06c1_c35]
    steps_in [t_06c1_c35, lt_zero]
    exact h m .refl fun n hn => (hR n hn).trans (mid_done hn)
  | succ k ih =>
    intro t m hk hT hR h
    have hL : 2 ^ t ≤ 32 := Nat.pow_le_pow_right (n := 2) (by omega) (show t ≤ 5 by omega)
    have hdiv : 1024 / (32 * 2 ^ t) = 2 ^ (5 - t) := by
      have : t < 6 := by omega
      interval_cases t <;> rfl
    rw [fn 35 t_06c1_c35]
    steps_in [t_06c1_c35, lt_zero, t_080d_c35, word_div (a := 1024) (b := 32 * 2 ^ t) (by decide) (by omega) (by have := Nat.two_pow_pos t; omega), hdiv]
    rw [ite_eq_right (by rw [ite_eq_left (by omega)]; decide)]
    rw [at_blocks]
    have hp : a.toU256 = (a + 32 * (2 ^ (t + 1) * 0)).toU256 := rfl
    have ht : t < 6 := by omega
    have B := blocks_enter (Q := Q) (s := x0 :: x1 :: Nat.toU256 1024 :: s) (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5)
      (f := f) (g := g) P ht h32 hA ha hA' hd (2 ^ (5 - t)) 0 m ?_ hT hR fun M hM hr => ?_
    · rw [← hp] at B
      exact B
    · rw [Nat.mul_zero, Nat.zero_add, ← pow_add, show t + 1 + (5 - t) = 6 by omega]; rfl
    steps_in [t_081c_c36, word_shl]
    rw [show 2 ^ 1 * (32 * 2 ^ t) = 32 * 2 ^ (t + 1) by ring]
    refine ih (t + 1) M (by omega) (fun j hj => ?_) hr fun M' hM' hr' => h M' (hM.trans hM') hr'
    rw [← hT j hj, hM.wordAt (by omega) (by omega)]

/-- **A cell's coefficients**, scaled and added to the sums. -/
theorem scaled_enter (P : Placed im ctx setup) {I : Nat} {e d : Scalar} {u v : ℕ → Scalar}
    (h32 : 32 ≤ a) (hI : 256 ≤ I) (ha : a + 2048 < 2 ^ 256) (hI' : I + 2048 < 2 ^ 256) (hd : a + 2048 ≤ I ∨ I + 2048 ≤ a) :
    ∀ (k i : Nat) (m : Memory), i + k = 64 → m.wordAt 224 = I.toU256 → Row64 m a u →
    Exact64 m I (fun n => v n + if n < i then u n * (e * d ^ n) else 0) →
    (∀ M, Only m M I 2048 → Exact64 M I (fun n => v n + u n * (e * d ^ n)) →
      Ends (prog im) ctx t_06d6_c34 ⟨sw (e * d ^ 64) :: a.toU256 :: Nat.toU256 2048 :: sw d :: z1 :: z2 :: z3 :: z4 :: z5 ::
        Nat.toU256 2048 :: s, M⟩ Q) →
    Enter (prog im) ctx 34 ⟨sw (e * d ^ i) :: a.toU256 :: (32 * i).toU256 :: sw d :: z1 :: z2 :: z3 :: z4 :: z5 ::
        Nat.toU256 2048 :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro i m hk hs hu hv h
    obtain rfl : i = 64 := by omega
    rw [fn 34 t_06ce_c34]
    steps_in [t_06ce_c34, lt_zero]
    exact h m .refl fun n hn => (hv n hn).trans (by simp only [hn, ite_true])
  | succ k ih =>
    intro i m hk hs hu hv h
    have e1 := hu i (by omega)
    have e2 := hv i (by omega)
    simp only [Nat.lt_irrefl, ite_false, add_zero] at e2
    rw [fn 34 t_06ce_c34]
    steps_in [t_06ce_c34, lt_zero, t_07e0_c34, P.order, mulmod_eq, addmod_eq, cast_sw, hs, e1, e2]
    rw [ite_eq_right (by rw [ite_eq_left (by omega)]; decide)]
    rw [mul_assoc, ← pow_succ]
    refine ih (i + 1) _ (by omega) ?_ (fun n hn => ?_) (fun n hn => ?_) fun M hM hr => h M (Only.trans ?_ hM) hr
    · rw [← hs]
      simp (disch := omega) only [wordAt_other, wordAt_extend]
    · rw [← hu n hn]
      simp (disch := omega) only [wordAt_other, wordAt_extend]
    · by_cases h1 : n = i
      · subst h1
        rw [wordAt_same rfl]
        simp only [Nat.lt_succ_self, ite_true]
      · have := hv n hn
        simp only [show n < i + 1 ↔ n < i by omega, ← this]
        simp (disch := omega) only [wordAt_other, wordAt_extend]
    · simp (disch := omega) only [only_word, only_extend, only_refl]

end Knomosis.Blob
