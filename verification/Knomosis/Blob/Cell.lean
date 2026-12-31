-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Spec
import Knomosis.Blob.Transform
import Knomosis.Blob.Twiddles
import Mathlib.Tactic.LinearCombination

/-!
Knomosis.Blob.Cell: what `CellOpening.verify` does with one cell (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {setup : ByteArray} {s : List U256} {m M : Memory}

/-! ### Small functions -/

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

/-- **Room taken** at `p`, for whole words. -/
theorem room_enter {p n : Nat} {ret : U256} (hn : n % 32 = 0) (hp : p + n + 31 < 2 ^ 64) :
    Enter (prog im) ctx 24 ⟨p.toU256 :: (n).toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨s, m.write 64 (p + n).toU256.toBytes⟩) := by
  have h : Nat.toU256 p + (Nat.toU256 (n + 31)).and (~~~ Nat.toU256 31) = (p + n).toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, word_and_comm,
      U256.toNat_add, U256.toNat_and, toNat_word (by omega), toNat_word (by omega),
      toNat_word (by omega), and_block (by omega) (by omega), Nat.lowBits_eq]
    omega
  have h1 : (Nat.toU256 (p + n)).gtCheck (Nat.toU256 18446744073709551615) = Nat.toU256 0 := by
    rw [yes_gt (by omega) (by omega)]; exact congrArg Nat.toU256 (ite_eq_right (by omega))
  have h2 : (Nat.toU256 (p + n)).ltCheck (Nat.toU256 p) = Nat.toU256 0 := by
    rw [yes_lt (by omega) (by omega)]; exact congrArg Nat.toU256 (ite_eq_right (by omega))
  steps [code 24, Nat.toU256_add_toU256 (n) 31, h, h1, h2]
  exact iff_of_eq (ite_eq_left (by decide +kernel))

/-- **Where the elements start** in an opening of `n` cells. -/
theorem start_enter {n : Nat} {ret : U256} (hn : n < 2 ^ 32) :
    Enter (prog im) ctx 25 ⟨n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(128 * (n + 1)).toU256 :: s, m⟩) := by
  steps [code 25, Nat.toU256_add_toU256, gt_zero (a := n) (b := n + 1) (by omega) (by omega), show n ≤ n + 1 by omega,
    fits (x := n + 1) (k := 249) (by omega) (by omega), word_shl (a := n + 1) (k := 7) (by omega), ite_true]
  rfl

/-- **A range** of call data. -/
theorem range_enter {o l a b : Nat} {ret : U256} (hb : a ≤ b) (hl : b ≤ l) (ho : o + l < 2 ^ 256) :
    Enter (prog im) ctx 32 ⟨o.toU256 :: l.toU256 :: a.toU256 :: b.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(b - a).toU256 :: (o + a).toU256 :: s, m⟩) := by
  steps [code 32, gt_zero (a := a) (b := b) (by omega) (by omega), gt_zero (a := b) (b := l) (by omega) (by omega), hb, hl, ite_true,
    Nat.toU256_add_toU256, Nat.add_comm a o, word_sub hb (by omega)]

/-! ### The memory -/

/-- What stays the same while `verify` works: the opening's length and place in the call data, the
number of its cells, the word that names the setup, and where the memory for the coefficients begins. -/
structure Work where
  /-- The opening's length. -/
  len : ℕ
  /-- Its place in the call data. -/
  at' : ℕ
  /-- The number of cells. -/
  cells : ℕ
  /-- The setup's address, as given. -/
  setup : U256
  /-- The coefficients' place. -/
  sums : ℕ

namespace Work

variable (W : Work)

/-- The terms of the left sum. -/
def left : ℕ := W.sums + 2048
/-- The terms of the right sum. -/
def right : ℕ := W.sums + 12480 + 160 * W.cells
/-- The table of roots. -/
def table : ℕ := W.sums + 12512 + 320 * W.cells
/-- The end of all of them. -/
def stop : ℕ := W.sums + 13536 + 320 * W.cells

end Work

/-- **What memory holds** when `k` cells are done: `S` is the sum of their factors, `v` the coefficients, and
`l` and `r` the terms of the two sums. -/
structure Held (W : Work) (l r : ℕ → Bytes) (m : Memory) (f : ℕ) (S : Scalar) (v : ℕ → Scalar) (k : ℕ) : Prop where
  low : 384 ≤ W.sums
  high : W.stop + 2 ^ 20 < 2 ^ 63
  few : W.cells ≤ 64
  free : m.wordAt 64 = f.toU256
  zero : m.wordAt 96 = 0
  after : W.stop ≤ f
  len : m.wordAt 128 = W.len.toU256
  cells : m.wordAt 160 = W.cells.toU256
  setup : m.wordAt 192 = W.setup
  sums : m.wordAt 224 = W.sums.toU256
  sum : m.wordAt 256 = sw S
  left : m.wordAt 288 = W.left.toU256
  right : m.wordAt 320 = W.right.toU256
  at' : m.wordAt 352 = W.at'.toU256
  leftLen : m.wordAt W.left = (160 * (65 + W.cells)).toU256
  rightLen : m.wordAt W.right = (160 * W.cells).toU256
  table : Table32 m W.table
  row : Exact64 m W.sums v
  lefts : ∀ j < k, Laid m (W.left + 32 + 160 * (65 + j)) (l j)
  rights : ∀ j < k, Laid m (W.right + 32 + 160 * j) (r j)

/-- What a step leaves, when it changes only the free memory's start, the sum, the coefficients and the memory
that was free. -/
theorem Held.move {W : Work} {l r : ℕ → Bytes} {f f' : ℕ} {S S' : Scalar} {v v' : ℕ → Scalar} {k : ℕ}
    (hl : ∀ j, (l j).length = 160) (hr : ∀ j, (r j).length = 160) (H : Held W l r m f S v k)
    (hk : k ≤ W.cells) (h1 : Same m M 96 160) (h2 : Same m M 288 96) (h3 : Same m M (W.sums + 2048) (11488 + 320 * W.cells))
    (h4 : M.wordAt 64 = f'.toU256) (h5 : f ≤ f') (h7 : M.wordAt 256 = sw S') (h8 : Exact64 M W.sums v') :
    Held W l r M f' S' v' k := by
  have hs := H.after
  unfold Work.stop at hs
  refine {
    low := H.low, high := H.high, few := H.few, free := h4, zero := (h1.wordAt (by omega) (by omega)).trans H.zero, after := H.after.trans h5,
    len := (h1.wordAt (by omega) (by omega)).trans H.len, cells := (h1.wordAt (by omega) (by omega)).trans H.cells,
    setup := (h1.wordAt (by omega) (by omega)).trans H.setup, sums := (h1.wordAt (by omega) (by omega)).trans H.sums,
    sum := h7, left := (h2.wordAt (by omega) (by omega)).trans H.left, right := (h2.wordAt (by omega) (by omega)).trans H.right,
    at' := (h2.wordAt (by omega) (by omega)).trans H.at',
    leftLen := (h3.wordAt ?_ ?_).trans H.leftLen, rightLen := (h3.wordAt ?_ ?_).trans H.rightLen,
    table := fun j hj => (h3.wordAt ?_ ?_).trans (H.table j hj), row := h8,
    lefts := fun j hj => (H.lefts j hj).same fun i hi hi' => h3 i ?_ ?_,
    rights := fun j hj => (H.rights j hj).same fun i hi hi' => h3 i ?_ ?_ }
  all_goals
    try rw [hl] at hi'
    try rw [hr] at hi'
    try unfold Work.left at *
    try unfold Work.right at *
    try unfold Work.table at *
    omega

/-- More memory taken. -/
theorem Held.grow {W : Work} {l r : ℕ → Bytes} {f f' : ℕ} {S : Scalar} {v : ℕ → Scalar} {k : ℕ}
    (hl : ∀ j, (l j).length = 160) (hr : ∀ j, (r j).length = 160) (H : Held W l r m f S v k)
    (hk : k ≤ W.cells) (h : Same m M 96 (f - 96)) (h4 : M.wordAt 64 = f'.toU256) (h5 : f ≤ f') :
    Held W l r M f' S v k := by
  have h1 := H.low
  have h2 := H.after
  unfold Work.stop at h2
  refine H.move hl hr hk (fun j _ _ => h j (by omega) (by omega)) (fun j _ _ => h j (by omega) (by omega))
    (fun j _ _ => h j (by omega) (by omega)) h4 h5 ((h.wordAt (by omega) (by omega)).trans H.sum) fun n hn => ?_
  rw [h.wordAt (by omega) (by omega)]
  exact H.row n hn

theorem Held.scratch {W : Work} {l r : ℕ → Bytes} {f : ℕ} {S : Scalar} {v : ℕ → Scalar} {k : ℕ}
    (hl : ∀ j, (l j).length = 160) (hr : ∀ j, (r j).length = 160) (H : Held W l r m f S v k)
    (hk : k ≤ W.cells) (h : Scratch m M) : Held W l r M f S v k :=
  H.grow hl hr hk (h.same (by decide)) ((h.wordAt (by decide)).trans H.free) Nat.le.refl

/-- Reading pieces back. -/
theorem laid_read {a : Nat} {xs : Bytes} (h : Laid m a xs) : (m.read a xs.length).1 = xs := by
  rw [Memory.read_eq_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, h i h2, List.getD_eq_getElem]

theorem at_powers {q : St} : Ends (prog im) ctx t_05b0_c8 q Q ↔ Enter (prog im) ctx 8 q Q :=
  (Enter.of (show (prog im)[8]? = some t_05b0_c8 from rfl)).symm

variable {W : Work} {l r : ℕ → Bytes} {f : ℕ} {S : Scalar} {v : ℕ → Scalar} {k : ℕ} {o : Bytes} {first : ℕ}

/-- **A cell's factor.** -/
theorem factor_enter (hl : ∀ j, (l j).length = 160) (hr : ∀ j, (r j).length = 160) (H : Held W l r m f S v k) (hk : k < W.cells) (h5 : f ≤ W.stop + 2144 * k)
    (h : ∀ M f', Held W l r M f' S v k → f' ≤ f + 96 → Ends (prog im) ctx t_05b5_c8 ⟨k.toU256 :: seed o first :: first.toU256 :: Nat.toU256 2048 ::
      W.table.toU256 :: sw (factor o first k) :: Nat.toU256 96 :: s, M⟩ Q) :
    Enter (prog im) ctx 33 ⟨k.toU256 :: seed o first :: first.toU256 :: Nat.toU256 2048 ::
      W.table.toU256 :: Nat.toU256 0 :: Nat.toU256 96 :: s, m⟩ Q := by
  have h1 := H.low
  have h2 := H.high
  have h3 := H.few
  have h4 := H.after
  have h6 : 13536 ≤ W.stop := by unfold Work.stop; omega
  rw [fn 33 t_052c_c33]
  steps_in [t_052c_c33, H.cells, lt_zero (a := k) (b := W.cells) (by omega) (by omega), t_05a7_c33]
  rw [ite_eq_right (by rw [ite_eq_left hk]; decide)]
  by_cases h0 : k = 0
  · subst h0
    rw [ite_eq_left rfl]
    steps_in [t_05ad_c33, t_05b0_c8]
    have := h (m.extend 160 32) f (H.grow hl hr hk.le Same.extend H.free Nat.le.refl) (by omega)
    rwa [factor, ite_eq_left rfl, sw_one] at this
  · steps_in [t_094a_c33, H.free, room_enter (p := f) (n := 96) (by decide) (by omega), t_0969_c33, fn 8 t_05b0_c8, t_05b0_c8]
    rw [ite_eq_right h0]
    have hf : ∀ w : U256, w >>> 128 = sw ((w.toNat / 2 ^ 128 : ℕ) : Scalar) := fun w => by
      have hw := U256.toNat_lt w
      have ho : 2 ^ 128 < order := by decide
      rw [sw_natCast (Nat.lt_trans (by omega) ho)]
      exact eq_word (by rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow])
    rw [hf]
    generalize hM : Memory.extend _ _ _ = M
    have := h (M.extend (f + 32) 64) (f + 96) (H.grow hl hr hk.le ?_ ?_ (by omega)) (by omega)
    · rw [factor, ite_eq_right h0] at this
      have e : (M.read (f + 32) 64).1 = (seed o first).toBytes ++ k.toU256.toBytes := by
        have : Laid M (f + 32) ((seed o first).toBytes ++ k.toU256.toBytes) := by
          have := U256.length_toBytes (seed o first)
          have := U256.length_toBytes k.toU256
          refine .append (b := f + 64) ?_ ?_ (by omega) <;> subst hM <;> still_laid
        have := laid_read this
        rwa [List.length_append, U256.length_toBytes, U256.length_toBytes] at this
      rw [e]
      exact this
    · rw [same_extend]; subst hM; unwritten
    · rw [wordAt_extend]; subst hM; simp (disch := omega) only [wordAt_same, wordAt_extend]

theorem at_bits {q : St} : Ends (prog im) ctx t_05eb_c8 q Q ↔ Enter (prog im) ctx 39 q Q :=
  (Enter.of (show (prog im)[39]? = some t_05eb_c8 from rfl)).symm

theorem at_point {q : St} : Ends (prog im) ctx t_061c_c39 q Q ↔ Enter (prog im) ctx 42 q Q :=
  (Enter.of (show (prog im)[42]? = some t_061c_c39 from rfl)).symm

theorem at_shift {q : St} : Ends (prog im) ctx t_0699_c42 q Q ↔ Enter (prog im) ctx 41 q Q :=
  (Enter.of (show (prog im)[41]? = some t_0699_c42 from rfl)).symm

/-- Minus the inverse of 64. -/
theorem scale_word : ((0x01cfb69d4ca675f520cce76020268760154ef6900bfff96ffbfffffffc000000 : ℕ) : Scalar) = -64⁻¹ := by
  have h : (64 * 0x01cfb69d4ca675f520cce76020268760154ef6900bfff96ffbfffffffc000000 + 1) % order = 0 := by decide +kernel
  have h' : ((64 * 0x01cfb69d4ca675f520cce76020268760154ef6900bfff96ffbfffffffc000000 + 1 : ℕ) : Scalar) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h
  generalize 0x01cfb69d4ca675f520cce76020268760154ef6900bfff96ffbfffffffc000000 = c at h'
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h'
  have h64 : ((64 : ℕ) : Scalar) = 64 := by norm_num
  rw [h64] at h'
  have := inv_64
  generalize (64 : Scalar)⁻¹ = z at *
  linear_combination z * h' - (c : Scalar) * this

theorem root_word : Nat.toU256 0x564c0a11a0f704f4fc3e8acfe0f8245f0ad1347b378fbf96e206da11a5d36306 = sw root :=
  (sw_natCast (by decide +kernel)).symm

/-- **What a cell needs**: the sum of the factors, the cell's first point and its shift, and the memory for its elements. -/
theorem points_enter (P : Placed im ctx setup) (hl : ∀ j, (l j).length = 160) (hr : ∀ j, (r j).length = 160) (H : Held W l r m f S v k)
    (hk : k < W.cells) (h5 : f ≤ W.stop + 2144 * k + 96) (hfirst : first + W.cells ≤ 64) (hlen : W.len = 128 * (W.cells + 1) + 2048 * W.cells)
    (hat : W.at' + W.len < 2 ^ 64) {e : Scalar} {w : U256}
    (h : ∀ M, Held W l r M (f + 2048) (S + e) v k → Ends (prog im) ctx t_06b5_c41 ⟨Nat.toU256 0 ::
      (W.at' + (128 * (W.cells + 1) + 2048 * k)).toU256 :: f.toU256 :: sw (e * -64⁻¹) :: sw (shift (first + k)) :: Nat.toU256 1 :: sw e ::
      k.toU256 :: w :: first.toU256 :: Nat.toU256 2048 :: W.table.toU256 :: sw (point (64 * (first + k))) :: Nat.toU256 96 :: s, M⟩ Q) :
    Ends (prog im) ctx t_05b5_c8 ⟨k.toU256 :: w :: first.toU256 :: Nat.toU256 2048 ::
      W.table.toU256 :: sw e :: Nat.toU256 96 :: s, m⟩ Q := by
  have h1 := H.low
  have h2 := H.high
  have h3 := H.few
  have h4 := H.after
  have h6 : 13536 ≤ W.stop := by unfold Work.stop; omega
  steps_in [t_05b5_c8, P.order, H.sum, addmod_eq, cast_sw, sum_enter, t_05d6_c8, fits, t_05e7_c8]
  generalize hM : Memory.write _ 256 _ = m1
  have H1 : Held W l r m1 f (S + e) v k := by
    have h7 := h4
    unfold Work.stop at h7
    refine H.move hl hr hk.le ?_ ?_ ?_ ?_ Nat.le.refl ?_ fun n hn => ?_ <;> subst hM
    · unwritten
    · unwritten
    · unwritten
    · rw [← H.free]; simp (disch := omega) only [wordAt_other, wordAt_extend]
    · exact wordAt_same rfl
    · rw [← H.row n hn]; simp (disch := omega) only [wordAt_other, wordAt_extend]
  clear hM
  rw [at_bits]
  refine exponent_enter (by omega) 12 0 m1 rfl ?_
  steps_in [t_05f4_c39, root_word]
  rw [at_point, ← sw_one]
  refine power_42 P 12 _ 1 root m1 (rev_lt 12 _) (by decide) fun m2 b2 h12 => ?_
  have H2 := H1.scratch hl hr hk.le h12
  rw [one_mul, show root ^ rev 12 (64 * (first + k)) = point (64 * (first + k)) from rfl]
  steps_in [t_0621_c42, H2.cells, start_enter, t_062d_c42, fits, t_063e_c42, show Nat.toU256 k <<< 11 = (2048 * k).toU256 from word_shl (by omega), H2.len, sum_enter, t_0652_c42, H2.at', range_enter, t_065e_c42,
    P.order, mulmod_eq, scale_word, cast_sw]
  rw [at_shift, ← sw_one]
  refine power_41 P 12 4095 1 (point (64 * (first + k))) _ (by decide) (by decide) fun m3 b3 h41 => ?_
  have H3 : Held W l r m3 f (S + e) v k := H2.scratch hl hr hk.le
    (Scratch.trans (by simp only [scratch_extend, scratch_word, Scratch.refl]) h41)
  rw [one_mul, show point (64 * (first + k)) ^ 4095 = shift (first + k) from rfl]
  steps_in [t_069e_c41, H3.free, room_enter (p := f) (n := 2048) (by decide) (by omega), t_06ac_c41]
  have h7 := h4
  unfold Work.stop at h7
  refine h _ (H3.grow hl hr hk.le ?_ ?_ (by omega))
  · simp (disch := omega) only [same_extend, same_after, same_word, same_refl]
  · rw [wordAt_below (by omega), wordAt_same rfl]

theorem at_copy {q : St} : Ends (prog im) ctx t_06b5_c41 q Q ↔ Enter (prog im) ctx 38 q Q :=
  (Enter.of (show (prog im)[38]? = some t_06b5_c41 from rfl)).symm

theorem at_stages {q : St} : Ends (prog im) ctx t_06c1_c38 q Q ↔ Enter (prog im) ctx 35 q Q :=
  (Enter.of (show (prog im)[35]? = some t_06c1_c38 from rfl)).symm

theorem at_scaled {q : St} : Ends (prog im) ctx t_06ce_c35 q Q ↔ Enter (prog im) ctx 34 q Q :=
  (Enter.of (show (prog im)[34]? = some t_06ce_c35 from rfl)).symm

/-- **The elements of a cell**, from call data to the coefficients. -/
theorem elements_enter (P : Placed im ctx setup) (hl : ∀ j, (l j).length = 160) (hr : ∀ j, (r j).length = 160) (H : Held W l r m f S v k)
    (hk : k < W.cells) {a x : ℕ} (ha : W.stop ≤ a) (hf : a + 2048 ≤ f) (hf' : f < 2 ^ 64) (hx : x + 2048 < 2 ^ 256) {e d : Scalar}
    {z2 z3 z4 z5 x0 ret : U256}
    (no : ¬ Below (fun n => wordOf ctx (x + 32 * n)) 64 → ∀ M, Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes : Below (fun n => wordOf ctx (x + 32 * n)) 64 → ∀ M,
      Held W l r M f S (fun n => v n + stage (fun n => ((wordOf ctx (x + 32 * n)).toNat : Scalar)) 6 0 n * (e * d ^ n)) k →
      Ends (prog im) ctx t_06df_c34 ⟨z2 :: z3 :: z4 :: z5 :: Nat.toU256 2048 :: W.table.toU256 :: x0 :: Nat.toU256 96 ::
        Nat.toU256 1024 :: ret :: s, M⟩ Q) :
    Ends (prog im) ctx t_06b5_c41 ⟨Nat.toU256 0 :: x.toU256 :: a.toU256 :: sw e :: sw d :: Nat.toU256 1 :: z2 :: z3 :: z4 :: z5 ::
      Nat.toU256 2048 :: W.table.toU256 :: x0 :: Nat.toU256 96 :: Nat.toU256 1024 :: ret :: s, m⟩ Q := by
  have h1 := H.low
  have h2 := H.high
  have h3 := H.few
  have h4 : W.stop = W.sums + 13536 + 320 * W.cells := rfl
  have h5 : W.table = W.sums + 12512 + 320 * W.cells := rfl
  have start : StepVMRoot.yes (Below (fun n => wordOf ctx (x + 32 * n)) 0) = Nat.toU256 1 := congrArg Nat.toU256 (ite_eq_left fun n hn => by omega)
  rw [at_copy, ← start]
  refine copy_enter P (by omega) (by omega) hx 64 0 m rfl (fun n hn => by omega) fun m1 o1 w1 => ?_
  steps_in [t_06bd_c38]
  rw [at_stages]
  have T1 : Table32 m1 W.table := fun j hj => (o1.wordAt (by omega) (by omega)).trans (H.table j hj)
  refine stages_enter (y := fun n => ((wordOf ctx (x + 32 * n)).toNat : Scalar)) (t := 0) P (by omega) (by omega) (by omega) (by omega) (by omega) 6 m1 rfl T1
    (fun n hn => by rw [w1 n hn, mid_start]) fun m2 o2 r2 => ?_
  steps_in [t_06ca_c35]
  have o3 := o1.trans o2
  have H2 : Held W l r m2 f S v k := by
    refine H.move hl hr hk.le (o3.same (by omega) (by omega)) (o3.same (by omega) (by omega)) (o3.same (by omega) (by omega))
      ((o3.wordAt (by omega) (by omega)).trans H.free) Nat.le.refl ((o3.wordAt (by omega) (by omega)).trans H.sum) fun n hn => ?_
    rw [o3.wordAt (by omega) (by omega)]; exact H.row n hn
  rw [at_scaled, show sw e = sw (e * d ^ 0) by rw [pow_zero, mul_one]]
  refine scaled_enter P (by omega) (by omega) (by omega) (by omega) (by omega) 64 0 m2 rfl H2.sums r2
    (v := v) (fun n hn => by simp only [H2.row n hn, Nat.not_lt_zero, ite_false, add_zero]) fun m3 o4 r3 => ?_
  have H3 : Held W l r m3 f S _ k := H2.move hl hr hk.le (o4.same (by omega) (by omega)) (o4.same (by omega) (by omega)) (o4.same (by omega) (by omega))
      ((o4.wordAt (by omega) (by omega)).trans H2.free) Nat.le.refl ((o4.wordAt (by omega) (by omega)).trans H2.sum) r3
  by_cases hb : Below (fun n => wordOf ctx (x + 32 * n)) 64
  · rw [show StepVMRoot.yes (Below (fun n => wordOf ctx (x + 32 * n)) 64) = Nat.toU256 1 from congrArg Nat.toU256 (ite_eq_left hb)]
    steps_in [t_06d6_c34]
    exact yes hb m3 H3
  · rw [show StepVMRoot.yes (Below (fun n => wordOf ctx (x + 32 * n)) 64) = Nat.toU256 0 from congrArg Nat.toU256 (ite_eq_right hb)]
    steps_in [t_06d6_c34, t_07d3_c34]
    exact no hb m3

theorem at_term {q : St} : Ends (prog im) ctx t_0742_c34 q Q ↔ Enter (prog im) ctx 40 q Q :=
  (Enter.of (show (prog im)[40]? = some t_0742_c34 from rfl)).symm

/-- **A cell's terms** in the two sums. -/
theorem terms_enter (P : Placed im ctx setup) (hl : ∀ j, (l j).length = 160) (hr : ∀ j, (r j).length = 160) (H : Held W l r m f S v k)
    (hk : k < W.cells) (hlen : W.len = 128 * (W.cells + 1) + 2048 * W.cells) (hat : W.at' + W.len < 2 ^ 64) {e d : Scalar} {w z : U256} {xs : Bytes}
    (hx : ctx.calldata.sliceD (W.at' + 128 * (k + 1)) 128 0 = xs) (hxs : xs.length = 128)
    (hlk : l k = xs ++ (sw (e * d ^ 64)).toBytes) (hrk : r k = xs ++ (sw e).toBytes)
    (h : ∀ M, Held W l r M f S v (k + 1) → Enter (prog im) ctx 33 ⟨(k + 1).toU256 :: w :: z :: Nat.toU256 2048 ::
      W.table.toU256 :: Nat.toU256 0 :: s, M⟩ Q) :
    Ends (prog im) ctx t_06df_c34 ⟨sw e :: k.toU256 :: w :: z :: Nat.toU256 2048 :: W.table.toU256 :: sw d :: s, m⟩ Q := by
  have h1 := H.low
  have h2 := H.high
  have h3 := H.few
  have h4 : W.stop = W.sums + 13536 + 320 * W.cells := rfl
  have h5 : W.table = W.sums + 12512 + 320 * W.cells := rfl
  have h6 : W.left = W.sums + 2048 := rfl
  have h7 : W.right = W.sums + 12480 + 160 * W.cells := rfl
  have h8 := H.after
  steps_in [t_06df_c34, gt_zero (a := k) (b := k + 1) (by omega) (by omega), show k ≤ k + 1 by omega, t_06ea_c34, fits, t_06fa_c34,
    gt_zero (a := k) (b := k + 2) (by omega) (by omega), show k ≤ k + 2 by omega, t_0706_c34, t_0716_c34,
    show Nat.toU256 (k + 1) <<< 7 = (128 * (k + 1)).toU256 from word_shl (by omega),
    show Nat.toU256 (k + 2) <<< 7 = (128 * (k + 2)).toU256 from word_shl (by omega), H.len, H.at', range_enter, t_072c_c34,
    gt_zero (a := 65) (b := 65 + k) (by omega) (by omega), show 65 ≤ 65 + k by omega, t_073a_c34]
  rw [at_term, ← sw_one]
  refine power_40 P 7 64 1 d _ (by decide) (by decide) fun m1 b1 h64 => ?_
  have H1 : Held W l r m1 f S v k := H.scratch hl hr hk.le (Scratch.trans (by simp only [scratch_extend, Scratch.refl]) h64)
  steps_in [t_0747_c40, P.order, H1.left, H1.right, Nat.toU256_mul_toU256, hx, mulmod_eq, cast_sw,
    wordAt_below]
  rw [one_mul, mul_comm (d ^ 64) e]
  refine h _ ?_
  generalize hM : Memory.write _ _ (sw e).toBytes = M
  have g : ∀ a n, 32 ≤ a → a + n ≤ W.left + 160 * (65 + k) + 32 ∨ W.left + 160 * (65 + k) + 192 ≤ a →
      a + n ≤ W.right + 160 * k + 32 ∨ W.right + 160 * k + 192 ≤ a → Same m1 M a n := fun a n h0 h h' => by
    rcases h with h | h <;> rcases h' with h' | h' <;> subst hM <;> unwritten
  have c : ∀ a, 32 ≤ a → a + 32 ≤ W.left + 160 * (65 + k) + 32 ∨ W.left + 160 * (65 + k) + 192 ≤ a →
      a + 32 ≤ W.right + 160 * k + 32 ∨ W.right + 160 * k + 192 ≤ a → M.wordAt a = m1.wordAt a := fun a h0 h h' =>
    (g a 32 h0 h h').wordAt (by omega) (by omega)
  exact {
    low := h1
    high := h2
    few := h3
    free := (c _ (by omega) (by omega) (by omega)).trans H1.free
    zero := (c _ (by omega) (by omega) (by omega)).trans H1.zero
    after := h8
    len := (c _ (by omega) (by omega) (by omega)).trans H1.len
    cells := (c _ (by omega) (by omega) (by omega)).trans H1.cells
    setup := (c _ (by omega) (by omega) (by omega)).trans H1.setup
    sums := (c _ (by omega) (by omega) (by omega)).trans H1.sums
    sum := (c _ (by omega) (by omega) (by omega)).trans H1.sum
    left := (c _ (by omega) (by omega) (by omega)).trans H1.left
    right := (c _ (by omega) (by omega) (by omega)).trans H1.right
    at' := (c _ (by omega) (by omega) (by omega)).trans H1.at'
    leftLen := (c _ (by omega) (by omega) (by omega)).trans H1.leftLen
    rightLen := (c _ (by omega) (by omega) (by omega)).trans H1.rightLen
    table := fun j hj => (c _ (by omega) (by omega) (by omega)).trans (H1.table j hj)
    row := fun n hn => (c _ (by omega) (by omega) (by omega)).trans (H1.row n hn)
    lefts := fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact (H1.lefts j hj).same (g _ _ (by omega) (by rw [hl]; omega) (by rw [hl]; omega))
      · have := U256.length_toBytes (sw (e * d ^ 64))
        rw [hlk]
        refine .append (b := W.left + 160 * (65 + j) + 160) ?_ ?_ (by omega) <;> subst hM
        · rw [show W.left + 32 + 160 * (65 + j) = W.left + 160 * (65 + j) + 32 by omega]; still_laid
        · still_laid
    rights := fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact (H1.rights j hj).same (g _ _ (by omega) (by rw [hr]; omega) (by rw [hr]; omega))
      · rw [hrk]
        refine .append (b := W.right + 160 * j + 160) ?_ ?_ (by omega) <;> subst hM
        · rw [show W.right + 32 + 160 * j = W.right + 160 * j + 32 by omega]; still_laid
        · still_laid }

/-! ### All cells -/

/-- A part of a part. -/
theorem slice_in {cd : Bytes} {a l i n : ℕ} (h : i + n ≤ l) : (cd.sliceD a l 0).sliceD i n 0 = cd.sliceD (a + i) n 0 := by
  rw [sliceD_eq_map _ i, sliceD_eq_map _ (a + i)]
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [sliceD_eq_map, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega), List.getElem_map, List.getElem_range,
    Nat.add_assoc]

/-- The left term of cell `k`. -/
def leftTerm (o : Bytes) (first k : ℕ) : Bytes := term (proof o k) (point (64 * (first + k)) ^ 64 * factor o first k)

/-- The right one. -/
def rightTerm (o : Bytes) (first k : ℕ) : Bytes := term (proof o k) (factor o first k)

/-- The sum of the first `k` factors. -/
def factors (o : Bytes) (first k : ℕ) : Scalar := ∑ j ∈ Finset.range k, factor o first j

/-- The coefficients of the first `k` cells. -/
def partials (o : Bytes) (first cells k i : ℕ) : Scalar := -∑ j ∈ Finset.range k, factor o first j * coeff (first + j) (values o cells j) i

theorem term_length {xs : Bytes} {a : Scalar} (h : xs.length = 128) : (term xs a).length = 160 := by
  rw [term, List.length_append, h, U256.length_toBytes]

/-- **The loop over the cells.** -/
theorem cells_enter (P : Placed im ctx setup) (ho : o = ctx.calldata.sliceD W.at' W.len 0) (hfirst : first + W.cells ≤ 64)
    (hlen : W.len = 128 * (W.cells + 1) + 2048 * W.cells) (hat : W.at' + W.len < 2 ^ 64) {ret : U256}
    (no : ¬ (∀ j < 64 * W.cells, (element o W.cells j).toNat < order) → ∀ M, Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes : (∀ j < 64 * W.cells, (element o W.cells j).toNat < order) → ∀ M f, f ≤ W.stop + 2144 * W.cells →
      Held W (leftTerm o first) (rightTerm o first) M f (factors o first W.cells) (partials o first W.cells W.cells) W.cells →
      Ends (prog im) ctx t_0536_c33 ⟨W.cells.toU256 :: seed o first :: first.toU256 :: Nat.toU256 2048 ::
        W.table.toU256 :: Nat.toU256 0 :: Nat.toU256 96 :: Nat.toU256 1024 :: ret :: s, M⟩ Q) :
    ∀ (n k : ℕ) (m : Memory) (f : ℕ), k + n = W.cells → (∀ j < 64 * k, (element o W.cells j).toNat < order) → f ≤ W.stop + 2144 * k →
      Held W (leftTerm o first) (rightTerm o first) m f (factors o first k) (partials o first W.cells k) k →
      Enter (prog im) ctx 33 ⟨k.toU256 :: seed o first :: first.toU256 :: Nat.toU256 2048 ::
        W.table.toU256 :: Nat.toU256 0 :: Nat.toU256 96 :: Nat.toU256 1024 :: ret :: s, m⟩ Q := by
  have hp : ∀ j, (proof o j).length = 128 := fun j => by rw [proof, sliceD_eq_map, List.length_map, List.length_range]
  have hl : ∀ j, (leftTerm o first j).length = 160 := fun j => term_length (hp j)
  have hr : ∀ j, (rightTerm o first j).length = 160 := fun j => term_length (hp j)
  have he : ∀ k < W.cells, ∀ n < 64, wordOf ctx (W.at' + (128 * (W.cells + 1) + 2048 * k) + 32 * n) = element o W.cells (64 * k + n) := by
    intro k hk n hn
    rw [element, wordIn, ho, slice_in (by omega), show W.at' + (128 * (W.cells + 1) + 32 * (64 * k + n)) = W.at' + (128 * (W.cells + 1) + 2048 * k) + 32 * n by omega]
  intro n
  induction n with
  | zero =>
    intro k m f hk hs hf H
    obtain rfl : k = W.cells := by omega
    have h1 := H.few
    rw [fn 33 t_052c_c33]
    steps_in [t_052c_c33, H.cells, lt_zero]
    rw [ite_eq_left (by rw [ite_eq_right (Nat.lt_irrefl _)]; rfl)]
    exact yes hs _ f hf (H.grow hl hr Nat.le.refl Same.extend H.free Nat.le.refl)
  | succ n ih =>
    intro k m f hk hs hf H
    have h1 := H.few
    have h2 := H.high
    have h3 := H.after
    have hk' : k < W.cells := by omega
    refine factor_enter hl hr H hk' hf fun M1 f1 H1 hf1 => ?_
    have h4 := H1.after
    refine points_enter P hl hr H1 hk' (by omega) hfirst hlen hat fun M2 H2 => ?_
    refine elements_enter P hl hr H2 hk' h4 Nat.le.refl (by omega) (by omega) (fun hb => no ?_) fun hb M3 H3 => ?_
    · intro h
      refine hb fun n hn => ?_
      show (wordOf _ _).toNat < _
      rw [he k hk' n hn]; exact h _ (by omega)
    refine terms_enter P hl hr H3 hk' hlen hat (xs := proof o k) ?_ (hp k) ?_ rfl fun M4 H4 => ?_
    · rw [proof, ho, slice_in (by omega)]
    · rw [leftTerm, term, mul_comm]; rfl
    refine ih (k + 1) M4 (f1 + 2048) (by omega) (fun j hj => ?_) (by omega) ?_
    · by_cases h : j < 64 * k
      · exact hs j h
      · have : (wordOf ctx (W.at' + (128 * (W.cells + 1) + 2048 * k) + 32 * (j - 64 * k))).toNat < order := hb (j - 64 * k) (by omega)
        rw [he k hk' _ (by omega), show 64 * k + (j - 64 * k) = j by omega] at this
        exact this
    have e1 : factors o first (k + 1) = factors o first k + factor o first k := Finset.sum_range_succ ..
    have e2 : partials o first W.cells (k + 1) = fun i => partials o first W.cells k i +
        stage (fun n => ((wordOf ctx (W.at' + (128 * (W.cells + 1) + 2048 * k) + 32 * n)).toNat : Scalar)) 6 0 i *
          (factor o first k * -64⁻¹ * shift (first + k) ^ i) := by
      funext i
      have e3 : stage (fun n => ((wordOf ctx (W.at' + (128 * (W.cells + 1) + 2048 * k) + 32 * n)).toNat : Scalar)) 6 0 i =
          stage (values o W.cells k) 6 0 i := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn : n < 64 := Finset.mem_range.1 hn
        simp only [Nat.zero_mul, Nat.zero_add]
        rw [he k hk' n hn]; rfl
      rw [e3, partials, partials, Finset.sum_range_succ, coeff_eq_stage (by omega)]
      generalize (64 : Scalar)⁻¹ = z
      ring
    rw [e1, e2]
    exact H4

end Knomosis.Blob
