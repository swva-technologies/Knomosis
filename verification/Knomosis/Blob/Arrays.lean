-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Seed

/-!
Knomosis.Blob.Arrays: the hash the factors come from, and the arrays that the loop fills (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {s : List U256} {m : Memory} {f : ℕ} {o xs : Bytes} {first cells at' len : ℕ} {setup : U256} {code : ByteArray}

theorem back32 {k : ℕ} (h : 32 ≤ k) (hk : k < 2 ^ 64) : Nat.toU256 k + ~~~ Nat.toU256 31 = Nat.toU256 (k - 32) := by
  refine eq_word ?_
  rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]
  omega

/-- Of the fixed words, they are some. -/
theorem Began.keep {M : Memory} (B : Began m at' len cells setup) (h : Same m M 128 96) (h' : Same m M 352 32) : Began M at' len cells setup :=
  ⟨(h.wordAt (by decide) (by decide)).trans B.len, (h.wordAt (by decide) (by decide)).trans B.cells,
    (h.wordAt (by decide) (by decide)).trans B.setup, (h'.wordAt (by decide) (by decide)).trans B.at'⟩

/-- **Room for `n` bytes**, with their number before them. -/
theorem array_enter {n : ℕ} {ret : U256} (hf : m.wordAt 64 = f.toU256) (hn : n % 32 = 0) (h1 : 96 ≤ f) (h2 : f + n < 2 ^ 60)
    (h : ∀ M, M.wordAt 64 = (f + 32 + n).toU256 → M.wordAt f = n.toU256 → Same m M 96 (f - 96) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter (prog im) ctx 27 ⟨n.toU256 :: ret :: s, m⟩ Q := by
  rw [fn 27 t_02f7_c27]
  steps_in [t_02f7_c27, round_enter, t_0301_c27, hf, show (n + 31) / 32 * 32 + 32 = n + 32 by omega, room_enter, t_030e_c27, t_031f_c27]
  refine h _ ?_ ?_ ?_
  · simp (disch := omega) only [word_before, wordAt_same, show f + (n + 32) = f + 32 + n by omega]
  · simp (disch := omega) only [word_before, wordAt_same]
  · unwritten

/-- **The seed**, and room for the coefficients. -/
theorem seed_ends {ret : U256} (B : Began m at' len cells setup) (hf : m.wordAt 64 = f.toU256) (h1 : 480 ≤ f) (h2 : f ≤ 576)
    (ho : o = ctx.calldata.sliceD at' len 0) (hc : cells ≤ 64) (hlen : len = 128 * (cells + 1) + 2048 * cells) (hat : at' + len < 2 ^ 64)
    (h : ∀ M, M.wordAt 64 = (f + len + 64 + 2048).toU256 → M.wordAt 224 = (f + len + 64).toU256 → M.wordAt 96 = m.wordAt 96 → Began M at' len cells setup →
      Ends (prog im) ctx t_047c_c7 ⟨first.toU256 :: Nat.toU256 96 :: seed o first :: Nat.toU256 2048 :: ret :: s, M⟩ Q) :
    Ends (prog im) ctx t_042d_c7 ⟨Nat.toU256 96 :: first.toU256 :: ret :: s, m⟩ Q := by
  have hl : (ctx.calldata.sliceD at' len 0).length = len := by rw [sliceD_eq_map, List.length_map, List.length_range]
  have hw := U256.length_toBytes first.toU256
  have e : (((((((((((m.extend 64 32).write (f + 32) (Nat.toU256 first).toBytes).extend 128 32).extend 352 32).write (f + 64)
      (ctx.calldata.sliceD at' len 0)).extend 128 32).write (f + len + 64) (Nat.toU256 0).toBytes).write f (Nat.toU256 (len + 64 - 32)).toBytes).write
        64 (Nat.toU256 (f + (len + 64))).toBytes).extend f 32).read (f + 32) (len + 64 - 32)).1 = first.toU256.toBytes ++ o := by
    have hn : (first.toU256.toBytes ++ o).length = len + 64 - 32 := by rw [List.length_append, hw, ho, hl]; omega
    rw [← hn]
    refine laid_read (Laid.append (b := f + 64) ?_ ?_ (by omega))
    · still_laid
    · rw [ho]; still_laid
  steps_in [t_042d_c7, hf, B.len, B.at', wordAt_below, StepVMRoot.word_sub, Nat.add_sub_cancel_left, Nat.toU256_add_toU256, back32, room_enter, t_0462_c7]
  rw [e]
  refine h _ ?_ ?_ ?_ (B.keep ?_ ?_)
  · simp (disch := omega) only [wordAt_same, show f + (len + 64) = f + len + 64 by omega]
  · simp (disch := omega) only [wordAt_other, wordAt_same, wordAt_extend, show f + (len + 64) = f + len + 64 by omega]
  · simp (disch := omega) only [wordAt_other, wordAt_extend, word_before]
  · unwritten
  · unwritten

theorem past_end {cd : Bytes} {n : ℕ} : cd.sliceD cd.length n 0 = List.replicate n 0 := by
  rw [sliceD_eq_map]
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_replicate]) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_replicate, List.getD_eq_default _ _ (Nat.le_add_right ..)]

theorem getD_zeros {n i : ℕ} : (List.replicate n (0 : UInt8)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem no_factors : Nat.toU256 0 = sw (factors o first 0) := by
  have : factors o first 0 = 0 := by simp only [factors, Finset.range_zero, Finset.sum_empty]
  exact (this ▸ sw_zero).symm

theorem no_partials {n : ℕ} : Nat.toU256 0 = sw (partials o first cells 0 n) := by
  have : partials o first cells 0 n = 0 := by simp only [partials, Finset.range_zero, Finset.sum_empty, neg_zero]
  exact (this ▸ sw_zero).symm

theorem at_power {q : St} : Ends (prog im) ctx t_050b_c7 q Q ↔ Enter (prog im) ctx 43 q Q :=
  (Enter.of (show (prog im)[43]? = some t_050b_c7 from rfl)).symm

theorem at_table {q : St} : Ends (prog im) ctx t_0518_c43 q Q ↔ Enter (prog im) ctx 31 q Q :=
  (Enter.of (show (prog im)[31]? = some t_0518_c43 from rfl)).symm

theorem at_cells {q : St} : Ends (prog im) ctx t_052c_c43 q Q ↔ Enter (prog im) ctx 33 q Q :=
  (Enter.of (show (prog im)[33]? = some t_052c_c43 from rfl)).symm

/-- **The arrays** of terms, and the table's. -/
theorem arrays_ends (P : Placed im ctx code) {x y ret : U256} (B : Began m at' len cells setup) (hf : m.wordAt 64 = (f + 2048).toU256) (hs : m.wordAt 224 = f.toU256) (h1 : 480 ≤ f) (h2 : f < 2 ^ 40)
    (hc : cells ≤ 64) (hzero : m.wordAt 96 = 0) (hcd : ctx.calldata.length < 2 ^ 64)
    (h : ∀ M, Held ⟨len, at', cells, setup, f⟩ (leftTerm o first) (rightTerm o first) M (f + 13536 + 320 * cells) (factors o first 0) (partials o first cells 0) 0 →
      Enter (prog im) ctx 33 ⟨Nat.toU256 0 :: seed o first :: x :: Nat.toU256 2048 :: (f + 12512 + 320 * cells).toU256 :: Nat.toU256 0 :: y :: Nat.toU256 1024 :: ret :: s, M⟩ Q) :
    Ends (prog im) ctx t_047c_c7 ⟨x :: y :: seed o first :: Nat.toU256 2048 :: ret :: s, m⟩ Q := by
  have hz : ctx.calldata.sliceD ctx.calldata.length 2048 0 = List.replicate 2048 0 := past_end
  have e1 : (Nat.toU256 (160 * (65 + cells)) / Nat.toU256 160 - Nat.toU256 (65 + cells)) = 0 := by
    rw [word_div (by omega) (by omega) (by omega), Nat.mul_div_cancel_left _ (by decide)]; exact sub_eq_zero_iff.2 rfl
  have e2 : Nat.toU256 cells - Nat.toU256 (160 * cells) / Nat.toU256 160 = 0 := by
    rw [word_div (by omega) (by omega) (by omega), Nat.mul_div_cancel_left _ (by decide)]; exact sub_eq_zero_iff.2 rfl
  steps_in [t_047c_c7, hs, B.cells, wordAt_below, t_0491_c7, gt_zero (a := 65) (b := 65 + cells) (by omega) (by omega), e1, ite_true, show 65 ≤ 65 + cells by omega,
    t_049f_c7, Nat.toU256_mul_toU256, hz]
  generalize hM : Memory.extend _ 160 32 = M1
  have hr : (List.replicate 2048 (0 : UInt8)).length = 2048 := List.length_replicate
  have b1 : M1.wordAt 64 = (f + 2048).toU256 := by subst hM; simp (disch := omega) only [word_before, wordAt_extend, hf]
  have g1 : Same m M1 96 (f - 96) := by subst hM; unwritten
  have z1 : Laid M1 f (List.replicate 2048 0) := by subst hM; still_laid
  clear hM
  refine array_enter (n := 160 * (65 + cells)) b1 (by omega) (by omega) (by omega) fun M2 b2 l2 g2 => ?_
  have g3 := g1.trans (g2.part (Nat.le_refl _) (by omega))
  steps_in [t_04a7_c7, (g3.wordAt (by omega) (by omega)).trans B.cells, wordAt_below, wordAt_other, e2, ite_true, t_04be_c7, Nat.toU256_mul_toU256]
  generalize hM : Memory.extend _ 160 32 = M3
  have b3 : M3.wordAt 64 = (f + 12480 + 160 * cells).toU256 := by
    subst hM; simp (disch := omega) only [word_before, wordAt_extend, b2]; exact congrArg _ (by omega)
  have k3 : M3.wordAt 288 = (f + 2048).toU256 := by subst hM; simp (disch := omega) only [wordAt_same, wordAt_extend]
  have l3 : M3.wordAt (f + 2048) = Nat.toU256 (160 * (65 + cells)) := by subst hM; simp (disch := omega) only [wordAt_other, wordAt_extend, l2]
  have g4 : Same M2 M3 96 192 := by subst hM; unwritten
  have g5 : Same M2 M3 320 (f + 2048 - 320) := by subst hM; unwritten
  clear hM
  refine array_enter (n := 160 * cells) b3 (by omega) (by omega) (by omega) fun M4 b4 l4 g6 => ?_
  steps_in [t_04c9_c7, b4, wordAt_other, wordAt_below, room_enter, t_04df_c7, hz]
  generalize hT : f + 12480 + 160 * cells + 32 + 160 * cells = T
  have hz' : (ctx.calldata.sliceD ctx.calldata.length 1024 0).length = 1024 := by rw [sliceD_eq_map, List.length_map, List.length_range]
  generalize hM : Memory.write _ T (List.sliceD _ _ 1024 0) = M5
  have b5 : M5.wordAt 64 = (T + 1024).toU256 := by subst hM; simp (disch := omega) only [word_before, wordAt_same]
  have k5 : M5.wordAt 320 = (f + 12480 + 160 * cells).toU256 := by subst hM; simp (disch := omega) only [word_before, wordAt_same, wordAt_extend, wordAt_other]
  have g7 : Same M4 M5 96 224 := by subst hM; unwritten
  have g8 : Same M4 M5 352 (T - 352) := by subst hM; unwritten
  clear hM
  rw [at_power, show Nat.toU256 1 = sw 1 from rfl, show Nat.toU256 39033254847818212395286706435128746857159659164139250548781411570340225835782 = sw root by decide +kernel]
  refine power_43 P 12 4032 1 root M5 (by decide) (by decide) fun M6 b' g9 => ?_
  steps_in [t_0510_c43]
  rw [at_table, one_mul, show root ^ 4032 = twiddle from rfl]
  have hT' : T = f + 12512 + 320 * cells := by omega
  clear hT
  refine table_enter P (by omega) (by omega) 31 1 _ rfl (by decide) (fun j hj => ?_) fun M7 g10 t7 => ?_
  · obtain rfl : j = 0 := by omega
    rw [pow_zero]; exact wordAt_same rfl
  steps_in [t_0521_c43]
  rw [at_cells]
  have g11 {a n : ℕ} (h0 : 32 ≤ a) (h1 : a + n ≤ T) : Same M5 M7 a n :=
    (g9.same h0).trans ((show Same M6 _ a n by unwritten).trans (g10.same h0 (.inl h1)))
  have g12 : Same m M7 96 160 := ((g3.part (by omega) (by omega)).trans ((g4.part (by omega) (by omega)).trans ((g6.part (by omega) (by omega)).trans (g7.part (by omega) (by omega))))).trans (g11 (by omega) (by omega))
  generalize hM : Memory.write _ 256 _ = M8
  have g13 {a n : ℕ} (h1 : a + n ≤ 256 ∨ 288 ≤ a) : Same M7 M8 a n := by
    subst hM; exact Same.write (by rw [U256.length_toBytes]; omega)
  have k8 : M8.wordAt 256 = Nat.toU256 0 := by subst hM; exact wordAt_same rfl
  clear hM
  have w0 {a : ℕ} (h0 : 96 ≤ a) (h1 : a + 32 ≤ 256) : M8.wordAt a = m.wordAt a := by
    exact ((g12.trans (g13 (by omega))).wordAt h0 (by omega))
  have g14 {a n : ℕ} (h0 : 288 ≤ a) (h1 : a + n ≤ T) : Same M5 M8 a n := (g11 (by omega) h1).trans (g13 (.inr h0))
  have g15 {a n : ℕ} (h0 : 352 ≤ a) (h1 : a + n ≤ T) : Same M4 M8 a n := (g8.part h0 (by omega)).trans (g14 (by omega) h1)
  have g16 {a n : ℕ} (h0 : 352 ≤ a) (h1 : a + n ≤ f + 12480 + 160 * cells) : Same M3 M8 a n := (g6.part (by omega) (by omega)).trans (g15 h0 (by omega))
  have g17 {a n : ℕ} (h0 : 352 ≤ a) (h1 : a + n ≤ f + 2048) : Same M1 M8 a n :=
    (g2.part (by omega) (by omega)).trans ((g5.part (by omega) (by omega)).trans (g16 h0 (by omega)))
  rw [show Nat.toU256 T = (f + 12512 + 320 * cells).toU256 from congrArg _ hT']
  refine h M8 {
    low := show 384 ≤ f by omega
    high := by simp only [Work.stop]; omega
    few := hc
    free := (((g11 (a := 64) (n := 32) (by decide) (by omega)).trans (g13 (by decide))).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans (b5.trans (congrArg _ (by omega)))
    zero := (w0 (by decide) (by decide)).trans hzero
    after := Nat.le_refl _
    len := (w0 (by decide) (by decide)).trans B.len
    cells := (w0 (by decide) (by decide)).trans B.cells
    setup := (w0 (by decide) (by decide)).trans B.setup
    sums := (w0 (by decide) (by decide)).trans hs
    sum := k8.trans no_factors
    left := ((g14 (a := 288) (n := 32) (by decide) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans ((g7.wordAt (by decide) (by decide)).trans ((g6.wordAt (by decide) (by omega)).trans k3))
    right := ((g14 (a := 320) (n := 32) (by decide) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans k5
    at' := ((g17 (a := 352) (n := 32) (by decide) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans ((g1.wordAt (by decide) (by omega)).trans B.at')
    leftLen := ((g16 (a := f + 2048) (n := 32) (by omega) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans l3
    rightLen := ((g15 (a := f + 12480 + 160 * cells) (n := 32) (by omega) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans l4
    table := fun j hj => ((g13 (a := f + 12512 + 320 * cells + 32 * j) (n := 32) (.inr (by omega))).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans (hT' ▸ t7 j hj)
    row := fun n hn => ?_
    lefts := fun j hj => absurd hj (Nat.not_lt_zero j)
    rights := fun j hj => absurd hj (Nat.not_lt_zero j) }
  refine ((g17 (a := f + 32 * n) (n := 32) (by omega) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans (Eq.trans ?_ no_partials)
  have hrow : Laid M1 (f + 32 * n) (List.replicate 32 0) := fun i hi => by
    rw [List.length_replicate] at hi
    rw [Nat.add_assoc, z1 (32 * n + i) (by rw [List.length_replicate]; omega)]
    rw [getD_zeros, getD_zeros]
  have hrow := laid_read hrow
  rw [List.length_replicate] at hrow
  rw [Memory.wordAt, hrow]
  decide +kernel

end Knomosis.Blob
