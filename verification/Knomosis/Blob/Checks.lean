-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Sums

/-!
Knomosis.Blob.Checks: what the opening's check does before its first cell (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {s : List U256} {m : Memory} {f : ℕ} {o : Bytes} {first cells at' len : ℕ} {setup : U256}

/-- The arguments in memory. -/
structure Began (m : Memory) (at' len cells : ℕ) (setup : U256) : Prop where
  /-- The opening's length. -/
  len : m.wordAt 128 = len.toU256
  /-- The number of cells. -/
  cells : m.wordAt 160 = cells.toU256
  /-- The setup's address. -/
  setup : m.wordAt 192 = setup
  /-- The opening's place. -/
  at' : m.wordAt 352 = at'.toU256

/-- They stay while only memory above them changes. -/
theorem Began.same {M : Memory} (B : Began m at' len cells setup) (h : Same m M 96 288) : Began M at' len cells setup :=
  ⟨(h.wordAt (by decide) (by decide)).trans B.len, (h.wordAt (by decide) (by decide)).trans B.cells,
    (h.wordAt (by decide) (by decide)).trans B.setup, (h.wordAt (by decide) (by decide)).trans B.at'⟩

theorem z1 {p : Prop} [Decidable p] : (StepVMRoot.yes p).eqCheck 0 = StepVMRoot.yes ¬ p := yes_not

/-- **The numbers fit**, or the answer is no. -/
theorem numbers_enter {content ret : U256} (hc : cells < 2 ^ 256) (hf : first < 2 ^ 256) (hl : len < 2 ^ 64)
    (no : ¬ (0 < cells ∧ first + cells ≤ 64 ∧ len = 128 * (cells + 1) + 2048 * cells) → ∀ M, Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes : 0 < cells → first + cells ≤ 64 → len = 128 * (cells + 1) + 2048 * cells → ∀ M, Same m M 0 128 → Began M at' len cells setup →
      Ends (prog im) ctx t_0393_c5 ⟨content :: first.toU256 :: ret :: s, M⟩ Q) :
    Enter (prog im) ctx 22 ⟨setup :: content :: first.toU256 :: cells.toU256 :: at'.toU256 :: len.toU256 :: ret :: s, m⟩ Q := by
  rw [fn 22 t_0329_c22]
  steps_in [t_0329_c22]
  generalize hM : Memory.extend _ 160 32 = M
  have h0 : Same m M 0 128 := by subst hM; unwritten
  have B : Began M at' len cells setup := by
    subst hM
    constructor <;> simp (disch := omega) only [wordAt_other, wordAt_same, wordAt_extend]
  clear hM
  rw [yes_zero hc]
  by_cases c1 : cells = 0
  · steps_in [c1, z1, yes_eq_zero, t_0347_c4, t_034e_c5, t_09fd_c13, fn 13 t_09fd_c13, not_not]
    exact no (fun h => by omega) _
  steps_in [c1, z1, yes_eq_zero, t_0b06_c22, yes_lt hf (show 64 < 2 ^ 256 by decide), not_not]
  by_cases c2 : first < 64
  · steps_in [c2, z1, yes_eq_zero, fn 4 t_0347_c4, t_0347_c4, t_0af0_c4, StepVMRoot.word_sub (show first ≤ 64 by omega) (by decide), not_not,
      gt_zero (a := 64 - first) (b := 64) (by omega) (by omega), show 64 - first ≤ 64 by omega, t_0afe_c4, B.cells, fn 5 t_034e_c5, yes_gt hc (show 64 - first < 2 ^ 256 by omega), t_034e_c5]
    have B1 : Began (M.extend 160 32) at' len cells setup := B.same Same.extend
    have h1 : Same m (M.extend 160 32) 0 128 := h0.trans Same.extend
    generalize M.extend 160 32 = M1 at *
    by_cases c3 : 64 - first < cells
    · steps_in [c3, t_09fd_c13, fn 13 t_09fd_c13]
      exact no (fun h => by omega) _
    steps_in [c3, t_0353_c5, B1.cells, start_enter, not_true_eq_false, not_false_eq_true, ite_true, ite_false, t_035d_c5, wordAt_below,
      fits (x := cells) (k := 245) (by omega) (by omega), t_0371_c5]
    rw [show Nat.toU256 cells <<< 11 = (2048 * cells).toU256 from (word_shl (a := cells) (k := 11) (by omega)).trans (congrArg _ (by omega)), sum_enter (by omega)]
    steps_in [t_0380_c5, wordAt_below, B1.len]
    generalize hM : Memory.extend _ 128 32 = M2
    have B2 : Began M2 at' len cells setup := by subst hM; exact B1.same (by unwritten)
    have h2 : Same m M2 0 128 := by subst hM; exact h1.trans (by unwritten)
    clear hM
    have key := word_sub_eq_zero (a := len) (b := 128 * (cells + 1) + 2048 * cells) (by omega) (by omega)
    by_cases c4 : len = 128 * (cells + 1) + 2048 * cells
    · rw [ite_eq_left (key.2 (by omega))]
      steps_in [t_0389_c5, B2.len, gt_zero (a := 128) (b := len) (by omega) (by omega)]
      rw [ite_eq_left (by omega)]
      exact yes (by omega) (by omega) (by omega) _ (h2.trans Same.extend) (B2.same Same.extend)
    · rw [ite_eq_right (fun h => c4 (by have := key.1 h; omega))]
      steps_in [fn 13 t_09fd_c13, t_09fd_c13]
      exact no (fun h => by omega) _
  · steps_in [c2, z1, yes_eq_zero, fn 4 t_0347_c4, t_0347_c4, t_034e_c5, t_09fd_c13, fn 13 t_09fd_c13, not_not]
    exact no (fun h => by omega) _

theorem size_ok {a n k : ℕ} (h1 : a + k ≤ n) (h2 : n < 2 ^ 64) : (Nat.toU256 n).ltCheck (Nat.toU256 (a + k)) = 0 := by
  rw [lt_zero (by omega) (by omega)]; exact h1

/-- The first byte with a mark. -/
theorem marked {w c : U256} {n : ℕ} (hc : c.toNat >>> 248 = n) (hn : n < 256) :
    lowByte (UInt8.toU256 (((w.and (Nat.toU256 255 <<< 248)).or c).toBytes.getD 0 0)) = w.toBytes.getD 0 0 ||| UInt8.ofNat n := by
  have h1 := word_top w
  have h2 := word_top ((w.and (Nat.toU256 255 <<< 248)).or c)
  have h3 : (Nat.toU256 255 <<< 248).toNat >>> 248 = 255 := by decide +kernel
  rw [U256.toNat_or, U256.toNat_and, Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib, h3, hc, h1] at h2
  have h4 (b : UInt8) : lowByte b.toU256 = b := by
    revert b; decide +kernel
  rw [h4]
  refine UInt8.toNat_inj.1 ?_
  rw [← h2, UInt8.toNat_or, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
  congr 1
  exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt (UInt8.toNat_lt _))

/-- A first byte written over another. -/
theorem laid_first {a : ℕ} {xs : Bytes} {b : UInt8} (h : Laid m a xs) (hx : 0 < xs.length) : Laid (m.write a [b]) a (b :: xs.tail) := by
  intro i hi
  obtain _ | ⟨x, xs⟩ := xs
  · exact absurd hx (Nat.lt_irrefl 0)
  rcases i with _ | i
  · exact laid_write 0 Nat.one_pos
  · exact (Same.write (m := m) (a := a + (i + 1)) (n := 1) (xs := [b]) (.inr (by simp)) _ (Nat.le_refl _) (by omega)).trans (h (i + 1) hi)

theorem eq_check_self {w : U256} : w.eqCheck w = 1 := ite_eq_left rfl

/-- The byte that marks the point, written over the first one. -/
theorem marked_ends {x1 x2 content ret : U256} {big : Prop} [Decidable big] (f1 : m.wordAt 384 = Nat.toU256 48) (f2 : Laid m 416 (commitmentX o))
    (hX : (commitmentX o).length = 48)
    (h : ∀ M, Same m M 0 416 → Laid M 416 (((commitmentX o).headD 0 ||| if big then 0xa0 else 0x80) :: (commitmentX o).tail) →
      Ends (prog im) ctx t_03fb_c7 ⟨Nat.toU256 384 :: Nat.toU256 416 :: Nat.toU256 0 :: Nat.toU256 32 :: content :: Nat.toU256 96 :: first.toU256 :: ret :: s, M⟩ Q) :
    Ends (prog im) ctx t_0a3d_c14 ⟨x1 :: x2 :: StepVMRoot.yes big :: Nat.toU256 416 :: Nat.toU256 384 :: content :: Nat.toU256 96 :: first.toU256 :: ret :: s, m⟩ Q := by
  steps_in [t_0a3d_c14, f1, t_0a45_c14, t_0a4a_c15, t_0a52_c15, t_0a65_c15, t_0a70_c14, fn 15 t_0a4a_c15, z1]
  have e0 : (m.wordAt 416).toBytes.getD 0 0 = (commitmentX o).headD 0 := by
    rw [Memory.wordAt, Bytes.toBytes_toU256 _ (Memory.read_length ..), Memory.read_eq_map]
    exact (f2 0 (by omega)).trans (by cases commitmentX o <;> rfl)
  have key {n : ℕ} {c : U256} (hc : c.toNat >>> 248 = n) (hn : n < 256) (hb : UInt8.ofNat n = if big then 0xa0 else 0x80) :
      Enter (prog im) ctx 7 ⟨Nat.toU256 384 :: Nat.toU256 416 :: Nat.toU256 0 :: Nat.toU256 32 :: content :: Nat.toU256 96 :: first.toU256 :: ret :: s,
        (((m.extend 384 32).extend 416 32).extend 384 32).write 416 [lowByte (UInt8.toU256 ((((m.wordAt 416).and (Nat.toU256 255 <<< 248)).or c).toBytes.getD 0 0))]⟩ Q := by
    rw [fn 7 t_03fb_c7, marked hc hn, e0, hb]
    refine h _ (by unwritten) (laid_first (by still_laid; exact f2) (by omega))
  by_cases hb : big
  · rw [ite_eq_left (yes_eq_zero.2 (not_not.2 hb))]
    exact key (n := 0xa0) (by decide +kernel) (by decide) (by rw [ite_eq_left hb]; rfl)
  · rw [ite_eq_right (fun h => yes_eq_zero.1 h hb)]
    exact key (n := 0x80) (by decide +kernel) (by decide) (by rw [ite_eq_right hb]; rfl)

/-- The point at infinity has a mark of its own. -/
theorem infinite_ends {x1 x2 content ret : U256} (f1 : m.wordAt 384 = Nat.toU256 48) (f2 : Laid m 416 (List.replicate 48 0))
    (h : ∀ M, Same m M 0 416 → Laid M 416 (0xc0 :: List.replicate 47 0) →
      Ends (prog im) ctx t_03fb_c7 ⟨Nat.toU256 384 :: Nat.toU256 416 :: Nat.toU256 0 :: Nat.toU256 32 :: content :: Nat.toU256 96 :: first.toU256 :: ret :: s, M⟩ Q) :
    Ends (prog im) ctx t_03e8_c6 ⟨x1 :: x2 :: Nat.toU256 416 :: Nat.toU256 384 :: content :: Nat.toU256 96 :: first.toU256 :: ret :: s, m⟩ Q := by
  steps_in [t_03e8_c6, f1, t_03f2_c6]
  exact h _ (by unwritten) (laid_first (xs := List.replicate 48 0) (by still_laid; exact f2) (by decide))

/-- A point's mark tells the larger of the two roots. -/
theorem finite_ends {content ret : U256} (f1 : m.wordAt 384 = Nat.toU256 48) (f2 : Laid m 416 (commitmentX o)) (hX : (commitmentX o).length = 48)
    (h : ∀ M, Same m M 0 416 → Laid M 416 (((commitmentX o).headD 0 ||| if fieldModulus < 2 * commitmentY o then 0xa0 else 0x80) :: (commitmentX o).tail) →
      Ends (prog im) ctx t_03fb_c7 ⟨Nat.toU256 384 :: Nat.toU256 416 :: Nat.toU256 0 :: Nat.toU256 32 :: content :: Nat.toU256 96 :: first.toU256 :: ret :: s, M⟩ Q) :
    Ends (prog im) ctx t_0a22_c6 ⟨wordIn o 96 :: wordIn o 64 :: Nat.toU256 416 :: Nat.toU256 384 :: content :: Nat.toU256 96 :: first.toU256 :: ret :: s, m⟩ Q := by
  have go {x1 x2 : U256} {big : Prop} [Decidable big] (hb : big ↔ fieldModulus < 2 * commitmentY o) :
      Ends (prog im) ctx t_0a3d_c14 ⟨x1 :: x2 :: StepVMRoot.yes big :: Nat.toU256 416 :: Nat.toU256 384 :: content :: Nat.toU256 96 :: first.toU256 :: ret :: s, m⟩ Q :=
    marked_ends f1 f2 hX fun M' g1 g2 => h M' g1 (by simpa only [hb] using g2)
  steps_in [t_0a22_c6]
  have hy : commitmentY o = (wordIn o 64).toNat * 2 ^ 256 + (wordIn o 96).toNat := rfl
  have w1 : wordIn o 64 = Nat.toU256 (wordIn o 64).toNat := eq_word rfl
  have w2 : wordIn o 96 = Nat.toU256 (wordIn o 96).toNat := eq_word rfl
  have b1 := U256.toNat_lt (wordIn o 64)
  have b2 := U256.toNat_lt (wordIn o 96)
  generalize (wordIn o 64).toNat = y1 at *
  generalize (wordIn o 96).toNat = y2 at *
  rw [w1, w2, yes_gt b1 (by decide), z1]
  unfold fieldModulus at go
  by_cases c1 : 17282741772707453034394598013407712875 < y1
  · rw [ite_eq_left (yes_eq_zero.2 (not_not.2 c1))]
    exact go (by omega)
  rw [ite_eq_right (fun h => yes_eq_zero.1 h c1)]
  steps_in [t_0a7a_c6, yes_eq (a := 17282741772707453034394598013407712875) (b := y1) (by decide) b1, yes_eq_zero]
  by_cases c2 : 17282741772707453034394598013407712875 = y1
  · steps_in [c2, t_0a9c_c6, not_true_eq_false, ite_false, fn 16 t_0a94_c16, t_0a94_c16, fn 14 t_0a3d_c14, yes_gt b2 (show 80617075055843030690312053732876818007934237714091801549733396136033114903893 < 2 ^ 256 by decide)]
    exact go (by omega)
  · steps_in [c2, t_0a94_c16, not_false_eq_true, ite_true, fn 14 t_0a3d_c14]
    exact go (iff_of_false id (by omega))

/-- Two words are zero. -/
theorem both_zero {a b : U256} {p : Prop} [Decidable p] (h : p ↔ a.toNat = 0 ∧ b.toNat = 0) : (a.or b).eqCheck 0 = StepVMRoot.yes p := by
  have h0 : a.or b = 0 ↔ p := by
    rw [h, ← Nat.or_eq_zero_iff, ← U256.toNat_or]
    exact ⟨fun h => h ▸ rfl, fun h => eq_word h⟩
  by_cases hp : p
  · simp only [h0.2 hp, StepVMRoot.yes, hp, ite_true]; decide +kernel
  · simp only [StepVMRoot.yes, hp, ite_false]; exact ite_eq_right fun h => hp (h0.1 h)

/-- **The commitment**, as it is hashed. -/
theorem commitment_ends {content ret : U256} (B : Began m at' len cells setup) (hf : m.wordAt 64 = Nat.toU256 384) (ho : o = ctx.calldata.sliceD at' len 0)
    (hl : 128 ≤ len) (hd : at' + len ≤ ctx.calldata.length) (hs : ctx.calldata.length < 2 ^ 64) 
    (hK : keccakBytes (commitmentX o) = keccakBytes (List.replicate 48 0) → commitmentX o = List.replicate 48 0)
    (h : ∀ M f', 480 ≤ f' → f' ≤ 576 → M.wordAt 64 = Nat.toU256 f' → M.wordAt 384 = Nat.toU256 48 → Laid M 416 (compressed o) → Same m M 96 288 →
      Ends (prog im) ctx t_03fb_c7 ⟨Nat.toU256 384 :: Nat.toU256 416 :: Nat.toU256 0 :: Nat.toU256 32 :: content :: Nat.toU256 96 :: first.toU256 :: ret :: s, M⟩ Q) :
    Ends (prog im) ctx t_0393_c5 ⟨content :: first.toU256 :: ret :: s, m⟩ Q := by
  steps_in [t_0393_c5, B.at', hf, wordAt_below, room_enter, t_03b8_c5, t_03c8_c5]
  rw [ite_eq_left (size_ok (by omega) hs)]
  have e1 : Bytes.toU256 (ctx.calldata.sliceD (at' + 64) 32 0) = wordIn o 64 := by rw [wordIn, ho, slice_in (by omega)]
  have e2 : Bytes.toU256 (ctx.calldata.sliceD (at' + 96) 32 0) = wordIn o 96 := by rw [wordIn, ho, slice_in (by omega)]
  have e3 : ctx.calldata.sliceD (at' + 16) 48 0 = commitmentX o := by rw [commitmentX, ho, slice_in (by omega)]
  have hX : (commitmentX o).length = 48 := by rw [commitmentX, sliceD_eq_map, List.length_map, List.length_range]
  rw [e1, e2, e3]
  generalize hM : Memory.write _ 464 _ = M
  have f1 : M.wordAt 64 = Nat.toU256 480 := by subst hM; simp (disch := omega) only [ wordAt_same, wordAt_extend, word_before]
  have f2 : M.wordAt 384 = Nat.toU256 48 := by subst hM; simp (disch := omega) only [ wordAt_same, wordAt_extend, word_before]
  have f3 : Laid M 416 (commitmentX o) := by subst hM; still_laid
  have f4 : Same m M 96 288 := by subst hM; unwritten
  clear hM
  have hz : ((wordIn o 64).or (wordIn o 96)).eqCheck 0 = StepVMRoot.yes (commitmentY o = 0) := by
    refine both_zero ?_
    rw [commitmentY]; omega
  rw [hz]
  by_cases y : commitmentY o = 0
  · have r1 := laid_read f3
    rw [hX] at r1
    have r2 : ctx.calldata.sliceD ctx.calldata.length 64 0 = List.replicate 48 0 ++ List.replicate 16 0 := by
      rw [sliceD_eq_map]
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.replicate_append_replicate, List.getElem_replicate]
      rw [List.getElem_map, List.getElem_range, List.getD_eq_default _ _ (by omega)]
    have r3 {N : Memory} : ((N.write 512 (List.replicate 48 0 ++ List.replicate 16 0)).read 512 48).1 = List.replicate 48 0 := by
      refine laid_read (xs := List.replicate 48 0) fun i hi => ?_
      rw [laid_write i (by simp only [List.length_append, List.length_replicate] at *; omega), List.getD_append _ _ _ _ hi]
    steps_in [y, yes_eq_zero, not_true_eq_false, t_0ac6_c5, f1, f2, room_enter, t_0ad9_c5, r2, read_extend, word_before, r3, r1]
    generalize hN : Memory.extend _ 512 _ = N
    have g1 : N.wordAt 64 = Nat.toU256 576 := by subst hN; simp (disch := omega) only [wordAt_same, wordAt_extend, word_before]
    have g2 : Same M N 96 384 := by subst hN; unwritten
    have g3 : Laid N 416 (commitmentX o) := f3.same (g2.part (by decide) (by omega))
    have g4 : N.wordAt 384 = Nat.toU256 48 := (g2.wordAt (by decide) (by decide)).trans f2
    clear hN
    rw [fn 6 t_03e2_c6]
    by_cases c : commitmentX o = List.replicate 48 0
    · have hc : compressed o = 0xc0 :: List.replicate 47 0 := by
        simp only [compressed, flags, y, c, and_self, ite_true]; decide +kernel
      rw [c, eq_check_self]
      steps_in [t_03e2_c6, not_zero, ite_true]
      exact infinite_ends g4 (c ▸ g3) fun M' e1 e2 => h M' 576 (by decide) (by decide) ((e1.wordAt (by decide) (by decide)).trans g1) ((e1.wordAt (by decide) (by decide)).trans g4)
        (hc ▸ e2) ((f4.trans (g2.part (by decide) (by decide))).trans (e1.part (by decide) (by decide)))
    · have hc : compressed o = ((commitmentX o).headD 0 ||| if fieldModulus < 2 * commitmentY o then 0xa0 else 0x80) :: (commitmentX o).tail := by
        simp only [compressed, flags, c, and_false, ite_false]
      rw [show (keccakBytes (List.replicate 48 0)).eqCheck (keccakBytes (commitmentX o)) = 0 from ite_eq_right fun e => c (hK e.symm)]
      steps_in [t_03e2_c6, is_zero, one, ite_false]
      exact finite_ends g4 g3 hX fun M' e1 e2 => h M' 576 (by decide) (by decide) ((e1.wordAt (by decide) (by decide)).trans g1) ((e1.wordAt (by decide) (by decide)).trans g4)
        (hc ▸ e2) ((f4.trans (g2.part (by decide) (by decide))).trans (e1.part (by decide) (by decide)))
  · have hc : compressed o = ((commitmentX o).headD 0 ||| if fieldModulus < 2 * commitmentY o then 0xa0 else 0x80) :: (commitmentX o).tail := by
      simp only [compressed, flags, y, false_and, ite_false]
    steps_in [y, yes_eq_zero, not_false_eq_true, not_true_eq_false, t_03e2_c6, z1, ite_false]
    exact finite_ends f2 f3 hX fun M' g1 g2 => h M' 480 (by decide) (by decide) ((g1.wordAt (by decide) (by decide)).trans f1) ((g1.wordAt (by decide) (by decide)).trans f2) (hc ▸ g2) (f4.trans (g1.part (by decide) (by decide)))

end Knomosis.Blob
