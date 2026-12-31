-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Cell
import Knomosis.StepLaws.Enacting

/-!
Knomosis.Blob.Pairing: `CellOpening.pairingHolds`, with the three questions it asks (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {s : List U256} {m M : Memory} {rd : Bytes} {f : ℕ}

/-- A `bytes` in memory. -/
structure Value (m : Memory) (p : ℕ) (xs : Bytes) : Prop where
  /-- Its length. -/
  size : m.wordAt p = xs.length.toU256
  /-- Its bytes. -/
  laid : Laid m (p + 32) xs

theorem Value.same {p : ℕ} {xs : Bytes} (h : Value m p xs) (hs : Same m M p (32 + xs.length)) : Value M p xs :=
  ⟨(hs.wordAt (Nat.le_refl _) (by omega)).trans h.size, h.laid.same fun j h1 h2 => hs j (by omega) (by omega)⟩

/-- **An array's size**, in whole words. -/
theorem round_enter {n : ℕ} {ret : U256} (hn : n < 2 ^ 60) :
    Enter (prog im) ctx 45 ⟨n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨((n + 31) / 32 * 32 + 32).toU256 :: s, m⟩) := by
  have h1 : (Nat.toU256 n).gtCheck (Nat.toU256 18446744073709551615) = 0 := by
    rw [yes_gt (by omega) (by omega)]; exact congrArg Nat.toU256 (ite_eq_right (by omega))
  have h2 : Nat.toU256 32 + (~~~ Nat.toU256 31).and (Nat.toU256 31 + Nat.toU256 n) = ((n + 31) / 32 * 32 + 32).toU256 := by
    refine eq_word ?_
    rw [Nat.toU256_add_toU256, Nat.add_comm 31 n, show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add, U256.toNat_and,
      toNat_word (by omega), toNat_word (by omega), toNat_word (by omega), and_block (by omega) (by omega), Nat.lowBits_eq]
    omega
  steps [code 45, h1, h2, ite_true]

/-- It is a size, or no size at all. -/
theorem round_any {w ret : U256} (no : ∀ z, Q (.reverted z)) (h : ∀ z, Q (.returned ⟨z :: s, m⟩)) :
    Enter (prog im) ctx 45 ⟨w :: ret :: s, m⟩ Q := by
  steps [code 45]
  split
  · exact h _
  · exact no _

theorem no_overflow {p f' : ℕ} (hp : p < 2 ^ 256) (hf : f' < 2 ^ 256)
    (h : ((Nat.toU256 f').gtCheck (Nat.toU256 18446744073709551615)).or ((Nat.toU256 f').ltCheck (Nat.toU256 p)) = 0) : p ≤ f' ∧ f' < 2 ^ 64 := by
  rw [yes_gt hf (by decide), yes_lt hf hp, yes_or, yes_eq_zero] at h
  omega

/-- So is room. -/
theorem room_any {p : ℕ} {w ret : U256} (hp : p < 2 ^ 256) (no : ∀ z, Q (.reverted z))
    (h : ∀ f', p ≤ f' → f' < 2 ^ 64 → Q (.returned ⟨s, m.write 64 f'.toU256.toBytes⟩)) :
    Enter (prog im) ctx 24 ⟨p.toU256 :: w :: ret :: s, m⟩ Q := by
  steps [code 24]
  split
  · next h0 =>
    revert h0
    generalize Nat.toU256 p + (w + Nat.toU256 31).and (~~~ Nat.toU256 31) = z
    obtain ⟨f', hf, rfl⟩ : ∃ f' < 2 ^ 256, z = Nat.toU256 f' := ⟨z.toNat, U256.toNat_lt z, eq_word rfl⟩
    exact fun h0 => h f' (no_overflow hp hf h0).1 (no_overflow hp hf h0).2
  · exact no _

/-- **A call's answer**, taken into memory. -/
theorem answer_enter {ret : U256} (hf : m.wordAt 64 = f.toU256) (hz : m.wordAt 96 = 0) (h0 : 128 ≤ f) (hf' : f < 2 ^ 62) (hn : rd.length < 2 ^ 40)
    (h : ∀ M p f', Same m M 96 (f - 96) → M.wordAt 64 = f'.toU256 → f ≤ f' → f' < f + 2 ^ 41 → Value M p rd →
      p = 96 ∧ rd = [] ∨ f ≤ p ∧ p + 32 + rd.length ≤ f' → 96 ≤ p → Q (.returned ⟨p.toU256 :: s, M⟩)) :
    Enter (prog im) (ctx.after rd) 44 ⟨ret :: s, m⟩ Q := by
  rw [fn 44 t_0b43_c44]
  steps_in [t_0b43_c44, ends_returndatasize]
  by_cases h1 : rd = []
  · subst h1
    rw [ite_eq_right (by decide)]
    steps_in [t_0b6d_c44]
    exact h m 96 f .refl hf Nat.le.refl (by omega) ⟨hz, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (.inl ⟨rfl, rfl⟩) Nat.le.refl
  · have h2 : rd.length ≠ 0 := fun h => h1 (List.eq_nil_of_length_eq_zero h)
    rw [ite_eq_left (by rw [U256.eqCheck_eq_zero_iff]; exact fun h => h2 ((word_inj (by omega) (by decide)).1 h))]
    steps_in [t_0b4a_c44, ends_returndatasize, round_enter, t_0b54_c44, hf, room_enter, t_0b62_c44, ends_returndatasize]
    rw [ends_copy (toNat_word (by omega)), toNat_word (by omega)]
    steps_in []
    refine h _ f (f + ((rd.length + 31) / 32 * 32 + 32)) ?_ ?_ (by omega) (by omega) ⟨?_, ?_⟩ (.inr ⟨Nat.le.refl, by omega⟩) (by omega)
    · unwritten
    · rw [wordAt_below (by omega), wordAt_other (by omega), wordAt_same rfl]
    · rw [wordAt_below (by omega), wordAt_same rfl]
    · exact laid_write

/-- What it leaves, whatever it is. -/
theorem any_enter {ret : U256} (hf : m.wordAt 64 = f.toU256) (h0 : 128 ≤ f) (hf' : f < 2 ^ 64)
    (no : ∀ z, Q (.reverted z))
    (h : ∀ M p f', Same m M 96 (f - 96) → M.wordAt 64 = f'.toU256 → f ≤ f' → f' < 2 ^ 64 → Q (.returned ⟨p :: s, M⟩)) :
    Enter (prog im) (ctx.after rd) 44 ⟨ret :: s, m⟩ Q := by
  steps [code 44]
  split
  · refine round_any (fun z => by simpa only [evm_step] using no z) fun z => ?_
    steps [hf]
    refine room_any (by omega) (fun z => by simpa only [evm_step] using no z) fun f' h1 h2 => ?_
    have hl : (Nat.toU256 rd.length).toNat ≤ rd.length := by rw [U256.toNat_toU256]; exact Nat.mod_le ..
    steps []
    rw [ends_returndatacopy (by rw [toNat_word (by decide)]; omega)]
    simp (disch := omega) only [Nat.toU256_add_toU256, toNat_word, evm_step]
    refine h _ _ f' ?_ ?_ h1 h2
    · unwritten
    · rw [wordAt_below (by omega), wordAt_other (by omega), wordAt_same rfl]
  · exact h _ _ f .refl hf Nat.le.refl hf'

/-- The same bytes everywhere. -/
def Like (m M : Memory) : Prop := ∀ j, M.byteAt j = m.byteAt j

theorem Like.same {a n : ℕ} (h : Like m M) : Same m M a n := fun j _ _ => h j

theorem Like.wordAt {a : ℕ} (h : Like m M) : M.wordAt a = m.wordAt a := (h.same (n := 32)).wordAt (Nat.le_refl _) (Nat.le_refl _)

/-- A call that writes no answer to memory leaves it. -/
theorem like_asked {xs : List (ℕ × ℕ)} {a : ℕ} {out : Bytes} : Like m ((m.extends xs).write a (out.take (Nat.toU256 0).toNat)) := fun j => by
  rw [show (Nat.toU256 0).toNat = 0 from rfl, List.take_zero]; exact Memory.byteAt_extends ..

variable {answers : U256 → Bytes → Option Bytes → Prop} {pre : Precompiles} {left right : Bytes} {L R : ℕ} {Q0 Q1 Q2 Q3 : Res → Prop}

/-- What `pairingHolds` works on. -/
structure Sums (m : Memory) (f L R : ℕ) (xs ys : Bytes) : Prop where
  /-- The free pointer. -/
  free : m.wordAt 64 = f.toU256
  /-- The empty value. -/
  zero : m.wordAt 96 = 0
  /-- There is room. -/
  high : f < 2 ^ 60
  /-- The first sum's terms. -/
  left : Value m L xs
  /-- The second's. -/
  right : Value m R ys
  /-- Past the fixed words. -/
  leftLow : 384 ≤ L
  /-- Below the free pointer. -/
  leftHigh : L + 32 + xs.length ≤ f
  /-- So is the second. -/
  rightLow : 384 ≤ R
  /-- At both ends. -/
  rightHigh : R + 32 + ys.length ≤ f

theorem is_zero : (0 : U256).eqCheck 0 = 1 := by decide +kernel
theorem one : ¬ (1 : U256) = 0 := by decide +kernel
theorem not_zero : (1 : U256).eqCheck 0 = 0 := by decide +kernel

/-- A failed call makes the answer no. -/
theorem failed_ends {p1 p2 o1 o2 ret : U256} (h : o1 = 0 ∧ o2 = 0 ∨ o1 = 0 ∧ o2 = 1 ∨ o1 = 1 ∧ o2 = 0)
    (hQ : Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) : Ends (prog im) ctx t_0b9c_c28 ⟨p2 :: o2 :: o1 :: p1 :: ret :: s, m⟩ Q := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    steps_in [t_0b9c_c28, t_0ba6_c17, t_0e77_c28, fn 17 t_0ba6_c17, is_zero, not_zero, t_0bae_c18, t_0bb5_c19, t_09fd_c13, fn 13 t_09fd_c13] <;>
    exact hQ

/-- Both calls answered: the answers' lengths decide. -/
theorem answered_ends {p1 p2 : ℕ} {l r : Bytes} {ret : U256} (h1 : Value m p1 l) (h2 : Value m p2 r) (hp1 : p1 < 2 ^ 62) (hp2 : p2 < 2 ^ 62)
    (hl : l.length < 2 ^ 40) (hr : r.length < 2 ^ 40)
    (no : ¬ (l.length = 128 ∧ r.length = 128) → ∀ M, Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes : l.length = 128 → r.length = 128 → ∀ M, Like m M → Ends (prog im) ctx t_0bba_c19 ⟨p2.toU256 :: p1.toU256 :: ret :: s, M⟩ Q) :
    Ends (prog im) ctx t_0b9c_c28 ⟨p2.toU256 :: 1 :: 1 :: p1.toU256 :: ret :: s, m⟩ Q := by
  have s2 : (m.extend p1 32).wordAt p2 = r.length.toU256 := h2.size
  have zeroed : ∀ {p : Prop} [Decidable p], (StepVMRoot.yes p).eqCheck 0 = StepVMRoot.yes ¬ p := yes_not
  steps_in [t_0b9c_c28, t_0ba6_c17, is_zero, not_zero, t_0e6b_c17, h1.size, fn 18 t_0bae_c18, t_0bae_c18, one, yes_eq, zeroed, yes_eq_zero, t_0e5f_c18,
    s2, fn 19 t_0bb5_c19, t_0bb5_c19, t_09fd_c13, fn 13 t_09fd_c13, t_0e77_c28, fn 17 t_0ba6_c17]
  by_cases c1 : l.length = 128
  · by_cases c2 : r.length = 128
    · simp only [c1, c2, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
      exact yes c1 c2 _ fun j => rfl
    · simp only [c1, c2, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
      exact no (fun h => c2 h.2) _
  · simp only [c1, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
    exact no (fun h => c1 h.1) _

/-- Words one after the other. -/
theorem laid_words {a : ℕ} {ns : List ℕ} (h : ∀ i < ns.length, m.wordAt (a + 32 * i) = Nat.toU256 (ns.getD i 0)) :
    Laid m a (ns.flatMap fun n => (Nat.toU256 n).toBytes) := by
  induction ns generalizing a with
  | nil => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | cons n ns ih =>
    rw [List.flatMap_cons]
    refine Laid.append (b := a + 32) (fun i hi => ?_) (ih fun i hi => ?_) (by rw [U256.length_toBytes])
    · rw [U256.length_toBytes] at hi
      have h0 : (m.read a 32).1 = (Nat.toU256 n).toBytes :=
        (Bytes.toBytes_toU256 _ (Memory.read_length ..)).symm.trans (congrArg U256.toBytes (h 0 (Nat.succ_pos _)))
      rw [← h0, Memory.read_eq_map, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    · exact (congrArg _ (by omega)).trans (h (i + 1) (by simpa using hi))

/-- The words just written are there. -/
macro "rows" : tactic =>
  `(tactic| (intro i hi
             rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
               first
               | (simp (disch := omega) only [wordAt_same, wordAt_other]; rfl)
               | exact absurd hi (by simp)))

theorem negG2_length : negG2.length = 256 := by decide +kernel
theorem tau64G2_length : tau64G2.length = 256 := by decide +kernel

/-- The input of the pairing check, and the question. -/
theorem pairs_ends {p1 p2 : ℕ} {l r : Bytes} {ret : U256} (hf : m.wordAt 64 = f.toU256) (h1 : Value m p1 l) (h2 : Value m p2 r) (h3 : f < 2 ^ 62)
    (hl : l.length = 128) (hr : r.length = 128) (h4 : 96 ≤ p1) (h5 : p1 + 160 ≤ f) (h6 : 96 ≤ p2) (h7 : p2 + 160 ≤ f)
    (h : ∀ M, M.wordAt 64 = (f + 1376).toU256 → M.wordAt 96 = m.wordAt 96 → M.wordAt (f + 576) = Nat.toU256 768 →
      Laid M (f + 608) (l ++ negG2 ++ r ++ tau64G2) → Ends (prog im) ctx t_0e1d_c19 ⟨(f + 576).toU256 :: (f + 608).toU256 :: Nat.toU256 0 :: Nat.toU256 0 :: ret :: s, M⟩ Q) :
    Ends (prog im) ctx t_0bba_c19 ⟨p2.toU256 :: p1.toU256 :: ret :: s, m⟩ Q := by
  steps_in [t_0bba_c19, hf, room_enter, t_0bd2_c19]
  generalize hM : Memory.write _ _ (Nat.toU256 0x993923066dddaf1040bc3ff59f825c78df74f2d75467e25e0f55f8a00fa030ed).toBytes = m1
  have a1 : m1.wordAt 64 = (f + 288).toU256 := by
    subst hM; simp (disch := omega) only [wordAt_other, wordAt_same]
  have g1 : Same m m1 96 (f - 96) := by subst hM; unwritten
  have n1 : Laid m1 (f + 32) negG2 := by
    subst hM
    exact laid_words (by rows)
  have k1 : m1.wordAt f = (Nat.toU256 256) := by
    subst hM; simp (disch := omega) only [wordAt_other, wordAt_same]
  clear hM
  have v1 := h1.same (g1.part (by omega) (by omega))
  have v2 := h2.same (g1.part (by omega) (by omega))
  have s1 := v1.size.trans (congrArg _ hl)
  have s2 := v2.size.trans (congrArg _ hr)
  have low {w : U256} {a : ℕ} {xs : Bytes} (h : Laid m1 a xs) (ha : 96 ≤ a) :
      (((m1.extend 64 32).write 64 w.toBytes).read a xs.length).1 = xs := laid_read (by
    rw [laid_word (by omega), laid_extend]; exact h)
  have r1 {w : U256} := hl ▸ low (w := w) v1.laid (by omega)
  have r2 {w : U256} := hr ▸ low (w := w) v2.laid (by omega)
  have r3 {w : U256} := negG2_length ▸ low (w := w) n1 (by omega)
  have r4 (N : Memory) (h : Laid N (f + 288 + 32) tau64G2) : (N.read (f + 288 + 32) 256).1 = tau64G2 := by
    have := laid_read h
    rwa [tau64G2_length] at this
  steps_in [a1, room_enter, t_0cd7_c19, s1, s2, k1, word_before, StepLaws.read_below, read_extend, r1, r2, r3]
  rw [r4 _ (laid_words (by rows)), StepVMRoot.word_sub (by omega) (by omega),
    show f + 288 + 288 + 128 + 256 + 32 + 128 + 256 - (f + 288 + 288) = 800 by omega, room_enter (n := 800) (by decide) (by omega)]
  steps_in []
  generalize hM : Memory.write _ 64 _ = m2
  refine h _ ?_ ?_ ?_ ?_
  all_goals subst hM
  · exact (wordAt_same rfl).trans (congrArg _ (by omega))
  · refine Eq.trans ?_ (g1.wordAt (Nat.le_refl _) (by omega))
    simp (disch := omega) only [wordAt_other, wordAt_extend, word_before]
  · simp (disch := omega) only [wordAt_other, wordAt_same]
    decide +kernel
  · have n2 := negG2_length
    have n3 := tau64G2_length
    refine Laid.append (b := f + 288 + 288 + 128 + 256 + 32 + 128) (Laid.append (b := f + 288 + 288 + 128 + 256 + 32)
      (Laid.append (b := f + 288 + 288 + 128 + 32) ?_ ?_ ?_) ?_ ?_) ?_ ?_
    · rw [show f + 608 = f + 288 + 288 + 32 by omega]; still_laid
    · still_laid
    · omega
    · still_laid
    · rw [List.length_append]; omega
    · still_laid
    · rw [List.length_append, List.length_append]; omega

/-- What the pairing precompile said. -/
theorem said_ends {p : ℕ} {o : Bytes} {ret : U256} (hv : Value m p o) (hp : p < 2 ^ 62) (hl : o.length < 2 ^ 40)
    (no : o ≠ (Nat.toU256 1).toBytes → ∀ M, Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes : o = (Nat.toU256 1).toBytes → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Ends (prog im) ctx t_0e2b_c19 ⟨p.toU256 :: 1 :: ret :: s, m⟩ Q := by
  steps_in [t_0e2b_c19, one, t_0e53_c19, hv.size, yes_eq, fn 20 t_0e31_c20, t_0e31_c20, yes_eq_zero]
  by_cases h : 32 = o.length
  · have h1 : m.wordAt (32 + p) = Bytes.toU256 o := by
      have := laid_read hv.laid
      rw [← h] at this
      rw [Nat.add_comm, Memory.wordAt, this]
    rw [ite_eq_right (by rw [not_not]; exact h)]
    steps_in [t_0e3a_c20, hv.size, ← h, t_0e4a_c20]
    rw [StepVMRoot.word_sub (by omega) (by omega), Nat.add_sub_cancel_left, ite_eq_left (by decide +kernel), h1]
    by_cases he : o = (Nat.toU256 1).toBytes
    · rw [he, U256.toU256_toBytes, show (Nat.toU256 1).eqCheck (Nat.toU256 1) = Nat.toU256 1 by decide +kernel]
      exact yes he _ fun j => rfl
    · rw [show (Nat.toU256 1).eqCheck (Bytes.toU256 o) = Nat.toU256 0 from ite_eq_right fun e => he (by rw [e, Bytes.toBytes_toU256 o h.symm])]
      exact no he _
  · rw [ite_eq_left h]
    steps_in [t_0e37_c20]
    rw [show StepVMRoot.yes (32 = o.length) = Nat.toU256 0 from by simp only [StepVMRoot.yes, h, ite_false]]
    exact no (fun he => h ((congrArg List.length he).trans (U256.length_toBytes _)).symm) _

/-- And when it said nothing. -/
theorem silent_ends {p ret : U256} (hQ : Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) : Ends (prog im) ctx t_0e2b_c19 ⟨p :: 0 :: ret :: s, m⟩ Q := by
  steps_in [t_0e2b_c19, fn 20 t_0e31_c20, t_0e31_c20, t_0e37_c20]
  exact hQ

/-- **The pairing check** says whether the equation holds. -/
theorem pairing_enter {ret : U256}
    (a3 : Asking (prog im) ctx answers Q3 Q2) (a2 : Asking (prog im) ctx answers Q2 Q1) (a1 : Asking (prog im) ctx answers Q1 Q0)
    (n1 : ∀ r, Q0 r → Q1 r) (n2 : ∀ r, Q1 r → Q2 r) (hA : ∀ t, Used t → ∀ i o, answers t i (some o) → pre t i = some o ∧ o.length < 2 ^ 40)
    (S : Sums m f L R left right)
    (good : PairingHolds pre left right → ∀ M f', M.wordAt 64 = Nat.toU256 f' → 384 ≤ f' → f' < 2 ^ 63 → Q0 (.returned ⟨Nat.toU256 1 :: s, M⟩))
    (bad : ¬ PairingHolds pre left right ∨ (∃ t i, answers t i none) → (∀ M, Q0 (.returned ⟨Nat.toU256 0 :: s, M⟩)) ∧ ∀ z, Q0 (.reverted z)) :
    Enter (prog im) ctx 28 ⟨L.toU256 :: R.toU256 :: ret :: s, m⟩ Q3 := by
  have h1 := S.leftLow
  have h2 := S.leftHigh
  have h3 := S.rightLow
  have h4 := S.rightHigh
  have h5 := S.high
  rw [fn 28 t_0b72_c28]
  steps_in [t_0b72_c28, S.left.size]
  have e1 : ∀ m' : Memory, Like m m' → (m'.read (L + 32) left.length).1 = left := fun m' h => laid_read (S.left.laid.same h.same)
  have e2 : ∀ m' : Memory, Like m m' → (m'.read (R + 32) right.length).1 = right := fun m' h => laid_read (S.right.laid.same h.same)
  refine a3 _ _ _ _ _ _ _ _ _ fun _ => ⟨fun lost rd m1 like1 => ?_, fun l hl => ?_⟩
  · have hm1 : Like _ m1 := like1 rfl
    have bad := bad (.inr ⟨_, _, lost⟩)
    steps_in []
    refine any_enter (hm1.wordAt.trans S.free) (by omega) (by omega) (fun z => ?_) fun M1 p1 f1 hM1 hf1 h6 h7 => ?_
    · exact n2 _ (n1 _ (bad.2 z))
    steps_in [t_0b89_c28, (hM1.wordAt (by omega) (by omega)).trans (hm1.wordAt.trans S.right.size)]
    refine a2 _ _ _ _ _ _ _ _ _ fun _ => ⟨fun _ rd2 m2 like2 => ?_, fun r hr => ?_⟩
    · have hm2 : Like _ m2 := like2 rfl
      steps_in []
      refine any_enter (hm2.wordAt.trans hf1) (by omega) (by omega) (fun z => ?_) fun M2 p2 f2 hM2 hf2 h8 h9 => ?_
      · exact n1 _ (bad.2 z)
      exact failed_ends (.inl ⟨rfl, rfl⟩) (n1 _ (bad.1 _))
    · have hm2 := like_asked (m := M1.extend R 32) (xs := [(R + 32, (M1.wordAt R).toNat), (0, 0)]) (a := 0) (out := r)
      steps_in []
      refine any_enter (hm2.wordAt.trans hf1) (by omega) (by omega) (fun z => ?_) fun M2 p2 f2 hM2 hf2 h8 h9 => ?_
      · exact n1 _ (bad.2 z)
      exact failed_ends (.inr (.inl ⟨rfl, rfl⟩)) (n1 _ (bad.1 _))
  · have ⟨hl, hl'⟩ := hA _ (.inr (.inl rfl)) _ _ hl
    have pre1 : pre (Nat.toU256 12) left = some l := by
      rw [← hl, toNat_word (by omega), toNat_word (by omega), e1 _ (fun j => Memory.byteAt_extend ..)]
    have hm1 := like_asked (m := m.extend L 32) (xs := [((Nat.toU256 (L + 32)).toNat, (Nat.toU256 left.length).toNat), ((Nat.toU256 0).toNat, (Nat.toU256 0).toNat)])
      (a := (Nat.toU256 0).toNat) (out := l)
    generalize Memory.write _ _ _ = m1 at hm1
    steps_in []
    refine answer_enter (hm1.wordAt.trans S.free) (hm1.wordAt.trans S.zero) (by omega) (by omega) hl' fun M1 p1 f1 hM1 hf1 h6 h7 v1 h8 h9 => ?_
    steps_in [t_0b89_c28, (hM1.wordAt (by omega) (by omega)).trans (hm1.wordAt.trans S.right.size)]
    refine a2 _ _ _ _ _ _ _ _ _ fun _ => ⟨fun lost rd2 m2 like2 => ?_, fun r hr => ?_⟩
    · have bad := bad (.inr ⟨_, _, lost⟩)
      have hm2 : Like _ m2 := like2 rfl
      steps_in []
      refine any_enter (hm2.wordAt.trans hf1) (by omega) (by omega) (fun z => ?_) fun M2 p2 f2 hM2 hf2 h8 h9 => ?_
      · exact n1 _ (bad.2 z)
      exact failed_ends (.inr (.inr ⟨rfl, rfl⟩)) (n1 _ (bad.1 _))
    · have ⟨hr, hr'⟩ := hA _ (.inr (.inl rfl)) _ _ hr
      have pre2 : pre (Nat.toU256 12) right = some r := by
        rw [← hr, toNat_word (by omega), toNat_word (by omega), read_extend, laid_read (S.right.same ((hm1.same).trans (hM1.part (by omega) (by omega)))).laid]
      have hm2 := like_asked (m := M1.extend R 32) (xs := [((Nat.toU256 (R + 32)).toNat, (Nat.toU256 right.length).toNat), ((Nat.toU256 0).toNat, (Nat.toU256 0).toNat)])
        (a := (Nat.toU256 0).toNat) (out := r)
      generalize Memory.write _ _ _ = m2 at hm2
      steps_in []
      refine answer_enter (hm2.wordAt.trans hf1) (hm2.wordAt.trans ((hM1.wordAt (by omega) (by omega)).trans (hm1.wordAt.trans S.zero))) (by omega) (by omega) hr'
        fun M2 p2 f2 hM2 hf2 h10 h11 v2 h12 h13 => ?_
      have v1' : Value M2 p1 l := by
        have : Same M1 M2 96 (f1 - 96) := fun j a b => (hM2 j a b).trans (hm2 j)
        rcases h8 with ⟨rfl, rfl⟩ | h8
        · exact v1.same fun j a b => this j (by omega) (by rw [List.length_nil] at b; omega)
        · exact v1.same fun j a b => this j (by omega) (by omega)
      refine answered_ends v1' v2 (by omega) (by omega) hl' hr' (fun h M => ?_) fun h h' M3 hM3 => ?_
      · refine n1 _ ((bad (.inl ?_)).1 _)
        rintro ⟨l', r', b1, b2, b3, b4, _⟩
        rw [pre1] at b1; rw [pre2] at b3; cases b1; cases b3
        exact h ⟨b2, b4⟩
      have r1 : f ≤ p1 ∧ p1 + 160 ≤ f1 := by
        rcases h8 with ⟨_, rfl⟩ | h8
        · exact absurd h (by decide)
        · omega
      have r2 : f1 ≤ p2 ∧ p2 + 160 ≤ f2 := by
        rcases h12 with ⟨_, rfl⟩ | h12
        · exact absurd h' (by decide)
        · omega
      have zero2 : M2.wordAt 96 = 0 := (hM2.wordAt (by omega) (by omega)).trans (hm2.wordAt.trans
        ((hM1.wordAt (by omega) (by omega)).trans (hm1.wordAt.trans S.zero)))
      refine pairs_ends ((hM3.wordAt).trans hf2) (v1'.same hM3.same) (v2.same hM3.same) (by omega) h h' h9 (by omega) h13 (by omega) fun M4 k1 k2 k3 k4 => ?_
      steps_in [t_0e1d_c19, k3]
      refine a1 _ _ _ _ _ _ _ _ _ fun _ => ⟨fun lost rd3 m4 like4 => ?_, fun o ho => ?_⟩
      · have bad := bad (.inr ⟨_, _, lost⟩)
        have hm4 : Like _ m4 := like4 rfl
        steps_in []
        refine any_enter (hm4.wordAt.trans k1) (by omega) (by omega) (fun z => bad.2 z) fun M5 p5 f5 _ _ _ _ => ?_
        exact silent_ends (bad.1 _)
      · have ⟨ho, ho'⟩ := hA _ (.inr (.inr rfl)) _ _ ho
        have pre3 : pre (Nat.toU256 15) (l ++ negG2 ++ r ++ tau64G2) = some o := by
          rw [← ho]
          have := laid_read k4
          rw [List.length_append, List.length_append, List.length_append, h, h', negG2_length, tau64G2_length] at this
          rw [toNat_word (by omega), toNat_word (by omega), read_extend, this]
        have hm3 := like_asked (m := M4.extend (f2 + 576) 32) (xs := [((Nat.toU256 (f2 + 608)).toNat, (Nat.toU256 768).toNat), ((Nat.toU256 0).toNat, (Nat.toU256 0).toNat)])
          (a := (Nat.toU256 0).toNat) (out := o)
        generalize Memory.write _ _ _ = m4 at hm3
        steps_in []
        refine answer_enter (hm3.wordAt.trans k1) (hm3.wordAt.trans (k2.trans (hM3.wordAt.trans zero2))) (by omega) (by omega) ho'
          fun M5 p5 f5 _ hf5 h15 h14 v5 _ _ => ?_
        refine said_ends v5 (by omega) ho' (fun hne M => ?_) fun he M hM => ?_
        · refine (bad (.inl ?_)).1 _
          rintro ⟨l', r', b1, _, b3, _, b5⟩
          rw [pre1] at b1; rw [pre2] at b3; cases b1; cases b3
          rw [pre3] at b5
          exact hne (Option.some.inj b5)
        · exact good ⟨l, r, pre1, h, pre2, h', pre3.trans (congrArg _ he)⟩ _ _ (hM.wordAt.trans hf5) (by omega) (by omega)

end Knomosis.Blob
