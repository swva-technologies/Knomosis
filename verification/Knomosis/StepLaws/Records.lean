-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Reads

/-!
Knomosis.StepLaws.Records: the cells' values in memory, read and changed in
place (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-! ### Numbers of a record -/

/-- A number's nine bytes. -/
abbrev num (n : Nat) : List UInt8 := Encodable.encode (T := Nat) n

/-- The number at `o` in a record. -/
abbrev Num (xs : List UInt8) (o n : Nat) : Prop := Tagged xs o 0 8 n

/-- The first byte is the tag. -/
theorem num_eq (n : Nat) : num n = 0 :: natToBytesLE n 8 := rfl

/-- Nine bytes. -/
theorem num_length (n : Nat) : (num n).length = 9 := by rw [num_eq, List.length_cons, natToBytesLE_length]

/-- The low eight bytes of a word. -/
theorem and_mask (x : U256) : x.and (Nat.toU256 1 <<< 64 - Nat.toU256 1) = (x.toNat % 2 ^ 64).toU256 := by
  refine eq_word ?_
  rw [mask64, U256.toNat_and, toNat_word (by omega), Nat.and_two_pow_sub_one_eq_mod]

/-- The low eight bytes of a word. -/
theorem and_mask' (x : U256) : (Nat.toU256 1 <<< 64 - Nat.toU256 1).and x = (x.toNat % 2 ^ 64).toU256 := by
  rw [word_and_comm, and_mask]

/-- A number of a record, as the contract reads it. -/
theorem num_word {xs : List UInt8} {p o n : Nat} (h : Str m p xs) (hn : Num xs o n) :
    (reverse (m.wordAt (p + 33 + o))).toNat % 2 ^ 64 = n := by
  have hl := hn.2.length (by simp)
  rw [List.length_cons, natToBytesLE_length] at hl
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < 64
  · have hi : j / 8 < 8 := by omega
    have e : UInt8.ofNat ((reverse (m.wordAt (p + 33 + o))).toNat >>> (8 * (j / 8))) = UInt8.ofNat (n >>> (8 * (j / 8))) := by
      rw [getD_reverse _ (by omega), wordAt_getD _ _ (by omega),
        show p + 33 + o + j / 8 = p + 32 + (o + (j / 8 + 1)) by omega, h.2 _ (by omega),
        hn.2.getD (by rw [List.length_cons, natToBytesLE_length]; omega), List.getD_cons_succ, natToBytesLE_getD _ _ _ hi]
    have e := congrArg (fun b : UInt8 => b.toNat.testBit (j % 8)) e
    simp only [UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      show 8 * (j / 8) + j % 8 = j by omega, show j % 8 < 8 by omega, decide_true, Bool.true_and] at e
    simp only [hj, decide_true, Bool.true_and, e]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn.1 (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [hj]

/-- The word that a number is written with: the bytes after it stay. -/
noncomputable def putWord (v : Nat) (w : U256) : U256 :=
  (reverse v.toU256).or ((Nat.toU256 1 <<< 192 - Nat.toU256 1).and w)

/-- Its bytes. -/
theorem putWord_getD {v : Nat} (hv : v < 2 ^ 64) (w : U256) {i : Nat} (hi : i < 32) :
    (putWord v w).toBytes.getD i 0 = if i < 8 then UInt8.ofNat (v >>> (8 * i)) else w.toBytes.getD i 0 := by
  have h1 := reverse_getD v.toU256 hi
  rw [toNat_word (by omega)] at h1
  rw [toBytes_getD _ hi] at h1 ⊢
  have hm : (Nat.toU256 1 <<< 192 - Nat.toU256 1).toNat = 2 ^ 192 - 1 := by decide +kernel
  split
  · next h =>
    rw [← h1]
    refine ofNat_congr fun j hj => ?_
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, putWord, U256.toNat_or, Nat.testBit_or, U256.toNat_and,
      Nat.testBit_and, hm, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · next h =>
    rw [toBytes_getD _ hi]
    have h0 : UInt8.ofNat (v >>> (8 * i)) = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
    refine ofNat_congr fun j hj => ?_
    have h2 := congrArg (fun b : UInt8 => b.toNat.testBit j) (h1.trans h0)
    simp only [UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj, decide_true, Bool.true_and] at h2
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, putWord, U256.toNat_or, Nat.testBit_or, U256.toNat_and,
      Nat.testBit_and, hm, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), Bool.true_and, h2]
    simp

/-- `m'` is `m` with a number's eight bytes at `a`. -/
def Puts (m m' : Memory) (a v : Nat) : Prop :=
  ∀ j, m'.byteAt j = if a ≤ j ∧ j < a + 8 then UInt8.ofNat (v >>> (8 * (j - a))) else m.byteAt j

/-- What the write leaves. -/
theorem puts_write {a v : Nat} (hv : v < 2 ^ 64) : Puts m (m.write a (putWord v (m.wordAt a)).toBytes) a v := by
  intro j
  have hl := U256.length_toBytes (putWord v (m.wordAt a))
  by_cases h : a ≤ j ∧ j < a + 32
  · rw [Memory.byteAt_write_in h.1 (by omega), putWord_getD hv _ (by omega)]
    by_cases h8 : j < a + 8
    · rw [ite_eq_left (by omega), ite_eq_left ⟨h.1, h8⟩]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), wordAt_getD _ _ (by omega), show a + (j - a) = j by omega]
  · rw [ite_eq_right (by omega)]
    rcases Nat.lt_or_ge j a with h1 | h1
    · exact Memory.byteAt_write_of_lt h1
    · exact Memory.byteAt_write_of_ge (by omega)

/-- Elsewhere nothing changes. -/
theorem Puts.same {a v b n : Nat} (h : Puts m m' a v) (hb : b + n ≤ a ∨ a + 8 ≤ b) : Same m m' b n :=
  fun j h1 h2 => by rw [h j, ite_eq_right (by omega)]

/-- **`_put`** writes a number at `y` in the record at `x`. -/
theorem put_enter {x y v : Nat} {ret : U256} (h : x + y + 33 < 2 ^ 64) (hv : v < 2 ^ 64)
    (hQ : ∀ m', Puts m m' (x + y + 33) v → Q (.returned ⟨s, m'⟩)) :
    Enter prog ctx 109 ⟨x.toU256 :: y.toU256 :: v.toU256 :: ret :: s, m⟩ Q := by
  steps [code 109, reverse_enter, low64 hv, low64' hv, Nat.toU256_add_toU256]
  rw [toNat_word (by omega)]
  refine hQ _ fun j => ?_
  have := puts_write (m := m.extend (x + y + 33) 32) (a := x + y + 33) hv j
  rwa [wordAt_extend, Memory.byteAt_extend] at this

/-! ### Strings made piece by piece -/

/-- The other way round. -/
theorem same_symm {a n : Nat} (h : Same m m' a n) : Same m' m a n := fun j h1 h2 => (h j h1 h2).symm

/-- A step that leaves the bytes alone can be left out. -/
theorem same_skip {M : Memory} {a n : Nat} (h : Same m' M a n) : Same m M a n ↔ Same m m' a n :=
  ⟨fun h' => Same.trans h' (same_symm h), fun h' => Same.trans h' h⟩

/-- Reading leaves them alone. -/
theorem same_extend {a n b k : Nat} : Same m (m'.extend b k) a n ↔ Same m m' a n := same_skip Same.extend

/-- So does a write after them. -/
theorem same_after {a n b : Nat} {zs : Bytes} (h : a + n ≤ b) : Same m (m'.write b zs) a n ↔ Same m m' a n :=
  same_skip (Same.write (.inl h))

/-- So does one before them. -/
theorem same_before {a n b : Nat} {zs : Bytes} (h : b + zs.length ≤ a) : Same m (m'.write b zs) a n ↔ Same m m' a n :=
  same_skip (Same.write (.inr h))

/-- So does a word before them. -/
theorem same_word {a n b : Nat} {w : U256} (h : b + 32 ≤ a) : Same m (m'.write b w.toBytes) a n ↔ Same m m' a n :=
  same_skip (Same.word (.inr h))

/-- Nothing left. -/
theorem same_refl {a n : Nat} : Same m m a n ↔ True := iff_true_intro Same.refl

/-- Bytes that the writes left alone. -/
macro "unwritten" : tactic =>
  `(tactic| simp (disch := omega) only [same_extend, same_after, same_word, same_before, same_refl])

/-- The bytes `xs` in memory from `a` on. -/
def Laid (m : Memory) (a : Nat) (xs : List UInt8) : Prop := ∀ i < xs.length, m.byteAt (a + i) = xs.getD i 0

/-- They stay. -/
theorem Laid.same {a : Nat} {xs : List UInt8} (h : Laid m a xs) (hs : Same m m' a xs.length) : Laid m' a xs :=
  fun i hi => (hs _ (by omega) (by omega)).trans (h i hi)

/-- One piece. -/
theorem laid_write {a : Nat} {ys : List UInt8} : Laid (m.write a ys) a ys := fun i hi => by
  rw [Memory.byteAt_write_in (by omega) (by omega), Nat.add_sub_cancel_left]

/-- A step that leaves them alone can be left out. -/
theorem laid_skip {a : Nat} {xs : List UInt8} (h : Same m m' a xs.length) : Laid m' a xs ↔ Laid m a xs :=
  ⟨fun h' => h'.same (same_symm h), fun h' => h'.same h⟩

/-- Reading leaves them alone. -/
theorem laid_extend {a b k : Nat} {xs : List UInt8} : Laid (m.extend b k) a xs ↔ Laid m a xs := laid_skip Same.extend

/-- So does a write after them. -/
theorem laid_after {a b : Nat} {xs zs : List UInt8} (h : a + xs.length ≤ b) : Laid (m.write b zs) a xs ↔ Laid m a xs :=
  laid_skip (Same.write (.inl h))

/-- So does a word before them. -/
theorem laid_word {a b : Nat} {xs : List UInt8} {w : U256} (h : b + 32 ≤ a) : Laid (m.write b w.toBytes) a xs ↔ Laid m a xs :=
  laid_skip (Same.word (.inr h))

/-- So does a piece before them. -/
theorem laid_before {a b : Nat} {xs zs : List UInt8} (h : b + zs.length ≤ a) : Laid (m.write b zs) a xs ↔ Laid m a xs :=
  laid_skip (Same.write (.inr h))

/-- The write that made them. -/
theorem laid_here {a : Nat} {xs : List UInt8} : Laid (m.write a xs) a xs ↔ True := iff_true_intro laid_write

/-- A piece that the later writes left alone. -/
macro "still_laid" : tactic =>
  `(tactic| simp (disch := omega) only [laid_extend, laid_here, laid_after, laid_word, laid_before])

/-- Two pieces, one after the other. -/
theorem Laid.append {a b : Nat} {xs ys : List UInt8} (h : Laid m a xs) (h' : Laid m b ys) (hb : b = a + xs.length) :
    Laid m a (xs ++ ys) := fun i hi => by
  subst hb
  rw [List.length_append] at hi
  rcases Nat.lt_or_ge i xs.length with h1 | h1
  · rw [List.getD_append _ _ _ _ h1, h i h1]
  · rw [List.getD_append_right _ _ _ _ h1, ← h' _ (by omega)]; congr 1; omega

/-- With its length before it, it is a string. -/
theorem Laid.held {f p : Nat} {xs : List UInt8} (h : Laid m (p + 32) xs) (hl : m.wordAt p = xs.length.toU256)
    (hp : 96 ≤ p) (hf : p + 32 + xs.length ≤ f) : Held m f p xs := ⟨⟨hl, h⟩, hp, hf⟩

/-- A string in memory, read. -/
theorem Held.read {f p : Nat} {xs : List UInt8} (h : Held m f p xs) : (m.read (p + 32) xs.length).1 = xs := h.str.read

/-- A part of a string in the call data. -/
theorem slice {d : U256} {xs : List UInt8} (h : BytesIn ctx d xs) {o n a : Nat} (hn : o + n ≤ xs.length) (ha : a = d.toNat + o) :
    ctx.calldata.sliceD a n 0 = (xs.drop o).take n := by
  subst ha
  have hh := h.high
  rw [sliceD_eq_map]
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_take, List.length_drop]; omega) fun i h1 h2 => ?_
  rw [List.length_take, List.length_drop] at h2
  rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, Nat.add_assoc, h.bytes _ (by omega),
    List.getD_eq_getElem]

/-- A number's nine bytes made at `p`, as the compiler writes them. -/
theorem num_made {p v : Nat} (hf : Free m p) (hp : p + 64 < 2 ^ 64) (hv : v < 2 ^ 64) :
    ∃ M, M = ((((m.extend 64 32).write (p + 32) (Nat.toU256 0).toBytes).write (p + 33) (headWord v.toU256).toBytes).write p
      (Nat.toU256 9).toBytes).write 64 (p + 64).toU256.toBytes ∧ Grown m M p (p + 64) ∧ Held M (p + 64) p (num v) := by
  have h := encoded (k := 8) (p' := p + 64) (t := Nat.toU256 0) (w := headWord v.toU256) (tag := 0) (xs := natToBytesLE v 8) (s := [])
    (Q := fun r => ∃ M, r = .returned ⟨[p.toU256], M⟩ ∧ Grown m M p (p + 64) ∧ Held M (p + 64) p (num v))
    hf (natToBytesLE_length ..) (by omega) (by decide +kernel)
    (fun i hi => by rw [headWord_getD _ hi, natToBytesLE_getD _ _ _ hi, toNat_word (by omega)]) (by omega) hp
    (fun M h1 h2 => ⟨M, rfl, h1, h2⟩)
  obtain ⟨M, h, h'⟩ := h
  injection h with h
  injection h with _ h
  exact ⟨M, h.symm, h'⟩

/-! ### The seven values -/

/-- One value changed. -/
def upd (v : Nat → List UInt8) (i : Nat) (x : List UInt8) : Nat → List UInt8 := fun j => if j = i then x else v j

/-- The seven values `v` in memory: an array at `C` of pointers `P`, where free memory begins at `f`. -/
structure Table (m : Memory) (f C : Nat) (P : Nat → Nat) (v : Nat → List UInt8) : Prop where
  /-- Free memory. -/
  free : Free m f
  /-- The array is past the reserved words. -/
  low : 128 ≤ C
  /-- It is in use. -/
  high : C + 224 ≤ f
  /-- The pointers. -/
  ptr : ∀ i < 7, m.wordAt (C + 32 * i) = (P i).toU256
  /-- The values. -/
  held : ∀ i < 7, Held m f (P i) (v i)
  /-- Each is past the array, or in the zero slot. -/
  place : ∀ i < 7, P i = 96 ∧ v i = [] ∨ C + 224 ≤ P i
  /-- No two share memory. -/
  apart : ∀ i < 7, ∀ j < 7, i ≠ j → P i = 96 ∨ P j = 96 ∨ P i + 32 + (v i).length ≤ P j ∨ P j + 32 + (v j).length ≤ P i

/-- It stays when memory grows. -/
theorem Table.grown {f f' C : Nat} {P : Nat → Nat} {v : Nat → List UInt8} (h : Table m f C P v) (g : Grown m m' f f') :
    Table m' f' C P v where
  free := g.free
  low := h.low
  high := Nat.le_trans h.high g.le
  ptr i hi := (g.same.wordAt (by have := h.low; omega) (by have := h.low; have := h.high; omega)).trans (h.ptr i hi)
  held i hi := (h.held i hi).grown g
  place := h.place
  apart := h.apart

/-- **A number of a string changed in place.** -/
theorem str_put {p n k : Nat} {a b : List UInt8} (h : Str m p (a ++ (num n ++ b))) (hp : Puts m m' (p + a.length + 33) k) :
    Str m' p (a ++ (num k ++ b)) := by
  have hl {k : Nat} : (a ++ (num k ++ b)).length = a.length + 9 + b.length := by
    rw [List.length_append, List.length_append, num_length]; omega
  refine ⟨by rw [hl, (hp.same (.inl (by omega))).wordAt (Nat.le_refl _) (Nat.le_refl _), h.1, hl], fun t ht => ?_⟩
  rw [hl] at ht
  have ho := h.2 t (by rw [hl]; exact ht)
  rw [hp]
  rcases Nat.lt_or_ge t a.length with t1 | t1
  · rw [ite_eq_right (by omega), ho, List.getD_append _ _ _ _ t1, List.getD_append _ _ _ _ t1]
  · rw [List.getD_append_right _ _ _ _ t1] at ho ⊢
    rcases Nat.lt_or_ge (t - a.length) 9 with t2 | t2
    · rw [List.getD_append _ _ _ _ (by rwa [num_length])] at ho ⊢
      obtain ⟨u, hu⟩ : ∃ u, t - a.length = u := ⟨_, rfl⟩
      rw [hu] at ho ⊢
      cases u with
      | zero => rw [ite_eq_right (by omega), ho]; rfl
      | succ u =>
        rw [ite_eq_left (by omega), num_eq, List.getD_cons_succ, natToBytesLE_getD _ _ _ (by omega)]
        congr 3; omega
    · rw [List.getD_append_right _ _ _ _ (by rwa [num_length])] at ho ⊢
      rw [ite_eq_right (by omega), ho, num_length, num_length]

/-- **A number of a value changed in place.** -/
theorem Table.put {f C i n k : Nat} {P : Nat → Nat} {v : Nat → List UInt8} {a b : List UInt8} (h : Table m f C P v)
    (hi : i < 7) (hv : v i = a ++ (num n ++ b)) (hp : Puts m m' (P i + a.length + 33) k) :
    Table m' f C P (upd v i (a ++ (num k ++ b))) := by
  have hl {k : Nat} : (a ++ (num k ++ b)).length = a.length + 9 + b.length := by
    rw [List.length_append, List.length_append, num_length]; omega
  have hh := h.held i hi
  have hPi : C + 224 ≤ P i := (h.place i hi).resolve_left fun e => by
    have := congrArg List.length (hv.symm.trans e.2); rw [hl] at this; simp at this
  have h1 := hh.high
  have h2 := h.low
  have hlv : (v i).length = a.length + 9 + b.length := by rw [hv, hl]
  have hlu : ∀ j, (upd v i (a ++ (num k ++ b)) j).length = (v j).length := fun j => by
    unfold upd; split
    · next e => rw [e, hv, hl, hl]
    · rfl
  refine ⟨⟨?_, h.free.low, h.free.top, ?_⟩, h.low, h.high, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj l hl hjl => ?_⟩
  · exact ((hp.same (.inl (by omega))).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans h.free.ptr
  · exact ((hp.same (.inl (by omega))).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans h.free.zero
  · exact ((hp.same (.inl (by omega))).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans (h.ptr j hj)
  · refine ⟨?_, (h.held j hj).low, by rw [hlu]; exact (h.held j hj).high⟩
    by_cases e : j = i
    · subst e
      simp only [upd, ite_true]
      have hs := hh.str
      rw [hv] at hs
      exact str_put hs hp
    · have := h.apart j hj i hi e
      have hs : Same m m' (P j) (32 + (v j).length) := hp.same (by
        have := (h.place j hj)
        rcases this with ⟨e, e'⟩ | this
        · rw [e, e']; exact .inl (by simp; omega)
        · omega)
      simp only [upd, ite_eq_right e]
      exact (h.held j hj).str.same hs
  · have := h.place j hj
    by_cases e : j = i
    · subst e; exact .inr hPi
    · simpa only [upd, ite_eq_right e] using this
  · rw [hlu, hlu]; exact h.apart j hj l hl hjl

/-- **A value replaced** by a string made since. -/
theorem Table.set {f f' C i p : Nat} {P : Nat → Nat} {v : Nat → List UInt8} {x : List UInt8} (h : Table m f C P v)
    (hi : i < 7) (g : Grown m m' f f') (hx : Held m' f' p x) (hp : f ≤ p ∨ p = 96 ∧ x = []) :
    Table (m'.write (C + 32 * i) p.toU256.toBytes) f' C (fun j => if j = i then p else P j) (upd v i x) := by
  have t := h.grown g
  have h1 := h.low
  have h2 := h.high
  have h3 := t.free.low
  have sf {j n : Nat} (hj : C + 224 ≤ j) : Same m' (m'.write (C + 32 * i) p.toU256.toBytes) j n := .word (.inr (by omega))
  have sl {j n : Nat} (hj : j + n ≤ C) : Same m' (m'.write (C + 32 * i) p.toU256.toBytes) j n := .word (.inl (by omega))
  have keep {q : Nat} {y : List UInt8} (hy : Held m' f' q y) (hq : q = 96 ∧ y = [] ∨ C + 224 ≤ q) :
      Held (m'.write (C + 32 * i) p.toU256.toBytes) f' q y := by
    refine ⟨hy.str.same ?_, hy.low, hy.high⟩
    rcases hq with ⟨e, e'⟩ | hq
    · rw [e, e']; exact sl (by simpa using h1)
    · exact sf hq
  have hp' : p = 96 ∧ x = [] ∨ C + 224 ≤ p := hp.elim (fun h => .inr (by omega)) .inl
  refine ⟨⟨?_, t.free.low, t.free.top, ?_⟩, h.low, t.high, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj l hl hjl => ?_⟩
  · exact ((sl (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans t.free.ptr
  · exact ((sl (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans t.free.zero
  · by_cases e : j = i
    · subst e; simp only [ite_true]; exact wordAt_same rfl
    · simp only [ite_eq_right e]; rw [wordAt_other (by omega)]; exact t.ptr j hj
  · by_cases e : j = i
    · subst e; simp only [upd, ite_true]; exact keep hx hp'
    · simp only [upd, ite_eq_right e]; exact keep (t.held j hj) (h.place j hj)
  · by_cases e : j = i
    · subst e; simp only [upd, ite_true]; exact hp'
    · simp only [upd, ite_eq_right e]; exact h.place j hj
  · have hhj := (h.held j hj).high
    have hhl := (h.held l hl).high
    by_cases e : j = i
    · have e' : l ≠ i := fun e' => hjl (e.trans e'.symm)
      simp only [upd, ite_eq_left e, ite_eq_right e']
      omega
    · by_cases e' : l = i
      · simp only [upd, ite_eq_left e', ite_eq_right e]; omega
      · simp only [upd, ite_eq_right e, ite_eq_right e']; exact h.apart j hj l hl hjl

/-- **A value replaced** by a string made in free memory. -/
theorem Table.make {f f' C i : Nat} {P : Nat → Nat} {v : Nat → List UInt8} {x : List UInt8} (h : Table m f C P v)
    (hi : i < 7) (hs : Same m m' 96 (f - 96)) (hx : Laid m' (f + 32) x) (hl : m'.wordAt f = x.length.toU256)
    (hp : m'.wordAt 64 = f'.toU256) (hf : f + 32 + x.length ≤ f') (hf' : f' < 2 ^ 64) :
    Table (m'.write (C + 32 * i) f.toU256.toBytes) f' C (fun j => if j = i then f else P j) (upd v i x) :=
  have h0 := h.free.low
  h.set hi ⟨⟨hp, by omega, hf', (hs.wordAt (Nat.le_refl _) (by omega)).trans h.free.zero⟩, by omega, hs⟩
    (hx.held hl (by omega) hf) (.inl (Nat.le_refl _))

end Knomosis.StepLaws
