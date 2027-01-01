-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.TermsFit
import Knomosis.StepVMRoot.Texts

/-!
Knomosis.StepLaws.Cells: `RoomFields.requireCell` ends exactly on the values
that a room's cell may hold (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256}
  {L L' p : Nat} {d ret : U256} {xs : List UInt8}

/-- Another tag is no effect's. -/
theorem effectText_none {e : Nat} (h : 7 ≤ e) : effectText e = [] := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 7 := ⟨e - 7, by omega⟩
  rfl

set_option maxRecDepth 4000 in
/-- `effectFields`. -/
theorem effectText_enter {e : Nat} (hf : Free m p) (hp : p + 128 < 2 ^ 64) (he : e < 2 ^ 64)
    (hQ : ∀ m' p', Grown m m' p p' → p' ≤ p + 64 → p + 32 + (effectText e).length ≤ p' →
      Text m' p (effectText e) → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx 201 ⟨e.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hroom {M : Memory} {n : Nat} (hn : n ≤ 64) {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := n) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  have lit {cs : List UInt8} {n : Nat} {w : U256} :=
    Text.lit (m := m) (p := p) (cs := cs) (n := n) (w := w) hf (by omega)
  have e1 : Nat.toU256 1 = 1 := by decide +kernel
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ 7 ≤ e by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | h7
  on_goal 8 =>
    have ne {x : Nat} (hx : x < 7) : (Nat.toU256 e).eqCheck (Nat.toU256 x) = 0 := by
      rw [yes_eq (by omega) (by omega), yes_eq_zero]; omega
    have ne' : (Nat.toU256 6).eqCheck (Nat.toU256 e) = 0 := by
      rw [yes_eq (by omega) (by omega), yes_eq_zero]; omega
    have n2 : ¬ Nat.toU256 e = 0 := by
      rw [← word_zero, word_inj (by omega) (by omega)]; omega
    have hn := effectText_none h7
    steps_mem [code 201, low64' he, low64 he, ne (show 1 < 7 by omega), ne (show 2 < 7 by omega), ne (show 3 < 7 by omega), ne (show 4 < 7 by omega),
      ne (show 5 < 7 by omega), ne', U256.eqCheck_eq_zero_iff, hf.ptr, hroom (show 32 ≤ 64 by omega)]
    rw [ite_eq_left n2]
    refine hQ _ (p + (32 + 31) / 32 * 32) (hf.grow (by omega) (by omega) ?_ ?_) (by omega) (by rw [hn]; simp) ⟨?_, ?_⟩
    · simp (disch := omega) only [wordAt_other, wordAt_same]
    · same_mem
    · rw [hn]; simp (disch := omega) only [wordAt_same]; rfl
    · rw [hn]; intro t ht; simp at ht
  all_goals
    steps_mem [code 201, low64' (show 0 < 2 ^ 64 by omega), low64' (show 1 < 2 ^ 64 by omega),
      low64' (show 2 < 2 ^ 64 by omega), low64' (show 3 < 2 ^ 64 by omega), low64' (show 4 < 2 ^ 64 by omega), low64' (show 5 < 2 ^ 64 by omega),
      low64' (show 6 < 2 ^ 64 by omega), hf.ptr, hroom (show 64 ≤ 64 by omega)]
    refine (fun gt => hQ _ (p + 64) gt.1 (by omega) (by simp [effectText]) gt.2) (lit ?_ ?_ ?_)
    · rfl
    · decide
    · decide +kernel

/-- `bytes.concat`. -/
theorem concat_enter {a b : List UInt8} (hf : Free m p) (hp : p + (a.length + b.length) + 128 < 2 ^ 64)
    (ha : Text m L a) (hb : Text m L' b) (hL : 128 ≤ L) (hL' : 128 ≤ L') (hLa : L + 32 + a.length ≤ p)
    (hLb : L' + 32 + b.length ≤ p)
    (hQ : ∀ m' p', Grown m m' p p' → p' ≤ p + (a.length + b.length) + 63 →
      p + 32 + (a.length + b.length) ≤ p' → Text m' p (a ++ b) →
      Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx 202 ⟨L.toU256 :: L'.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 32 + (a.length + b.length)) (ret := r) (s := s') (Q := Q')
      (p := p) (by omega)
  have e1 : (p + a.length + b.length + 32).toU256 - p.toU256 = (32 + (a.length + b.length)).toU256 :=
    eq_word (by rw [U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]; omega)
  have e2 : (32 + (a.length + b.length)).toU256 + ~~~ Nat.toU256 31 = (a.length + b.length).toU256 :=
    eq_word (by
      rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add,
        toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]; omega)
  steps_mem [code 202, hf.ptr, ha.len, hb.len, wordAt_below, e1, e2, hroom]
  rw [(ha.same (q := p) ?_ hL hLa).read, (hb.same (q := p) ?_ hL' hLb).read]
  · refine hQ _ _ (hf.grow (p' := p + (32 + (a.length + b.length) + 31) / 32 * 32) (by omega) (by omega)
      ?_ ?_) (by omega) (by omega) ⟨?_, fun t ht => ?_⟩
    · simp (disch := omega) only [wordAt_same]
    · refine Same.trans ?_ (Same.word (by omega))
      refine Same.trans ?_ (Same.word (by omega))
      refine Same.trans ?_ (Same.word (by omega))
      refine Same.trans ?_ (Same.write (.inl (by omega)))
      refine Same.trans ?_ Same.extend
      refine Same.trans ?_ Same.extend
      refine Same.trans ?_ (Same.word (by omega))
      refine Same.trans ?_ (Same.write (.inl (by omega)))
      same_mem
    · rw [List.length_append]; simp (disch := omega) only [wordAt_other, wordAt_same]
    · rw [List.length_append] at ht
      rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
        Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
        Memory.byteAt_write_of_lt (by omega)]
      rcases Nat.lt_or_ge t a.length with h | h
      · rw [Memory.byteAt_write_of_lt (by omega), Memory.byteAt_extend, Memory.byteAt_extend,
          Memory.byteAt_write_of_lt (by omega), Memory.byteAt_write_in (by omega) (by omega),
          show 32 + (t + p) - (p + 32) = t by omega, List.getD_append _ _ _ _ h]
      · rw [Memory.byteAt_write_in (by omega) (by omega), List.getD_append_right _ _ _ _ h,
          show 32 + (t + p) - (p + a.length + 32) = t - a.length by omega]
  · refine Same.trans ?_ Same.extend
    refine Same.trans ?_ (Same.word (by omega))
    refine Same.trans ?_ (Same.write (.inl (by omega)))
    exact Same.extend.trans (Same.extend.trans Same.extend)
  · exact Same.extend.trans Same.extend


/-- The letters of a room's record. -/
def roomLetters : List UInt8 := [0x75, 0x75, 0x68, 0x61, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75,
  0x75, 0x75, 0x75, 0x75, 0x75]

/-- The letters of a proposal after its effect. -/
def tallyLetters : List UInt8 := [0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x63]

/-- A value that a room's cell of this kind may hold. -/
def Stored (kind : Nat) (xs : List UInt8) : Prop :=
  xs = [] ∨ match kind with
    | 15 => ∃ fs, Fielded xs 0 roomLetters fs
    | 16 => ∃ fs, Fielded xs 0 [0x75] fs
    | 17 => ∃ e < 7, Tagged xs 0 0 8 e ∧ (∃ fs, Fielded xs 0 (effectText e ++ tallyLetters) fs) ∧
        (e = 3 → Fit (xs.drop 9))
    | _ => ∃ fs, Fielded xs 0 [0x63] fs

set_option maxRecDepth 4000 in
/-- **`RoomFields.cellWords`** ends on the values that the cell may hold. -/
theorem cellWords_enter {kind : Nat} (hk : 15 ≤ kind) (hk' : kind ≤ 18) (h : BytesIn ctx d xs)
    (hf : Free m p) (ht : p + 8192 < 2 ^ 64) (no : ¬ Stored kind xs → ∀ z, Q (.reverted z))
    (yes_ : Stored kind xs → ∀ m' p', Grown m m' p p' → p' ≤ p + 4096 → ∀ v, Q (.returned ⟨v :: s, m'⟩)) :
    Enter prog ctx 204 ⟨kind.toU256 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hh := h.high
  have hs := h.short
  have hroom {M : Memory} {n : Nat} (hn : n ≤ 64) {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := n) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  have lit {cs : List UInt8} {n : Nat} {w : U256} :=
    Text.lit (m := m) (p := p) (cs := cs) (n := n) (w := w) hf (by omega)
  have hzero : xs.length.toU256 = 0 ↔ xs = [] := by
    rw [← word_zero, word_inj (by omega) (by omega), List.length_eq_zero_iff]
  by_cases hx : xs = []
  · have hx' := hzero.2 hx
    steps_mem [code 204, code 16, hx']
    rw [ite_eq_right (show ¬ U256.eqCheck 0 0 = 0 by decide +kernel)]
    exact yes_ (.inl hx) m p ⟨hf, by omega, fun _ _ _ => rfl⟩ (by omega) _
  have hx' : ¬ xs.length.toU256 = 0 := fun h => hx (hzero.1 h)
  -- The end: the fields are read.
  have last {M : Memory} {q L : Nat} {cs : List UInt8} {r : U256} {s' : List U256} {Q' : Res → Prop}
      (g : Grown m M p q) (hq : q ≤ p + 256)
      (hL : 128 ≤ L) (hLq : L + 32 + cs.length ≤ q) (t : Text M L cs) (hl : cs.length ≤ 32)
      (hcs : ∀ c ∈ cs, c ∈ letters) (no' : (¬ ∃ fs, Fielded xs 0 cs fs) → ∀ z, Q' (.reverted z))
      (yes' : (∃ fs, Fielded xs 0 cs fs) → ∀ m' p', Grown m m' p p' → p' ≤ p + 4096 →
        Q' (.returned ⟨q.toU256 :: s', m'⟩)) :
      Enter prog ctx 223 ⟨d :: xs.length.toU256 :: L.toU256 :: r :: s', M⟩ Q' :=
    words_enter h g.free hL hLq (by omega) (by omega) t.len
      (fun i hi => (t.byte i hi).trans (List.getD_eq_getElem _ _ hi)) hcs no'
      fun fs he m' p' g' _ hp' _ _ => yes' ⟨fs, he⟩ m' p' (g.trans hf g') (by omega)
  obtain rfl | rfl | rfl | rfl : kind = 15 ∨ kind = 16 ∨ kind = 17 ∨ kind = 18 := by omega
  all_goals
    steps_mem [code 204, code 16, code 13, U256.eqCheck_eq_zero_iff, hf.ptr, hroom (show 64 ≤ 64 by omega)]
    rw [ite_eq_left hx']
  · obtain ⟨g, t⟩ := lit (cs := roomLetters) (w := Nat.toU256 0x7575686175757575757575757575757575 <<< 120) rfl (by decide) (by decide +kernel)
    refine last g (by omega) (by omega) (by simp [roomLetters]) t (by decide) (by decide)
      (fun hc z => ?_) fun he m' p' g' hp' => ?_
    · steps []
      exact no (fun h => hc ((or_iff_right hx).1 h)) z
    · steps_mem []
      exact yes_ (.inr he) m' p' g' hp' _
  · obtain ⟨g, t⟩ := lit (cs := [0x75]) (w := Nat.toU256 0x75 <<< 248) rfl (by decide) (by decide +kernel)
    refine last g (by omega) (by omega) (by simp) t (by decide) (by decide)
      (fun hc z => ?_) fun he m' p' g' hp' => ?_
    · steps []
      exact no (fun h => hc ((or_iff_right hx).1 h)) z
    · steps_mem []
      exact yes_ (.inr he) m' p' g' hp' _
  · refine readUint_enter h (Nat.zero_le _) (fun hc => ?_) fun e he => ?_
    · steps []
      exact no (fun hs => hs.elim hx fun ⟨e, _, he, _⟩ => hc ⟨e, he⟩)
    have he64 : e < 2 ^ 64 := he.1
    steps []
    refine effectText_enter hf (by omega) he64 fun m1 p1 g1 hp1 hl1 t1 => ?_
    have h1 := g1.le
    by_cases he3 : e < 7
    · have hz : ¬ (effectText e).length = 0 := by clear * - he3; revert e; decide
      have hl : (effectText e).length ≤ 15 := by clear * - he3; revert e; decide
      have hcs : ∀ c ∈ effectText e ++ tallyLetters, c ∈ letters := by clear * - he3; revert e; decide
      have hroom' {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
        room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p1) (by omega)
      obtain ⟨g2, t2⟩ := Text.lit (m := m1.extend p 32) (p := p1) (cs := tallyLetters)
        (w := Nat.toU256 0x757575757575757575757563 <<< 160)
        (Grown.refl g1.free).extend.free (by omega) rfl (by decide) (by decide +kernel)
      steps_mem [t1.len, g1.free.ptr, hroom']
      rw [ite_eq_left (by rw [ite_eq_right hz]; rfl)]
      refine concat_enter g2.free (by simp only [tallyLetters, List.length_cons, List.length_nil]; omega)
        ((t1.same Same.extend h0 hl1).same g2.same h0 hl1) t2 h0 (by omega) (by omega) (by simp [tallyLetters])
        fun m3 p3 g3 h3 h3' t3 => ?_
      steps [code 13]
      have gf := (((g1.trans hf (Grown.refl g1.free).extend).trans hf g2).trans hf g3)
      have ht : tallyLetters.length = 12 := rfl
      refine last gf (by omega) (by omega) (by rw [List.length_append]; omega) t3 (by rw [List.length_append]; omega) hcs
        (fun hc z => ?_) fun hfs m' p' g' hp' => ?_
      · steps []
        exact no (fun hs => hs.elim hx fun ⟨e', _, hg, hf, _⟩ => hc (he.inj hg ▸ hf)) z
      have h9 := he.le
      have b1 : wordOf ctx (d.toNat + 1) >>> 248 = e.toU256 := by
        rw [tag_word h (by omega), he.2.getD (i := 1) (by simp [natToBytesLE_length]), List.getD_cons_succ,
          natToBytesLE_getD _ _ _ (by omega)]
        congr 1
        clear * - he3; revert e; decide
      have hd : (Nat.toU256 9 + d).toNat = d.toNat + 9 := by
        rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
      have hl9 : ~~~ Nat.toU256 8 + xs.length.toU256 = (xs.drop 9).length.toU256 := eq_word (by
        rw [U256.toNat_add, toNat_word (by omega), show (~~~ Nat.toU256 8).toNat = 2 ^ 256 - 9 by decide +kernel,
          Nat.lowBits_eq, List.length_drop]; omega)
      steps_mem [code 14, code 15, (place h (o := 1) (by omega)).1, b1, yes_eq (show e < 2 ^ 256 by omega) (show 3 < 2 ^ 256 by omega),
        (inside_check (o := 1) (l := xs.length) (by omega) (by omega)).2 (by omega),
        (gt_zero (a := 9) (b := xs.length) (by omega) (by omega)).2 h9, hl9]
      by_cases h3 : e = 3
      · subst h3
        obtain ⟨fs, hfs⟩ := hfs
        obtain ⟨_, _, h0', hfs', -⟩ := fielded_cons hfs
        rw [h0'.tag_length] at hfs'
        rw [ite_eq_right (by decide +kernel)]
        refine fit_enter (cs := tallyLetters) (h.from hd h9) hfs' fun P _ hP => ?_
        steps_mem [code 15]
        by_cases hp : P
        · simp only [ite_eq_left (yes_eq_zero.2 (not_not.2 hp)), yes_not]
          exact yes_ (.inr ⟨3, he3, he, ⟨fs, hfs⟩, fun _ => hP.1 hp⟩) m' p' g' hp' _
        · simp only [yes_not, ite_eq_right (mt yes_eq_zero.1 (not_not.2 hp))]
          exact no (fun hs => hs.elim hx fun ⟨e', _, hg, _, h3'⟩ => hp (hP.2 (h3' (hg.inj he)))) _
      · simp only [ite_eq_left (yes_eq_zero.2 h3)]
        exact yes_ (.inr ⟨e, he3, he, hfs, fun h => absurd h h3⟩) m' p' g' hp' _
    · have h3 := effectText_none (Nat.le_of_not_lt he3)
      rw [h3] at t1
      steps_mem [t1.len]
      rw [ite_eq_right (by decide +kernel)]
      refine no (fun hs => hs.elim hx fun ⟨e', he', hg, _⟩ => ?_) _
      rw [Tagged.inj he hg] at he3
      exact he3 he'
  · obtain ⟨g, t⟩ := lit (cs := [0x63]) (w := Nat.toU256 0x63 <<< 248) rfl (by decide) (by decide +kernel)
    refine last g (by omega) (by omega) (by simp) t (by decide) (by decide)
      (fun hc z => ?_) fun he m' p' g' hp' => ?_
    · steps []
      exact no (fun h => hc ((or_iff_right hx).1 h)) z
    · steps_mem []
      exact yes_ (.inr he) m' p' g' hp' _

end Knomosis.StepLaws
