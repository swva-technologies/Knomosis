-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.LawGate.Words
import Knomosis.StepLaws.Entry

/-!
Knomosis.LawGate.Cells: `RoomFields.cellWords` ends exactly on the values
that a cell may hold, with the words of their fields (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {p : Nat} {d ret v : U256} {xs : List UInt8}

/-! ### The terms of a proposed deal -/

gather_loop 32 71 gather_second
gather_loop 32 72 gather_first
gather_loop 32 73 gather_third

/-- The last of the tests. -/
theorem last_enter {a b : U256} (P : Prop) [Decidable P] (no : ¬ P → ∀ z, Q (.reverted z)) (yes_ : P → Q (.returned ⟨v :: s, m⟩)) :
    Enter prog ctx 8 ⟨a :: b :: (yes P).eqCheck 0 :: ret :: v :: s, m⟩ Q := by
  steps [code 8, yes_not, yes_eq_zero, not_not]
  exact check Iff.rfl (fun h => no h _) yes_

set_option maxRecDepth 4000 in
/-- **`termsFit`**, in place, on the terms of a deal. -/
theorem terms_enter {a b c : Nat} (h : BytesIn ctx d xs) (h9 : 9 ≤ xs.length) (ha : Tagged (xs.drop 9) 86 6 32 a)
    (hb : Tagged (xs.drop 9) 119 6 32 b) (hc : Tagged (xs.drop 9) 161 6 32 c)
    (no : ¬ (a < 2 ^ 112 ∧ b < 2 ^ 112 ∧ c < 2 ^ 112) → ∀ z, Q (.reverted z))
    (yes_ : a < 2 ^ 112 ∧ b < 2 ^ 112 ∧ c < 2 ^ 112 → Q (.returned ⟨v :: s, m⟩)) :
    Enter prog ctx 7 ⟨d :: xs.length.toU256 :: yes True :: ret :: v :: s, m⟩ Q := by
  have at72 {q : St} : Ends prog ctx t_06b9_c72 q Q ↔ Enter prog ctx 71 q Q := (code 71).symm
  have at73 {q : St} : Ends prog ctx t_05d2_c7 q Q ↔ Enter prog ctx 72 q Q := (code 72).symm
  have at74 {q : St} : Ends prog ctx t_0630_c9 q Q ↔ Enter prog ctx 73 q Q := (code 73).symm
  have at9 {q : St} : Ends prog ctx t_05e9_c9 q Q ↔ Enter prog ctx 9 q Q := (code 9).symm
  have hs := h.short
  have hh := h.high
  have hd : (d + Nat.toU256 9).toNat = d.toNat + 9 := by rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  have h := h.from hd h9
  have hl : ~~~ Nat.toU256 8 + xs.length.toU256 = (xs.drop 9).length.toU256 := eq_word (by
    rw [U256.toNat_add, toNat_word (by omega), show (~~~ Nat.toU256 8).toNat = 2 ^ 256 - 9 by decide +kernel, Nat.lowBits_eq, List.length_drop]; omega)
  have l9 : (xs.drop 9).length = xs.length - 9 := List.length_drop
  generalize hys : xs.drop 9 = ys at *
  obtain ⟨l1, w1, g1⟩ := amount_there h ha
  obtain ⟨l2, w2, g2⟩ := amount_there h hb
  obtain ⟨l3, w3, g3⟩ := amount_there h hc
  have at' {o : Nat} (ho : o < 2 ^ 32) : (d + Nat.toU256 (o + 9)).toNat = (d + Nat.toU256 9).toNat + o := by
    rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq, hd]; omega
  have at_ {o : Nat} (ho : o < 2 ^ 32) : (d + Nat.toU256 9 + Nat.toU256 o).toNat = (d + Nat.toU256 9).toNat + o := by
    rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq, hd]; omega
  have at_' {o : Nat} (ho : o < 2 ^ 32) : (Nat.toU256 o + (d + Nat.toU256 9)).toNat = (d + Nat.toU256 9).toNat + o := by
    rw [U256.add_comm, at_ ho]
  have fits {n : Nat} (hn : n < 2 ^ 256) : (Nat.toU256 1 <<< 112).gtCheck n.toU256 = yes (n < 2 ^ 112) := by
    rw [show Nat.toU256 1 <<< 112 = Nat.toU256 (2 ^ 112) by decide +kernel, yes_gt (by decide) hn]
  have last : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have third (P : Prop) [Decidable P] (hP : P ↔ a < 2 ^ 112 ∧ b < 2 ^ 112) : Enter prog ctx 9 ⟨(d + Nat.toU256 9) :: ys.length.toU256 :: d :: yes P :: ret :: v :: s, m⟩ Q := by
    steps [code 9, code 10, ↓at74, (inside_check (o := 161) (l := ys.length) (by omega) (by omega)).2 (by omega), at_' (show 161 < 2 ^ 32 by omega),
      at' (show 162 < 2 ^ 32 by omega), w3, (gt_zero (a := 194) (b := ys.length) (by omega) (by omega)).2 (by omega), ↓reduceIte]
    split
    · next hp =>
      rw [yes_eq_zero] at hp
      exact last_enter P (fun _ => no fun h => hp (hP.2 ⟨h.1, h.2.1⟩)) fun h => absurd h hp
    · next hp =>
      rw [yes_eq_zero, not_not] at hp
      refine (gather_third 32 0 rfl).2 ?_
      steps [code 73, code 10, last, ↓reduceIte, g3, fits hc.1]
      have := hP.1 hp
      exact last_enter _ (fun h => no fun h' => h h'.2.2) fun h => yes_ ⟨this.1, this.2, h⟩
  steps [code 7, ↓at73, hl, (gt_zero (a := 9) (b := xs.length) (by omega) (by omega)).2 h9]
  rw [ite_eq_right (by decide +kernel)]
  steps [(inside_check (o := 86) (l := ys.length) (by omega) (by omega)).2 (by omega), at_ (show 86 < 2 ^ 32 by omega),
      at' (show 87 < 2 ^ 32 by omega), w1, (gt_zero (a := 119) (b := ys.length) (by omega) (by omega)).2 (by omega), ↓reduceIte]
  refine (gather_first 32 0 rfl).2 ?_
  steps [code 72, ↓at9, ↓at72, last, ↓reduceIte, g1, fits ha.1]
  split
  · next hp =>
    rw [yes_eq_zero] at hp
    exact third _ ⟨fun h => absurd h hp, fun h => h.1⟩
  · next hp =>
    rw [yes_eq_zero, not_not] at hp
    steps [(inside_check (o := 119) (l := ys.length) (by omega) (by omega)).2 (by omega), at_ (show 119 < 2 ^ 32 by omega),
      at' (show 120 < 2 ^ 32 by omega), w2, (gt_zero (a := 152) (b := ys.length) (by omega) (by omega)).2 (by omega), ↓reduceIte]
    refine (gather_second 32 0 rfl).2 ?_
    steps [code 71, last, ↓reduceIte, g2, fits hb.1]
    exact third _ ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

/-! ### A cell's value -/

/-- **The words of a cell's fields** in an array at `q`, between `a` and `b`; no words are in the empty array of every program. -/
structure Words (m : Memory) (a b q : Nat) (gs : List Field) : Prop where
  /-- The words. -/
  listed : Listed m q gs
  /-- Their number. -/
  size : m.wordAt q = gs.length.toU256
  /-- Where. -/
  place : q = 96 ∧ gs = [] ∨ a ≤ q ∧ q + 32 + 32 * gs.length ≤ b

/-- **`RoomFields.effectFields`**. -/
theorem effectText_enter {e : Nat} (hf : Free m p) (hp : p + 128 < 2 ^ 64) (he : e < 2 ^ 64)
    (hQ : ∀ m' p', Grown m m' p p' → p' ≤ p + 64 → p + 32 + (effectText e).length ≤ p' → Text m' p (effectText e) → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx 56 ⟨e.toU256 :: ret :: s, m⟩ Q :=
  Iff.mpr as_laws (StepLaws.effectText_enter hf hp he hQ)

/-- **`bytes.concat`**. -/
theorem concat_enter {L L' : Nat} {a b : List UInt8} (hf : Free m p) (hp : p + (a.length + b.length) + 128 < 2 ^ 64)
    (ha : Text m L a) (hb : Text m L' b) (hL : 128 ≤ L) (hL' : 128 ≤ L') (hLa : L + 32 + a.length ≤ p) (hLb : L' + 32 + b.length ≤ p)
    (hQ : ∀ m' p', Grown m m' p p' → p' ≤ p + (a.length + b.length) + 63 → p + 32 + (a.length + b.length) ≤ p' → Text m' p (a ++ b) →
      Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx 57 ⟨L.toU256 :: L'.toU256 :: ret :: s, m⟩ Q :=
  Iff.mpr as_laws (StepLaws.concat_enter hf hp ha hb hL hL' hLa hLb hQ)

/-- The letters of a cell's value, where it is no proposal. -/
def cellText : Nat → List UInt8
  | 15 => roomLetters
  | 16 | 30 => [0x75]
  | 27 => [0x75, 0x62, 0x6d, 0x6d, 0x6d, 0x6d, 0x75, 0x75]
  | 28 => [0x75, 0x75, 0x6d, 0x6d, 0x75, 0x75, 0x75, 0x75, 0x6d]
  | 29 => [0x75, 0x75, 0x6d, 0x75, 0x75, 0x75]
  | _ => [0x63]

/-- **What a cell's value says**: nothing, or the fields that have words. -/
def Said (kind : Nat) (xs : List UInt8) (gs : List Field) : Prop :=
  xs = [] ∧ gs = [] ∨ xs ≠ [] ∧ if kind = 17 then
    ∃ e < 7, Tagged xs 0 0 8 e ∧ (e = 3 → Fit (xs.drop 9)) ∧ ∃ fs, Fielded xs 0 (effectText e ++ tallyLetters) fs ∧ gs = tagless fs
  else ∃ fs, Fielded xs 0 (cellText kind) fs ∧ gs = tagless fs

/-- The kinds of the cells that a law reads. -/
def cellKinds : List Nat := [15, 16, 17, 18, 27, 28, 29, 30]

set_option maxRecDepth 4000 in
/-- **`RoomFields.cellWords`** ends on the values that the cell may hold, with their words. -/
theorem cellWords_enter {kind : Nat} (hk : kind ∈ cellKinds) (h : BytesIn ctx d xs)
    (hf : Free m p) (ht : p + 8192 < 2 ^ 64) (no : (¬ ∃ gs, Said kind xs gs) → ∀ z, Q (.reverted z))
    (yes_ : ∀ gs, Said kind xs gs → ∀ m' p' q, Grown m m' p p' → p' ≤ p + 4096 → Words m' p p' q gs → Q (.returned ⟨q.toU256 :: s, m'⟩)) :
    Enter prog ctx 69 ⟨kind.toU256 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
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
    steps_mem [code 69, hx']
    rw [ite_eq_right (show ¬ U256.eqCheck 0 0 = 0 by decide +kernel)]
    exact yes_ [] (.inl ⟨hx, rfl⟩) m p 96 ⟨hf, by omega, fun _ _ _ => rfl⟩ (by omega) ⟨nofun, hf.zero, .inl ⟨rfl, rfl⟩⟩
  have hx' : ¬ xs.length.toU256 = 0 := fun h => hx (hzero.1 h)
  have at7 {q : St} : Ends prog ctx t_0569_c7 q Q ↔ Enter prog ctx 7 q Q := (code 7).symm
  -- The end: the fields are read.
  have last {M : Memory} {q L : Nat} {cs : List UInt8} {r : U256} {s' : List U256} {Q' : Res → Prop}
      (g : Grown m M p q) (hq : q ≤ p + 256)
      (hL : 128 ≤ L) (hLq : L + 32 + cs.length ≤ q) (t : Text M L cs) (hl : cs.length ≤ 32)
      (hcs : ∀ c ∈ cs, c ∈ letters) (no' : (¬ ∃ fs, Fielded xs 0 cs fs) → ∀ z, Q' (.reverted z))
      (yes' : ∀ fs, Fielded xs 0 cs fs → ∀ m' p', Grown m m' p p' → p' ≤ p + 4096 → Words m' p p' q (tagless fs) →
        Q' (.returned ⟨q.toU256 :: s', m'⟩)) :
      Enter prog ctx 58 ⟨d :: xs.length.toU256 :: L.toU256 :: r :: s', M⟩ Q' :=
    words_enter h g.free hL hLq (by omega) (by omega) t.len
      (fun i hi => (t.byte i hi).trans (List.getD_eq_getElem _ _ hi)) hcs no'
      fun fs he m' p' g' h1 hp' hl hw => yes' fs he m' p' (g.trans hf g') (by omega) ⟨hl, hw, .inr ⟨g.le, by
        have := List.length_filter_le (fun f : Field => decide (f.letter ≠ 0x74)) fs
        have e : fs.length = cs.length := by rw [← he.1, List.length_map]
        unfold tagless; omega⟩⟩
  -- A cell that is no proposal.
  have plain {M : Memory} {q L : Nat} {r : U256} (hk17 : kind ≠ 17) (hk8 : kind < 256) (g : Grown m M p q) (hq : q ≤ p + 256) (hL : 128 ≤ L)
      (hLq : L + 32 + (cellText kind).length ≤ q) (t : Text M L (cellText kind)) (hl : (cellText kind).length ≤ 32) (hcs : ∀ c ∈ cellText kind, c ∈ letters) :
      Enter prog ctx 6 ⟨L.toU256 :: r :: Nat.toU256 17 :: xs.length.toU256 :: d :: ret :: kind.toU256 :: s, M⟩ Q := by
    steps_mem [code 6, ↓at7]
    refine last g hq hL hLq t hl hcs (fun hc z => ?_) fun fs he m' p' g' hp' W => ?_
    · steps []
      refine no ?_ z
      rintro ⟨gs, ⟨h, -⟩ | ⟨-, h⟩⟩
      · exact hx h
      · rw [ite_eq_right hk17] at h
        exact hc ⟨_, h.choose_spec.1⟩
    · steps_mem [code 7, yes_eq (show kind < 2 ^ 256 by omega) (show 17 < 2 ^ 256 by omega), ite_eq_left (yes_eq_zero.2 hk17)]
      exact yes_ _ (.inr ⟨hx, by rw [ite_eq_right hk17]; exact ⟨fs, he, rfl⟩⟩) m' p' q g' hp' W
  simp only [cellKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hk
  all_goals
    steps_mem [code 69, code 11, U256.eqCheck_eq_zero_iff, hf.ptr, hroom (show 64 ≤ 64 by omega), ↓at7]
    rw [ite_eq_left hx']
  · obtain ⟨g, t⟩ := lit (cs := roomLetters) (w := Nat.toU256 0x7575686175757575757575757575757575 <<< 120) rfl (by decide) (by decide +kernel)
    refine last g (by omega) (by omega) (by simp [roomLetters]) t (by decide) (by decide) (fun hc z => ?_) fun fs he m' p' g' hp' W => ?_
    · steps []
      refine no ?_ z
      rintro ⟨gs, ⟨h, -⟩ | ⟨-, h⟩⟩
      · exact hx h
      · rw [ite_eq_right (by decide)] at h
        exact hc ⟨_, h.choose_spec.1⟩
    · steps_mem [code 7]
      exact yes_ _ (.inr ⟨hx, by rw [ite_eq_right (by decide)]; exact ⟨fs, he, rfl⟩⟩) m' p' _ g' hp' W
  · obtain ⟨g, t⟩ := lit (cs := cellText 16) (w := Nat.toU256 117 <<< 248) rfl (by decide) (by decide +kernel)
    exact plain (by decide) (by decide) g (by omega) (by omega) (by simp [cellText]) t (by decide) (by decide)
  · refine readUint_enter h (Nat.zero_le _) (fun hc => ?_) fun e he => ?_
    · steps []
      refine no ?_
      rintro ⟨gs, ⟨h, -⟩ | ⟨-, e, -, he, -⟩⟩
      · exact hx h
      · exact hc ⟨e, he⟩
    have he64 : e < 2 ^ 64 := he.1
    steps []
    refine effectText_enter hf (by omega) he64 fun m1 p1 g1 hp1 hl1 t1 => ?_
    have h1 := g1.le
    have said {gs : List Field} (h : Said 17 xs gs) : e < 7 ∧ (e = 3 → Fit (xs.drop 9)) ∧ ∃ fs, Fielded xs 0 (effectText e ++ tallyLetters) fs ∧ gs = tagless fs := by
      obtain ⟨h, -⟩ | ⟨-, e', h1, h2, h3, h4⟩ := h
      · exact absurd h hx
      · rw [← Tagged.inj he h2] at h1 h3 h4; exact ⟨h1, h3, h4⟩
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
      have gf := (((g1.trans hf (Grown.refl g1.free).extend).trans hf g2).trans hf g3)
      have ht : tallyLetters.length = 12 := rfl
      steps_mem [code 6, ↓at7]
      refine last gf (by omega) (by omega) (by rw [List.length_append]; omega) t3 (by rw [List.length_append]; omega) hcs
        (fun hc z => ?_) fun fs hfs m' p' g' hp' W => ?_
      · steps []
        exact no (fun ⟨gs, hg⟩ => hc ⟨_, (said hg).2.2.choose_spec.1⟩) z
      have h9 := he.le
      have b1 : wordOf ctx (d.toNat + 1) >>> 248 = e.toU256 := by
        rw [tag_word h (by omega), he.2.getD (i := 1) (by simp [natToBytesLE_length]), List.getD_cons_succ,
          natToBytesLE_getD _ _ _ (by omega)]
        congr 1
        clear * - he3; revert e; decide
      steps_mem [(place h (o := 1) (by omega)).1, b1, yes_eq (show e < 2 ^ 256 by omega) (show 3 < 2 ^ 256 by omega),
        (inside_check (o := 1) (l := xs.length) (by omega) (by omega)).2 (by omega)]
      by_cases h3 : e = 3
      · subst h3
        obtain ⟨_, _, h0', hfs', -⟩ := fielded_cons hfs
        rw [h0'.tag_length] at hfs'
        obtain ⟨a, b, c, ha, hb, hc⟩ := terms_amounts (o := 9) (cs := tallyLetters) hfs'
        have fit : (a < 2 ^ 112 ∧ b < 2 ^ 112 ∧ c < 2 ^ 112) ↔ Fit (xs.drop 9) := by
          refine ⟨fun ⟨h1, h2, h3⟩ o ho n hn => ?_, fun h => ⟨h 86 (by simp) a ha, h 119 (by simp) b hb, h 161 (by simp) c hc⟩⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          obtain rfl | rfl | rfl := ho
          exacts [hn.inj ha ▸ h1, hn.inj hb ▸ h2, hn.inj hc ▸ h3]
        rw [yes_is (show 3 = 3 from rfl), ← yes_is trivial]
        refine terms_enter h h9 ha hb hc (fun hn => no fun ⟨gs, hg⟩ => hn (fit.2 ((said hg).2.1 rfl))) fun hfit => ?_
        exact yes_ _ (.inr ⟨hx, 3, he3, he, fun _ => fit.1 hfit, fs, hfs, rfl⟩) m' p' _ g' hp' W
      · rw [yes_isnt h3]
        steps_mem [code 7]
        exact yes_ _ (.inr ⟨hx, e, he3, he, fun h => absurd h h3, fs, hfs, rfl⟩) m' p' _ g' hp' W
    · have h3 := effectText_none (Nat.le_of_not_lt he3)
      rw [h3] at t1
      steps_mem [t1.len]
      rw [ite_eq_right (by decide +kernel)]
      exact no (fun ⟨gs, hg⟩ => he3 (said hg).1) _
  · obtain ⟨g, t⟩ := lit (cs := cellText 18) (w := Nat.toU256 99 <<< 248) rfl (by decide) (by decide +kernel)
    exact plain (by decide) (by decide) g (by omega) (by omega) (by simp [cellText]) t (by decide) (by decide)
  · obtain ⟨g, t⟩ := lit (cs := cellText 27) (w := Nat.toU256 0x75626d6d6d6d7575 <<< 192) rfl (by decide) (by decide +kernel)
    exact plain (by decide) (by decide) g (by omega) (by omega) (by simp [cellText]) t (by decide) (by decide)
  · obtain ⟨g, t⟩ := lit (cs := cellText 28) (w := Nat.toU256 0x75756d6d757575756d <<< 184) rfl (by decide) (by decide +kernel)
    exact plain (by decide) (by decide) g (by omega) (by omega) (by simp [cellText]) t (by decide) (by decide)
  · obtain ⟨g, t⟩ := lit (cs := cellText 29) (w := Nat.toU256 0x75756d757575 <<< 208) rfl (by decide) (by decide +kernel)
    exact plain (by decide) (by decide) g (by omega) (by omega) (by simp [cellText]) t (by decide) (by decide)
  · obtain ⟨g, t⟩ := lit (cs := cellText 30) (w := Nat.toU256 117 <<< 248) rfl (by decide) (by decide +kernel)
    exact plain (by decide) (by decide) g (by omega) (by omega) (by simp [cellText]) t (by decide) (by decide)

end Knomosis.LawGate
