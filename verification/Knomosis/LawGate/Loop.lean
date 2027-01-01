-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.LawGate.Entry

/-!
Knomosis.LawGate.Loop: each cell that a law reads is copied to its place, and
the words of its fields are listed (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret d : U256} {f f' p W : Nat}
  {k signer pos n q : Nat} {xs : Bytes} {cs : Nat → Raw × Bytes} {room : Prop} [Decidable room]
  {P R : Nat → Nat} {v : Nat → Bytes} {gs : Nat → List Field}

/-! ### The array of the words -/

/-- A place for words does not hold a value. -/
theorem _root_.Knomosis.StepLaws.Table.apart_rows (t : Table m f 128 P v) (past : ∀ i < 16, P i = 96 ∨ W + 512 ≤ P i) (hW : 640 ≤ W) (hf : W + 512 ≤ f) {i : Nat} (hi : i < 16) (w : U256) :
    Table (m.write (W + 32 * i) w.toBytes) f 128 P v where
  free := ⟨(wordAt_other (by omega)).trans t.free.ptr, t.free.low, t.free.top, (wordAt_other (by omega)).trans t.free.zero⟩
  low := t.low
  high := t.high
  ptr j hj := (wordAt_other (by omega)).trans (t.ptr j hj)
  held j hj := by
    have h := t.held j hj
    exact ⟨h.str.same (Same.word (by rcases past j hj with e | e <;> rcases t.place j hj with ⟨e1, e2⟩ | e1 <;> simp_all <;> omega)), h.low, h.high⟩
  place := t.place
  apart := t.apart

/-- **The words of one more cell.** -/
theorem Rows.set (r : Rows m f W R gs) {i q : Nat} (hi : i < 16) {g : List Field} (w : Words m (W + 512) f q g) :
    Rows (m.write (W + 32 * i) q.toU256.toBytes) f W (fun l => if l = i then q else R l) (fun l => if l = i then g else gs l) where
  low := r.low
  high := r.high
  ptr j hj := by
    by_cases e : j = i
    · subst e; rw [wordAt_same rfl, ite_eq_left rfl]
    · rw [wordAt_other (by omega), r.ptr j hj, ite_eq_right e]
  words j hj := by
    have keep {q' : Nat} {g' : List Field} (w' : Words m (W + 512) f q' g') : Words (m.write (W + 32 * i) q.toU256.toBytes) (W + 512) f q' g' := by
      have := r.low
      obtain ⟨h1, h2, h3⟩ := w'
      rcases h3 with ⟨rfl, rfl⟩ | ⟨h3, h4⟩
      · exact ⟨nofun, (wordAt_other (by omega)).trans h2, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨fun t n e => by
          have ht : t < g'.length := Nat.lt_of_not_le fun h => by rw [List.getElem?_eq_none h] at e; cases e
          rw [wordAt_other (by omega)]; exact h1 t n e, (wordAt_other (by omega)).trans h2, .inr ⟨h3, h4⟩⟩
    split
    · exact keep w
    · exact keep (r.words j hj)

/-- Words past a place are past a lower one. -/
theorem Words.lower {a a' b q : Nat} {g : List Field} (h : Words m a b q g) (ha : a' ≤ a) : Words m a' b q g :=
  ⟨h.listed, h.size, h.place.imp id fun e => ⟨by omega, e.2⟩⟩

/-! ### The loop over the cells -/

/-- **One more cell**: its value is copied, then its words are listed. -/
theorem Got.add (t : Got k xs m f W q P R v gs) {j f1 f2 q' : Nat} {M M' : Memory} {x : Bytes} {g : List Field} (h15 : 15 ≤ j) (hj : j < 31) (hf : f < 2 ^ 63)
    (g2 : Grown m M f f1) (h2 : Held M f1 f x) (g3 : Grown (M.write (128 + 32 * (j - 15)) f.toU256.toBytes) M' f1 f2) (w : Words M' f1 f2 q' g) (hg : Said j x g) :
    Got k xs (M'.write (W + 32 * (j - 15)) q'.toU256.toBytes) f2 W q (fun l => if l = j - 15 then f else P l) (fun l => if l = j - 15 then q' else R l)
      (upd v (j - 15) x) (fun l => if l = j - 15 then g else gs l) := by
  have hW := t.rows.low
  have hW' := t.rows.high
  have hg2 := g2.le
  have hg3 := g3.le
  have t3 := (t.values.set (i := j - 15) (by omega) g2 h2 (.inl (Nat.le_refl _))).grown g3
  have past : ∀ l < 16, (if l = j - 15 then f else P l) = 96 ∨ W + 512 ≤ if l = j - 15 then f else P l := fun l hl => by
    split
    · exact .inr hW'
    · exact t.past l hl
  have s2 : Same m (M.write (128 + 32 * (j - 15)) f.toU256.toBytes) 640 (f - 640) := (g2.same.part (by omega) (by omega)).trans (Same.word (.inr (by omega)))
  have z2 : (M.write (128 + 32 * (j - 15)) f.toU256.toBytes).wordAt 96 = m.wordAt 96 := (wordAt_other (by omega)).trans (g2.same.wordAt (by omega) (by omega))
  have s3 : Same (M.write (128 + 32 * (j - 15)) f.toU256.toBytes) M' 640 (f1 - 640) := g3.same.part (by omega) (by omega)
  have z3 : M'.wordAt 96 = (M.write (128 + 32 * (j - 15)) f.toU256.toBytes).wordAt 96 := g3.same.wordAt (by omega) (by omega)
  have hw : (M'.write (W + 32 * (j - 15)) q'.toU256.toBytes).wordAt 96 = M'.wordAt 96 := wordAt_other (by omega)
  have sw : Same M' (M'.write (W + 32 * (j - 15)) q'.toU256.toBytes) 640 (W - 640) := Same.word (.inl (by omega))
  refine ⟨t3.apart_rows past hW (by omega) (by omega) _, ((t.rows.same s2 z2 hg2).same s3 z3 hg3).set (by omega) (w.lower (by omega)), fun l hl => ?_, past,
    t.given.same ((s2.part (by omega) (by omega)).trans ((s3.part (by omega) (by omega)).trans sw)) (hw.trans (z3.trans z2)) (Nat.le_refl _)⟩
  dsimp only [upd]
  split
  · next e => subst e; rw [show j - 15 + 15 = j by omega]; exact hg
  · exact t.said l hl

/-- The sixteen values after the first `i` cells: those that a law reads. -/
def gateValues (cs : Nat → Raw × Bytes) : Nat → Nat → Bytes
  | 0 => fun _ => []
  | i + 1 => if (cs i).1.1.toNat ∈ cellKinds then upd (gateValues cs i) ((cs i).1.1.toNat - 15) (cs i).2 else gateValues cs i

theorem gateValues_mem {i j : Nat} (hj : (cs i).1.1 = j.toU256) (hj' : j < 31) (hk : j ∈ cellKinds) :
    gateValues cs (i + 1) = upd (gateValues cs i) (j - 15) (cs i).2 := by
  rw [gateValues, hj, toNat_word (by omega), ite_eq_left hk]

/-- **The place of a cell's kind.** -/
theorem less_enter {j : Nat} (h : 15 ≤ j) (hj : j < 256) : Enter prog ctx 67 ⟨j.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(j - 15).toU256 :: s, m⟩) := by
  have e : j.toU256.and (Nat.toU256 255) = j.toU256 := kind_byte' hj
  have e' : (Nat.toU256 255).and j.toU256 = j.toU256 := kind_byte hj
  steps [code 67, e, e']
  rw [show j.toU256 + ~~~ Nat.toU256 14 = (j - 15).toU256 from sub_lit (k := 14) (by omega) (by omega)]
  rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]

set_option maxRecDepth 8000 in
/-- **One turn of the loop.** -/
theorem cell_enter {i : Nat} (h : Question ctx k xs signer pos cs n room) (hi : i < n)
    {j : Nat} (hj : (cs i).1.1 = j.toU256) (hj' : j < 31) (hlen : (cs i).2.length < 2 ^ 25) (hff : f + 2 ^ 26 < 2 ^ 63)
    (t : Got k xs m f W q P R (gateValues cs i) gs)
    (no : j ∈ cellKinds → (¬ ∃ g, Said j (cs i).2 g) → ∀ z, Q (.reverted z))
    (hQ : (j ∈ cellKinds → ∃ g, Said j (cs i).2 g) → ∀ M f' P' R' gs', f ≤ f' → f' ≤ f + 2 ^ 26 → Got k xs M f' W q P' R' (gateValues cs (i + 1)) gs' →
      Enter prog ctx 71 ⟨(i + 1).toU256 :: asked xs.length n pos W q ret s, M⟩ Q) :
    Enter prog ctx 71 ⟨i.toU256 :: asked xs.length n pos W q ret s, m⟩ Q := by
  have hs := h.short
  have hc := h.places
  have hin := h.high i hi
  have hO : cellsAt xs.length ≤ cellPlace xs.length cs n i := by unfold cellPlace; omega
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  have kind {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := byte_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
    ((h.cellKind i hi).trans hj) (by omega) (by omega)
  have e : j.toU256.and (Nat.toU256 255) = j.toU256 := kind_byte' (show j < 256 by omega)
  have e' : (Nat.toU256 255).and j.toU256 = j.toU256 := kind_byte (show j < 256 by omega)
  have skip {M : Memory} (hk : j ∉ cellKinds) (t : Got k xs M f W q P R (gateValues cs i) gs) : Enter prog ctx 4 ⟨i.toU256 :: Nat.toU256 1 :: asked xs.length n pos W q ret s, M⟩ Q := by
    steps [code 4, asked, Nat.toU256_add_toU256]
    refine hQ (fun h => absurd h hk) M f P R gs (Nat.le_refl _) (by omega) ?_
    rw [gateValues, ite_eq_right (by rw [hj, toNat_word (by omega)]; exact hk)]
    exact t
  have copy {M : Memory} {w : U256} (hk : j ∈ cellKinds) (t : Got k xs M f W q P R (gateValues cs i) gs) : Enter prog ctx 3 ⟨w :: Nat.toU256 0 :: n.toU256 :: i.toU256 :: Nat.toU256 128 :: j.toU256 ::
      (cellsAt xs.length).toU256 :: i.toU256 :: Nat.toU256 1 :: asked xs.length n pos W q ret s, M⟩ Q := by
    have h15 : 15 ≤ j := by
      simp only [cellKinds, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
    have high := t.values.high
    steps_mem [code 3, asked, cell_opened h hi, cell_string h hi, less_enter h15 (show j < 256 by omega)]
    refine copy_enter t.values.free (by omega) (by omega) (e := ctx.calldata.length) (by omega) (by omega) fun M2 g2 h2 => ?_
    rw [slice_bytes (h.held i hi) (by omega)] at h2
    have slot {C : Nat} {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      slot_enter (ctx := ctx) (m := M) (a := C) (ret := r) (s := s') (Q := Q') (i := j - 15) (by omega)
    have d8 : (Nat.toU256 255).and (j - 15).toU256 = (j - 15).toU256 := kind_byte (show j - 15 < 256 by omega)
    have d8' : (j - 15).toU256.and (Nat.toU256 255) = (j - 15).toU256 := kind_byte' (show j - 15 < 256 by omega)
    have t2 := t.values.set (i := j - 15) (by omega) g2 h2 (.inl (Nat.le_refl _))
    have hg2 := g2.le
    have hW := t.rows.high
    steps_mem [d8, d8', slot, toNat_word (show 128 + 32 * (j - 15) < 2 ^ 256 by omega), cell_opened h hi, cell_string h hi]
    refine cellWords_enter hk (h.held i hi) t2.free (by omega) (no hk) fun g hg M3 p3 q3 g3 hp3 w3 => ?_
    steps_mem [less_enter h15 (show j < 256 by omega), d8, d8', slot]
    have hg3 := g3.le
    have eW : (W + 32 * (j - 15)).toU256.toNat = W + 32 * (j - 15) := toNat_word (by omega)
    rw [show M3.write (W + 32 * (j - 15)) q3.toU256.toBytes = M3.write (W + 32 * (j - 15)).toU256.toNat q3.toU256.toBytes by rw [eW]]
    rw [eW]
    refine hQ (fun _ => ⟨g, hg⟩) _ p3 _ _ _ (by omega) (by omega) (gateValues_mem hj hj' hk ▸ t.add h15 hj' (by omega) g2 h2 g3 w3 hg)
  refine (code 71).2 ?_
  steps [asked]
  rw [ite_eq_right hlt]
  steps [cell_opened h hi, kind]
  by_cases h15 : j < 15
  · rw [e, yes_lt (by omega) (by omega), yes_is h15]
    rw [ite_eq_left (by decide +kernel), ite_eq_right (by decide +kernel)]
    exact skip (by simp only [cellKinds, List.mem_cons, List.not_mem_nil, or_false]; omega) t
  · rw [e, yes_lt (by omega) (by omega), yes_isnt h15]
    rw [ite_eq_right (by decide +kernel), yes_lt (by omega) (by omega)]
    by_cases h19 : j < 19
    · rw [yes_is h19, ite_eq_left (by decide +kernel)]
      rw [show (Nat.toU256 1).eqCheck 0 = Nat.toU256 0 by decide +kernel]
      exact copy (by simp only [cellKinds, List.mem_cons, List.not_mem_nil, or_false]; omega) t
    · rw [yes_isnt h19, ite_eq_right (by decide +kernel)]
      refine (code 5).2 ?_
      steps []
      rw [yes_lt (by omega) (by omega)]
      by_cases h27 : j < 27
      · rw [yes_is h27]
        steps [code 3]
        exact skip (by simp only [cellKinds, List.mem_cons, List.not_mem_nil, or_false]; omega) t
      · rw [yes_isnt h27]
        exact copy (by simp only [cellKinds, List.mem_cons, List.not_mem_nil, or_false]; omega) t

/-- **One of the sixteen values**: that of the cells of its kind, if they hold one. -/
theorem gateValues_at {i : Nat} {w : Bytes} (hm : i + 15 ∈ cellKinds) (h : ∀ l < n, (cs l).1.1.toNat = i + 15 → (cs l).2 = w)
    (h0 : (∀ l < n, (cs l).1.1.toNat ≠ i + 15) → w = []) : gateValues cs n i = w := by
  have step : ∀ l ≤ n, ((∃ t < l, (cs t).1.1.toNat = i + 15) → gateValues cs l i = w) ∧
      ((∀ t < l, (cs t).1.1.toNat ≠ i + 15) → gateValues cs l i = []) := by
    intro l
    induction l with
    | zero => exact fun _ => ⟨fun ⟨t, ht, _⟩ => absurd ht (Nat.not_lt_zero _), fun _ => rfl⟩
    | succ l ih =>
      intro hl
      obtain ⟨h1, h2⟩ := ih (by omega)
      by_cases e : (cs l).1.1.toNat = i + 15
      · refine ⟨fun _ => ?_, fun hn => absurd e (hn l (by omega))⟩
        rw [gateValues, e, ite_eq_left hm, upd, ite_eq_left (by omega), h l (by omega) e]
      · have hs : gateValues cs (l + 1) i = gateValues cs l i := by
          rw [gateValues]
          split
          · next hk =>
            have : 15 ≤ (cs l).1.1.toNat := by
              simp only [cellKinds, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
            rw [upd, ite_eq_right (by omega)]
          · rfl
        rw [hs]
        refine ⟨fun ⟨t, ht, hk⟩ => h1 ⟨t, ?_, hk⟩, fun hn => h2 fun t ht => hn t (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
        · exact ht
        · exact absurd hk e
  by_cases e : ∃ l < n, (cs l).1.1.toNat = i + 15
  · exact (step n (Nat.le_refl _)).1 e
  · have hn : ∀ l < n, (cs l).1.1.toNat ≠ i + 15 := fun l hl hk => e ⟨l, hl, hk⟩
    rw [(step n (Nat.le_refl _)).2 hn, h0 hn]

/-- **The loop**: each cell that a law reads is one, and the sixteen values are those of the cells. -/
theorem cells_enter (h : Question ctx k xs signer pos cs n room) (hn : n ≤ 64) (hW : W < 2 ^ 32)
    (hj : ∀ i < n, ∃ j < 31, (cs i).1.1 = j.toU256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (no : ∀ i < n, (cs i).1.1.toNat ∈ cellKinds → (¬ ∃ g, Said (cs i).1.1.toNat (cs i).2 g) → ∀ z, Q (.reverted z))
    (hQ : (∀ i < n, (cs i).1.1.toNat ∈ cellKinds → ∃ g, Said (cs i).1.1.toNat (cs i).2 g) → ∀ M f P R gs, f ≤ 2 ^ 34 → Got k xs M f W q P R (gateValues cs n) gs →
      Enter prog ctx 71 ⟨n.toU256 :: asked xs.length n pos W q ret s, M⟩ Q) :
    ∀ (r i f : Nat) (P R : Nat → Nat) (gs : Nat → List Field) (M : Memory), r + i = n → f ≤ 2 ^ 32 + 2 ^ 26 * i → Got k xs M f W q P R (gateValues cs i) gs →
      (∀ l < i, (cs l).1.1.toNat ∈ cellKinds → ∃ g, Said (cs l).1.1.toNat (cs l).2 g) →
      Enter prog ctx 71 ⟨i.toU256 :: asked xs.length n pos W q ret s, M⟩ Q := by
  intro r
  induction r with
  | zero =>
    intro i f P R gs M hi hf t hs
    obtain rfl : i = n := by omega
    exact hQ hs M f P R gs (by omega) t
  | succ r ih =>
    intro i f P R gs M hi hf t hs
    obtain ⟨j, hj1, hj3⟩ := hj i (by omega)
    have e : (cs i).1.1.toNat = j := by rw [hj3, toNat_word (by omega)]
    have no := no i (by omega)
    rw [e] at no
    refine cell_enter h (by omega) hj3 hj1 (hlen i (by omega)) (by omega) t no fun hg M' f' P' R' gs' hf0 hf' t' => ?_
    refine ih (i + 1) f' P' R' gs' M' (by omega) (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.le_trans hf' (Nat.add_le_add_right hf _)) t' fun l hl => ?_
    by_cases el : l = i
    · subst el; rw [e]; exact hg
    · exact hs l (by omega)

end Knomosis.LawGate
