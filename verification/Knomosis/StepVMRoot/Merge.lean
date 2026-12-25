-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Rooms
import Knomosis.StepVMRoot.ReadSet

/-!
Knomosis.StepVMRoot.Merge: the contract puts both lists of cells into one
array: the cells that the action writes, and then those it only reads (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof

variable {ctx : CallContext} {Q : Res → Prop} {m m' m₀ : Memory} {s : List U256}
  {f f₀ p q : Nat} {cs : List (Option Raw)} {vs ws rs : List Raw}

/-- An index into an array that is there. -/
theorem CellsAt.item {i : Nat} {ret : U256} (h : CellsAt m f p cs) (hi : i < cs.length)
    (ht : f < 2 ^ 64) :
    Enter prog ctx itemFn ⟨p.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(p + 32 + 32 * i).toU256 :: s, m.extend p 32⟩) := by
  have h1 := h.high
  exact item_enter (by omega) hi h.len

/-- An array of `vs` in which the first `i` places are filled. -/
def filled (vs : List Raw) (i : Nat) : List (Option Raw) :=
  (vs.take i).map some ++ List.replicate (vs.length - i) none

theorem filled_length (vs : List Raw) (i : Nat) : (filled vs i).length = vs.length := by
  simp only [filled, List.length_append, List.length_map, List.length_take, List.length_replicate]
  omega

theorem filled_zero (vs : List Raw) : filled vs 0 = List.replicate vs.length none := by
  simp [filled]

theorem filled_all (vs : List Raw) : filled vs vs.length = vs.map some := by simp [filled]

/-- One more place filled. -/
theorem filled_set {vs : List Raw} {i : Nat} (h : i < vs.length) :
    (filled vs i).set i (some vs[i]) = filled vs (i + 1) := by
  refine List.ext_getElem? fun j => ?_
  simp only [filled, List.getElem?_set, List.getElem?_append, List.length_append, List.length_map,
    List.length_take, List.length_replicate, List.getElem?_map, List.getElem?_take,
    List.getElem?_replicate]
  rcases Nat.lt_trichotomy i j with hj | rfl | hj
  · grind
  · grind
  · grind

/-- Two words added, as the compiler does. -/
theorem sum_enter {x y : Nat} {ret : U256} (h : x + y < 2 ^ 256) :
    Enter prog ctx 128 ⟨x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(x + y).toU256 :: s, m⟩) := by
  have e : x.toU256 + y.toU256 = (x + y).toU256 := Nat.toU256_add_toU256 ..
  have hg : x.toU256.gtCheck (x + y).toU256 = 0 := U256.gtCheck_eq_zero_of_toNat_le (by
    rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  steps [code 128, e, hg, ite_true]

set_option maxRecDepth 4000 in
/-- Where the loop for the cells that are written begins. -/
theorem at_writes {q : St} : Ends prog ctx t_0ffc_c22 q Q ↔ Enter prog ctx 166 q Q :=
  (Enter.of (show prog[166]? = some t_0ffc_c22 from rfl)).symm

set_option maxRecDepth 4000 in
/-- Where the loop for the cells that are only read begins. -/
theorem at_reads {q : St} : Ends prog ctx t_1007_c166 q Q ↔ Enter prog ctx 153 q Q :=
  (Enter.of (show prog[153]? = some t_1007_c166 from rfl)).symm

/-- The loop that copies the cells an action writes. -/
theorem copy_writes {x64 act pre rp a : U256} (hf : Free m f) (hp : CellsAt m f p (ws.map some))
    (hv : ∀ i (h : i < ws.length), ∃ h' : i < vs.length, vs[i] = ws[i])
    (hQ : ∀ m', Making m f m' f₀ q (filled vs ws.length) →
      Enter prog ctx 153 ⟨Nat.toU256 0 :: act :: pre :: rp :: q.toU256 :: x64 ::
        ws.length.toU256 :: a :: s, m'⟩ Q) :
    ∀ (k i : Nat) (m' : Memory), i + k = ws.length → Making m f m' f₀ q (filled vs i) →
      Enter prog ctx 166 ⟨i.toU256 :: p.toU256 :: act :: pre :: rp :: q.toU256 :: x64 ::
        ws.length.toU256 :: a :: s, m'⟩ Q := by
  have hp1 := hp.high
  have hp2 := hp.low
  rw [List.length_map] at hp1
  intro k
  induction k with
  | zero =>
    intro i m' hi h
    have hin : i = ws.length := by omega
    have ht := h.grown.free.top
    have hle := h.grown.le
    subst hin
    steps_lit [code 166, lt_len (show ws.length < 2 ^ 256 by omega) (show ws.length < 2 ^ 256 by omega) (Nat.le_refl _), ↓at_reads]
    exact hQ m' h
  | succ k ih =>
    intro i m' hi h
    have ht := h.grown.free.top
    have hle := h.grown.le
    obtain ⟨hv1, hv2⟩ := hv i (by omega)
    have hcl := h.cells.high
    rw [filled_length] at hcl
    have hlt : ¬ i.toU256.ltCheck ws.length.toU256 = 0 := U256.ltCheck_ne_zero_of_toNat_lt (by
      rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    have hp' := hp.grown h.grown
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := hp.cells i (by rw [List.length_map]; omega) ws[i]
      (by rw [List.getElem?_map, List.getElem?_eq_getElem]; rfl)
    steps [code 166, hlt, ↓reduceIte]
    have hb := h.base
    have hq : (p + 32 + 32 * i).toU256.toNat = p + 32 + 32 * i := toNat_word (by omega)
    have hq' : (q + 32 + 32 * i).toU256.toNat = q + 32 + 32 * i := toNat_word (by omega)
    have hc : m'.wordAt (p + 32 + 32 * i) = c.toU256 := (h.grown.same.wordAt (by omega) (by omega)).trans hc1
    have hl := (h.cells.len).trans (by rw [filled_length])
    rw [hp'.item (by rw [List.length_map]; omega) ht]
    steps [hq, wordAt_extend, hc]
    rw [Making.item (by read_word; exact h.cells.len) h (by rw [filled_length]; exact hv1)]
    steps [hq']
    refine Making.place h i ws[i] (by rw [filled_length]; exact hv1) (hc4.grown h.grown (by omega) hc3)
      hc2.1 (.inr (Nat.le_trans hc3 hb)) (Nat.le_trans hc3 hle) (by read_word) (by read_word) (by same_mem) (by same_mem)
      fun m2 h2 => ?_
    rw [← hv2, filled_set hv1] at h2
    rw [Making.item h2.cells.len h2 (by rw [filled_length]; exact hv1)]
    steps [Nat.toU256_add_toU256]
    exact ih (i + 1) _ (by omega) (h2.extend hf)

set_option maxRecDepth 4000 in
/-- Where the count of the distinct cells begins. -/
theorem at_count {q : St} : Ends prog ctx t_104c_c153 q Q ↔ Enter prog ctx 167 q Q :=
  (Enter.of (show prog[167]? = some t_104c_c153 from rfl)).symm

/-- The loop that copies the cells an action only reads, after the first `n`. -/
theorem copy_reads {x64 act pre a : U256} {n : Nat} (hf : Free m f)
    (hp : CellsAt m f p (rs.map some)) (hn : vs.length = n + rs.length)
    (hv : ∀ i (h : i < rs.length), vs[n + i] = rs[i])
    (hQ : ∀ m', Making m f m' f₀ q (vs.map some) →
      Enter prog ctx 167 ⟨Nat.toU256 0 :: pre :: x64 :: n.toU256 :: q.toU256 :: act ::
        Nat.toU256 0 :: p.toU256 :: q.toU256 :: x64 :: n.toU256 :: a :: s, m'⟩ Q) :
    ∀ (k i : Nat) (m' : Memory), i + k = rs.length → Making m f m' f₀ q (filled vs (n + i)) →
      Enter prog ctx 153 ⟨i.toU256 :: act :: pre :: p.toU256 :: q.toU256 :: x64 ::
        n.toU256 :: a :: s, m'⟩ Q := by
  have hp1 := hp.high
  have hp2 := hp.low
  rw [List.length_map] at hp1
  intro k
  induction k with
  | zero =>
    intro i m' hi h
    have ht := h.grown.free.top
    have hle := h.grown.le
    have hl := (hp.grown h.grown).len
    rw [List.length_map] at hl
    have hz : ¬ (i.toU256.ltCheck rs.length.toU256).eqCheck 0 = 0 := by
      rw [lt_len (show i < 2 ^ 256 by omega) (show rs.length < 2 ^ 256 by omega) (by omega)]
      decide +kernel
    steps [code 153, toNat_word (show p < 2 ^ 256 by omega), hl, hz, ↓reduceIte, ↓at_count]
    rw [show n + i = vs.length by omega, filled_all] at h
    exact hQ _ (h.extend hf)
  | succ k ih =>
    intro i m' hi h
    have ht := h.grown.free.top
    have hle := h.grown.le
    have hv2 := hv i (by omega)
    have hcl := h.cells.high
    rw [filled_length] at hcl
    have hlt : ¬ i.toU256.ltCheck rs.length.toU256 = 0 := U256.ltCheck_ne_zero_of_toNat_lt (by
      rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    have hz : (i.toU256.ltCheck rs.length.toU256).eqCheck 0 = 0 := U256.eqCheck_eq_zero_iff.mpr hlt
    have hp' := hp.grown h.grown
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := hp.cells i (by rw [List.length_map]; omega) rs[i]
      (by rw [List.getElem?_map, List.getElem?_eq_getElem]; rfl)
    have hb := h.base
    have hq : (p + 32 + 32 * i).toU256.toNat = p + 32 + 32 * i := toNat_word (by omega)
    have hq' : (q + 32 + 32 * (n + i)).toU256.toNat = q + 32 + 32 * (n + i) := toNat_word (by omega)
    have hc : m'.wordAt (p + 32 + 32 * i) = c.toU256 :=
      (h.grown.same.wordAt (by omega) (by omega)).trans hc1
    have hl := hp'.len
    rw [List.length_map] at hl
    steps [code 153, toNat_word (show p < 2 ^ 256 by omega), hl, hz, ite_true]
    rw [(hp'.grown h.grown.free.extend).item (by rw [List.length_map]; omega) ht]
    steps [hq, wordAt_extend, hc, sum_enter (show n + i < 2 ^ 256 by omega)]
    rw [Making.item (by read_word; exact h.cells.len) h (by rw [filled_length]; omega)]
    steps [hq']
    refine Making.place h (n + i) rs[i] (by rw [filled_length]; omega)
      (hc4.grown h.grown (by omega) hc3)
      hc2.1 (.inr (Nat.le_trans hc3 hb)) (Nat.le_trans hc3 hle) (by read_word) (by read_word)
      (by same_mem) (by same_mem) fun m2 h2 => ?_
    rw [← hv2, filled_set (by omega)] at h2
    rw [Making.item h2.cells.len h2 (by rw [filled_length]; omega)]
    steps [Nat.toU256_add_toU256]
    exact ih (i + 1) _ (by omega) (h2.extend hf)

/-- **Both lists in one array**: the cells written, then those only read. -/
theorem merge {x64 act pre a : U256} {rp : Nat} (hf : Free m f)
    (hw : CellsAt m f p (ws.map some)) (hr : CellsAt m f rp (rs.map some))
    (ht : f + 32 + 128 * (ws.length + rs.length) < 2 ^ 64)
    (hQ : ∀ m' q, Making m f m' (f + 32 + 128 * (ws.length + rs.length)) q ((ws ++ rs).map some) →
      Enter prog ctx 167 ⟨Nat.toU256 0 :: pre :: x64 :: ws.length.toU256 :: q.toU256 :: act ::
        Nat.toU256 0 :: rp.toU256 :: q.toU256 :: x64 :: ws.length.toU256 :: a :: s, m'⟩ Q) :
    Enter prog ctx 22 ⟨pre :: rp.toU256 :: p.toU256 :: x64 :: act :: a :: s, m⟩ Q := by
  have h1 := hw.high
  have h2 := hr.high
  have l1 := hw.len
  have l2 := hr.len
  rw [List.length_map] at h1 h2 l1 l2
  steps [code 22, toNat_word (show p < 2 ^ 256 by omega), toNat_word (show rp < 2 ^ 256 by omega),
    wordAt_extend, l1, l2, sum_enter (show ws.length + rs.length < 2 ^ 256 by omega)]
  have g0 := hf.extend (a := p) (n := 32)
  have g0 := g0.trans hf (g0.free.extend (a := rp) (n := 32))
  refine newArray g0.free ht fun m1 g1 c1 => ?_
  have k0 : Making m f m1 _ f (filled (ws ++ rs) 0) :=
    ⟨g0.trans hf g1, by rwa [filled_zero, List.length_append], Nat.le_refl _⟩
  steps [↓at_writes]
  refine copy_writes hf hw (fun i h => ⟨by rw [List.length_append]; omega,
    List.getElem_append_left h⟩) (fun m2 k2 => ?_) ws.length 0 m1 (by omega) k0
  exact copy_reads hf hr (by rw [List.length_append])
    (fun i h => by rw [List.getElem_append_right (by omega)]; congr 1; omega) (fun m3 k3 => hQ m3 f k3)
    rs.length 0 m2 (by omega) k2

end Knomosis.StepVMRoot
