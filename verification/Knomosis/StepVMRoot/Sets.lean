-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Fields

/-!
Knomosis.StepVMRoot.Sets: `StepWrites.deriveWriteSet`, from the deployed
bytes, names the cells that the specification says the action writes (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence

variable {ctx : Env} {Q : Res → Prop} {m m' m₀ : Memory} {s : List U256}
  {f f₀ p : Nat} {cs : List (Option Raw)}

/-- An array that a function is filling, which began where free memory was at `f₀`. -/
structure Making (m₀ : Memory) (f₀ : Nat) (m : Memory) (f p : Nat) (cs : List (Option Raw)) :
    Prop where
  /-- What was in use before is the same. -/
  grown : Grown m₀ m f₀ f
  /-- The array so far. -/
  cells : CellsAt m f p cs
  /-- It is new. -/
  base : f₀ ≤ p

/-- **One place filled**, with a new cell where free memory began. -/
theorem Making.put {k : Nat} (h : Making m₀ f₀ m f p cs) (i : Nat) (c : Raw)
    (hi : i < cs.length) (ht : f + 96 < 2 ^ 64)
    (h64 : m'.wordAt 64 = (f + 96).toU256) (hc : Holds m' f c.1 c.2.1 c.2.2)
    (hw : m'.wordAt (p + 32 + 32 * i) = f.toU256)
    (hs : Same m m' 96 (p + 32 + 32 * i - 96))
    (hs' : Same m m' (p + 64 + 32 * i) (f - (p + 64 + 32 * i)))
    (hP : ∀ m', Making m₀ f₀ m' (f + 96) p (cs.set i (some c)) → Enter prog ctx k ⟨s, m'⟩ Q) :
    Enter prog ctx k ⟨s, m'⟩ Q := by
  have h1 := h.cells.low
  have h2 := h.base
  obtain ⟨a, b⟩ := h.cells.set h.grown.free hi ht h64 hc hw hs hs'
  exact hP _ ⟨⟨a, Nat.le_trans h.grown.le (by omega),
    h.grown.same.trans (hs.part (Nat.le_refl _) (by omega))⟩, b, h2⟩

/-- Growing memory keeps it. -/
theorem Making.extend {a n : Nat} (h : Making m₀ f₀ m f p cs) (hf : Free m₀ f₀) :
    Making m₀ f₀ (m.extend a n) f p cs :=
  ⟨h.grown.trans hf h.grown.free.extend, h.cells.grown h.grown.free.extend, h.base⟩

/-- An index into the array. -/
theorem Making.item {i : Nat} {ret : U256} (hn : m'.wordAt p = cs.length.toU256)
    (h : Making m₀ f₀ m f p cs) (hi : i < cs.length) :
    Enter prog ctx itemFn ⟨p.toU256 :: i.toU256 :: ret :: s, m'⟩ Q ↔
      Q (.returned ⟨(p + 32 + 32 * i).toU256 :: s, m'.extend p 32⟩) := by
  have h1 := h.cells.high
  have h2 := h.grown.free.top
  exact item_enter (by omega) hi hn

/-- A place is in the array. -/
macro "in_array" : tactic => `(tactic|
  first | omega | (simp only [List.length_set]; omega) | (simp; done))

/-- After the writes that make a cell and put it in place `i`: the array so far has it. -/
macro "put_cell" h:term "," i:term "," c:term "=>" h':ident : tactic => `(tactic| (
  refine Making.put $h $i $c ?_ ?_ ?_ (And.intro ?_ (And.intro ?_ ?_)) ?_ ?_ ?_ fun _ $h' => ?_
  · in_array
  · omega
  iterate 5
    · read_word
  · same_mem
  · same_mem))

/-- `_appendUniform` at one place: the signer's nonce cell, then its budget cell. -/
local macro "uniform_of" fn:num i:num j:num name:ident : command => `(
  /-- `_appendUniform` at this place: the signer's nonce cell, then its budget cell. -/
  theorem $name {signer : Nat} {ret : U256} (hf : Free m₀ f₀) (h : Making m₀ f₀ m f p cs)
      (hl : $j < cs.length) (hsg : signer < 2 ^ 64) (ht : f + 192 < 2 ^ 64)
      (hQ : ∀ m', Making m₀ f₀ m' (f + 192) p
        ((cs.set $i (some (Nat.toU256 1, signer.toU256, Nat.toU256 0))).set $j
          (some (Nat.toU256 13, signer.toU256, Nat.toU256 0))) → Q (.returned ⟨s, m'⟩)) :
      Enter prog ctx $fn ⟨p.toU256 :: signer.toU256 :: ret :: s, m⟩ Q := by
    have h1 := h.cells.low
    have h2 := h.cells.high
    have hw := h.cells.len
    have ha {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      alloc_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
        (show f + 96 < 2 ^ 64 by omega)
    steps [code $fn, h.grown.free.ptr, ha, low64 hsg, Nat.toU256_add_toU256,
      toNat_word (show f < 2 ^ 256 by omega),
      toNat_word (show f + 32 < 2 ^ 256 by omega), toNat_word (show f + 64 < 2 ^ 256 by omega)]
    rw [h.item (by read_word; exact hw) (by omega)]
    steps [toNat_word (show p + 32 + 32 * $i < 2 ^ 256 by omega)]
    put_cell h, $i, (Nat.toU256 1, signer.toU256, Nat.toU256 0) => h3
    have hw3 := h3.cells.len
    rw [h3.item hw3 (by rw [List.length_set]; omega)]
    have ha {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      alloc_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
        (show f + 96 + 96 < 2 ^ 64 by omega)
    steps [wordAt_extend, h3.grown.free.ptr, ha, low64 hsg, Nat.toU256_add_toU256,
      toNat_word (show f + 96 < 2 ^ 256 by omega), toNat_word (show f + 96 + 32 < 2 ^ 256 by omega),
      toNat_word (show f + 96 + 64 < 2 ^ 256 by omega)]
    rw [h3.item (by read_word; exact hw3) (by rw [List.length_set]; omega)]
    steps [toNat_word (show p + 32 + 32 * $j < 2 ^ 256 by omega)]
    put_cell h3, $j, (Nat.toU256 13, signer.toU256, Nat.toU256 0) => h4
    rw [h4.item h4.cells.len (by rw [List.length_set, List.length_set]; omega)]
    steps []
    exact hQ _ (h4.extend hf))

uniform_of 131 2 3 uniform2_enter
uniform_of 129 3 4 uniform3_enter
uniform_of 176 5 6 uniform5_enter

/-- **`_appendUniform`** at any place: the signer's nonce cell, then its budget cell. -/
theorem uniform_enter {i signer : Nat} {ret : U256} (hf : Free m₀ f₀) (h : Making m₀ f₀ m f p cs)
    (hl : i + 1 < cs.length) (hsg : signer < 2 ^ 64) (ht : f + 192 < 2 ^ 64)
    (hQ : ∀ m', Making m₀ f₀ m' (f + 192) p
      ((cs.set i (some (Nat.toU256 1, signer.toU256, Nat.toU256 0))).set (i + 1)
        (some (Nat.toU256 13, signer.toU256, Nat.toU256 0))) → Q (.returned ⟨s, m'⟩)) :
    Enter prog ctx 185 ⟨p.toU256 :: i.toU256 :: signer.toU256 :: ret :: s, m⟩ Q := by
  have h1 := h.cells.low
  have h2 := h.cells.high
  have hw := h.cells.len
  have ha {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    alloc_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
      (show f + 96 < 2 ^ 64 by omega)
  have hg : i.toU256.gtCheck (i + 1).toU256 = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  steps [code 185, h.grown.free.ptr, ha, low64 hsg, Nat.toU256_add_toU256,
    toNat_word (show f < 2 ^ 256 by omega),
    toNat_word (show f + 32 < 2 ^ 256 by omega), toNat_word (show f + 64 < 2 ^ 256 by omega)]
  rw [h.item (by read_word; exact hw) (by omega)]
  steps [toNat_word (show p + 32 + 32 * i < 2 ^ 256 by omega)]
  put_cell h, i, (Nat.toU256 1, signer.toU256, Nat.toU256 0) => h3
  have hw3 := h3.cells.len
  rw [h3.item hw3 (by rw [List.length_set]; omega)]
  have ha {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    alloc_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
      (show f + 96 + 96 < 2 ^ 64 by omega)
  steps [wordAt_extend, h3.grown.free.ptr, ha, low64 hsg, Nat.toU256_add_toU256, hg, ite_true,
    toNat_word (show f + 96 < 2 ^ 256 by omega), toNat_word (show f + 96 + 32 < 2 ^ 256 by omega),
    toNat_word (show f + 96 + 64 < 2 ^ 256 by omega)]
  rw [h3.item (by read_word; exact hw3) (by rw [List.length_set]; omega)]
  steps [toNat_word (show p + 32 + 32 * (i + 1) < 2 ^ 256 by omega)]
  put_cell h3, (i + 1), (Nat.toU256 13, signer.toU256, Nat.toU256 0) => h4
  rw [h4.item h4.cells.len (by rw [List.length_set, List.length_set]; omega)]
  steps []
  exact hQ _ (h4.extend hf)

/-- Two less than a length, and that it is less. -/
theorem two_less {n : Nat} (hn : n + 2 < 2 ^ 64) :
    (n + 2).toU256 + ~~~ Nat.toU256 1 = n.toU256 ∧ n.toU256.gtCheck (n + 2).toU256 = 0 :=
  ⟨eq_word (by
    rw [show ~~~ Nat.toU256 1 = Nat.toU256 (2 ^ 256 - 2) by decide +kernel, U256.toNat_add,
      toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]; omega),
  U256.gtCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)⟩

/-- `_appendUniform` in the last two of `n + 2` places. -/
macro "uniform_last" h:term "," i:num "," hf:term "," hsg:term "=>" h':ident : tactic => `(tactic| (
  have hb1 := ($h).cells.low
  have hb2 := ($h).cells.high
  have hw := ($h).cells.len
  simp only [List.length_set, List.length_replicate] at hb2 hw
  steps_lit [code 86, toNat_word (show _ < 2 ^ 256 from Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hb2))
      ($h).grown.free.top) (by decide)), hw, (two_less (n := $i) (by decide)).1,
    (two_less (n := $i) (by decide)).2]
  refine uniform_enter (i := $i) $hf (($h).extend $hf |>.extend $hf) (by simp) $hsg (by omega)
    fun _ $h' => ?_
  steps []))

/-- `out[i]` with a constant `i`. -/
local macro "index_of" fn:num i:num name:ident : command => `(
  /-- `out[i]` for this `i`. -/
  theorem $name {ret : U256} (hn : m'.wordAt p = cs.length.toU256)
      (h : Making m₀ f₀ m f p cs) (hi : $i < cs.length) :
      Enter prog ctx $fn ⟨p.toU256 :: ret :: s, m'⟩ Q ↔
        Q (.returned ⟨(p + 32 + 32 * $i).toU256 :: s, m'.extend p 32⟩) := by
    have h1 := h.cells.high
    have h2 := h.grown.free.top
    have hlt : ((Nat.toU256 $i).ltCheck cs.length.toU256).eqCheck 0 = 0 :=
      U256.eqCheck_eq_zero_iff.mpr (U256.ltCheck_ne_zero_of_toNat_lt (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega))
    steps [code $fn, toNat_word (show p < 2 ^ 256 by omega), hn, hlt, Nat.toU256_add_toU256,
      ite_true]
    rw [show ∀ k, k + p = p + k from fun k => Nat.add_comm k p])

index_of 126 1 index1
index_of 128 2 index2
index_of 175 3 index3
index_of 171 4 index4
index_of 173 5 index5
index_of 177 7 index7

/-- `out[6]`. -/
theorem item6 {ret : U256} (hn : m'.wordAt p = cs.length.toU256)
    (h : Making m₀ f₀ m f p cs) (hi : 6 < cs.length) :
    Enter prog ctx itemFn ⟨p.toU256 :: Nat.toU256 6 :: ret :: s, m'⟩ Q ↔
      Q (.returned ⟨(p + 32 + 32 * 6).toU256 :: s, m'.extend p 32⟩) := h.item hn hi

/-- `out[7]`. -/
theorem item7 {ret : U256} (hn : m'.wordAt p = cs.length.toU256)
    (h : Making m₀ f₀ m f p cs) (hi : 7 < cs.length) :
    Enter prog ctx itemFn ⟨p.toU256 :: Nat.toU256 7 :: ret :: s, m'⟩ Q ↔
      Q (.returned ⟨(p + 32 + 32 * 7).toU256 :: s, m'.extend p 32⟩) := h.item hn hi

/-- `out[0]`. -/
theorem index0 {ret : U256} (hn : m'.wordAt p = cs.length.toU256)
    (h : Making m₀ f₀ m f p cs) (hi : 0 < cs.length) :
    Enter prog ctx 132 ⟨p.toU256 :: ret :: s, m'⟩ Q ↔
      Q (.returned ⟨(p + 32 + 32 * 0).toU256 :: s, m'.extend p 32⟩) := by
  rw [show p + 32 + 32 * 0 = p + 32 from rfl]
  have h1 := h.cells.high
  have h2 := h.grown.free.top
  have hne : cs.length.toU256.eqCheck 0 = 0 :=
    U256.eqCheck_eq_zero_iff.mpr fun e => by
      have e := congrArg U256.toNat e
      rw [toNat_word (by omega)] at e
      exact absurd (show cs.length = 0 from e) (by omega)
  steps [code 132, toNat_word (show p < 2 ^ 256 by omega), hn, hne, Nat.toU256_add_toU256,
    ite_true, Nat.add_comm]

end Knomosis.StepVMRoot
