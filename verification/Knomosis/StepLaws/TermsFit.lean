-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Words
import Knomosis.StepVMRoot.Derive
import Knomosis.StepVMRoot.Terms

/-!
Knomosis.StepLaws.TermsFit: `DealSteps.termsFit` says whether a deal can hold
the three amounts of its terms (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}

gather_of 32 348 gather348
gather_of 32 328 gather328
gather_of 32 329 gather329

/-- What a reader sees where an amount is. -/
theorem amount_there {o n : Nat} (h : BytesIn ctx d xs) (hn : Tagged xs o 6 32 n) :
    o + 33 ≤ xs.length ∧ wordOf ctx (d.toNat + o) >>> 248 - Nat.toU256 6 = 0 ∧
      gather (wordOf ctx (d.toNat + o + 1)) 32 = n.toU256 := by
  have hl := hn.le
  refine ⟨hl, ?_, hn.gather h (by omega)⟩
  rw [tag_word h (by omega)]
  exact (tag_sub (t := 6)).2 (hn.2.getD (i := 0) (by simp))

/-- The end of the bytes in the call data. -/
theorem _root_.Knomosis.StepVMRoot.BytesIn.from {d' : U256} {b : Nat} (h : BytesIn ctx d xs)
    (hd : d'.toNat = d.toNat + b) (hb : b ≤ xs.length) : BytesIn ctx d' (xs.drop b) := by
  have := h.part hd (l := xs.length - b) (by omega)
  rwa [List.take_of_length_le (by simp)] at this

/-- Whether the three amounts of the terms fit. -/
def Fit (xs : List UInt8) : Prop :=
  ∀ o ∈ [86, 119, 161], ∀ n, Tagged xs o 6 32 n → n < 2 ^ 112

/-- A reader of an amount at a place the compiler knows. -/
local macro "amount_reader" name:ident fn:num loop:num tree:ident gath:ident o:num next:num : command => `(
  /-- The amount that is there. -/
  theorem $name {n : Nat} (h : BytesIn ctx d xs) (hn : Tagged xs $o 6 32 n)
      (hQ : Q (.returned ⟨Nat.toU256 ($o + 33) :: n.toU256 :: s, m⟩)) :
      Enter prog ctx $fn ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
    have at_loop {q : St} : Ends prog ctx $tree q Q ↔ Enter prog ctx $loop q Q := (code $loop).symm
    have hs := h.short
    have hh := h.high
    obtain ⟨l, w, g⟩ := amount_there h hn
    have p1 := (place h (o := $o) (by omega)).1
    have p2 := (place h (o := $next) (by omega)).1
    have last : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
    steps [code $fn, ↓at_loop, (inside_check (o := $o) (l := xs.length) (by omega) (by omega)).2 (by omega), p1, p2, w,
      (gt_zero (a := $o + 33) (b := xs.length) (by omega) (by omega)).2 (by omega), ↓reduceIte]
    refine ($gath 32 0 rfl).2 ?_
    steps [code $loop, last, ↓reduceIte, g]
    exact hQ)

amount_reader read86 327 348 t_1440_c327 gather348 86 87
amount_reader read161 229 329 t_149a_c229 gather329 161 162

set_option maxRecDepth 4000 in
/-- **`termsFit`**, where the terms are an encoding. -/
theorem termsFit_enter {a b c : Nat} (h : BytesIn ctx d xs) (ha : Tagged xs 86 6 32 a) (hb : Tagged xs 119 6 32 b)
    (hc : Tagged xs 161 6 32 c) (hQ : Q (.returned ⟨yes (a < 2 ^ 112 ∧ b < 2 ^ 112 ∧ c < 2 ^ 112) :: s, m⟩)) :
    Enter prog ctx 225 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have at_second {q : St} : Ends prog ctx t_129d_c225 q Q ↔ Enter prog ctx 328 q Q :=
    (Enter.of (show prog[328]? = some t_129d_c225 from rfl)).symm
  have hs := h.short
  have hh := h.high
  obtain ⟨l2, w2, g2⟩ := amount_there h hb
  have p2 := (place h (o := 119) (by omega)).1
  have p2' := (place h (o := 120) (by omega)).1
  have fits {n : Nat} (hn : n < 2 ^ 256) : (Nat.toU256 1 <<< 112).gtCheck n.toU256 = yes (n < 2 ^ 112) := by
    rw [show Nat.toU256 1 <<< 112 = Nat.toU256 (2 ^ 112) by decide +kernel, yes_gt (by decide) hn]
  have last : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have fa := fits ha.1
  have fb := fits hb.1
  have fc := fits hc.1
  steps [code 225]
  refine read86 h ha ?_
  steps [fa, code 24, ↓at_second]
  by_cases ha : a < 2 ^ 112
  · rw [ite_eq_right (by rw [yes_eq_zero]; exact not_not.2 ha)]
    steps [↓at_second, ↓reduceIte, (inside_check (o := 119) (l := xs.length) (by omega) (by omega)).2 (by omega), p2, p2', w2,
      (gt_zero (a := 152) (b := xs.length) (by omega) (by omega)).2 (by omega)]
    refine (gather328 32 0 rfl).2 ?_
    steps [code 328, code 24, last, ↓reduceIte, g2, fb]
    by_cases hb : b < 2 ^ 112
    · rw [ite_eq_right (by rw [yes_eq_zero]; exact not_not.2 hb)]
      refine read161 h hc ?_
      steps [fc]
      rwa [yes_congr (p := a < 2 ^ 112 ∧ b < 2 ^ 112 ∧ c < 2 ^ 112) (q := c < 2 ^ 112) ⟨fun h => h.2.2, fun h => ⟨ha, hb, h⟩⟩] at hQ
    · rw [yes_congr (p := a < 2 ^ 112 ∧ b < 2 ^ 112 ∧ c < 2 ^ 112) (q := b < 2 ^ 112) (by simp only [hb, false_and, and_false])] at hQ
      simp only [ite_eq_left (yes_eq_zero.2 hb)]
      exact hQ
  · rw [yes_congr (p := a < 2 ^ 112 ∧ b < 2 ^ 112 ∧ c < 2 ^ 112) (q := a < 2 ^ 112) (by simp only [ha, false_and])] at hQ
    simp only [ite_eq_left (yes_eq_zero.2 ha)]
    exact hQ

/-! ### The terms among the fields of a value -/

/-- A number's place. -/
theorem FieldAt.num_length {o : Nat} {fld : Field} (h : FieldAt xs o 0x75 fld) : fld.bytes.length = 9 := by
  obtain ⟨h1, -, -⟩ := h
  cases fld <;> first | (exfalso; simp [Field.letter] at h1; done) | rfl

/-- A tag's place. -/
theorem FieldAt.tag_length {o : Nat} {fld : Field} (h : FieldAt xs o 0x74 fld) : fld.bytes.length = 9 := by
  obtain ⟨h1, -, -⟩ := h
  cases fld <;> first | (exfalso; simp [Field.letter] at h1; done) | rfl

/-- A hash's place. -/
theorem FieldAt.hash_length {o : Nat} {fld : Field} (h : FieldAt xs o 0x68 fld) : fld.bytes.length = 41 := by
  obtain ⟨h1, h2, -⟩ := h
  cases fld <;> first
    | (simp [Field.letter] at h1; done)
    | (simp only [Field.Ok] at h2; simp only [Field.bytes, List.length_append, h2]; rfl)

/-- An amount of a deal, and its place. -/
theorem FieldAt.small {o : Nat} {fld : Field} (h : FieldAt xs o 0x6c fld) :
    ∃ n, Tagged xs o 6 32 n ∧ fld.bytes.length = 33 := by
  obtain ⟨h1, h2, h3⟩ := h
  cases fld <;> first
    | (simp [Field.letter] at h1; done)
    | exact ⟨_, ⟨h2, h3⟩, rfl⟩

/-- The letters of a deal's terms. -/
def termsText : List UInt8 := [0x68, 0x75, 0x75, 0x75, 0x75, 0x75, 0x6c, 0x6c, 0x75, 0x6c]

/-- The three amounts of the terms that start at `o`. -/
theorem terms_amounts {o : Nat} {cs : List UInt8} {fs : List Field} (h : Fielded xs o (termsText ++ cs) fs) :
    ∃ a b c, Tagged (xs.drop o) 86 6 32 a ∧ Tagged (xs.drop o) 119 6 32 b ∧ Tagged (xs.drop o) 161 6 32 c := by
  obtain ⟨_, _, h0, h, -⟩ := fielded_cons h
  rw [h0.hash_length] at h
  obtain ⟨_, _, h0, h, -⟩ := fielded_cons h
  rw [h0.num_length] at h
  obtain ⟨_, _, h0, h, -⟩ := fielded_cons h
  rw [h0.num_length] at h
  obtain ⟨_, _, h0, h, -⟩ := fielded_cons h
  rw [h0.num_length] at h
  obtain ⟨_, _, h0, h, -⟩ := fielded_cons h
  rw [h0.num_length] at h
  obtain ⟨_, _, h0, h, -⟩ := fielded_cons h
  rw [h0.num_length] at h
  obtain ⟨_, _, h0, h, -⟩ := fielded_cons h
  obtain ⟨a, ha, l⟩ := h0.small
  rw [l] at h
  obtain ⟨_, _, h0, h, -⟩ := fielded_cons h
  obtain ⟨b, hb, l⟩ := h0.small
  rw [l] at h
  obtain ⟨_, _, h0, h, -⟩ := fielded_cons h
  rw [h0.num_length] at h
  obtain ⟨_, _, h0, h, -⟩ := fielded_cons h
  obtain ⟨c, hc, l⟩ := h0.small
  exact ⟨a, b, c, ⟨ha.1, Has.drop ha.2⟩, ⟨hb.1, Has.drop hb.2⟩, ⟨hc.1, Has.drop hc.2⟩⟩

/-- **`termsFit`** says whether they fit. -/
theorem fit_enter {o : Nat} {cs : List UInt8} {fs : List Field} (h : BytesIn ctx d (xs.drop o))
    (hf : Fielded xs o (termsText ++ cs) fs)
    (hQ : ∀ (P : Prop) [Decidable P], (P ↔ Fit (xs.drop o)) → Q (.returned ⟨yes P :: s, m⟩)) :
    Enter prog ctx 225 ⟨d :: (xs.drop o).length.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨a, b, c, ha, hb, hc⟩ := terms_amounts hf
  refine termsFit_enter h ha hb hc (hQ _ ⟨fun ⟨h1, h2, h3⟩ o ho n hn => ?_, fun h => ⟨?_, ?_, ?_⟩⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    obtain rfl | rfl | rfl := ho
    exacts [hn.inj ha ▸ h1, hn.inj hb ▸ h2, hn.inj hc ▸ h3]
  · exact h 86 (by simp) a ha
  · exact h 119 (by simp) b hb
  · exact h 161 (by simp) c hc

end Knomosis.StepLaws
