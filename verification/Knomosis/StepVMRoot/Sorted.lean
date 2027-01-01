-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Heads
import Knomosis.StepVMRoot.Key
import Knomosis.StepVMRoot.Sort

/-!
Knomosis.StepVMRoot.Sorted: the loop of `SmtMultiVerifier._sorted` over the
opened cells and the proof's witnesses (MV.1b).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot

variable {u v w : U256}

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {base n : Nat}

/-- The head of `placeLoop`, where `sortLoop` runs into it. -/
theorem at_place {q : St} : Ends prog ctx t_087a_c7 q Q ↔ Enter prog ctx placeLoop q Q :=
  (Enter.of (show prog[placeLoop]? = some t_087a_c7 from rfl)).symm

/-- **An opened cell's turn**: the code takes the one that the array `lv` names. -/
theorem openedCount_enter {lv o i q top : Nat} {wn ap wp : U256} {s : List U256}
    (hlv : lv + 32 + 32 * o < 2 ^ 64) (hi : i < n) (hn : n < 2 ^ 64) (hio : i < o)
    (ho : m.wordAt lv = o.toU256) (hq : m.wordAt (lv + 32 + 32 * i) = q.toU256)
    (hlt : lv + 32 + 32 * o ≤ top) (h0 : 96 ≤ lv)
    (h64 : m.wordAt 64 = top.toU256) (htop : top + 96 < 2 ^ 64)
    (h : ∀ m', m'.wordAt 64 = (top + 96).toU256 → Same m m' 96 (top - 96) →
      Enter prog ctx placeLoop ⟨i.toU256 :: lv.toU256 :: wn :: n.toU256 :: u :: w :: ap :: v :: wp :: i.toU256 :: base.toU256 :: q.toU256 :: s, m'⟩ Q) :
    Enter prog ctx sortLoop ⟨wn :: n.toU256 :: wp :: i.toU256 :: lv.toU256 :: u :: base.toU256 :: ap :: v :: w :: s, m⟩ Q := by
  have hlt' : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 :=
    U256.ltCheck_ne_zero_of_toNat_lt (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have hlo : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 o) = 0 :=
    U256.ltCheck_ne_zero_of_toNat_lt (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  steps [code sortLoop, hlt', ite_false]
  refine zero_enter h64 (by omega) htop fun m1 h1 _ h3 => ?_
  have hlv1 := (h3.wordAt h0 (by omega)).trans ho
  have hq1 := (h3.wordAt (show 96 ≤ lv + 32 + 32 * i by omega) (by omega)).trans hq
  have it {M : Memory} {ret : U256} {s' : List U256} {Q' : Res → Prop}
      (hM : M.wordAt lv = o.toU256) := item_enter (ctx := ctx) (ret := ret) (s := s')
        (Q := Q') hlv hio hM
  steps [toNat_word (show lv < 2 ^ 256 by omega), hlv1, U256.eqCheck_eq_zero_iff, ne_eq, hlo,
    not_true_eq_false, not_false_eq_true, ite_true, wordAt_extend, it, ↓at_place,
    toNat_word (show lv + 32 + 32 * i < 2 ^ 256 by omega), hq1]
  exact h _ (by simp only [wordAt_extend]; exact h1)
    ((h3.trans Same.extend).trans (Same.extend.trans Same.extend))

/-- **A witness's turn**: the code makes its cell from the key and the digest in the call data. -/
theorem witness_enter {lv o i top wat : Nat} {ap wp : U256} {s : List U256}
    (hlv : lv + 32 + 32 * o < 2 ^ 64) (hi : i < n) (hn : n < 2 ^ 32) (hio : o ≤ i)
    (ho : m.wordAt lv = o.toU256) (hlt : lv + 32 + 32 * o ≤ top) (h0 : 96 ≤ lv)
    (h64 : m.wordAt 64 = top.toU256) (htop : top + 192 < 2 ^ 64)
    (hwp : wp + Nat.toU256 36 = wat.toU256) (hwat : wat < 2 ^ 64)
    (h : ∀ m', m'.wordAt 64 = (top + 192).toU256 → Same m m' 96 (top - 96) →
      Holds m' (top + 96) (pathIndex (wordOf ctx (wat + 64 * (i - o))))
        (leaf (wordOf ctx (wat + 64 * (i - o))) (wordOf ctx (wat + 64 * (i - o) + 32)))
        (leaf (wordOf ctx (wat + 64 * (i - o))) (wordOf ctx (wat + 64 * (i - o) + 32))) →
      Enter prog ctx placeLoop ⟨i.toU256 :: lv.toU256 :: (n - o).toU256 :: n.toU256 :: u :: w :: ap :: v :: wp :: i.toU256 :: base.toU256 :: (top
        + 96).toU256 :: s, m'⟩ Q) :
    Enter prog ctx sortLoop ⟨(n - o).toU256 :: n.toU256 :: wp :: i.toU256 :: lv.toU256 :: u :: base.toU256 :: ap :: v :: w :: s, m⟩ Q := by
  have hlt' : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 :=
    U256.ltCheck_ne_zero_of_toNat_lt (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have hlo : (Nat.toU256 i).ltCheck (Nat.toU256 o) = 0 :=
    U256.ltCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have hsub : Nat.toU256 i - Nat.toU256 o = Nat.toU256 (i - o) :=
    Nat.toU256_sub_toU256 (by omega) (by omega)
  have hlk : ¬ (Nat.toU256 (i - o)).ltCheck (Nat.toU256 (n - o)) = 0 :=
    U256.ltCheck_ne_zero_of_toNat_lt (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  steps [code sortLoop, hlt', ite_false]
  refine zero_enter h64 (by omega) (by omega) fun m1 h1 _ h3 => ?_
  have hlv1 := (h3.wordAt h0 (by omega)).trans ho
  have hadd (k : Nat) (hk : k ≤ 64) (hk' : 32 ≤ k) :
      (wp + Nat.toU256 (i - o) <<< 6 + Nat.toU256 4 + Nat.toU256 k).toNat =
        wat + 64 * (i - o) + (k - 32) := by
    have := congrArg U256.toNat hwp
    rw [U256.toNat_add, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq] at this
    rw [word_shl (by omega), U256.toNat_add, U256.toNat_add, U256.toNat_add, toNat_word (by omega),
      toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq, Nat.lowBits_eq, Nat.lowBits_eq]
    have := U256.toNat_lt wp
    omega
  have a1 := hadd 32 (by omega) (by omega)
  have a2 := hadd 64 (by omega) (by omega)
  rw [Nat.sub_self, Nat.add_zero] at a1
  rw [show 64 - 32 = 32 from rfl] at a2
  have hf (x y : U256) : (((m1.extend lv 32).write 0 x.toBytes).write 32 y.toBytes).wordAt 64 =
      (top + 96).toU256 := by read_word; exact h1
  have al {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    alloc_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
      (show top + 96 + 96 < 2 ^ 64 by omega)
  steps [toNat_word (show lv < 2 ^ 256 by omega), hlv1, U256.eqCheck_eq_zero_iff, ne_eq, hlo, hlk,
    not_true_eq_false, not_false_eq_true, ite_true, ite_false, wordAt_extend, hsub,
    keccak_scratch, code 149, path_enter, a1, a2, hf, al, code 7, ↓at_place, Nat.toU256_add_toU256,
    toNat_word (show top + 96 < 2 ^ 256 by omega),
    toNat_word (show top + 96 + 32 < 2 ^ 256 by omega),
    toNat_word (show top + 96 + 64 < 2 ^ 256 by omega)]
  refine h _ ?_ ?_ ⟨?_, ?_, ?_⟩
  · read_word
  · refine h3.trans <| Same.extend.trans <| (Same.word (by omega)).trans <|
      (Same.word (by omega)).trans <| Same.extend.trans <| Same.extend.trans <|
      (Same.word (by omega)).trans <| (Same.word (by omega)).trans <|
      (Same.word (by omega)).trans (Same.word (by omega))
  · read_word
  all_goals (read_word; rfl)

/-- The witnesses' cells, and where the code puts them: `top` is where free memory began at the
first one's turn. -/
noncomputable def witnessAt (ctx : CallContext) (wat top j : Nat) : Placed :=
  (top + 192 * j + 96,
    { path := pathIndex (wordOf ctx (wat + 64 * j))
      pre := leaf (wordOf ctx (wat + 64 * j)) (wordOf ctx (wat + 64 * j + 32))
      post := leaf (wordOf ctx (wat + 64 * j)) (wordOf ctx (wat + 64 * j + 32)) })

/-- All the cells to sort: the opened ones, then the witnesses'. -/
noncomputable def toSort (ctx : CallContext) (os : List Placed) (wat top k : Nat) : List Placed :=
  os ++ (List.range k).map (witnessAt ctx wat (top + 96 * os.length))

/-- **What the sort keeps** in memory: where free memory begins, the opened cells' array `lv`, the
sorted ones' array `base` with `S` in it, and all that was there before `F`. -/
structure Sorting (lv base n F : Nat) (os : List Placed) (m₀ m : Memory) (top : Nat)
    (S : List Placed) : Prop where
  /-- Where free memory begins. -/
  free : m.wordAt 64 = top.toU256
  /-- It only grows. -/
  ge : F ≤ top
  /-- The array's length. -/
  count : m.wordAt base = n.toU256
  /-- The sorted cells, by address. -/
  sorted : Names m base 0 S
  /-- The sorted cells. -/
  held : ∀ c ∈ S, Kept₁ m base n c ∧ c.1 + 96 ≤ top
  /-- What was there before is still there, but for the array. -/
  rest : ∀ a, 96 ≤ a → a < F → (a < base + 32 ∨ base + 32 + 32 * n ≤ a) → m.byteAt a = m₀.byteAt a

/-- What follows the sort. -/
def Ready (ctx : Env) (q : St) (Q : Res → Prop) : Prop := Ends prog ctx t_059c_c159 q Q

/-- That part, by its name. -/
theorem at_ready {q : St} : Ends prog ctx t_059c_c159 q Q ↔ Ready ctx q Q := Iff.rfl

/-- **The loop sorts** the opened cells and the witnesses, or reverts when two have one path. -/
theorem sort_loop {lv F wat : Nat} {os : List Placed} {m₀ : Memory} {ap wp : U256}
    {s : List U256} (hb : base + 32 + 32 * n ≤ F) (hb0 : 96 ≤ base) (hF : F + 192 * n < 2 ^ 64)
    (hn : n < 2 ^ 32) (hos : os.length ≤ n) (h0 : 96 ≤ lv)
    (hlv : lv + 32 + 32 * os.length ≤ base) (hcount : m₀.wordAt lv = os.length.toU256)
    (hnames : Names m₀ lv 0 os) (hheld : ∀ c ∈ os, Kept₁ m₀ base n c ∧ c.1 + 96 ≤ F)
    (hwp : os.length < n → wp + Nat.toU256 36 = wat.toU256 ∧ wat < 2 ^ 64) :
    ∀ (k i : Nat) (S : List Placed) (m : Memory), i + k = n → S.length = i →
    Sorting lv base n F os m₀ m (F + 96 * i + 96 * (i - os.length)) S →
    (sortCells ((toSort ctx os wat F (n - os.length)).drop i) S = none → ∀ out, Q (.reverted out)) →
    (∀ T, sortCells ((toSort ctx os wat F (n - os.length)).drop i) S = some T →
      ∀ m' top, top ≤ F + 192 * n → Sorting lv base n F os m₀ m' top T →
      Ready ctx ⟨(n - os.length).toU256 :: n.toU256 :: wp :: n.toU256 :: lv.toU256 :: u :: base.toU256 :: ap :: v :: w :: s, m'⟩ Q) →
    Enter prog ctx sortLoop ⟨(n - os.length).toU256 :: n.toU256 :: wp :: i.toU256 :: lv.toU256 :: u :: base.toU256 :: ap :: v :: w :: s, m⟩ Q := by
  have hlen : (toSort ctx os wat F (n - os.length)).length = n := by simp [toSort]; omega
  intro k
  induction k with
  | zero =>
    intro i S m hi hS hm hnone hsome
    obtain rfl : i = n := by omega
    have hlt : (Nat.toU256 i).ltCheck (Nat.toU256 i) = 0 :=
      U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
    rw [List.drop_eq_nil_of_le (by omega)] at hsome
    steps [code sortLoop, hlt, ite_true, ↓at_ready]
    exact hsome S rfl m _ (by omega) hm
  | succ k ih =>
    intro i S m hi hS hm hnone hsome
    have hil : i < (toSort ctx os wat F (n - os.length)).length := by omega
    rw [List.drop_eq_getElem_cons hil, sortCells] at hnone hsome
    generalize hcell : (toSort ctx os wat F (n - os.length))[i] = cell at hnone hsome
    -- the loop's step, once the cell is in memory
    have step : ∀ m1, Sorting lv base n F os m₀ m1
          (F + 96 * (i + 1) + 96 * (i + 1 - os.length)) S → Kept₁ m1 base n cell →
        cell.1 + 96 ≤ F + 96 * (i + 1) + 96 * (i + 1 - os.length) →
        Enter prog ctx placeLoop ⟨i.toU256 :: lv.toU256 :: (n - os.length).toU256 :: n.toU256 :: u :: w :: ap :: v :: wp :: i.toU256 ::
          base.toU256 :: cell.1.toU256 :: s, m1⟩ Q := by
      intro m1 h1 h2 h3
      have hp := place_spec cell S.reverse []
      rw [← hS, ← List.length_reverse]
      refine place_loop (by omega) hb0 (by rw [List.length_reverse]; omega) S.reverse [] m1
        (by simp) h1.count h2 (fun a ha => (h1.held a (List.mem_reverse.1 ha)).1)
        (by rw [List.reverse_reverse]; exact h1.sorted) (fun j hj => absurd hj (by simp)) ?_ ?_
      · intro h; exact hnone (by rw [h, Option.bind_none])
      · intro T hT m2 hm2 hn2
        rw [hT, Option.bind_some] at hnone hsome
        rw [List.length_reverse, hS]
        have hperm := place_perm hT
        rw [List.reverse_reverse, List.append_nil] at hperm
        refine ih (i + 1) T m2 (by omega) (by rw [hperm.length_eq, List.length_cons, hS])
          ⟨(hm2.wordAt (by have := h1.ge; omega)).trans h1.free, h1.ge,
            (hm2.wordAt (by omega)).trans h1.count, hn2, fun a ha => ?_,
            fun a a1 a2 a3 => (hm2 a a3).trans (h1.rest a a1 a2 a3)⟩ hnone hsome
        rcases List.mem_cons.1 (hperm.mem_iff.1 ha) with rfl | ha
        · exact ⟨h2.moved hm2, h3⟩
        · exact ⟨(h1.held a ha).1.moved hm2, (h1.held a ha).2⟩
    -- what a new cell leaves of the state
    have keep : ∀ m1 top', m1.wordAt 64 = top'.toU256 →
        F + 96 * i + 96 * (i - os.length) ≤ top' →
        Same m m1 96 (F + 96 * i + 96 * (i - os.length) - 96) →
        Sorting lv base n F os m₀ m1 top' S := by
      intro m1 top' h1 h2 h3
      have := hm.ge
      refine ⟨h1, by omega, (h3.wordAt hb0 (by omega)).trans hm.count, fun j hj => ?_,
        fun a ha => ?_, fun a a1 a2 a3 => (h3 a a1 (by omega)).trans (hm.rest a a1 a2 a3)⟩
      · rw [h3.wordAt (by omega) (by omega)]; exact hm.sorted j hj
      · obtain ⟨⟨b1, b2⟩, b3⟩ := hm.held a ha
        have := b1.1
        exact ⟨⟨b1, b2.same (h3.part (by omega) (by omega))⟩, by omega⟩
    by_cases hio : i < os.length
    · -- an opened cell
      have hci : cell = os[i] := by rw [← hcell]; exact List.getElem_append_left hio
      have hold : ∀ a, 96 ≤ a → a + 32 ≤ base → m.wordAt a = m₀.wordAt a := fun a a1 a2 =>
        Memory.wordAt_eq_of_agreeOn fun j _ _ => hm.rest j (by omega) (by omega) (by omega)
      have hq := hnames i hio
      rw [Nat.zero_add, ← hold _ (by omega) (by omega), ← hci] at hq
      refine openedCount_enter (o := os.length) (by omega) (by omega) (by omega) hio
        ((hold _ h0 (by omega)).trans hcount) hq (by omega) h0 hm.free (by omega)
        fun m1 h1 h2 => ?_
      have hk := keep m1 _ h1 (by omega) h2
      obtain ⟨⟨b1, b2⟩, b3⟩ := hheld _ (List.getElem_mem hio)
      rw [← hci] at b1 b2 b3
      have := b1.1; have := b1.2.2
      refine step m1 ?_ ⟨b1, b2.same fun a a1 a2 => hk.rest a (by omega) (by omega) (by omega)⟩
        (by omega)
      rwa [show F + 96 * (i + 1) + 96 * (i + 1 - os.length) =
        F + 96 * i + 96 * (i - os.length) + 96 by omega]
    · -- a witness
      obtain ⟨w1, w2⟩ := hwp (by omega)
      have hci : cell = witnessAt ctx wat (F + 96 * os.length) (i - os.length) := by
        rw [← hcell]
        simp only [toSort]
        rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_range]
      have hold : m.wordAt lv = m₀.wordAt lv :=
        Memory.wordAt_eq_of_agreeOn fun j _ _ => hm.rest j (by omega) (by omega) (by omega)
      refine witness_enter (by omega) (by omega) hn (by omega) (hold.trans hcount) (by omega) h0
        hm.free (by omega) w1 w2 fun m1 h1 h2 h3 => ?_
      have hc1 : cell.1 = F + 96 * i + 96 * (i - os.length) + 96 := by
        rw [hci, witnessAt]; omega
      have hk := keep m1 _ h1 (by omega) h2
      rw [← hc1]
      refine step m1 ?_ ⟨⟨by omega, by omega, by omega⟩, ?_⟩ (by omega)
      · rwa [show F + 96 * (i + 1) + 96 * (i + 1 - os.length) =
          F + 96 * i + 96 * (i - os.length) + 192 by omega]
      · rw [hc1, hci]; exact h3

end Knomosis.StepVMRoot
