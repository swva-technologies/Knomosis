-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Find

/-!
Knomosis.StepVMRoot.Arrays: arrays of `StepWrites.Cell` in memory (MV.1c).

`deriveWriteSet` and `deriveReadSet` make an array of a size that the kind of
the action fixes, and then put a new cell in each of its places.  Here is what
one such step does to an array.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-- A cell's kind and its key, as the contract holds them. -/
abbrev Raw : Type := U256 × U256 × U256

/-- **An array of cells** at `p`, where free memory begins at `f`.  `none` is a place not written
yet. -/
structure CellsAt (m : Memory) (f p : Nat) (cs : List (Option Raw)) : Prop where
  /-- Its length. -/
  len : m.wordAt p = cs.length.toU256
  /-- It is past the words that the compiler keeps for itself. -/
  low : 288 ≤ p
  /-- It ends before free memory. -/
  high : p + 32 + 32 * cs.length ≤ f
  /-- Each place written holds the place of a cell, outside the array. -/
  cells : ∀ i < cs.length, ∀ c, cs[i]? = some (some c) → ∃ q, m.wordAt (p + 32 + 32 * i) = q.toU256 ∧
    (288 ≤ q ∧ (p + 32 + 32 * cs.length ≤ q ∨ q + 96 ≤ p)) ∧ q + 96 ≤ f ∧ Holds m q c.1 c.2.1 c.2.2

/-- An array in use stays. -/
theorem CellsAt.grown {f f' p : Nat} {cs : List (Option Raw)} (h : CellsAt m f p cs)
    (g : Grown m m' f f') : CellsAt m' f' p cs := by
  have h1 := h.low
  have h2 := h.high
  refine ⟨(g.same.wordAt (by omega) (by omega)).trans h.len, h1, Nat.le_trans h2 g.le,
    fun i hi c hc => ?_⟩
  obtain ⟨q, a, b, d, e⟩ := h.cells i hi c hc
  exact ⟨q, (g.same.wordAt (by omega) (by omega)).trans a, b, Nat.le_trans d g.le,
    e.same (g.same.part (by omega) (by omega))⟩

/-- A word outside of the bytes that were copied. -/
theorem wordAt_copied {a b o n : Nat} {cd : Bytes} (h : a + n ≤ b ∨ b + 32 ≤ a) :
    (m.write a (cd.sliceD o n 0)).wordAt b = m.wordAt b :=
  Memory.wordAt_write_disjoint _ _ _ _ (by rw [List.sliceD, List.takeD_length]; omega)

/-- What is copied from behind the call data is zero. -/
theorem wordAt_zeroed {a b n : Nat} {cd : Bytes} (h1 : a ≤ b) (h2 : b + 32 ≤ a + n) :
    (m.write a (cd.sliceD cd.length n 0)).wordAt b = 0 := by
  refine (Memory.wordAt_eq_of_agreeOn fun j h3 h4 => ?_).trans (Memory.wordAt_write_self m b 0)
  rw [Memory.byteAt_write, ite_eq_left (by rw [List.sliceD, List.takeD_length]; omega), List.sliceD, List.drop_length,
    List.takeD_nil, Memory.byteAt_write, ite_eq_left (by rw [U256.length_toBytes]; omega),
    List.getD_replicate _ (by omega)]
  rw [show (0 : U256).toBytes = List.replicate 32 0 by decide +kernel, List.getD_replicate _ (by omega)]

/-- A stretch outside of the bytes that were copied. -/
theorem Same.copied {a k b o n : Nat} {cd : Bytes} (h : a + k ≤ b ∨ b + n ≤ a) :
    Same m (m.write b (cd.sliceD o n 0)) a k := .write (by rwa [List.sliceD, List.takeD_length])

open Lean Elab Tactic Meta in
/-- What a chain of writes elsewhere leaves the same. The step is chosen by the name of the
outermost change: to try one step after the other would unfold both. -/
elab "same_mem" : tactic => do
  repeat
    let t ← instantiateMVars (← getMainTarget)
    match (t.getAppArgs[1]?).map (·.getAppFn.constName?) with
    | some (some ``Memory.write) =>
      if ((t.getAppArgs[1]?).bind (·.getAppArgs[2]?)).any (·.isAppOf ``List.sliceD) then
        evalTactic (← `(tactic| refine Same.trans ?_ (Same.copied (by omega))))
      else evalTactic (← `(tactic| refine Same.trans ?_ (Same.word (by omega))))
    | some (some ``Memory.extend) => evalTactic (← `(tactic| refine Same.trans ?_ Same.extend))
    | _ => evalTactic (← `(tactic| exact fun _ _ _ => rfl)); break

/-- **One place written**: a new cell at `f`, where free memory began, and its place in the
array. -/
theorem CellsAt.set {f p i : Nat} {cs : List (Option Raw)} {c : Raw} (h : CellsAt m f p cs)
    (hf : Free m f) (hi : i < cs.length) (ht : f + 96 < 2 ^ 64)
    (h64 : m'.wordAt 64 = (f + 96).toU256) (hc : Holds m' f c.1 c.2.1 c.2.2)
    (hw : m'.wordAt (p + 32 + 32 * i) = f.toU256)
    (hs : Same m m' 96 (p + 32 + 32 * i - 96))
    (hs' : Same m m' (p + 64 + 32 * i) (f - (p + 64 + 32 * i))) :
    Free m' (f + 96) ∧ CellsAt m' (f + 96) p (cs.set i (some c)) := by
  have h1 := h.low
  have h2 := h.high
  refine ⟨⟨h64, by have := hf.low; omega, ht, (hs.wordAt (by omega) (by omega)).trans hf.zero⟩,
    ⟨?_, h1, by rw [List.length_set]; omega, fun j hj d hd => ?_⟩⟩
  · rw [List.length_set]; exact (hs.wordAt (by omega) (by omega)).trans h.len
  · rw [List.length_set] at hj ⊢
    by_cases hij : i = j
    · subst hij
      rw [List.getElem?_set_self hi] at hd
      obtain rfl : c = d := by simpa using hd
      exact ⟨f, hw, by omega, by omega, hc⟩
    · rw [List.getElem?_set_ne hij] at hd
      obtain ⟨q, a, b, e, g⟩ := h.cells j hj d hd
      refine ⟨q, ?_, b, by omega, ?_⟩
      swap
      · rcases b.2 with b | b
        · exact g.same (hs'.part (by omega) (by omega))
        · exact g.same (hs.part (by omega) (by omega))
      rcases Nat.lt_or_ge j i with hlt | hge
      · exact (hs.wordAt (by omega) (by omega)).trans a
      · exact (hs'.wordAt (by omega) (by omega)).trans a

/-! ### New arrays

The compiler has one function, with a loop, for each size that the contract
asks for. -/

local macro "array_of" n:num fn:num loop:num head:ident name:ident : command => do
  let loopName := Lean.mkIdent (name.getId.appendAfter "_loop")
  `(
  /-- The loop that fills this new array with cells of zeros. -/
  theorem $loopName {p n : Nat} {ret : U256} (h0 : 96 ≤ p) (hp : p + 32 + 128 * n < 2 ^ 64) :
      ∀ (k i : Nat) (m : Memory), i + k = n → m.wordAt 64 = (p + 32 + 32 * n + 96 * i).toU256 →
      (∀ m', m'.wordAt 64 = (p + 32 + 128 * n).toU256 → Same m m' 96 (p + 32 - 96) →
        Q (.returned ⟨s, m'⟩)) →
      Enter prog ctx $loop ⟨(32 * i).toU256 :: p.toU256 :: (32 * n).toU256 :: ret :: s, m⟩ Q := by
    intro k
    induction k with
    | zero =>
      intro i m hi h64 h
      have hin : i = n := by omega
      subst hin
      have hlt : (Nat.toU256 (32 * i)).ltCheck (Nat.toU256 (32 * i)) = 0 :=
        U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
      steps [code $loop, hlt, ite_true]
      exact h m (h64.trans (by congr 1; omega)) fun _ _ _ => rfl
    | succ k ih =>
      intro i m hi h64 h
      have hlt : ¬ (Nat.toU256 (32 * i)).ltCheck (Nat.toU256 (32 * n)) = 0 :=
        U256.ltCheck_ne_zero_of_toNat_lt (by
          rw [toNat_word (by omega), toNat_word (by omega)]; omega)
      steps [code $loop, hlt, ite_false]
      refine zero_enter h64 (by omega) (by omega) fun m1 h1 _ h3 => ?_
      steps [Nat.toU256_add_toU256]
      rw [toNat_word (by omega)]
      refine ih (i + 1) _ (by omega) ?_ fun m' h4 h5 => h m' h4 ?_
      · read_word
        rw [h1, show p + 32 + 32 * n + 96 * i + 96 = p + 32 + 32 * n + 96 * (i + 1) by omega]
      · exact (h3.part (by omega) (by omega)).trans ((Same.word (by omega)).trans h5)

  /-- **A new array** of this size at `p`, where free memory began. -/
  theorem $name {p : Nat} {ret : U256} (hf : Free m p) (hp : p + 32 + 128 * $n < 2 ^ 64)
      (h : ∀ m', Grown m m' p (p + 32 + 128 * $n) →
        CellsAt m' (p + 32 + 128 * $n) p (List.replicate $n none) →
        Q (.returned ⟨p.toU256 :: s, m'⟩)) (hb : 288 ≤ p := by omega) :
      Enter prog ctx $fn ⟨ret :: s, m⟩ Q := by
    have h0 := hf.low
    have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      reserve_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
        (show p + 32 * ($n + 1) < 2 ^ 64 by omega)
    have hw : ~~~ Nat.toU256 31 + Nat.toU256 (32 * ($n + 1)) = (32 * $n).toU256 := by
      decide +kernel
    have at_loop {q : St} : Ends prog ctx $head q Q ↔ Enter prog ctx $loop q Q :=
      (Enter.of (show prog[$loop]? = some $head from rfl)).symm
    simp only [Nat.reduceAdd, Nat.reduceMul] at hr hw
    steps [code $fn, hf.ptr, hr, hw, toNat_word (show p < 2 ^ 256 by omega), ↓at_loop]
    refine $loopName (by omega) hp $n 0 _ (by omega) ?_ fun m' h1 h2 => ?_
    · read_word
    · have hs : Same m m' 96 (p - 96) :=
        Same.extend.trans <| (Same.word (by omega)).trans <| (Same.word (by omega)).trans
          (h2.part (Nat.le_refl _) (by omega))
      refine h m' (hf.grow (by omega) (by omega) h1 hs) ⟨?_, hb, by rw [List.length_replicate]; omega, ?_⟩
      · rw [h2.wordAt (by omega) (by omega), List.length_replicate]; read_word
      · intro i hi c hc
        rw [List.length_replicate] at hi
        rw [List.getElem?_replicate_of_lt hi] at hc
        cases hc)

array_of 3 165 261 t_262d_c165 array3
array_of 4 149 247 t_272e_c149 array4
array_of 5 125 240 t_26ae_c125 array5
array_of 6 153 248 t_26ee_c153 array6
array_of 8 155 249 t_266e_c155 array8

/-! ### An array of any size -/

/-- The loop that fills this new array with cells of zeros. -/
theorem newArray_loop {p n : Nat} {ret : U256} (h0 : 96 ≤ p) (hp : p + 32 + 128 * n < 2 ^ 64) :
    ∀ (k i : Nat) (m : Memory), i + k = n → m.wordAt 64 = (p + 32 + 32 * n + 96 * i).toU256 →
    (∀ m', m'.wordAt 64 = (p + 32 + 128 * n).toU256 → Same m m' 96 (p + 32 - 96) →
      Q (.returned ⟨s, m'⟩)) →
    Enter prog ctx 243 ⟨(32 * i).toU256 :: p.toU256 :: (32 * n).toU256 :: ret :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro i m hi h64 h
    have hin : i = n := by omega
    subst hin
    have hlt : (Nat.toU256 (32 * i)).ltCheck (Nat.toU256 (32 * i)) = 0 :=
      U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
    steps [code 243, hlt, ite_true]
    exact h m (h64.trans (by congr 1; omega)) fun _ _ _ => rfl
  | succ k ih =>
    intro i m hi h64 h
    have hlt : ¬ (Nat.toU256 (32 * i)).ltCheck (Nat.toU256 (32 * n)) = 0 :=
      U256.ltCheck_ne_zero_of_toNat_lt (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    steps [code 243, hlt, ite_false]
    refine zero_enter h64 (by omega) (by omega) fun m1 h1 _ h3 => ?_
    steps [Nat.toU256_add_toU256]
    rw [toNat_word (by omega)]
    refine ih (i + 1) _ (by omega) ?_ fun m' h4 h5 => h m' h4 ?_
    · read_word
      rw [h1, show p + 32 + 32 * n + 96 * i + 96 = p + 32 + 32 * n + 96 * (i + 1) by omega]
    · exact (h3.part (by omega) (by omega)).trans ((Same.word (by omega)).trans h5)
/-- The room for an array of `n` words. -/
theorem arraySize_enter {n : Nat} {ret : U256} (hn : n < 2 ^ 58) :
    Enter prog ctx 242 ⟨n.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(32 * (n + 1)).toU256 :: s, m⟩) := by
  have hg : n.toU256.gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by
      rw [toNat_word (by omega), show (Nat.toU256 1 <<< 64 - Nat.toU256 1).toNat = 2 ^ 64 - 1
        by decide +kernel]; omega)
  have he : Nat.toU256 32 + n.toU256 <<< 5 = (32 * (n + 1)).toU256 := eq_word (by
    rw [U256.toNat_add, U256.toNat_shiftLeft, toNat_word (by omega), toNat_word (by omega),
      Nat.shiftLeft_eq, Nat.lowBits_eq]; omega)
  steps [code 242, hg, he, ite_true]

/-- Without its length. -/
theorem arraySize_less {n : Nat} (hn : n < 2 ^ 58) :
    (32 * (n + 1)).toU256 + ~~~ Nat.toU256 31 = (32 * n).toU256 := eq_word (by
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add,
      toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]; omega)

/-- **A new array** of `n` places at `p`, where free memory began. -/
theorem newArray {n p : Nat} {ret : U256} (hf : Free m p) (hp : p + 32 + 128 * n < 2 ^ 64)
    (h : ∀ m', Grown m m' p (p + 32 + 128 * n) →
      CellsAt m' (p + 32 + 128 * n) p (List.replicate n none) →
      Q (.returned ⟨p.toU256 :: s, m'⟩)) (hb : 288 ≤ p := by omega) :
    Enter prog ctx 137 ⟨n.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    reserve_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
      (show p + 32 * (n + 1) < 2 ^ 64 by omega)
  have at_loop {q : St} : Ends prog ctx t_277d_c137 q Q ↔ Enter prog ctx 243 q Q :=
    (Enter.of (show prog[243]? = some t_277d_c137 from rfl)).symm
  steps [code 137, hf.ptr, arraySize_enter (show n < 2 ^ 58 by omega), hr,
    arraySize_less (show n < 2 ^ 58 by omega), toNat_word (show p < 2 ^ 256 by omega), ↓at_loop]
  refine newArray_loop (by omega) hp n 0 _ (by omega) ?_ fun m' h1 h2 => ?_
  · read_word
    congr 1; omega
  · have hs : Same m m' 96 (p - 96) :=
      Same.extend.trans <| (Same.word (by omega)).trans <| (Same.word (by omega)).trans
        (h2.part (Nat.le_refl _) (by omega))
    refine h m' (hf.grow (by omega) (by omega) h1 hs)
      ⟨?_, hb, by rw [List.length_replicate]; omega, ?_⟩
    · rw [h2.wordAt (by omega) (by omega), List.length_replicate]; read_word
    · intro i hi c hc
      rw [List.length_replicate] at hi
      rw [List.getElem?_replicate_of_lt hi] at hc
      cases hc

end Knomosis.StepVMRoot
