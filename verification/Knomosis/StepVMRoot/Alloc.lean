-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Cells

/-!
Knomosis.StepVMRoot.Alloc: new cells and new arrays of cells in memory
(MV.1b).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-- A new `Cell` of zeros. -/
abbrev zeroFn : Nat := 159

/-- **A new cell of zeros** at `p`, where free memory began. -/
theorem zero_enter {p : Nat} {ret : U256} (h64 : m.wordAt 64 = p.toU256) (h0 : 96 ≤ p)
    (hp : p + 96 < 2 ^ 64)
    (h : ∀ m', m'.wordAt 64 = (p + 96).toU256 → Holds m' p 0 0 0 → Same m m' 96 (p - 96) →
      Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx zeroFn ⟨ret :: s, m⟩ Q := by
  have ha {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    alloc_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q') hp
  steps [code zeroFn, h64, ha, Nat.toU256_add_toU256, toNat_word (show p < 2 ^ 256 by omega),
    toNat_word (show p + 32 < 2 ^ 256 by omega), toNat_word (show p + 64 < 2 ^ 256 by omega)]
  refine h _ ?_ ⟨?_, ?_, ?_⟩ ?_
  iterate 4 read_word; try rfl
  exact Same.extend.trans <| (Same.word (by omega)).trans <| (Same.word (by omega)).trans <|
    (Same.word (by omega)).trans (Same.word (by omega))

/-- The size in memory of an array of words. -/
abbrev sizeFn : Nat := 199

/-- **An array's size.** -/
theorem size_enter {n : Nat} {ret : U256} (hn : n < 2 ^ 32) :
    Enter prog ctx sizeFn ⟨n.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(32 * n + 32).toU256 :: s, m⟩) := by
  have h1 : (Nat.toU256 n).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    refine U256.gtCheck_eq_zero_of_toNat_le ?_
    rw [show Nat.toU256 1 <<< 64 - Nat.toU256 1 = Nat.toU256 (2 ^ 64 - 1) by decide +kernel,
      toNat_word (by omega), toNat_word (by omega)]
    omega
  steps [code sizeFn, h1, ite_true]
  rw [word_shl (by omega), Nat.toU256_add_toU256, show 32 + 2 ^ 5 * n = 32 * n + 32 by omega]

/-- Room for whole words. -/
abbrev reserveFn : Nat := 123

/-- **Room for `k` words** at `p`, where free memory began. -/
theorem reserve_enter {p k : Nat} {ret : U256} (hp : p + 32 * k < 2 ^ 64) :
    Enter prog ctx reserveFn ⟨p.toU256 :: (32 * k).toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨s, m.write 64 (p + 32 * k).toU256.toBytes⟩) := by
  have h : Nat.toU256 p + (Nat.toU256 (32 * k + 31)).and (~~~ Nat.toU256 31) =
      (p + 32 * k).toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, word_and_comm,
      U256.toNat_add, U256.toNat_and, toNat_word (by omega), toNat_word (by omega),
      toNat_word (by omega), and_block (by omega) (by omega), Nat.lowBits_eq]
    omega
  have h1 : (Nat.toU256 (p + 32 * k)).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    refine U256.gtCheck_eq_zero_of_toNat_le ?_
    rw [show Nat.toU256 1 <<< 64 - Nat.toU256 1 = Nat.toU256 (2 ^ 64 - 1) by decide +kernel,
      toNat_word (by omega), toNat_word (by omega)]
    omega
  have h2 : (Nat.toU256 (p + 32 * k)).ltCheck (Nat.toU256 p) = 0 := by
    refine U256.ltCheck_eq_zero_of_toNat_le ?_
    rw [toNat_word (by omega), toNat_word (by omega)]
    omega
  steps [code reserveFn, Nat.toU256_add_toU256, h]
  rw [h1, h2, ite_eq_left (by decide +kernel)]

/-- The loop that fills a new array with cells of zeros. -/
abbrev fillLoop : Nat := 223

/-- **The loop** gives each of the array's places a cell of its own. -/
theorem fill_loop {p n : Nat} {ret : U256} (h0 : 96 ≤ p) (hp : p + 32 + 128 * n < 2 ^ 64) :
    ∀ (k i : Nat) (m : Memory), i + k = n → m.wordAt 64 = (p + 32 + 32 * n + 96 * i).toU256 →
    (∀ m', m'.wordAt 64 = (p + 32 + 128 * n).toU256 → Same m m' 96 (p + 32 - 96) →
      Q (.returned ⟨s, m'⟩)) →
    Enter prog ctx fillLoop ⟨(32 * i).toU256 :: p.toU256 :: (32 * n).toU256 :: ret :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro i m hi h64 h
    obtain rfl : i = n := by omega
    have hlt : (Nat.toU256 (32 * i)).ltCheck (Nat.toU256 (32 * i)) = 0 :=
      U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
    steps [code fillLoop, hlt, ite_true]
    exact h m (h64.trans (by congr 1; omega)) fun _ _ _ => rfl
  | succ k ih =>
    intro i m hi h64 h
    have hlt : ¬ (Nat.toU256 (32 * i)).ltCheck (Nat.toU256 (32 * n)) = 0 :=
      U256.ltCheck_ne_zero_of_toNat_lt (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    steps [code fillLoop, hlt, ite_false]
    refine zero_enter h64 (by omega) (by omega) fun m1 h1 _ h3 => ?_
    steps [Nat.toU256_add_toU256]
    rw [toNat_word (by omega)]
    refine ih (i + 1) _ (by omega) ?_ fun m' h4 h5 => h m' h4 ?_
    · read_word; rw [h1, show p + 32 + 32 * n + 96 * i + 96 = p + 32 + 32 * n + 96 * (i + 1) by omega]
    · exact (h3.part (by omega) (by omega)).trans ((Same.word (by omega)).trans h5)

/-- The head of that loop, where `arrayFn` runs into it. -/
theorem at_fill {q : St} : Ends prog ctx t_24d7_c127 q Q ↔ Enter prog ctx fillLoop q Q :=
  (Enter.of (show prog[fillLoop]? = some t_24d7_c127 from rfl)).symm

/-- A new array of `Cell`s. -/
abbrev arrayFn : Nat := 127

/-- **A new array of `n` cells** at `p`, where free memory began. -/
theorem array_enter {p n : Nat} {ret : U256} (h64 : m.wordAt 64 = p.toU256) (h0 : 96 ≤ p)
    (hp : p + 32 + 128 * n < 2 ^ 64) (hn : n < 2 ^ 32)
    (h : ∀ m', m'.wordAt 64 = (p + 32 + 128 * n).toU256 → m'.wordAt p = n.toU256 →
      Same m m' 96 (p - 96) → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx arrayFn ⟨n.toU256 :: ret :: s, m⟩ Q := by
  have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    reserve_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
      (show p + 32 * (n + 1) < 2 ^ 64 by omega)
  rw [show 32 * (n + 1) = 32 * n + 32 by omega] at hr
  have hw : Nat.toU256 (32 * n + 32) + ~~~ Nat.toU256 31 = (32 * n).toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add,
      toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]
    omega
  steps [code arrayFn, size_enter hn, h64, hr, hw, toNat_word (show p < 2 ^ 256 by omega), ↓at_fill]
  refine fill_loop h0 hp n 0 _ (by omega) ?_ fun m' h1 h2 => h m' h1 ?_ ?_
  · read_word; congr 1; omega
  · rw [h2.wordAt h0 (by omega)]; read_word
  · exact Same.extend.trans <| (Same.word (by omega)).trans <| (Same.word (by omega)).trans
      (h2.part (Nat.le_refl _) (by omega))

end Knomosis.StepVMRoot
