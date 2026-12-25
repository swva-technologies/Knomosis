-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Law

/-!
Knomosis.StepLaws.Pools: how `KnomosisStepLaws` holds a pool and a round in
memory while it judges a swap (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws
open Knomosis.StepVMRoot hiding prog code

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f p : Nat}

/-- Room for four words. -/
theorem four_enter (hp : p + 128 < 2 ^ 64) :
    Enter prog ctx 77 ⟨p.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨s, m.write 64 (p + 128).toU256.toBytes⟩) := by
  have h1 : (Nat.toU256 (p + 128)).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by rw [gt_mask64, toNat_word (by omega)]; omega
  have h2 : (Nat.toU256 (p + 128)).ltCheck (Nat.toU256 p) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  steps [code 77, Nat.toU256_add_toU256, h1, h2]
  rw [ite_eq_left (by decide +kernel)]

/-- **Four numbers in memory**, one after the other. -/
structure Four (m : Memory) (p : Nat) (a b c d : Nat) : Prop where
  /-- The first. -/
  one : m.wordAt p = a.toU256
  /-- The second. -/
  two : m.wordAt (p + 32) = b.toU256
  /-- The third. -/
  three : m.wordAt (p + 64) = c.toU256
  /-- The last. -/
  four : m.wordAt (p + 96) = d.toU256

/-- They stay when their bytes do. -/
theorem Four.same {a b c d : Nat} (h : Four m p a b c d) (hs : Same m m' p 128) : Four m' p a b c d :=
  ⟨(hs.wordAt (by omega) (by omega)).trans h.one, (hs.wordAt (by omega) (by omega)).trans h.two,
    (hs.wordAt (by omega) (by omega)).trans h.three, (hs.wordAt (by omega) (by omega)).trans h.four⟩

/-- **An empty round.** -/
theorem round_enter (hf : Free m f) (ht : f + 128 < 2 ^ 64)
    (hQ : ∀ M, Grown m M f (f + 128) → Four M f 0 0 0 0 → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 78 ⟨ret :: s, m⟩ Q := by
  have h0 := hf.low
  steps_mem [code 78, hf.ptr, four_enter ht]
  refine hQ _ ⟨⟨?_, by omega, ht, ?_⟩, by omega, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · simp (disch := omega) only [wordAt_other, wordAt_extend, hf.zero]
  · unwritten
  all_goals simp (disch := omega) only [wordAt_other, wordAt_same]

end Knomosis.StepLaws
