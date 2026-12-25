-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.RoomLaw

/-!
Knomosis.StepLaws.Copies: a part of the call data copied to a string (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f : Nat}

/-- **A string copied** from the call data. -/
theorem copy_enter {a n e : Nat} (hf : Free m f) (hn : n < 2 ^ 32) (hp : f + n + 256 < 2 ^ 64) (ha : a + n ≤ e) (he : e < 2 ^ 64)
    (hQ : ∀ M, Grown m M f (f + 32 + (n + 31) / 32 * 32) →
      Held M (f + 32 + (n + 31) / 32 * 32) f (ctx.calldata.sliceD a n 0) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 84 ⟨a.toU256 :: n.toU256 :: e.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hg : ¬ (Nat.toU256 n).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) ≠ 0 := by
    rw [ne_eq, not_not, gt_mask64, toNat_word (by omega)]; omega
  have hw : (~~~ Nat.toU256 31).and (n + 31).toU256 = ((n + 31) / 32 * 32).toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel,
      U256.toNat_and, toNat_word (by omega), toNat_word (by omega), and_block (by omega) (by omega), Nat.mul_comm]
  have rm {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 32 + (n + 31) / 32 * 32) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  rw [show f + (32 + (n + 31) / 32 * 32 + 31) / 32 * 32 = f + 32 + (n + 31) / 32 * 32 by omega] at rm
  have hl : (ctx.calldata.sliceD a n 0).length = n := by rw [sliceD_eq_map, List.length_map, List.length_range]
  steps_mem [code 84, not_not.1 hg, hf.ptr, hw, rm, yes_gt, yes_eq_zero]
  rw [ite_eq_left (by omega)]
  clear rm hw hg
  revert hQ hl
  generalize ctx.calldata.sliceD a n 0 = ys
  intro hQ hl
  refine hQ _ (hf.grow (by omega) (by omega) ?_ ?_) (Laid.held ?_ ?_ (by omega) (by omega))
  · simp (disch := omega) only [wordAt_below, wordAt_same]
  · unwritten
  · still_laid
  · simp (disch := omega) only [wordAt_below, wordAt_same, hl]

end Knomosis.StepLaws
