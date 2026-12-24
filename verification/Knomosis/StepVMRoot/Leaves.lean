-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Values
import Knomosis.StepVMRoot.Key
import LegalKernel.FaultProof.CellValue

/-!
Knomosis.StepVMRoot.Leaves: `StepWrites.cellLeaf`, from the deployed bytes,
is the specification's leaf (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.Encoding
open LegalKernel.FaultProof

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-- `StepWrites.canonicalAbsentValue`. -/
abbrev absentFn : Nat := 241

/-- **`canonicalAbsentValue`** is the specification's, for every kind of cell. -/
theorem absent_enter {f : Nat} (t : CellTag) {ret : U256} (hf : Free m f) (hp : f + 160 < 2 ^ 64)
    (h : ∀ m' f' p, Grown m m' f f' → f' ≤ f + 96 →
      Held m' f' p (canonicalAbsentValue t).data.toList → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx absentFn ⟨t.kindIndex.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 32) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  have red (k : Nat) : (Nat.toU256 k).and (Nat.toU256 255) = (Nat.toU256 (k % 256)) := sorry
  cases t
  case balance r a =>
    simp only [CellTag.kindIndex]
    steps [code absentFn, ite_true, ite_false, U256.eqCheck_eq_zero_iff, ne_eq]
    trace_state
    sorry
  case registry =>
    simp only [CellTag.kindIndex]
    steps [code absentFn, ite_true, ite_false, U256.eqCheck_eq_zero_iff, ne_eq]
    trace_state
    sorry
  all_goals sorry

end Knomosis.StepVMRoot
