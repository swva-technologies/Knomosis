-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Fits

/-!
Knomosis.StepVMRoot.Texts: byte strings in memory (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.Encoding

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256}
  {L L' p : Nat} {d ret k : U256} {xs : List UInt8}

/-- The bytes `cs` in memory at `L`, behind their number. -/
structure Text (m : Memory) (L : Nat) (cs : List UInt8) : Prop where
  /-- How many. -/
  len : m.wordAt L = cs.length.toU256
  /-- They. -/
  byte : ∀ t < cs.length, m.byteAt (32 + (t + L)) = cs.getD t 0

/-- It stays. -/
theorem Text.same {cs : List UInt8} {q : Nat} (h : Text m L cs) (hs : Same m m' 96 (q - 96))
    (hL : 128 ≤ L) (hq : L + 32 + cs.length ≤ q) : Text m' L cs :=
  ⟨(hs.wordAt (by omega) (by omega)).trans h.len,
    fun t ht => (hs _ (by omega) (by omega)).trans (h.byte t ht)⟩

/-- It is read. -/
theorem Text.read {cs : List UInt8} (h : Text m L cs) : (m.read (L + 32) cs.length).1 = cs := by
  rw [Memory.read_eq_map]
  refine List.ext_getElem (by simp) fun t h1 h2 => ?_
  have := h.byte t h2
  rw [List.getD_eq_getElem _ _ h2, show 32 + (t + L) = L + 32 + t by omega] at this
  simpa using this

/-- A word below what is written. -/
theorem wordAt_below {a b : Nat} {zs : Bytes} (h : b + 32 ≤ a) :
    (m.write a zs).wordAt b = m.wordAt b := Memory.wordAt_write_disjoint _ _ _ _ (.inr h)

end Knomosis.StepVMRoot
