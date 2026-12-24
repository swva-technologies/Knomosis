-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.WitnessAbi: what the refuter on L1 is shown for an
action (`KnomosisRefuter.Step`; docs/abi.md §15; remediation plan DG.4a).

The kernel process and the corpora that hold the contracts to Lean both
write it from here.

This module is non-TCB.
-/

import LegalKernel.Authority.BudgetGate
import LegalKernel.FaultProof.StepVMCoherence
import LegalKernel.FaultProof.Terminate

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.FaultProof.StepVMCoherence

/-! ## ABI encoding -/

/-- A value in Solidity's ABI, as far as a witness needs it. -/
inductive Abi where
  /-- A static 32-byte word. -/
  | word (b : ByteArray)
  /-- A `bytes`. -/
  | bytes (b : ByteArray)
  /-- A dynamic array. -/
  | array (xs : List Abi)
  /-- A struct. -/
  | struct (xs : List Abi)

/-- A number as a word. -/
def Abi.nat (n : Nat) : Abi := .word (uint256BE n)

/-- Whether a value is stored behind an offset. -/
partial def Abi.isDynamic : Abi → Bool
  | .word _    => false
  | .struct xs => xs.any Abi.isDynamic
  | _          => true

mutual

/-- The ABI encoding of a value, without its own offset. -/
partial def Abi.encode : Abi → ByteArray
  | .word b    => b
  | .bytes b   => uint256BE b.size ++ b ++ ⟨Array.replicate ((32 - b.size % 32) % 32) 0⟩
  | .array xs  => uint256BE xs.length ++ encodeSeq xs
  | .struct xs => encodeSeq xs

/-- Heads, then tails: a dynamic member's head is its tail's offset. -/
partial def encodeSeq (xs : List Abi) : ByteArray :=
  let parts := xs.map fun x => (x.isDynamic, x.encode)
  let headSize := parts.foldl (fun n p => n + if p.1 then 32 else p.2.size) 0
  let (heads, tails) := parts.foldl (init := (ByteArray.empty, ByteArray.empty))
    fun (heads, tails) (dyn, bs) =>
      if dyn then (heads ++ uint256BE (headSize + tails.size), tails ++ bs)
      else (heads ++ bs, tails)
  heads ++ tails

end

/-! ## A step -/

/-- A proof as L1's `SmtMultiVerifier.Proof`. -/
def proofAbi (p : SmtMultiProof) : Abi :=
  .struct [ .bytes p.gapMask, .array (p.siblings.toList.map .word),
            .array (p.witnesses.map fun w => .struct [.word w.1, .word w.2]) ]

/-- A bundle's cells as L1's `StepWrites.OpenedCell[]`. -/
def cellsAbi (b : MultiBundle) : Abi :=
  .array (b.cells.map fun (t, v) =>
    let (kind, keyA, keyB) := t.flatKey
    .struct [.nat kind, .nat keyA, .nat keyB, .bytes v])

/-- A bundle as L1's `KnomosisRefuter.Step`. -/
def stepAbi (b : MultiBundle) : Abi := .struct [cellsAbi b, proofAbi b.proof]

/-- Whether the refuter asks for the cells of an action: a dispute can settle
    it, and its fields are ones an action can have. -/
def isAsked (a : Action) : Bool :=
  FaultProofAdjudicable a && decide (Action.fieldsBounded a) && registeredKeyFits a

end FaultProof
end LegalKernel
