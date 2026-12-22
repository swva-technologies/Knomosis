-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.StepVMCoherence
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Gen.Case

/-!
LegalKernel.Test.Gen.StepCorpus — the generated step-verifier corpus
(remediation plan §11.1 MX.2, Genesis Plan §15D.9).

For each generated case: the pre-root, the action in its L1 form, and a
list of attempts.  An attempt is a bundle and Lean's own verdict on it,
`verifierPostRootMulti`: the post-root it reaches, or a refusal.  The
first attempt is the honest bundle; the rest are mutations of it, one
per `Mutation`.  `solidity/test/CrossCheck/StepVMRootMulti.t.sol` gives
each bundle to `executeStepToRootMulti` and compares.

The three mutations that change the cell set carry an HONEST proof of
the changed set, so only the frontier check can refuse them.

One case is one line: the ABI encoding of the consumer's `StepCase`,
in hex.  The corpus is generated, read and discarded
(`scripts/verify_keccak_crossstack.sh`); `Tests step-corpus` writes it.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Test.Gen.StepCorpus

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence
open LegalKernel.Runtime (hashBytes)
open LegalKernel.Test
open LegalKernel.Test.Bridge.CrossCheck (hexFromBytes)

/-! ## ABI encoding -/

/-- A value in Solidity's ABI, as far as `StepCase` needs it. -/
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

/-! ## Mutations -/

/-- What is done to an honest bundle.  The order is the consumer's
    `shape` column. -/
inductive Mutation where
  /-- Nothing. -/
  | honest
  /-- The cells in reverse order, which carries no meaning. -/
  | permuted
  /-- One claimed pre-value has a byte changed, or a byte added. -/
  | forgedValue
  /-- One claimed pre-value is the value of absence, or stops being it. -/
  | forgedPresence
  /-- The wire is one sibling short. -/
  | shortWire
  /-- The wire has one sibling too many. -/
  | longWire
  /-- One sibling has a byte changed. -/
  | forgedSibling
  /-- One mask bit is flipped. -/
  | flippedMaskBit
  /-- The mask has one byte too many. -/
  | longMask
  /-- One witness is dropped, or an invented one added. -/
  | wrongWitnesses
  /-- One cell is opened twice. -/
  | repeatedCell
  /-- One cell is missing, with an honest proof of the others. -/
  | missingCell
  /-- One extra cell is opened, with an honest proof. -/
  | extraCell
  /-- One cell is exchanged for another, with an honest proof. -/
  | exchangedCell
  deriving Repr, DecidableEq

/-- Every mutation, in the consumer's order. -/
def mutations : List Mutation :=
  [ .honest, .permuted, .forgedValue, .forgedPresence, .shortWire, .longWire,
    .forgedSibling, .flippedMaskBit, .longMask, .wrongWitnesses, .repeatedCell,
    .missingCell, .extraCell, .exchangedCell ]

/-- Change one byte of a non-empty string; add one to an empty string. -/
def forgeBytes (bs : ByteArray) : Gen ByteArray := do
  let i ← below bs.size
  let d ← range 1 255
  pure (if bs.size = 0 then ⟨#[UInt8.ofNat d]⟩ else bs.set! i (bs.get! i ^^^ UInt8.ofNat d))

/-- `es`'s honest opening of `ts`. -/
def openCells (es : ExtendedState) (ts : List CellTag) : MultiBundle :=
  { cells := ts.map fun t => (t, getCellValue es t), proof := proveStateCells hashBytes es ts }

/-- A cell outside `ts`: a user's nonce or balance. -/
def genOtherCell (ts : List CellTag) : Gen CellTag :=
  pick .bridgeBoldTvlCap ((actors.flatMap fun a => [.nonce a, .balance 1 a]).filter (· ∉ ts))

/-- Mutate the honest bundle `b` of `es`; `none` where the mutation
    needs a part that `b` does not have. -/
def Mutation.apply (es : ExtendedState) (b : MultiBundle) :
    Mutation → Gen (Option MultiBundle)
  | .honest => pure (some b)
  | .permuted => pure (some { b with cells := b.cells.reverse })
  | .forgedValue => do
      let i ← below b.cells.length
      let some (t, v) := b.cells[i]? | pure none
      pure (some { b with cells := b.cells.set i (t, ← forgeBytes v) })
  | .forgedPresence => do
      let i ← below b.cells.length
      let some (t, v) := b.cells[i]? | pure none
      let absent := canonicalAbsentValue t
      let v' ← if v == absent then forgeBytes v else pure absent
      pure (some { b with cells := b.cells.set i (t, v') })
  | .shortWire =>
      pure (if b.proof.siblings.isEmpty then none
        else some { b with proof := { b.proof with siblings := b.proof.siblings.pop } })
  | .longWire =>
      pure (some { b with proof :=
        { b.proof with siblings := b.proof.siblings.push (uint256BE 1) } })
  | .forgedSibling => do
      let i ← below b.proof.siblings.size
      let some s := b.proof.siblings[i]? | pure none
      pure (some { b with proof :=
        { b.proof with siblings := b.proof.siblings.set! i (← forgeBytes s) } })
  | .flippedMaskBit => do
      let mask := b.proof.gapMask
      let g ← below (mask.size * 8)
      pure (if mask.size = 0 then none
        else some { b with proof := { b.proof with
          gapMask := mask.set! (g / 8) (mask.get! (g / 8) ^^^ UInt8.ofNat (1 <<< (g % 8))) } })
  | .longMask =>
      pure (some { b with proof := { b.proof with gapMask := b.proof.gapMask.push 0 } })
  | .wrongWitnesses =>
      pure (some { b with proof := { b.proof with witnesses :=
        match b.proof.witnesses with
        | []      => [(uint256BE 1, uint256BE 2)]
        | _ :: ws => ws } })
  | .repeatedCell => do
      pure (some { b with cells := b.cells ++ [← pick (.budgetPolicy, .empty) b.cells] })
  | .missingCell => do
      let ts := b.cells.map Prod.fst
      pure (some (openCells es (ts.eraseIdx (← below ts.length))))
  | .extraCell => do
      let ts := b.cells.map Prod.fst
      pure (some (openCells es (sortCells ((← genOtherCell ts) :: ts))))
  | .exchangedCell => do
      let ts := b.cells.map Prod.fst
      pure (some (openCells es
        (sortCells ((← genOtherCell ts) :: ts.eraseIdx (← below ts.length)))))
where
  /-- The path order an honest proof is built in. -/
  sortCells (ts : List CellTag) : List CellTag := frontierOf hashBytes ts

/-! ## Cases -/

/-- A mutated bundle and Lean's verdict on it. -/
structure Attempt where
  /-- What was done to the honest bundle. -/
  shape : Mutation
  /-- The bundle. -/
  bundle : MultiBundle
  /-- The post-root the verifier reaches, or its refusal. -/
  verdict : Option StateCommit

/-- Every attempt at a case. -/
def attempts (c : GenCase) : Gen (List Attempt) := do
  let b := stepMultiBundle c.es c.st
  let root := commitExtendedState c.es
  mutations.filterMapM fun m => do
    pure ((← m.apply c.es b).map fun b' =>
      { shape := m, bundle := b'
        verdict := verifierPostRootMulti root c.st.action c.st.signer c.idx b' })

/-- A proof as the consumer's `SmtMultiVerifier.Proof`. -/
def proofAbi (p : SmtMultiProof) : Abi :=
  .struct [ .bytes p.gapMask, .array (p.siblings.toList.map .word),
            .array (p.witnesses.map fun w => .struct [.word w.1, .word w.2]) ]

/-- An attempt as the consumer's `StepAttempt`. -/
def attemptAbi (a : Attempt) : Abi :=
  .struct
    [ .nat (mutations.idxOf a.shape)
    , .array (a.bundle.cells.map fun (t, v) =>
        let (kind, keyA, keyB) := t.flatKey
        .struct [.nat kind, .nat keyA, .nat keyB, .bytes v])
    , proofAbi a.bundle.proof
    , .nat a.verdict.isSome.toNat
    , .word (a.verdict.getD (uint256BE 0)) ]

/-- A case as the consumer's `StepCase`, in hex. -/
def caseLine (c : GenCase) (as : List Attempt) : String :=
  hexFromBytes <| uint256BE 32 ++ (Abi.struct
    [ .word (commitExtendedState c.es)
    , .nat (actionKindByte c.st.action).toNat
    , .bytes (actionFieldsForL1 c.st.action)
    , .nat c.st.signer.toNat
    , .nat c.idx
    , .array (as.map attemptAbi) ]).encode

/-- Write the first `n` cases of the stream `seed` names to `path`, one
    per line.  Refused on a fallback-hash build, whose roots the EVM
    cannot reach. -/
def write (seed n : Nat) (path : System.FilePath) : IO UInt32 := do
  unless isKeccak256Linked do
    IO.eprintln "step-corpus: this build hashes with the fallback, not keccak256"
    return 1
  IO.FS.withFile path .write fun h => do
    let mut rng := Rng.ofSeed seed
    for _ in [0:n] do
      let ((c, as), rng') := (do let c ← genCase; pure (c, ← attempts c) : Gen _).run rng
      rng := rng'
      h.putStrLn (caseLine c as)
  return 0

/-! ## Lean's own verdicts -/

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "Gen: each bundle's verdict is the one its mutation calls for"
    , body := do
        for c in genCases 20261222 200 do
          let k := c.st.action.tag
          let published := commitExtendedState (stepFunction c.es c.st c.idx)
          for a in (attempts c).run' (k + c.idx) do
            let wanted := match a.shape with
              | .honest | .permuted => if FaultProofAdjudicable c.st.action then some published
                                       else none
              | _ => none
            assert (a.verdict == wanted) s!"kind {k}, {reprStr a.shape}: \
              verdict {a.verdict.map hexFromBytes}, wanted {wanted.map hexFromBytes}"
    }
  , { name := "ABI: a struct's encoding"
    , body := do
        -- `cast abi-encode 'f((uint256,bytes,(uint256,uint256)[]))' '(1,0xaabb,[(2,3)])'`
        let v := Abi.struct [.nat 1, .bytes ⟨#[0xAA, 0xBB]⟩, .array [.struct [.nat 2, .nat 3]]]
        let words := [32, 1, 96, 160, 2, 0xAABB * 256 ^ 30, 1, 2, 3]
        assertEq (expected := hexFromBytes (words.foldl (· ++ uint256BE ·) .empty))
          (actual := hexFromBytes (uint256BE 32 ++ v.encode)) "against cast"
    }
  ]

end LegalKernel.Test.Gen.StepCorpus
