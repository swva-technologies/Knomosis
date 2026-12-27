-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.StepVMCoherence
import LegalKernel.FaultProof.WitnessAbi
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Encoding.PolicyTable
import LegalKernel.Test.Gen.Case

/-!
LegalKernel.Test.Gen.StepCorpus — the generated step-verifier corpus
(remediation plan §11.1 MX.2, Genesis Plan §15D.9).

For each generated case: the action's kind and signer, whether it was
signed or queued, its log index, the policy table, whether Lean admits the action, and a list of attempts.  An attempt is a pre-root, the action's field bytes, a
bundle and Lean's own verdict on them, `verifierPostRootMulti`: the
post-root it reaches, or a refusal.  The first attempt is the honest
one; the rest are mutations of it, one per `Mutation`.  `solidity/test/CrossCheck/StepVMRootMulti.t.sol` gives
each bundle to `executeStepToRootMulti`, asks `KnomosisAdmission` about
the honest cells, and compares.

The three mutations that change the cell set carry an HONEST proof of
the changed set, so only the frontier check can refuse them.  A
damaged cell comes with the root of a tree that holds it, so only the
decoders can.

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
  /-- More witnesses than a proof may carry. -/
  | tooManyWitnesses
  /-- One opened cell is a witness as well. -/
  | witnessedCell
  /-- One cell's value is damaged, in the tree as well. -/
  | damagedCell
  /-- The action's field bytes are cut short. -/
  | shortFields
  /-- A choice, a membership or an effect's tag is a number that names
      none. -/
  | unnamedField
  deriving Repr, DecidableEq

/-- Every mutation, in the consumer's order. -/
def mutations : List Mutation :=
  [ .honest, .permuted, .forgedValue, .forgedPresence, .shortWire, .longWire,
    .forgedSibling, .flippedMaskBit, .longMask, .wrongWitnesses, .repeatedCell,
    .missingCell, .extraCell, .exchangedCell, .tooManyWitnesses, .witnessedCell,
    .damagedCell, .shortFields, .unnamedField ]

/-- Change one byte of a non-empty string; add one to an empty string. -/
def forgeBytes (bs : ByteArray) : Gen ByteArray := do
  let i ← below bs.size
  let d ← range 1 255
  pure (if bs.size = 0 then ⟨#[UInt8.ofNat d]⟩ else bs.set! i (bs.get! i ^^^ UInt8.ofNat d))

/-- Where the tags of a cell value stand: numbers take 9 bytes, amounts 33,
    and strings what their length says. -/
def heads (bs : ByteArray) : List Nat :=
  go 0 (bs.size / 9)
where
  /-- The tags from `at_` on. -/
  go (at_ : Nat) : Nat → List Nat
    | 0 => []
    | fuel + 1 =>
      if bs.size ≤ at_ then [] else
        let length := match bs.get! at_ with
          | 2 => 9 + (bs.get! (at_ + 1)).toNat
          | 6 => 33
          | _ => 9
        at_ :: go (at_ + length) fuel

/-- Damage a cell value where a decoder looks: a tag, a number
    set to zero or to a number near its greatest, or the length.  The
    greatest itself is left out: a counter there would wrap, which
    `ExtendedState.CanonicalBounds` rules out of every reached state. -/
def damageBytes (bs : ByteArray) : Gen ByteArray := do
  let head ← pick 0 (heads bs)
  let width := if bs.size ≠ 0 && bs.get! head = 6 then 32 else 8
  let fill (b : UInt8) : ByteArray :=
    (List.range width).foldl (fun acc i => if head + 1 + i < acc.size
      then acc.set! (head + 1 + i) b else acc) bs
  weighted (forgeBytes bs)
    [ (2, pure (if bs.size = 0 then bs else bs.set! head 0xFF)),
      (2, pure (fill 0)), (2, pure (fill 0xFE)),
      (1, pure (bs.extract 0 (bs.size - 1))), (1, pure (bs.push 0)),
      (1, forgeBytes bs) ]

/-- `es`'s honest opening of `ts`. -/
def openCells (es : ExtendedState) (ts : List CellTag) : MultiBundle :=
  { cells := ts.map fun t => (t, getCellValue es t), proof := proveStateCells hashBytes es ts }

/-- A cell outside `ts`: a user's nonce or balance. -/
def genOtherCell (ts : List CellTag) : Gen CellTag :=
  pick .bridgeNextWdId ((actors.flatMap fun a => [.nonce a, .balance 1 a]).filter (· ∉ ts))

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
      -- Often a room, which a law asks for before anything else.
      let i ← weighted (below b.cells.length)
        [(1, below b.cells.length), (1, pure (b.cells.findIdx (·.1.kindIndex = 15) % b.cells.length))]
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
      -- The last byte has the bits no gap uses.
      let g ← weighted (below (mask.size * 8))
        [(7, below (mask.size * 8)), (1, range ((mask.size - 1) * 8) (mask.size * 8 - 1))]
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
      pure (some { b with cells := b.cells ++ [← pick (.bridgeNextWdId, .empty) b.cells] })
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
  | .tooManyWitnesses => do
      let ws := (List.range 33).map fun i => (uint256BE i, uint256BE 1)
      pure (some { b with proof := { b.proof with witnesses := ws } })
  | .witnessedCell => do
      let (t, v) ← pick (.bridgeNextWdId, .empty) b.cells
      let ws := b.proof.witnesses ++ [(smtCellKey hashBytes t, hashBytes v)]
      pure (some { b with proof := { b.proof with witnesses := ws } })
  | .damagedCell => do
      -- Often a deal or a proposal, which have the most fields.
      let kind ← pick 25 [17, 25]
      let i ← weighted (below b.cells.length)
        [(1, below b.cells.length), (1, pure (b.cells.findIdx (·.1.kindIndex = kind) % b.cells.length))]
      let some (t, v) := b.cells[i]? | pure none
      pure (some { b with cells := b.cells.set i (t, ← damageBytes v) })
  | .shortFields | .unnamedField => pure (some b)
where
  /-- The path order an honest proof is built in. -/
  sortCells (ts : List CellTag) : List CellTag := frontierOf hashBytes ts

/-! ## Cases -/

/-- A mutated step and Lean's verdict on it. -/
structure Attempt where
  /-- What was done to the honest bundle. -/
  shape : Mutation
  /-- The pre-root it is claimed against. -/
  preRoot : StateCommit
  /-- The action's field bytes. -/
  fields : ByteArray
  /-- The bundle. -/
  bundle : MultiBundle
  /-- The post-root the verifier reaches, or its refusal. -/
  verdict : Option StateCommit

/-- The kinds the step verifier reads fields of, all of a fixed length
    but for the key at the end of 4. -/
def fieldKinds : List Nat :=
  [0, 1, 2, 4, 5, 13, 14, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32] ++ List.range' 33 10

/-- The case's action as the ledger runs it: signed, or from the inbox. -/
def ledgerAction (c : GenCase) (queued : Bool) : LedgerAction :=
  if queued then ⟨c.st.action, c.st.signer, inboxOrigin c.st.signer⟩
  else ⟨c.st.action, c.st.signer, .signed (expectsNonce c.es c.st.signer) default c.st.terms (limitsOf c.st)⟩

/-- Every attempt at a case.  Field bytes cut short are no action's, so
    the verdict on them is a refusal, and a damaged cell is claimed
    against the root its own proof reaches. -/
def attempts (c : GenCase) (queued : Bool) : Gen (List Attempt) := do
  let b := stepMultiBundle c.es (ledgerAction c queued)
  let root := commitExtendedState c.es
  let fields := actionFieldsForL1 c.st.action
  let kind := c.st.action.tag
  mutations.filterMapM fun m => do
    let some b' ← m.apply c.es b | pure none
    if m = .shortFields then
      if kind ∉ fieldKinds then return none
      let n ← below (if kind = 4 then 8 else fields.size)
      return some { shape := m, preRoot := root, fields := fields.extract 0 n, bundle := b'
                    verdict := none }
    if m = .unnamedField then
      -- The third field of these kinds; its tag byte is at 18.
      if kind ∉ [27, 28, 29, 31] then return none
      return some { shape := m, preRoot := root, bundle := b', verdict := none
                    fields := fields.set! 19 (UInt8.ofNat (← range 3 255)) }
    let root' := if m = .damagedCell then
        (b'.proof.root hashBytes true
          (b'.cells.map fun (t, v) => openedAt hashBytes t v)).getD root
      else root
    pure (some { shape := m, preRoot := root', fields, bundle := b'
                 verdict := verifierPostRootMulti root' (ledgerAction c queued) c.idx b' })

/-- An attempt as the consumer's `StepAttempt`. -/
def attemptAbi (a : Attempt) : Abi :=
  .struct
    [ .nat (mutations.idxOf a.shape)
    , .word a.preRoot
    , .bytes a.fields
    , cellsAbi a.bundle
    , proofAbi a.bundle.proof
    , .nat a.verdict.isSome.toNat
    , .word (a.verdict.getD (uint256BE 0)) ]

/-- Lean's verdict on whether the ledger admits the case's action, from
    the honest cells alone.  The nonce of a signed one is the one the state
    expects, which is the only one a posted action has, and every signature
    of a registered key counts: the consumer signs with a key of its own. -/
def admitted (c : GenCase) (queued : Bool) : Bool :=
  verifierAdmissible (fun _ _ _ => true) c.table genDeploymentId
    (bundleValueAt (stepMultiBundle c.es (ledgerAction c queued)))
    (ledgerAction c queued) c.idx

/-- A case as the consumer's `StepCase`, in hex. -/
def caseLine (c : GenCase) (queued : Bool) (as : List Attempt) : String :=
  let terms := (ledgerAction c queued).terms
  let limits := limitsOf (ledgerAction c queued)
  hexFromBytes <| uint256BE 32 ++ (Abi.struct
    [ .nat (actionKindByte c.st.action).toNat
    , .nat c.st.signer.toNat
    , .nat queued.toNat
    , .nat terms.charge, .nat terms.poster.toNat, .nat terms.pay, .nat terms.relayed.toNat
    , .nat limits.maxCharge.toNat, .nat limits.lastTurn.toNat, .nat limits.relayOnly.toNat
    , .nat c.idx
    , .bytes (Encoding.PolicyTable.encodeAsBytes c.table)
    , .nat (admitted c queued).toNat
    , .array (as.map attemptAbi) ]).encode

/-- A case, a third of them and most deposits from the inbox, and its
    attempts. -/
def drawCase : Gen (GenCase × Bool × List Attempt) := do
  let c ← genCase
  let queued ← if c.st.origin = .deposited then pure true else chance 1 3
  pure (c, queued, ← attempts c queued)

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
      let ((c, queued, as), rng') := drawCase.run rng
      rng := rng'
      h.putStrLn (caseLine c queued as)
  return 0

/-! ## Lean's own verdicts -/

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "Gen: each bundle's verdict is the one its mutation calls for"
    , body := do
        for (c, i) in (genCases 20261222 200).zipIdx do
          let queued := i % 3 = 0
          let k := c.st.action.tag
          let published := commitExtendedState (stepFunction c.es (ledgerAction c queued) c.idx)
          for a in (attempts c queued).run' (k + c.idx) do
            -- What a damaged cell leads to depends on the damage.
            if a.shape = .damagedCell then continue
            let wanted := match a.shape with
              | .honest | .permuted => if FaultProofAdjudicable c.st.action then some published
                                       else none
              | _ => none
            assertThat (a.verdict == wanted) s!"kind {k}, {reprStr a.shape}: \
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
