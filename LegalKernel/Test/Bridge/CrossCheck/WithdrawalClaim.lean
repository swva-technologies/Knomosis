-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Runtime.Withdrawal
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Gen.StepCorpus

/-!
LegalKernel.Test.Bridge.CrossCheck.WithdrawalClaim: what L1 pays a
withdrawal against.

`withdrawal_claim.json` holds records of withdrawals, each with a proof and a
state root, and what `withdrawalOpens` says of the three: every pending
withdrawal of some random states, and changes to the record, the proof and
the root.  `solidity/test/CrossCheck/WithdrawalClaim.t.sol` has
`KnomosisBridge` say the same.
-/

namespace LegalKernel.Test.Bridge.CrossCheck
namespace WithdrawalClaim

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Gen
open LegalKernel.Test.Gen.StepCorpus (Mutation openCells)
open LegalKernel.FaultProof.StepVMCoherence (uint256BE)

/-- A record shown to L1. -/
structure Claim where
  /-- Which change made it; empty for none. -/
  change : String
  /-- The root it is held against. -/
  root : StateCommit
  /-- The record. -/
  wd : PendingWithdrawal
  /-- The proof. -/
  proof : SmtMultiProof

/-- What L1 has to say of it. -/
def Claim.opens (c : Claim) : Bool := withdrawalOpens hashBytes c.root c.wd c.proof

/-- A number of `bits` bits or fewer, mostly small. -/
def genNumber (bits : Nat) : Gen Nat :=
  weighted (range 1 1000) [(3, range 1 1000), (1, below (2 ^ bits)), (1, pure (2 ^ bits - 1))]

/-- A state with one to five withdrawals, numbered anywhere. -/
def genWithdrawals : Gen ExtendedState := do
  let es ← genState
  let mut pending : Std.TreeMap WithdrawalId PendingWithdrawal compare := ∅
  for _ in List.range (← range 1 5) do
    let wdId ← genNumber 64
    pending := pending.insert wdId
      { resource := UInt64.ofNat (← genNumber 64), recipient := ← genEthAddress
        amount := ← genNumber 256, maxFee := ← genNumber 256, position := ← genNumber 64, wdId }
  pure { es with bridge := { es.bridge with pending } }

/-- Another record: one of its fields is another. -/
def changeRecord (wd : PendingWithdrawal) : Gen PendingWithdrawal := do
  let other (n bits : Nat) : Gen Nat := do pure ((n + (← range 1 1000)) % 2 ^ bits)
  match ← below 6 with
  -- The other resource that the bridge pays in.
  | 0 => pure { wd with resource := (wd.resource + 1) % 2 }
  | 1 => pure { wd with recipient := ⟨(wd.recipient.val + 1) % ethAddressBound,
                                      Nat.mod_lt _ (Nat.two_pow_pos 160)⟩ }
  | 2 => pure { wd with amount := ← other wd.amount 256 }
  | 3 => pure { wd with maxFee := ← other wd.maxFee 256 }
  | 4 => pure { wd with position := ← other wd.position 64 }
  | _ => pure { wd with wdId := ← other wd.wdId 64 }

/-- The changes to a proof. -/
def proofChanges : List Mutation :=
  [ .shortWire, .longWire, .forgedSibling, .flippedMaskBit, .longMask, .wrongWitnesses,
    .tooManyWitnesses ]

/-- Each withdrawal of a state as it is, and changed in every way that it can
    be. -/
def genClaims : Gen (List Claim) := do
  let es ← genWithdrawals
  let root := commitExtendedState es
  let mut claims := []
  for (_, wd) in es.bridge.pending.toList do
    let bundle := openCells es [.bridgePending wd.wdId]
    let honest : Claim := ⟨"", root, wd, bundle.proof⟩
    claims := claims ++
      [ honest
      , { honest with change := "record", wd := ← changeRecord wd }
      , { honest with change := "root", root := commitExtendedState (← genWithdrawals) } ]
    let change ← pick .shortWire proofChanges
    if let some b := ← change.apply es bundle then
      claims := claims ++ [{ honest with change := "proof", proof := b.proof }]
  pure claims

/-- The claims. -/
def claims : List Claim := (Gen.run' (seed := 17) (replicateGen 40 genClaims)).flatten

/-- A claim as the consumer's `Claim`: the call that shows it to the bridge once
    `period` periods have settled before its root. -/
def Claim.abi (c : Claim) (period : Nat) : Abi :=
  .struct [.word c.root, .bytes (withdrawalCall period c.wd c.proof), .nat c.opens.toNat]

/-- The fixture. -/
def buildFixture : Json :=
  .obj
    [ ("identifier", .str "knomosis-bridge/withdrawal-claim/v1")
    , ("claimsHex", .str (hexFromBytes
        (uint256BE 32 ++ (Abi.array (claims.zipIdx.map fun (c, i) => c.abi i)).encode))) ]

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "every withdrawal of the ledger passes, and nothing else does"
    , body := do
        for c in claims do
          assertEq (expected := c.change.isEmpty) (actual := c.opens) s!"changed: {c.change}"
        for change in ["", "record", "root", "proof"] do
          let n := claims.countP (·.change == change)
          assertThat (n ≥ 60) s!"{n} claims changed in: {change}" }
  , { name := "API: a record that passes is the ledger's"
    , body := do
        let _ : ∀ {H : ByteArray → ByteArray} (_ : Hash32 H) (es : ExtendedState)
            (wd : PendingWithdrawal) (p : SmtMultiProof),
            StateCellsWellFormed es → ExtendedState.CanonicalBounds es → WithdrawalFits wd →
            CollisionFreeOn (withdrawalPreimages H es wd p) (cutHash H) →
            withdrawalOpens H (commitExtendedStateWith H es) wd p = true →
            es.bridge.pending[wd.wdId]? = some wd := @withdrawal_claim_sound
        let _ : ∀ {H : ByteArray → ByteArray} (_ : Hash32 H) (es : ExtendedState)
            (wd : PendingWithdrawal), StateCellsWellFormed es → wd.wdId < 256 ^ 8 →
            CollisionFreeOn ((withdrawalCells es wd).map cellKeyPreimage) H →
            es.bridge.pending[wd.wdId]? = some wd →
            withdrawalOpens H (commitExtendedStateWith H es) wd
              (proveStateCells H es [.bridgePending wd.wdId]) = true := @withdrawal_claim_complete
        pure () }
  , { name := "write withdrawal_claim.json fixture file"
    , body := CrossCheck.writeHashDependentFixture "withdrawal_claim.json"
        buildFixture.encodeIndented } ]

end WithdrawalClaim
end LegalKernel.Test.Bridge.CrossCheck
