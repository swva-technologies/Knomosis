-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.BlobSlots: the corpus of the
slot reader, and the round trip through a blob.

`slot_reads.json` holds windows of field elements, some of them spoiled,
and what the first slot of each holds.  `solidity/src/lib/SlotReader.sol`
is held to those (`SlotReader.t.sol`).

It holds bytes and no digest, so it is the same under either hash.
-/

import LegalKernel.Test.Framework
import LegalKernel.Test.RetiredTags
import LegalKernel.Test.Gen.Wire
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Encoding.BlobOpening
import LegalKernel.Encoding.PostedAction
import LegalKernel.FaultProof.StepVMCoherence

namespace LegalKernel.Test.Bridge.CrossCheck
namespace BlobSlots

open LegalKernel.Encoding
open LegalKernel.Authority
open LegalKernel.FaultProof.StepVMCoherence
open LegalKernel.Test

/-- Rows of each kind. -/
def rowsPerKind : Nat := 8

/-- What can be posted among generated signed actions, kind by kind. -/
def generated : List SignedAction :=
  ((liveActionTags.flatMapM fun kind =>
    Gen.replicateGen rowsPerKind (Gen.wireSignedAction kind)).run' 2).filter fun st =>
      decide (Action.fieldsBounded st.action) && registeredKeyFits st.action

/-- The largest action: a policy at its limit, and the widest signer and limits. -/
def largest : SignedAction :=
  { action := .declareLocalPolicy
      { clauses := [.requireRecipientIn 1 ((List.range 109).map UInt64.ofNat)] }
    signer := 0xFFFFFFFFFFFFFFFF, nonce := 1, sig := ⟨Array.replicate wireSignatureSize 0xAB⟩
    limits := { relayOnly := true } }

/-- The corpus, in order of kind. -/
def actions : List SignedAction :=
  let (before, after) := generated.partition (·.action.tag ≤ 15)
  before ++ largest :: after

/-- Windows of each kind that the reader is held to. -/
def readsPerKind : Nat := 40

/-- The deal actions with an amount `n` that only a deal has to hold. -/
def dealAmounts (n : Nat) : List Action :=
  let terms : Deals.DealTerms :=
    { text := ⟨Array.replicate 32 7⟩, resource := 1, payer := 4, agent := 4, payee := 5
      pool := 1, amount := 9, fallback := 3, last := 8, minPay := 2 }
  [ .deal (.openPool 1 1 n), .deal (.openDeal 0 { terms with amount := n })
  , .deal (.openDeal 0 { terms with fallback := n }), .deal (.openDeal 0 { terms with minPay := n }) ]

/-- One window for each of `dealAmounts n`. -/
def dealWindows (n : Nat) : List (List Stream) :=
  (dealAmounts n).map fun action =>
    (toSlots (PostedAction.encode
      { action, signer := 4, sig := ⟨Array.replicate wireSignatureSize 0xAB⟩, limits := {} })).flatMap slotToElements

/-- What the reader is given: the elements of a few slots, and last the
    largest amounts that a deal can hold and the ones after them. -/
def windows : List (List Stream) :=
  (liveActionTags.flatMapM fun kind => Gen.replicateGen readsPerKind (Gen.wireWindow kind)).run' 3 ++
    dealWindows (Swaps.sizeLimit - 1) ++ dealWindows Swaps.sizeLimit

/-- What the first slot of a window does. -/
def readWindow (els : List Stream) : Option PostedAction :=
  headResult postedCodec (slotsOfElements els)

/-- Two bytes of length, then the bytes. -/
def lengthPrefixed (s : Stream) : Stream :=
  UInt8.ofNat (s.length / 256) :: UInt8.ofNat s.length :: s

/-- One reading: the window, and what it holds.  An action is its signer in
    8 bytes, its signature, its limits in 8, 8 and 1, its kind and the fields
    the step verifier takes;
    nothing is the empty string. -/
def reading (els : List Stream) : Stream :=
  lengthPrefixed els.flatten ++ lengthPrefixed (match readWindow els with
    | none   => []
    | some p => (uint64BE p.signer.toNat ++ p.sig ++ uint64BE p.limits.maxCharge.toNat ++
          uint64BE p.limits.lastTurn.toNat).data.toList ++
        UInt8.ofNat p.limits.relayOnly.toNat :: UInt8.ofNat p.action.tag :: (actionFieldsForL1 p.action).data.toList)

/-- Bytes as a JSON string. -/
def hexStream (s : Stream) : Json := .str (hexFromBytes ⟨s.toArray⟩)

/-- The reader's fixture: every reading, one after the other. -/
def buildReadsFixture : Json :=
  .obj
    [ ("identifier", .str "knomosis-blob/slot-reads/v3")
    , ("readsHex", hexStream (windows.flatMap reading)) ]

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "every live kind is in the blob corpus, and it reads back"
    , body := do
        for k in liveActionTags do
          assertThat (actions.any (·.action.tag == k)) s!"kind {k} is missing"
        let ps := actions.map projectSigned
        let slots := blobEncode postedCodec ps 0
        assertThat (slots.length ≤ slotsPerBlob) "the corpus fits one blob"
        assertEq ps (blobDecode postedCodec slots) "round trip" }
  , { name := "the windows hold every kind, and as many that hold nothing"
    , body := do
        let read := windows.map readWindow
        for k in liveActionTags do
          assertThat (read.any fun r => r.any (·.action.tag == k)) s!"kind {k} is never read"
        let nothing := (read.filter Option.isNone).length
        assertThat (3 * nothing ≥ read.length) s!"{nothing} of {read.length} hold nothing" }
  , { name := "a deal's amounts are read up to the most that it can hold"
    , body := do
        assertEq ((dealAmounts (Swaps.sizeLimit - 1)).map some)
          ((dealWindows (Swaps.sizeLimit - 1)).map fun w => (readWindow w).map (·.action)) "the most"
        assertThat ((dealWindows Swaps.sizeLimit).all fun w => (readWindow w).isNone) "one more" }
  , { name := "write slot_reads.json fixture file"
    , body := CrossCheck.writeFixture "slot_reads.json" buildReadsFixture.encodeIndented } ]

end BlobSlots
end LegalKernel.Test.Bridge.CrossCheck
