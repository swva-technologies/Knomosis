-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.BlobSlots: the corpora of the blob
writer and of the slot reader.

`blob_slots.json` holds signed actions of every live kind in CBE, the
short form of each, and the row of slots they all make together.
`runtime/knomosis-blob` rebuilds both from the CBE alone
(`tests/lean_slots.rs`).

`slot_reads.json` holds windows of field elements, some of them spoiled,
and what the first slot of each holds.  `solidity/src/lib/SlotReader.sol`
is held to those (`SlotReader.t.sol`).

Both hold bytes and no digest, so they are the same under either hash.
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

/-- The largest action: a policy at its limit and the widest signer. -/
def largest : SignedAction :=
  { action := .declareLocalPolicy
      { clauses := [.requireRecipientIn 1 ((List.range 109).map UInt64.ofNat)] }
    signer := 0xFFFFFFFFFFFFFFFF, nonce := 1, sig := ⟨Array.replicate wireSignatureSize 0xAB⟩ }

/-- The corpus, in order of kind. -/
def actions : List SignedAction :=
  let (before, after) := generated.partition (·.action.tag ≤ 15)
  before ++ largest :: after

/-- Windows of each kind that the reader is held to. -/
def readsPerKind : Nat := 40

/-- What the reader is given: the elements of a few slots. -/
def windows : List (List Stream) :=
  (liveActionTags.flatMapM fun kind => Gen.replicateGen readsPerKind (Gen.wireWindow kind)).run' 3

/-- What the first slot of a window does. -/
def readWindow (els : List Stream) : Option PostedAction :=
  headResult postedCodec (slotsOfElements els)

/-- Two bytes of length, then the bytes. -/
def lengthPrefixed (s : Stream) : Stream :=
  UInt8.ofNat (s.length / 256) :: UInt8.ofNat s.length :: s

/-- One reading: the window, and what it holds.  An action is its signer in
    8 bytes, its signature, its kind and the fields the step verifier takes;
    nothing is the empty string. -/
def reading (els : List Stream) : Stream :=
  lengthPrefixed els.flatten ++ lengthPrefixed (match readWindow els with
    | none   => []
    | some p => (uint64BE p.signer.toNat ++ p.sig).data.toList ++
        UInt8.ofNat p.action.tag :: (actionFieldsForL1 p.action).data.toList)

/-- Bytes as a JSON string. -/
def hexStream (s : Stream) : Json := .str (hexFromBytes ⟨s.toArray⟩)

/-- The fixture. -/
def buildFixture : Json :=
  .obj
    [ ("identifier", .str "knomosis-blob/slots/v1")
    , ("rows", .arr (actions.map fun st => .obj
        [ ("kind", .num st.action.tag)
        , ("signedActionHex", hexStream (Encodable.encode (T := SignedAction) st))
        , ("postedHex", hexStream (projectSigned st).encode) ]))
    , ("slotsHex", hexStream (blobEncode postedCodec (actions.map projectSigned) 0).flatten) ]

/-- The reader's fixture: every reading, one after the other. -/
def buildReadsFixture : Json :=
  .obj
    [ ("identifier", .str "knomosis-blob/slot-reads/v2")
    , ("readsHex", hexStream (windows.flatMap reading)) ]

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "every live kind is in the blob corpus, and it reads back"
    , body := do
        for k in liveActionTags do
          assert (actions.any (·.action.tag == k)) s!"kind {k} is missing"
        let ps := actions.map projectSigned
        let slots := blobEncode postedCodec ps 0
        assert (slots.length ≤ slotsPerBlob) "the corpus fits one blob"
        assertEq ps (blobDecode postedCodec slots) "round trip" }
  , { name := "the windows hold every kind, and as many that hold nothing"
    , body := do
        let read := windows.map readWindow
        for k in liveActionTags do
          assert (read.any fun r => r.any (·.action.tag == k)) s!"kind {k} is never read"
        let nothing := (read.filter Option.isNone).length
        assert (3 * nothing ≥ read.length) s!"{nothing} of {read.length} hold nothing" }
  , { name := "write blob_slots.json fixture file"
    , body := CrossCheck.writeFixture "blob_slots.json" buildFixture.encodeIndented }
  , { name := "write slot_reads.json fixture file"
    , body := CrossCheck.writeFixture "slot_reads.json" buildReadsFixture.encodeIndented } ]

end BlobSlots
end LegalKernel.Test.Bridge.CrossCheck
