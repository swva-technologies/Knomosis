-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.BlobSlots: the blob writer's corpus.

Writes `blob_slots.json`: signed actions of every live kind in CBE, the
short form of each, and the row of slots they all make together.
`runtime/knomosis-blob` rebuilds both from the CBE alone
(`tests/lean_slots.rs`).  The corpus holds bytes and no digest, so it is
the same under either hash.
-/

import LegalKernel.Test.Framework
import LegalKernel.Test.RetiredTags
import LegalKernel.Test.Gen.Wire
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Encoding.PostedAction

namespace LegalKernel.Test.Bridge.CrossCheck
namespace BlobSlots

open LegalKernel.Encoding
open LegalKernel.Authority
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
  , { name := "write blob_slots.json fixture file"
    , body := CrossCheck.writeFixture "blob_slots.json" buildFixture.encodeIndented } ]

end BlobSlots
end LegalKernel.Test.Bridge.CrossCheck
