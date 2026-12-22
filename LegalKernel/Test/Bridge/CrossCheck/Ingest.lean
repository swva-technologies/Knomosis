-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.Ingest — the L1-event translation
corpus (remediation plan MX.4).

Writes `l1_ingest.json`: runs of generated L1 events, each threaded
through `Bridge.ingest` from the empty address book.  Every step records
the event, the unsigned bridge action it emits (its CBE bytes, signer and
nonce) or nothing, and what the address book holds afterwards.  The Rust
translator (`knomosis-l1-ingest`'s `translation::ingest`) replays the
runs in `runtime/knomosis-l1-ingest/tests/lean_ingest.rs`.

The corpus carries no digest, so it is the same under every hash.

This module is non-TCB.
-/

import LegalKernel.Encoding.Action
import LegalKernel.Test.Framework
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Gen.Wire

namespace LegalKernel.Test.Bridge.CrossCheck.Ingest

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Test
open LegalKernel.Test.Bridge.CrossCheck

/-- One translated event: the event, what `ingest` emitted, and the
    book after it. -/
structure Step where
  /-- The L1 event. -/
  event   : L1Event
  /-- The emitted action, if any. -/
  emitted : Option UnsignedBridgeAction
  /-- The address book afterwards. -/
  book    : AddressBook

/-- Thread `events` through `ingest`, the bridge's nonce advancing by one
    per emitted action. -/
def steps : AddressBook → Nonce → List L1Event → List Step
  | _, _, [] => []
  | book, nonce, event :: rest =>
    let (book, emitted) := ingest book nonce event
    { event, emitted, book } :: steps book (nonce + if emitted.isSome then 1 else 0) rest

/-- One run: 24 events about six addresses, from a nonce that leaves room
    for all of them under the 8-byte head. -/
def genRun : Gen.Gen (List Step) := do
  let addrs ← Gen.replicateGen 6 Gen.wireAddress
  let nonce := min (← Gen.wireNat 8) (2 ^ 64 - 25)
  pure (steps AddressBook.empty nonce (← Gen.replicateGen 24 (Gen.wireEvent addrs)))

/-- The corpus: eight runs from a fixed seed. -/
def runs : List (List Step) := (Gen.replicateGen 8 genRun).run' 1

/-- An event's fields.  Block number and log index are left out: they
    identify the event and do not reach the translation. -/
def eventFields : L1Event → List (String × Json)
  | .identityRegistered addr pk _ _ =>
    [ ("event", .str "identityRegistered"), ("addressHex", .str (hexFromBytes addr.toBytes)),
      ("pubkeyHex", .str (hexFromBytes pk)) ]
  | .identityRevoked addr _ _ =>
    [ ("event", .str "identityRevoked"), ("addressHex", .str (hexFromBytes addr.toBytes)) ]
  | .depositInitiated addr resource amount receiptHash _ _ =>
    [ ("event", .str "depositInitiated"), ("addressHex", .str (hexFromBytes addr.toBytes)),
      ("resource", .num resource.toNat), ("amount", .str (toString amount)),
      ("receiptHashHex", .str (hexFromBytes receiptHash)) ]

/-- A step's row.  `emitted` lists the emitted action, so it has zero or
    one element, and `assigned` the address's actor in the same way. -/
def stepJson (s : Step) : Json :=
  .obj (eventFields s.event ++
    [ ("emitted", .arr (s.emitted.toList.map fun u => .obj
        [ ("cbeActionHex", .str (hexFromBytes
            (ByteArray.mk (Encodable.encode (T := Action) u.action).toArray))),
          ("signer", .num u.signer.toNat), ("nonce", .num u.nonce) ])),
      ("assigned", .arr ((s.book.lookup s.event.address).toList.map (.num ·.toNat))),
      ("nextActorId", .num s.book.nextActorId.toNat) ])

/-- A run's row: the nonce its first emission uses, then its steps. -/
def runJson (run : List Step) : Json :=
  .obj [ ("startNonce", .num ((run.findSome? (·.emitted)).elim 0 (·.nonce))),
         ("steps", .arr (run.map stepJson)) ]

/-- The corpus file's value. -/
def buildFixture : Json :=
  .obj [ ("identifier", .str "knomosis-l1-ingest/translation/v1"),
         ("runs", .arr (runs.map runJson)) ]

/-- The suite: the corpus reaches every branch of `ingest`, and the file
    is current. -/
def tests : List TestCase :=
  [ { name := "MX.4: the ingest corpus reaches every branch"
    , body := do
        let all := runs.flatten
        let count (p : Step → Bool) : Nat := (all.filter p).length
        let registers := count fun s => match s.emitted with
          | some { action := .registerIdentity .., .. } => true
          | _ => false
        let rotates := count fun s => match s.emitted with
          | some { action := .replaceKey .., .. } => true
          | _ => false
        let revokes := count fun s => match s.event with
          | .identityRevoked .. => s.emitted.isNone
          | _ => false
        let deposits := count fun s => match s.event with
          | .depositInitiated .. => s.emitted.isNone
          | _ => false
        for (branch, n) in [("registration", registers), ("rotation", rotates),
            ("revocation", revokes), ("deposit", deposits)] do
          if n < 10 then
            throw <| IO.userError s!"only {n} steps take the {branch} branch"
    }
  , { name := "MX.4: write l1_ingest.json fixture file"
    , body := writeFixture "l1_ingest.json" buildFixture.encodeIndented }
  ]

end LegalKernel.Test.Bridge.CrossCheck.Ingest
