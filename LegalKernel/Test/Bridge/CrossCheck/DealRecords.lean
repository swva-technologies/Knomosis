-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Encoding.Event
import LegalKernel.Events.Extract
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Runtime.DealReachable

/-!
# LegalKernel.Test.Bridge.CrossCheck.DealRecords — the indexer's deals

Genesis Plan §8.13.  `deal_records.json` is the run of
`Test/Runtime/DealReachable.lean`: the events the kernel announces for each
action, and the cells of its pools, places, deals and ballots that the action
wrote (`getCellValue`).  The indexer replays the events and has to hold the
same bytes (`runtime/knomosis-indexer/tests/lean_deals.rs`).  A hash draws the
jurors, so the bytes are those of a build with keccak.
-/

namespace LegalKernel.Test.Bridge.CrossCheck.DealRecords

open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.Events
open LegalKernel.FaultProof
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Runtime.DealReachable

/-- One step of the fixture: the entry's events, and the cells it wrote. -/
private def stepJson (pos : Nat) (events : List Event) (cells : List (CellTag × ByteArray)) : Json :=
  .obj
    [ ("seq", .num (pos + 1)),
      ("events", .arr <| events.map fun e =>
        .str (hexFromBytes (ByteArray.mk (Encodable.encode e).toArray))),
      ("cells", .arr <| cells.map fun (tag, value) =>
        .arr [.str (hexFromBytes (cellKeyPreimage tag)), .str (hexFromBytes value)]) ]

/-- The cells of the deals that differ between two states. -/
private def written (before after : ExtendedState) : List (CellTag × ByteArray) :=
  let keys := (before.records.keys ++ after.records.keys).eraseDups.filter (22 ≤ ·.kind)
  (keys.map CellTag.record).filterMap fun tag =>
    let value := getCellValue after tag
    if getCellValue before tag = value then none else some (tag, value)

/-- The run goes through, and the fixture holds it. -/
def writeFixtureFile : TestCase := {
  name := "JL.4b: write deal_records.json"
  body := do
    let (entries, final) ← played
    let states := entries.map (·.2.2) ++ [final]
    let steps := (entries.zip states.tail).map fun ((pos, st, before), after) =>
      stepJson pos (extractEvents before after st) (written before after)
    let fixture := Json.obj
      [("identifier", .str "knomosis/deal-records/v1"), ("steps", .arr steps)]
    writeHashDependentFixture "deal_records.json" (fixture.encode ++ "\n")
}

/-- All tests. -/
def tests : List TestCase := [writeFixtureFile]

end LegalKernel.Test.Bridge.CrossCheck.DealRecords
