-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Encoding.Event
import LegalKernel.FaultProof.CellValue
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Framework
import LegalKernel.Test.Governance.Laws

/-!
# LegalKernel.Test.Bridge.CrossCheck.RoomRecords — the indexer's rooms

Remediation plan GL.5b.  `room_records.json` is a run of room actions: the
events the kernel announces for it, and the cells of the rooms and
proposals it leaves (`getCellValue`).  The indexer replays the events and
has to hold the same bytes (`runtime/knomosis-indexer/tests/lean_rooms.rs`).
-/

namespace LegalKernel.Test.Bridge.CrossCheck.RoomRecords

open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.Events
open LegalKernel.FaultProof
open LegalKernel.Governance
open LegalKernel.Test

/-- One turn to vote in, and the next five to enact in. -/
private def rule : VoteRule :=
  { quorumBps := 5000, thresholdBps := 5000, minApprovals := 1, window := 1, delay := 0, grace := 5 }

/-- The charter that room 1 votes itself, with rules of its own. -/
private def amended : Effect :=
  .charter ⟨Array.replicate 32 0xab⟩ ⟨5, by decide⟩ { rule with window := 7 } { rule with delay := 2 }

/-- The run: log position, signer, action.  It opens proposals in the first
    and the last entry of turn 1, and settles one of every kind. -/
def steps : List (Nat × ActorId × RoomAction) :=
  let turn1 := slotsPerTurn
  let turn2 := 2 * slotsPerTurn
  [ (0, 4, .openRoom 1 42 43 ⟨Array.replicate 32 1⟩ ⟨9, by decide⟩ rule { rule with grace := 6 }),
    (1, 4, .openRoom 2 44 45 ⟨Array.replicate 32 2⟩ ⟨8, by decide⟩ rule rule),
    (2, 42, .setRole 1 7 true), (3, 42, .setRole 1 8 true), (4, 42, .setRole 1 9 true),
    (5, 42, .setRole 1 10 true), (6, 42, .setRole 1 10 false),
    (turn1, 7, .propose 1 0 (.payout 1 9 (2 ^ 255 + 1))),
    (turn1 + 1, 7, .propose 1 1 (.officers 46 47)),
    (turn1 + 2, 8, .propose 1 2 amended) ] ++
  ([0, 1, 2].flatMap fun n =>
    [ (turn1 + 3 + 3 * n, 7, .castVote 1 (.ofNat n) .approve),
      (turn1 + 4 + 3 * n, 8, .castVote 1 (.ofNat n) .approve),
      (turn1 + 5 + 3 * n, 9, .castVote 1 (.ofNat n) (if n = 0 then .reject else .abstain)) ]) ++
  [ (turn2 - 1, 7, .propose 1 3 (.payout 0 7 5)),
    (turn2, 43, .cancelProposal 1 3),
    (turn2 + 1, 9, .enact 1 0 (.payout 1 9 (2 ^ 255 + 1))),
    (turn2 + 2, 9, .enact 1 1 (.officers 46 47)),
    (turn2 + 3, 9, .enact 1 2 amended),
    (turn2 + 4, 7, .propose 1 4 (.payout 0 7 6)) ]

/-- The rooms after the run, or `none` if a step was refused. -/
def final : Option GovernanceState :=
  steps.foldlM (init := .empty) fun g (idx, signer, a) => a.apply (turnOf idx) signer g

/-- The fixture: the events, then rooms 1 and 2 and the five proposals of
    room 1. -/
def buildFixture (g : GovernanceState) : Json :=
  let es := { ExtendedState.empty with governance := g }
  let cell (tag : CellTag) : Json := .str (hexFromBytes (getCellValue es tag))
  .obj
    [ ("identifier", .str "knomosis/room-records/v1"),
      ("steps", .arr <| steps.map fun (idx, signer, a) => .obj
        [ ("seq", .num (idx + 1)),
          ("event", .str (hexFromBytes
            (ByteArray.mk (Encodable.encode (T := Event) (.room signer a)).toArray))) ]),
      ("rooms", .arr <| [1, 2].map (cell <| .room ·)),
      ("proposals", .arr <| (List.range 5).map (cell <| .proposal 1 <| .ofNat ·)) ]

/-- The run goes through, and the fixture holds it. -/
def writeFixtureFile : TestCase := {
  name := "GL.5b: write room_records.json"
  body := do
    let some g := final | throw <| IO.userError "a step was refused"
    assertEq (some .enacted) ((g.proposal? 1 2).map (·.outcome)) "the charter"
    writeFixture "room_records.json" ((buildFixture g).encode ++ "\n")
}

/-- All tests. -/
def tests : List TestCase := [writeFixtureFile]

end LegalKernel.Test.Bridge.CrossCheck.RoomRecords
