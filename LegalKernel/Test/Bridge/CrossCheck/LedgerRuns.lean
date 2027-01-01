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
import LegalKernel.FaultProof.StateCells
import LegalKernel.Meta.AgentWitnesses
import LegalKernel.Meta.SwapWitnesses
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Runtime.DealReachable

/-!
# LegalKernel.Test.Bridge.CrossCheck.LedgerRuns — what the indexer is sent

Remediation plan CK.8.  `ledger_runs.json` has four runs of the ledger, of a
room, its agent, swap rounds and deals: the cells before the first action,
and for each action its events and the cells it changed (`changedCells`), as
the kernel gives them to the indexer.  The indexer has to read all of them,
and what the gateway works out of the records has to be what the ledger does
next (`runtime/knomosis-gateway/tests/lean_runs.rs`).  A hash draws the
jurors, so the bytes are those of a build with keccak.
-/

namespace LegalKernel.Test.Bridge.CrossCheck.LedgerRuns

open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.Events
open LegalKernel.FaultProof
open LegalKernel.Governance
open LegalKernel.Meta
open LegalKernel.Runtime
open LegalKernel.Swaps
open LegalKernel.Test

/-- One turn to vote in, and the next five to enact in. -/
private def rule : VoteRule :=
  { quorumBps := 5000, thresholdBps := 5000, minApprovals := 1, window := 1, delay := 0, grace := 5 }

/-- The charter that room 1 votes itself, with rules of its own. -/
private def amended : Effect :=
  .charter ⟨Array.replicate 32 0xab⟩ ⟨5, by decide⟩ { rule with window := 7 } { rule with delay := 2 }

/-- Two rooms: log position, signer, action.  The run opens proposals in the
    first and the last entry of turn 1, and settles one of every kind. -/
def rooms : List (Nat × ActorId × RoomAction) :=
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

/-- What the first of these rooms pays out. -/
def roomsGenesis : ExtendedState :=
  { ExtendedState.empty with
    registry := [4, 7, 8, 9, 42, 43].foldl (·.register · roomKey) KeyRegistry.empty
    base := setBalance genesisState 1 (treasuryOf 1) (2 ^ 255 + 1) }

/-- Three swap rounds.  Round 2 begins while round 1 is unpaid, and rounds 3
    and 4 have no order. -/
def swaps : List (Nat × ActorId × SwapAction) :=
  let second : Round := ⟨1010000 - 9970, 2020000 - 19940, 5000, 0⟩
  let third : Round := ⟨second.x + 5000, second.y - second.outY 5000, 3000, 0⟩
  [ (2 * slotsPerTurn, 7, .order 1 0 4000 7800),
    (2 * slotsPerTurn + 1, 8, .order 1 1 20000 9700),
    (3 * slotsPerTurn, 7, .order 1 0 6000 1),
    (4 * slotsPerTurn, 7, .order 2 0 5000 1),
    (4 * slotsPerTurn + 1, 7, .settle 1 1 8 9970),
    (5 * slotsPerTurn, 8, .settle 1 0 7 19940),
    (10 * slotsPerTurn, 7, .order 5 0 3000 1),
    (10 * slotsPerTurn + 1, 7, .settle 2 0 7 (second.outY 5000)),
    (12 * slotsPerTurn, 7, .settle 5 0 7 (third.outY 3000)) ]

/-- The steps of a run: each position, action, and the states around it. -/
abbrev Steps := List (Nat × LedgerAction × ExtendedState × ExtendedState)

/-- A run, each action with its signer's next nonce. -/
def play (cfg : RuntimeConfig) (genesis : ExtendedState) (actions : List (Nat × ActorId × Action)) :
    Except String Steps := do
  let mut es := genesis
  let mut out := #[]
  for (pos, signer, action) in actions do
    let st : LedgerAction := ⟨action, signer, .signed (expectsNonce es signer) default⟩
    let .ok next := runtimeStep cfg es pos st | throw s!"the action at {pos} is refused"
    out := out.push (pos, st, es, next)
    es := next
  return out.toList

/-- Cells of the fixture, each as its key and its value. -/
private def cellsJson (cells : List CellWrite) : Json :=
  .arr <| cells.map fun (tag, value) =>
    .arr [.str (hexFromBytes (cellKeyPreimage tag)), .str (hexFromBytes value)]

/-- A run of the fixture. -/
private def runJson (genesis : ExtendedState) (steps : Steps) : Json :=
  .obj
    [ ("start", cellsJson ((stateCellTags genesis).map fun t => (t, getCellValue genesis t))),
      ("steps", .arr <| steps.map fun (pos, st, before, after) => .obj
        [ ("seq", .num (pos + 1)),
          ("events", .arr <| (extractEvents before after st).map fun e =>
            .str (hexFromBytes (ByteArray.mk (Encodable.encode e).toArray))),
          ("cells", cellsJson (changedCells before after st)) ]) ]

/-- The runs go through, and the fixture holds them. -/
def writeFixtureFile : TestCase := {
  name := "CK.8: write ledger_runs.json"
  body := do
    let played ← IO.ofExcept <| Except.mapError IO.userError do
      let rooms ← play roomCfg roomsGenesis (rooms.map fun (pos, signer, a) => (pos, signer, .room a))
      let agent ← play roomCfg agentStart.state
        ((runtimeFoldPlaced roomCfg agentStart agentLog).map fun (pos, st) => (pos, st.signer, st.action))
      let swaps ← play swapCfg swapGenesis (swaps.map fun (pos, signer, a) => (pos, signer, .swap a))
      let deals ← play dealCfg Runtime.DealReachable.genesis Runtime.DealReachable.positioned
      return [ ("rooms", runJson roomsGenesis rooms), ("agent", runJson agentStart.state agent),
        ("swaps", runJson swapGenesis swaps), ("deals", runJson Runtime.DealReachable.genesis deals) ]
    let fixture := Json.obj <| ("identifier", .str "knomosis/ledger-runs/v1") :: played
    writeHashDependentFixture "ledger_runs.json" (fixture.encode ++ "\n")
}

/-- All tests. -/
def tests : List TestCase := [writeFixtureFile]

end LegalKernel.Test.Bridge.CrossCheck.LedgerRuns
