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
import LegalKernel.FaultProof.CellValue
import LegalKernel.Meta.SwapWitnesses
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Framework

/-!
# LegalKernel.Test.Bridge.CrossCheck.SwapRecords — the indexer's swap rounds

Genesis Plan §8.12.  `swap_records.json` is a run of the ledger through
three swap rounds: the events the kernel announces for each action, and the
cells of the pool, the rounds and the orders after it (`getCellValue`).
The indexer replays the events and has to hold the same bytes
(`runtime/knomosis-indexer/tests/lean_swaps.rs`).
-/

namespace LegalKernel.Test.Bridge.CrossCheck.SwapRecords

open LegalKernel.Authority
open LegalKernel.Bridge (ammReserveActor)
open LegalKernel.Encoding
open LegalKernel.Events
open LegalKernel.FaultProof
open LegalKernel.Governance (slotsPerTurn)
open LegalKernel.Meta (swapCfg swapGenesis)
open LegalKernel.Runtime
open LegalKernel.Swaps
open LegalKernel.Test

/-- The run: log position, signer, action.  Round 2 begins while round 1 is
    unpaid, and rounds 3 and 4 have no order. -/
def steps : List (Nat × ActorId × SwapAction) :=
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

/-- The records the run touches. -/
def cells : List CellTag :=
  [.swapPool, .swapRound 1, .swapRound 2, .swapRound 5,
    .swapOrder 1 0 7, .swapOrder 1 1 8, .swapOrder 2 0 7, .swapOrder 5 0 7]

/-- One step of the fixture: the events of the entry with this position, and
    every cell of `cells` after it. -/
private def stepJson (pos : Nat) (events : List Event) (es : ExtendedState) : Json :=
  .obj
    [ ("seq", .num (pos + 1)),
      ("events", .arr <| events.map fun e =>
        .str (hexFromBytes (ByteArray.mk (Encodable.encode e).toArray))),
      ("cells", .arr <| cells.map fun tag => .str (hexFromBytes (getCellValue es tag))) ]

/-- The run through the runtime.  Its first entry announces what the reserve
    starts with. -/
def buildSteps : Except String (List Json) := do
  let funded := balanceChangeEvents genesisState swapGenesis.base 0 [ammReserveActor] ++
    balanceChangeEvents genesisState swapGenesis.base 1 [ammReserveActor]
  let mut es := swapGenesis
  let mut out := [stepJson 0 funded es]
  for (pos, signer, a) in steps do
    let st : LedgerAction := ⟨.swap a, signer, .signed (expectsNonce es signer) default⟩
    match runtimeStep swapCfg es pos st with
    | .error _ => throw s!"the action at {pos} is refused"
    | .ok next =>
      out := out ++ [stepJson pos (extractEvents es next st) next]
      es := next
  return out

/-- The run goes through, and the fixture holds it. -/
def writeFixtureFile : TestCase := {
  name := "SR.3: write swap_records.json"
  body := do
    match buildSteps with
    | .error e => throw <| IO.userError e
    | .ok steps =>
      let fixture := Json.obj
        [("identifier", .str "knomosis/swap-records/v1"), ("steps", .arr steps)]
      writeFixture "swap_records.json" (fixture.encode ++ "\n")
}

/-- All tests. -/
def tests : List TestCase := [writeFixtureFile]

end LegalKernel.Test.Bridge.CrossCheck.SwapRecords
