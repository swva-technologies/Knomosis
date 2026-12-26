-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.SequencerSeats: a list of seats and who
is drawn from it.

`sequencer_seats.json` holds random calls of eight addresses, what
`Bridge.changeSeats` makes of each, and after each the holder of a turn
nearby.  `solidity/src/contracts/KnomosisSequencerBond.sol` is held to that
(`SequencerSeats.t.sol`).  A draw is a digest, so the real hash has to
write it.
-/

import LegalKernel.Test.Framework
import LegalKernel.Test.Gen.Rng
import LegalKernel.Test.Bridge.CrossCheck.InboxQueue
import LegalKernel.Bridge.Seats
import LegalKernel.Bridge.Eip712

namespace LegalKernel.Test.Bridge.CrossCheck
namespace SequencerSeats

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Test
open LegalKernel.Test.Bridge.CrossCheck.InboxQueue (beBytes)
open LegalKernel.Test.Gen (Gen below range weighted)

/-- The contract's draw: the hash of three words, the highest byte
    first. -/
def pick (random turn i : Nat) : Nat :=
  (Runtime.hashBytes
      (encodeUint256BE random ++ encodeUint256BE turn ++ encodeUint256BE i)).data.foldl
    (fun n b => n * 256 + b.toNat) 0

/-- A call, whether the list took it, and a turn's holder after it. -/
structure Row where
  /-- Who calls. -/
  caller : Nat
  /-- In which period. -/
  period : Nat
  /-- 0 to enter, 1 to leave, 2 for a slash. -/
  kind : Nat
  /-- The place. -/
  place : Nat
  /-- Whether the list is another one after it. -/
  taken : Bool
  /-- The turn asked about, and the randomness of its period. -/
  turn : Nat
  /-- The randomness. -/
  random : Nat
  /-- Whose turn it is, if it is anybody's. -/
  holder : Option Nat

/-- Address `n`. -/
def address (n : Nat) : EthAddress :=
  ⟨n % ethAddressBound, Nat.mod_lt _ (Nat.two_pow_pos 160)⟩

/-- `n` rows from a list in a period.  A place that is free is entered, and
    seldom a new one while the list is long. -/
def genRows (seats : List Seat) (period : Nat) : Nat → Gen (List Row)
  | 0 => pure []
  | n + 1 => do
    let period := period + (← weighted (pure 0) [(6, pure 0), (3, range 1 2), (1, below 40)])
    let new ← below (seats.length + 1)
    let place ← if new = 0 then pure seats.length else below seats.length
    let free := match seats[place]? with
      | none => true
      | some s => s.leaves.any (· + exitPeriods ≤ period)
    let kind ← if free then pure 0 else weighted (pure 1) [(1, pure 0), (4, pure 1), (1, pure 2)]
    -- An owner leaves more often than a stranger tries.
    let stranger ← below 8
    let owner := (seats[place]?).elim (stranger + 1) (·.owner.val)
    let caller ← if free then pure (stranger + 1)
      else weighted (pure owner) [(4, pure owner), (1, pure (stranger + 1))]
    let after := changeSeats seats (address caller) period <|
      match kind with | 0 => .enter place | 1 => .leave place | _ => .slash place
    let turn := (period + 1 - (← below 6)) * periodTurns + (← below periodTurns)
    let random ← range 1 250
    pure (⟨caller, period, kind, place, after != seats, turn, random,
      (holder pick after random turn).map (·.val)⟩ :: (← genRows after period n))

/-- The rows. -/
def rows : List Row := Gen.run' (seed := 7) (genRows [] 0 800)

/-- A row in 14 bytes. -/
def Row.bytes (r : Row) : Encoding.Stream :=
  beBytes 1 r.caller ++ beBytes 3 r.period ++ beBytes 1 r.kind ++ beBytes 2 r.place ++
    beBytes 1 r.taken.toNat ++ beBytes 4 r.turn ++ beBytes 1 r.random ++
    beBytes 1 (r.holder.getD 0)

/-- The fixture. -/
def buildFixture : Json :=
  .obj
    [ ("identifier", .str "knomosis-sequencer/seats/v1")
    , ("rowsHex", .str (hexFromBytes ⟨(rows.flatMap Row.bytes).toArray⟩)) ]

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "the calls reach every rule of the list"
    , body := do
        let count (p : Row → Bool) : Nat := rows.countP p
        for (what, n) in
          [ ("a new place", count fun r => r.kind == 0 && r.taken)
          , ("a place that is taken", count fun r => r.kind == 0 && !r.taken)
          , ("a seat given up", count fun r => r.kind == 1 && r.taken)
          , ("another's seat, or one given up", count fun r => r.kind == 1 && !r.taken)
          , ("a slashed seat", count fun r => r.kind == 2 && r.taken)
          , ("a turn with a holder", count fun r => r.holder.isSome)
          , ("a turn without one", count fun r => r.holder.isNone) ] do
          assertThat (n ≥ 20) s!"{what}: {n}"
        -- A place that somebody had before.
        let entered := (rows.filter fun r => r.kind == 0 && r.taken).map (·.place)
        assertThat (entered.length ≥ entered.eraseDups.length + 20) "places used again" }
  , { name := "write sequencer_seats.json fixture file"
    , body := CrossCheck.writeHashDependentFixture "sequencer_seats.json"
        buildFixture.encodeIndented } ]

end SequencerSeats
end LegalKernel.Test.Bridge.CrossCheck
