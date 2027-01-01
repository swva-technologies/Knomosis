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
`Bridge.SeatList.call` makes of each, and after each the holder of a turn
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

/-- The contract's draw: the hash of two words, the highest byte first. -/
def pick (random turn : Nat) : Nat :=
  (Runtime.hashBytes (encodeUint256BE random ++ encodeUint256BE turn)).data.foldl
    (fun n b => n * 256 + b.toNat) 0

/-- A call, whether the list took it, and a turn's holder after it. -/
structure Row where
  /-- Who calls. -/
  caller : Nat
  /-- In which period. -/
  period : Nat
  /-- 0 to enter, 1 to leave, 2 for a slash, 3 to release. -/
  kind : Nat
  /-- The seat. -/
  id : Nat
  /-- Whether the seats are others after it. -/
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

/-- `n` rows from a list in a period.  Seats come and go about as often. -/
def genRows (s : SeatList) (period : Nat) : Nat → Gen (List Row)
  | 0 => pure []
  | n + 1 => do
    let period := period + (← weighted (pure 0) [(6, pure 0), (3, range 1 2), (1, below 40)])
    -- Mostly one of the last seats, for the old ones are gone.
    let id := s.seats.length - 1 - (← weighted (below 12) [(5, below 12), (1, below (s.seats.length + 1))])
    let kind ← if s.seats.isEmpty then pure 0 else weighted (pure 0) [(3, pure 0), (4, pure 1), (3, pure 2), (5, pure 3)]
    -- An owner leaves more often than a stranger tries.
    let stranger ← below 8
    let owner := (s.seats[id]?).elim (stranger + 1) (·.owner.val)
    let caller ← weighted (pure owner) [(4, pure owner), (1, pure (stranger + 1))]
    let after := s.call (address caller) period <|
      match kind with | 0 => .enter | 1 => .leave id | 2 => .slash id | _ => .release id
    let turn := (period + (← range 0 4) - 2) * periodTurns + (← below periodTurns)
    let random ← range 1 250
    pure (⟨caller, period, kind, id, after.seats != s.seats, turn, random,
      (after.holder pick random turn).map (·.val)⟩ :: (← genRows after period n))

/-- The rows. -/
def rows : List Row := Gen.run' (seed := 8) (genRows {} 0 800)

/-- A row in 14 bytes. -/
def Row.bytes (r : Row) : Encoding.Stream :=
  beBytes 1 r.caller ++ beBytes 3 r.period ++ beBytes 1 r.kind ++ beBytes 2 r.id ++
    beBytes 1 r.taken.toNat ++ beBytes 4 r.turn ++ beBytes 1 r.random ++
    beBytes 1 (r.holder.getD 0)

/-- The fixture. -/
def buildFixture : Json :=
  .obj
    [ ("identifier", .str "knomosis-sequencer/seats/v2")
    , ("rowsHex", .str (hexFromBytes ⟨(rows.flatMap Row.bytes).toArray⟩)) ]

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "the calls reach every rule of the list"
    , body := do
        let count (p : Row → Bool) : Nat := rows.countP p
        for (what, n) in
          [ ("a seat taken", count fun r => r.kind == 0)
          , ("a seat given up", count fun r => r.kind == 1 && r.taken)
          , ("another's seat, or one given up", count fun r => r.kind == 1 && !r.taken)
          , ("a slashed seat", count fun r => r.kind == 2 && r.taken)
          , ("a bond given back", count fun r => r.kind == 3 && r.taken)
          , ("a bond that is not free", count fun r => r.kind == 3 && !r.taken)
          , ("a turn with a holder", count fun r => r.holder.isSome)
          , ("a turn without one", count fun r => r.holder.isNone) ] do
          assertThat (n ≥ 20) s!"{what}: {n}" }
  , { name := "write sequencer_seats.json fixture file"
    , body := CrossCheck.writeHashDependentFixture "sequencer_seats.json"
        buildFixture.encodeIndented } ]

end SequencerSeats
end LegalKernel.Test.Bridge.CrossCheck
