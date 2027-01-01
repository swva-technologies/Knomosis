-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Governance.State — the governance component: its
encoding, its cells, and that it is absent from the root while empty.
-/

import LegalKernel.Test.Framework
import LegalKernel.Encoding.Governance
import LegalKernel.FaultProof.StateCells

namespace LegalKernel.Test.Governance.State

open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Governance
open LegalKernel.Test

private def rule : VoteRule :=
  { quorumBps := 2000, thresholdBps := 5000, minApprovals := 1, window := 240, delay := 80, grace := 560 }

private def hash : ByteArray := ByteArray.mk (Array.replicate 32 7)

private def address : Bridge.EthAddress := ⟨0x1234, by decide⟩

private def room : Room :=
  { registrar := 5, steward := 6, members := 3, charterHash := hash, exitAddress := address,
    charterRule := rule, payoutRule := { rule with quorumBps := 1000 } }

private def proposal (effect : Effect) (outcome : Governance.Outcome) : Proposal :=
  { effect, rule, opened := 9, electorate := 3, approve := 2, reject := 1, abstain := 0, outcome }

private def effects : List Effect :=
  [.charter hash address rule rule, .officers 7 8, .payout 1 9 (2 ^ 255 + 1)]

/-- Two rooms, a member, three proposals and three votes. -/
private def governance : GovernanceState where
  rooms := .ofList [((1 : RoomId), room), (2 ^ 63 - 1, { room with members := 0 })]
  roles := .ofList [((1, 7), 4)] _
  proposals := .ofList [((1, 0), proposal (.charter hash address rule rule) .pending),
    ((1, 1), proposal (.officers 7 8) .enacted), ((2, 0), proposal (.payout 1 9 50) .cancelled)] _
  votes := .ofList [(((1, 0), 7), .approve), (((1, 1), 7), .reject), (((2, 0), 7), .abstain)] _

private def withRooms : ExtendedState := { ExtendedState.empty with governance }

/-- `v` reads back from its own bytes, with nothing left. -/
private def readsBack {α : Type} [Encodable α] [BEq α] (v : α) (label : String) : IO Unit :=
  match Encodable.decode (T := α) (Encodable.encode v) with
  | .ok (v', []) => assertThat (v == v') label
  | .ok _        => throw <| IO.userError s!"{label}: bytes left over"
  | .error e     => throw <| IO.userError s!"{label}: {repr e}"

/-- The cells of a state's records. -/
private def recordCells (es : ExtendedState) : List CellTag := es.records.keys.map .record

/-- Test cases for the governance component. -/
def tests : List TestCase :=
  [ { name := "every record, and the whole component, reads back"
    , body := do
        readsBack room "room"
        for e in effects do
          for o in [Governance.Outcome.pending, .enacted, .cancelled] do
            readsBack (proposal e o) s!"proposal {repr e}"
        for c in [Choice.approve, .reject, .abstain] do
          readsBack c "choice"
        match Encodable.decode (T := GovernanceState) (Encodable.encode governance) with
        | .ok (g, []) =>
          assertThat (g.rooms.toList == governance.rooms.toList) "rooms"
          assertThat (g.roles.toList == governance.roles.toList) "roles"
          assertThat (g.proposals.toList == governance.proposals.toList) "proposals"
          assertThat (g.votes.toList == governance.votes.toList) "votes"
        | _ => throw <| IO.userError "the component does not read back"
    }
  , { name := "a hash of another length is refused"
    , body := do
        let short := { room with charterHash := ByteArray.mk (Array.replicate 31 7) }
        match Encodable.decode (T := Room) (Encodable.encode short) with
        | .ok _    => throw <| IO.userError "accepted a 31-byte charter hash"
        | .error _ => pure ()
    }
  , { name := "a map out of order is refused"
    , body := do
        let g := governance.rooms.toList.reverse
        let bytes := encodeSortedPairs g ++ (Encodable.encode GovernanceState.empty).drop 9
        match Encodable.decode (T := GovernanceState) bytes with
        | .ok _    => throw <| IO.userError "accepted unsorted rooms"
        | .error _ => pure ()
    }
  , { name := "an empty component has no cell, a used one has one per entry"
    , body := do
        assertThat (ExtendedState.empty.records.keys.isEmpty) "empty"
        assertEq (expected := stateCellTags ExtendedState.empty |>.length)
          (actual := (stateCellTags withRooms).length - 9) "one cell per entry"
        for t in recordCells withRooms do
          assertThat (getCellValue withRooms t != canonicalAbsentValue t) s!"{repr t} has a value"
    }
  , { name := "every entry moves the root"
    , body := do
        let root := commitExtendedState withRooms
        for t in recordCells withRooms do
          let without := setCell withRooms t (canonicalAbsentValue t)
          assertThat (commitExtendedState without != root) s!"{repr t} is not in the root"
    }
  , { name := "cells written one by one rebuild the state"
    , body := do
        let copy := (recordCells withRooms).foldl
          (fun es t => setCell es t (getCellValue withRooms t)) ExtendedState.empty
        assertThat (commitExtendedState copy == commitExtendedState withRooms) "same root"
        let erased := (recordCells withRooms).foldl
          (fun es t => setCell es t (canonicalAbsentValue t)) withRooms
        assertThat (commitExtendedState erased == commitExtendedState ExtendedState.empty)
          "erasing every cell gives the root with no rooms"
    }
  , { name := "API: one encoding names one record"
    , body := do
        let _room : ∀ a b : Room, Room.fieldsBounded a → Room.fieldsBounded b →
            Encodable.encode a = Encodable.encode b → a = b :=
          fun _ _ => Codec.room.injective
        let _proposal : ∀ a b : Proposal, Effect.fieldsBounded a.effect →
            Effect.fieldsBounded b.effect → Encodable.encode a = Encodable.encode b → a = b :=
          fun _ _ => Codec.proposal.injective
        let _choice : ∀ a b : Choice, Encodable.encode a = Encodable.encode b → a = b :=
          fun _ _ => Codec.vote.injective ⟨⟩ ⟨⟩
        pure ()
    }
  ]

end LegalKernel.Test.Governance.State
