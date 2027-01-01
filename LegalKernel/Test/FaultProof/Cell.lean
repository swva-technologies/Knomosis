-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.FaultProof.Cell — value-level tests for the
`CellTag`, `CellProof`, `CellProofBundle` types (Workstream H §12 /
WUs H.3.1 + H.3.2).
-/

import LegalKernel.FaultProof.Cell
import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.CellValue
import LegalKernel.FaultProof.CellWrites
import LegalKernel.FaultProof.StateCells
import LegalKernel.FaultProof.KeyDerivation
import LegalKernel.FaultProof.StepVariants
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.FaultProof
open LegalKernel.Authority
open LegalKernel.Test

namespace LegalKernel.Test.FaultProof.Cell

/-- Tests for the cell-proof shape primitives. -/
def tests : List TestCase :=
  [ { name := "CellTag.kindIndex pins every tag index"
    , body := do
        -- 0–6 are FROZEN: they are mirrored in the Solidity `CellKind`
        -- enum and pinned by the cross-stack corpus, so a reorder here
        -- is a consensus split.  The rest append to them.  Every
        -- constructor is listed, so a new tag added without a decision
        -- about its index fails this test rather than drifting.
        assertEq (expected := 0) (actual := (CellTag.balance 1 2).kindIndex) "balance"
        assertEq (expected := 1) (actual := (CellTag.nonce 5).kindIndex) "nonce"
        assertEq (expected := 2) (actual := (CellTag.registry 5).kindIndex) "registry"
        assertEq (expected := 3) (actual := (CellTag.localPolicy 5).kindIndex) "localPolicy"
        assertEq (expected := 4) (actual := CellTag.bridgeNextDeposit.kindIndex) "bridgeNextDeposit"
        assertEq (expected := 5) (actual := (CellTag.bridgePending 50).kindIndex) "bridgePending"
        assertEq (expected := 6) (actual := CellTag.bridgeNextWdId.kindIndex) "bridgeNextWdId"
        -- Kinds 7 to 12 and 14 are retired; the neighbouring pins guard
        -- the holes.
        assertEq (expected := 13) (actual := (CellTag.budget 5).kindIndex)
          "budget"
        assertEq (expected := 15) (actual := (CellTag.room 5).kindIndex) "room"
        assertEq (expected := 16) (actual := (CellTag.role 5 6).kindIndex) "role"
        assertEq (expected := 17) (actual := (CellTag.proposal 5 6).kindIndex) "proposal"
        assertEq (expected := 18) (actual := (CellTag.vote 5 6 7).kindIndex) "vote"
        assertEq (expected := 19) (actual := CellTag.swapPool.kindIndex) "swapPool"
        assertEq (expected := 20) (actual := (CellTag.swapRound 5).kindIndex) "swapRound"
        assertEq (expected := 21) (actual := (CellTag.swapOrder 5 1 7).kindIndex) "swapOrder"
        assertEq (expected := 22) (actual := (CellTag.juryPool 5).kindIndex) "juryPool"
        assertEq (expected := 23) (actual := (CellTag.juryPlace 5 6).kindIndex) "juryPlace"
        assertEq (expected := 24) (actual := (CellTag.dealCount 5).kindIndex) "dealCount"
        assertEq (expected := 25) (actual := (CellTag.deal (5, 6)).kindIndex) "deal"
        assertEq (expected := 26) (actual := (CellTag.ballot (5, 6) 7).kindIndex) "ballot"
    }
  , { name := "CellTag DecidableEq distinguishes balance keys"
    , body := do
        assertThat (CellTag.balance 1 2 = CellTag.balance 1 2) "self equality"
        assertThat (¬ (CellTag.balance 1 2 = CellTag.balance 1 3))
          "distinct actor distinguishable"
        assertThat (¬ (CellTag.balance 1 2 = CellTag.balance 2 2))
          "distinct resource distinguishable"
    }
  , { name := "CellTag DecidableEq across variants"
    , body := do
        assertThat (¬ (CellTag.balance 1 2 = CellTag.nonce 2)) "balance ≠ nonce"
        assertThat (¬ (CellTag.registry 2 = CellTag.localPolicy 2))
          "registry ≠ localPolicy"
        assertThat (¬ (CellTag.bridgeNextDeposit = CellTag.bridgeNextWdId))
          "bridgeNextDeposit ≠ bridgeNextWdId"
    }
  , { name := "setCell writes the nonce cell (was a no-op)"
    , body := do
        -- `setCell` is the L1 step VM's per-cell write primitive and
        -- every one of the 25 actions writes `.nonce signer`.  Its
        -- nonce arm used to return the state unchanged, so replaying
        -- a step's proven writes produced a state carrying the
        -- PRE-state's nonce — and therefore a different root from the
        -- one the sequencer published, on every action.
        let es := ExtendedState.empty
        let t : CellTag := .nonce 7
        let v := ByteArray.mk (Encoding.Encodable.encode (T := Nat) 9).toArray
        let es' := setCell es t v
        assertEq (expected := v.toList) (actual := (getCellValue es' t).toList)
          "the written value reads back"
        assertThat ((getCellValue es t).toList != (getCellValue es' t).toList)
          "and the write is not inert"
        assertThat ((commitExtendedState es).toList != (commitExtendedState es').toList)
          "so it moves the published root"
    }
  , { name := "setCell round-trips every value-carrying cell kind"
    , body := do
        -- The round-trip the write primitive owes `getCellValue`.
        -- Listed per kind so a future arm that silently no-ops is
        -- caught here rather than at a post-root mismatch.
        let es := ExtendedState.empty
        let nat9 := ByteArray.mk (Encoding.Encodable.encode (T := Nat) 9).toArray
        let amt9 := ByteArray.mk (Encoding.encodeAmount 9).toArray
        let cases : List (CellTag × ByteArray) :=
          [ (.balance 1 7, amt9)
          , (.nonce 7, nat9)
          , (.bridgeNextWdId, nat9) ]
        for (t, v) in cases do
          assertEq (expected := v.toList)
            (actual := (getCellValue (setCell es t v) t).toList)
            s!"round-trip for {repr t}"
        -- `bridgePending` carries a structured value, so its bytes
        -- come from `getCellValue` on a state that holds one — which
        -- is also the exact round-trip a replayed write performs.
        let esWith : ExtendedState :=
          { es with bridge := { es.bridge with
              pending := es.bridge.pending.insert 4
                { resource := 1, recipient := LegalKernel.Bridge.EthAddress.zero
                , amount := 25, maxFee := 2, position := 9 } } }
        let pwBytes := getCellValue esWith (.bridgePending 4)
        assertThat (pwBytes.size != 0) "the fixture state really holds the withdrawal"
        assertEq (expected := pwBytes.toList)
          (actual := (getCellValue (setCell es (.bridgePending 4) pwBytes)
                       (.bridgePending 4)).toList)
          "round-trip for bridgePending"
        assertThat ((commitExtendedState (setCell es (.bridgePending 4) pwBytes)).toList
                  != (commitExtendedState es).toList)
          "and the pending write moves the published root"
    }
  , { name := "setCell is local: one write leaves every other cell alone"
    , body := do
        -- `getCellValue_setCell_ne` at the value level.  Locality is
        -- what discharges the off-cell hypothesis the write fold asks
        -- of each link — `dropKey_stateCellEntries_perm_of_agree_off`
        -- is stated over cell VALUES, which is exactly what this
        -- supplies.
        let es := ExtendedState.empty
        let target : CellTag := .balance 1 7
        let v := ByteArray.mk (Encoding.encodeAmount 42).toArray
        let es' := setCell es target v
        let others : List CellTag :=
          [ .balance 1 8, .balance 2 7, .nonce 7, .registry 7, .localPolicy 7
          , .bridgeNextDeposit, .bridgePending 4, .bridgeNextWdId
          , .budget 7
          , .room 1, .role 1 7, .proposal 1 7, .vote 1 7 7
          , .swapPool, .swapRound 1, .swapOrder 1 0 7
          , .juryPool 1, .juryPlace 1 7, .dealCount 7, .deal (7, 1), .ballot (7, 1) 7 ]
        for t in others do
          assertEq (expected := (getCellValue es t).toList)
            (actual := (getCellValue es' t).toList)
            s!"write to {repr target} disturbed {repr t}"
        assertEq (expected := v.toList) (actual := (getCellValue es' target).toList)
          "and the target itself took the value"
    }
  , { name := "API stability: cell-store law signatures"
    , body := do
        let _local : ∀ (es : ExtendedState) (t t₀ : CellTag) (v : ByteArray),
            t ≠ t₀ → getCellValue (setCell es t₀ v) t = getCellValue es t :=
          getCellValue_setCell_ne
        let _back : ∀ (target source : ExtendedState) (t : CellTag),
            ExtendedState.CanonicalBounds source →
            (t.appendOnly = true → getCellValue source t = canonicalAbsentValue t →
              getCellValue target t = canonicalAbsentValue t) →
            cellDatum (setCell target t (getCellValue source t)) t = cellDatum source t :=
          cellDatum_setCell_getCellValue
        pure ()
    }
  , -- ===== SMT cell-key derivation =====
    { name := "smtCellKey LegalKernel.Runtime.hashBytes: every tag maps to a distinct 32-byte key"
    , body := do
        -- One representative per kind, plus two same-kind tags that
        -- differ only in their key components.  A collision here is a
        -- proof-replay vector: an SMT proof opening one cell would
        -- verify as a proof about the other.
        let tags : List CellTag :=
          [ .balance 1 2, .balance 2 1, .balance 1 3
          , .nonce 5, .registry 5, .localPolicy 5, .budget 5
          , .bridgeNextDeposit, .bridgePending 9
          , .bridgeNextWdId
          , .room 5, .role 5 6, .role 6 5, .proposal 5 6, .proposal 6 5
          , .vote 5 6 7, .vote 5 7 6, .vote 6 5 7
          , .swapPool, .swapRound 5, .swapOrder 5 0 7, .swapOrder 5 1 7, .swapOrder 7 1 5
          , .juryPool 5, .juryPlace 5 6, .juryPlace 6 5, .dealCount 5, .deal (5, 6), .deal (6, 5)
          , .ballot (5, 6) 7, .ballot (6, 5) 7, .ballot (5, 7) 6 ]
        for t in tags do
          assertEq (expected := 32) (actual := (smtCellKey LegalKernel.Runtime.hashBytes t).size)
            s!"key width for {repr t}"
        -- Pairwise distinctness.  Tags travel with their keys so the
        -- failure message can name the colliding pair (`CellTag` has
        -- no `Inhabited` instance, so indexed access is not available).
        let keyed : List (CellTag × List UInt8) :=
          tags.map (fun t => (t, (smtCellKey LegalKernel.Runtime.hashBytes t).toList))
        let rec check : List (CellTag × List UInt8) → IO Unit
          | [] => pure ()
          | (t, k) :: rest => do
            for (t', k') in rest do
              if k == k' then
                throw <| IO.userError
                  s!"COLLISION: tags {repr t} and {repr t'} share an SMT \
                     key — a cell proof for one would verify as a proof \
                     about the other"
            check rest
        check keyed
    }
  , { name := "cellKeyPreimage: fixed 1 + 32 + 32 layout"
    , body := do
        -- The layout Solidity reproduces with
        -- `abi.encodePacked(uint8, uint256, uint256)`.  A width or
        -- order change here is a silent cross-stack root divergence,
        -- so it is pinned byte-wise rather than by size alone.
        let pre := cellKeyPreimage (.balance 0x1122 0x3344)
        assertEq (expected := 65) (actual := pre.size) "preimage width"
        let bytes := pre.toList
        assertEq (expected := 0) (actual := bytes[0]!.toNat)
          "byte 0 is the kind index (balance = 0)"
        -- keyA occupies bytes 1..32, big-endian.
        assertEq (expected := 0x11) (actual := bytes[31]!.toNat) "keyA high byte"
        assertEq (expected := 0x22) (actual := bytes[32]!.toNat) "keyA low byte"
        -- keyB occupies bytes 33..64, big-endian.
        assertEq (expected := 0x33) (actual := bytes[63]!.toNat) "keyB high byte"
        assertEq (expected := 0x44) (actual := bytes[64]!.toNat) "keyB low byte"
        -- Every other byte is zero padding.
        for i in List.range 65 do
          if i != 0 && i != 31 && i != 32 && i != 63 && i != 64 then
            assertEq (expected := 0) (actual := bytes[i]!.toNat)
              s!"padding byte {i}"
    }
  , { name := "CellTag.flatKey agrees with kindIndex and keyParts"
    , body := do
        -- `flatKey` is the single source of truth the JSON formatter
        -- and the fixture writer both consume; this pins that it
        -- really is the composition of the two projections.
        for t in [CellTag.balance 3 4, .budget 9, .bridgeNextWdId,
                  .bridgePending 77] do
          let (k, a, b) := t.flatKey
          assertEq (expected := t.kindIndex) (actual := k) "kind agrees"
          assertEq (expected := t.keyParts.1) (actual := a) "keyA agrees"
          assertEq (expected := t.keyParts.2) (actual := b) "keyB agrees"
    }
  ]

end LegalKernel.Test.FaultProof.Cell
