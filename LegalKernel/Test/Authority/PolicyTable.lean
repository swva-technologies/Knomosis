-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Authority.PolicyTable — tests for policy as data
(remediation plan PT.1): `PolicyTable` decisions, the decidable
`BridgeBackedPolicy` / `AdjudicableOnly` checks, the shipped tables'
agreement with the hand-written policies they re-express, and API pins
for every theorem.
-/

import LegalKernel.Authority.PolicyTable
import LegalKernel.Bridge.PolicyTables
import LegalKernel.FaultProof.PolicyTableAdjudicable
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof
open LegalKernel.Test

namespace LegalKernel.Test.Authority.PolicyTableTests

/-- A bridge-backed table: actor 7 may mint resource 9 only (not bridged
    resources 0 and 1), actor 8 may transfer anything; nobody else signs. -/
def backedTable : PolicyTable where
  rows := [ { signer := 7, kinds := [1], resources := some [9] }
          , { signer := 8, kinds := [0] } ]
  defaultAllow := false

/-- A table that would let actor 7 mint a bridged resource. -/
def unbackedTable : PolicyTable where
  rows := [ { signer := 7, kinds := [1] } ]
  defaultAllow := false

/-- A fault-proof-only table that admits transfers and burns. -/
def adjudicableTable : PolicyTable where
  rows := [ { signer := 7, kinds := [0, 2] } ]
  defaultAllow := false
  faultProofOnly := true

/-- A fault-proof-only table that wrongly lists `distributeOthers`. -/
def bulkTable : PolicyTable where
  rows := [ { signer := 7, kinds := [0, 6] } ]
  defaultAllow := false
  faultProofOnly := true

/-- A sample of actions covering every restriction a row can express. -/
def sampleActions : List Action :=
  [ .transfer 0 1 2 5, .transfer 0 1 2 500, .transfer 1 1 2 5, .transfer 2 1 2 5
  , .transfer 0 2 2 5, .transfer 0 1 3 5, .mint 0 1 5, .mint 9 1 5, .burn 0 1 5
  , .distributeOthers 0 1 5, .proportionalDilute 0 1 5, .freezeResource 0 ]

/-- Signers covering the restricted actors and an unrestricted one. -/
def sampleSigners : List ActorId := [gasPoolActor, sequencerActor, ammReserveActor, 7, 8, 99]

/-- Tests for `PolicyTable`. -/
def tests : List TestCase :=
  [ { name := "a row permits only its kinds and resources"
    , body := do
        assert (backedTable.permits 7 (.mint 9 1 5)) "mint of the scoped resource"
        assert (!backedTable.permits 7 (.mint 0 1 5)) "mint outside the scope"
        assert (!backedTable.permits 7 (.burn 9 1 5)) "unlisted kind"
        assert (backedTable.permits 8 (.transfer 0 8 2 5)) "unscoped transfer"
    }
  , { name := "a signer with no row gets the default"
    , body := do
        assert (!backedTable.permits 99 (.transfer 0 99 2 5)) "default deny"
        assert (unrestrictedTable.permits 99 (.mint 0 1 5)) "default allow"
    }
  , { name := "transfer row: sender, receiver and cap"
    , body := do
        let t := gasPoolTable 100 50
        assert (t.permits gasPoolActor (.transfer 0 gasPoolActor sequencerActor 100))
          "at the ETH cap"
        assert (!t.permits gasPoolActor (.transfer 0 gasPoolActor sequencerActor 101))
          "over the ETH cap"
        assert (!t.permits gasPoolActor (.transfer 1 gasPoolActor sequencerActor 51))
          "over the BOLD cap"
        assert (!t.permits gasPoolActor (.transfer 0 gasPoolActor 99 1)) "wrong receiver"
        assert (!t.permits gasPoolActor (.transfer 0 99 sequencerActor 1)) "sender not signer"
        assert (!t.permits gasPoolActor (.transfer 2 gasPoolActor sequencerActor 1))
          "resource outside scope"
    }
  , { name := "WellFormed is decidable and rejects duplicate signers"
    , body := do
        assert (decide backedTable.WellFormed) "distinct signers"
        let dup : PolicyTable :=
          { rows := [{ signer := 7, kinds := [] }, { signer := 7, kinds := [0] }]
          , defaultAllow := false }
        assert (!decide dup.WellFormed) "duplicate signer"
    }
  , { name := "BridgeBackedPolicy evaluates"
    , body := do
        assert (decide (BridgeBackedPolicy [0, 1] backedTable)) "backed table passes"
        assert (!decide (BridgeBackedPolicy [0, 1] unbackedTable)) "unscoped mint fails"
        assert (!decide (BridgeBackedPolicy [0, 1] unrestrictedTable)) "default allow fails"
        assert (!decide (BridgeBackedPolicy [9] backedTable)) "minting a bridged resource fails"
    }
  , { name := "AdjudicableOnly evaluates"
    , body := do
        assert (decide (AdjudicableOnly adjudicableTable)) "no bulk kind passes"
        assert (!decide (AdjudicableOnly bulkTable)) "a bulk kind fails"
        assert (decide (AdjudicableOnly unrestrictedTable)) "vacuous without the flag"
    }
  , { name := "bulkTags is the complement of FaultProofAdjudicable on the sample"
    , body := do
        for act in sampleActions do
          assert (FaultProofAdjudicable act == !bulkTags.contains act.tag)
            s!"tag {act.tag}"
    }
  , { name := "shipped tables agree with the hand-written policies on the sample"
    , body := do
        for a in sampleSigners do
          for act in sampleActions do
            assert (unrestrictedTable.permits a act ==
                decide (AuthorityPolicy.unrestricted.authorized a act)) "unrestricted"
            assert ((gasPoolTable 100 50).permits a act ==
                decide ((gasPoolAuthorityPolicy 100 50).authorized a act)) "gas pool"
            assert (ammReserveTable.permits a act ==
                decide (ammReserveAuthorityPolicy.authorized a act)) "AMM reserve"
    }
  , { name := "API pins"
    , body := do
        let _ : ∀ (t : PolicyTable) (a : ActorId) (act : Action),
            t.toPolicy.authorized a act ↔ t.permits a act = true :=
          @PolicyTable.toPolicy_authorized_iff
        let _ : ∀ (t : PolicyTable) (a : ActorId) (act : Action),
            (∀ row ∈ t.rows, row.signer ≠ a) → t.permits a act = t.defaultAllow :=
          @PolicyTable.permits_of_no_row
        let _ : ∀ (bridged : List ResourceId) (t : PolicyTable),
            BridgeBackedPolicy bridged t → ∀ (a : ActorId) (act : Action) (r : ResourceId),
            r ∈ bridged → act.resource? = some r → act.tag ∈ supplyCreatingTags →
            ¬ t.toPolicy.authorized a act :=
          @bridgeBacked_forbids_supply_creation
        let _ : ∀ (t : PolicyTable), AdjudicableOnly t → t.faultProofOnly = true →
            ∀ (a : ActorId) (act : Action), act.tag ∈ bulkTags →
            ¬ t.toPolicy.authorized a act :=
          @adjudicableOnly_forbids_bulk
        let _ : ∀ (a : Action), FaultProofAdjudicable a = true ↔ a.tag ∉ bulkTags :=
          @faultProofAdjudicable_eq_true_iff_tag
        let _ : ∀ (t : PolicyTable), AdjudicableOnly t → t.faultProofOnly = true →
            ∀ (a : ActorId) (act : Action), t.toPolicy.authorized a act →
            FaultProofAdjudicable act = true :=
          @adjudicableOnly_authorized_adjudicable
        let _ : ∀ (a : ActorId) (act : Action),
            unrestrictedTable.toPolicy.authorized a act ↔
              AuthorityPolicy.unrestricted.authorized a act :=
          @unrestrictedTable_agrees
        let _ : ∀ (mEth mBold : Amount) (a : ActorId) (act : Action),
            (gasPoolTable mEth mBold).toPolicy.authorized a act ↔
              (gasPoolAuthorityPolicy mEth mBold).authorized a act :=
          @gasPoolTable_agrees
        let _ : ∀ (a : ActorId) (act : Action),
            ammReserveTable.toPolicy.authorized a act ↔
              ammReserveAuthorityPolicy.authorized a act :=
          @ammReserveTable_agrees
        pure ()
    }
  ]

end LegalKernel.Test.Authority.PolicyTableTests
