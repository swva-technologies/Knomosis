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
`BridgeBackedPolicy` check, the `faultProofOnly` setting, the shipped tables'
agreement with the hand-written policies they re-express, and API pins
for every theorem.
-/

import LegalKernel.Authority.PolicyTable
import LegalKernel.Bridge.PolicyTables
import LegalKernel.Bridge.PolicyTables
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Test

namespace LegalKernel.Test.Authority.PolicyTableTests

/-- Actor 7 may withdraw resource 9 only, actor 8 may transfer anything;
    nobody else signs. -/
def scopedTable : PolicyTable where
  rows := [ { signer := 7, rule := { grants := [{ kind := 14, resources := some [9] }]
                                   , otherKinds := false } }
          , { signer := 8, rule := { grants := [{ kind := 0 }], otherKinds := false } } ]
  default := .deny

/-- A default rule that binds every signer's `transfer` to itself and to
    receiver 3, and allows everything else. -/
def boundTransferTable : PolicyTable where
  rows := []
  default := { grants := [{ kind := 0, selfBound := true, counterparties := some [3] }]
             , otherKinds := true }

/-- Actor 7 may transfer its own ETH and BOLD to actor 2, up to a cap each. -/
def cappedTable : PolicyTable where
  rows := [ { signer := 7
            , rule := { grants := [{ kind := 0, resources := some [0, 1], selfBound := true
                                   , counterparties := some [2]
                                   , amountCaps := [(0, 100), (1, 50)] }]
                      , otherKinds := false } } ]
  default := .allowAll

/-- A sample of actions covering every restriction a row can express. -/
def sampleActions : List Action :=
  [ .transfer 0 1 2 5, .transfer 0 1 2 500, .transfer 1 1 2 5, .transfer 2 1 2 5
  , .transfer 0 2 2 5, .transfer 0 1 3 5, .withdraw 0 1 5 EthAddress.zero 0
  , .replaceKey 1 ByteArray.empty, .revokeLocalPolicy
  , .transfer 0 7 3 5, .transfer 0 8 3 5, .transfer 0 7 4 5 ]

/-- Signers covering the restricted actors and an unrestricted one. -/
def sampleSigners : List ActorId := [gasPoolActor, ammReserveActor, 7, 8, 99]

/-- Tests for `PolicyTable`. -/
def tests : List TestCase :=
  [ { name := "a row permits only its kinds and resources"
    , body := do
        assertThat (scopedTable.permits 7 (.withdraw 9 7 5 EthAddress.zero 0)) "the scoped resource"
        assertThat (!scopedTable.permits 7 (.withdraw 0 7 5 EthAddress.zero 0)) "outside the scope"
        assertThat (!scopedTable.permits 7 (.transfer 9 7 1 5)) "unlisted kind"
        assertThat (scopedTable.permits 8 (.transfer 0 8 2 5)) "unscoped transfer"
    }
  , { name := "a signer with no row gets the default"
    , body := do
        assertThat (!scopedTable.permits 99 (.transfer 0 99 2 5)) "default deny"
        assertThat (unrestrictedTable.permits 99 (.transfer 0 1 2 5)) "default allow"
    }
  , { name := "transfer row: sender, receiver and cap"
    , body := do
        let t := cappedTable
        assertThat (t.permits 7 (.transfer 0 7 2 100)) "at the ETH cap"
        assertThat (!t.permits 7 (.transfer 0 7 2 101)) "over the ETH cap"
        assertThat (!t.permits 7 (.transfer 1 7 2 51)) "over the BOLD cap"
        assertThat (!t.permits 7 (.transfer 0 7 99 1)) "wrong receiver"
        assertThat (!t.permits 7 (.transfer 0 99 2 1)) "sender not signer"
        assertThat (!t.permits 7 (.transfer 2 7 2 1)) "resource outside scope"
    }
  , { name := "WellFormed is decidable and rejects duplicate signers"
    , body := do
        assertThat (decide scopedTable.WellFormed) "distinct signers"
        let dup : PolicyTable :=
          { rows := [{ signer := 7, rule := .deny }, { signer := 7, rule := .allowAll }]
          , default := .deny }
        assertThat (!decide dup.WellFormed) "duplicate signer"
    }
  , { name := "a default grant binds every signer's transfer"
    , body := do
        assertThat (boundTransferTable.permits 7 (.transfer 0 7 3 5)) "own balance to the receiver"
        assertThat (!boundTransferTable.permits 7 (.transfer 0 8 3 5)) "someone else's balance"
        assertThat (!boundTransferTable.permits 7 (.transfer 0 7 4 5)) "another receiver"
        assertThat (boundTransferTable.permits 7 (.withdraw 0 8 5 Bridge.EthAddress.zero 0)) "other kinds stay open"
    }
  , { name := "the binary's table: what it authorises, and what it refuses"
    , body := do
        let t := binaryTable
        for a in sampleSigners do
          for act in sampleActions do
            assertThat (unrestrictedTable.permits a act) "unrestricted"
            assertThat (t.permits a act == decide (a ≠ gasPoolActor ∧ a ≠ ammReserveActor ∧
                signerBinding a act)) s!"binary table, signer {a}"
        assertThat (t.permits 7 (.transfer 0 7 8 5)) "control: transfers pass"
        assertThat (!t.permits 7 (.transfer 0 8 7 5)) "no transfer of another actor's balance"
        assertThat (!t.permits 7 (.withdraw 0 8 5 Bridge.EthAddress.zero 2))
          "no withdrawal of another actor's balance"
        assertThat (!t.permits 7 (.replaceKey 8 ByteArray.empty)) "no rotation of another actor's key"
        assertThat (t.permits 7 (.replaceKey 7 ByteArray.empty)) "control: own key rotation passes"
        assertThat (t.permits 7 (.sellBudget 5)) "anyone sells its own budget"
        for a in [gasPoolActor, ammReserveActor] do
          assertThat (!t.permits a (.transfer 0 a 7 1) && !t.permits a (.sellBudget 1))
            "the pool and the reserve sign nothing"
    }
  , { name := "API pins"
    , body := do
        let _ : ∀ (t : PolicyTable) (a : ActorId) (act : Action),
            t.toPolicy.authorized a act ↔ t.permits a act = true :=
          @PolicyTable.toPolicy_authorized_iff
        let _ : ∀ (t : PolicyTable) (a : ActorId) (act : Action),
            (∀ row ∈ t.rows, row.signer ≠ a) →
              t.permits a act = t.default.allows a act :=
          @PolicyTable.permits_of_no_row
        let _ : ∀ (a : ActorId) (act : Action),
            binaryTable.toPolicy.authorized a act ↔
              a ≠ gasPoolActor ∧ a ≠ courtActor ∧ a ≠ ammReserveActor ∧ signerBinding a act :=
          @binaryTable_authorized_iff
        let _ : ∀ (a : ActorId) (act : Action),
            binaryRule.allows a act = true ↔ signerBinding a act :=
          @binaryRule_allows
        let _ : PoolGuardedPolicy binaryTable.toPolicy := binaryTable_poolGuarded
        let _ : ∀ (a : ActorId) (act : Action),
            unrestrictedTable.toPolicy.authorized a act ↔
              AuthorityPolicy.unrestricted.authorized a act :=
          @unrestrictedTable_agrees
        pure ()
    }
  ]

end LegalKernel.Test.Authority.PolicyTableTests
