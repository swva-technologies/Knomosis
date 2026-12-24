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
  rows := [ { signer := 7, rule := { grants := [{ kind := 1, resources := some [9] }]
                                   , otherKinds := false } }
          , { signer := 8, rule := { grants := [{ kind := 0 }], otherKinds := false } } ]
  default := .deny

/-- A table that would let actor 7 mint a bridged resource. -/
def unbackedTable : PolicyTable where
  rows := [ { signer := 7, rule := { grants := [{ kind := 1 }], otherKinds := false } } ]
  default := .deny

/-- A fault-proof-only table that admits transfers and burns. -/
def adjudicableTable : PolicyTable where
  rows := [ { signer := 7, rule := { grants := [{ kind := 0 }, { kind := 2 }]
                                   , otherKinds := false } } ]
  default := .deny
  faultProofOnly := true

/-- A fault-proof-only table that grants `distributeOthers` anyway: the
    setting overrides the grant. -/
def bulkTable : PolicyTable where
  rows := [ { signer := 7, rule := { grants := [{ kind := 0 }, { kind := 6 }]
                                   , otherKinds := false } } ]
  default := .deny
  faultProofOnly := true

/-- A default rule that binds every signer's `reserveSwap` to itself and
    the canonical reserve, and allows everything else. -/
def boundSwapTable : PolicyTable where
  rows := []
  default := { grants := [{ kind := 25, selfBound := true, counterparties := some [3] }]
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
  , .transfer 0 2 2 5, .transfer 0 1 3 5, .mint 0 1 5, .mint 9 1 5, .burn 0 1 5
  , .distributeOthers 0 1 5, .proportionalDilute 0 1 5, .freezeResource 0
  , .reserveSwap 0 1 7 5 1 3, .reserveSwap 0 1 8 5 1 3, .reserveSwap 0 1 7 5 1 4 ]

/-- Signers covering the restricted actors and an unrestricted one. -/
def sampleSigners : List ActorId := [gasPoolActor, ammReserveActor, 7, 8, 99]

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
        let t := cappedTable
        assert (t.permits 7 (.transfer 0 7 2 100)) "at the ETH cap"
        assert (!t.permits 7 (.transfer 0 7 2 101)) "over the ETH cap"
        assert (!t.permits 7 (.transfer 1 7 2 51)) "over the BOLD cap"
        assert (!t.permits 7 (.transfer 0 7 99 1)) "wrong receiver"
        assert (!t.permits 7 (.transfer 0 99 2 1)) "sender not signer"
        assert (!t.permits 7 (.transfer 2 7 2 1)) "resource outside scope"
    }
  , { name := "WellFormed is decidable and rejects duplicate signers"
    , body := do
        assert (decide backedTable.WellFormed) "distinct signers"
        let dup : PolicyTable :=
          { rows := [{ signer := 7, rule := .deny }, { signer := 7, rule := .allowAll }]
          , default := .deny }
        assert (!decide dup.WellFormed) "duplicate signer"
    }
  , { name := "BridgeBackedPolicy evaluates"
    , body := do
        assert (decide (BridgeBackedPolicy [0, 1] backedTable)) "backed table passes"
        assert (!decide (BridgeBackedPolicy [0, 1] unbackedTable)) "unscoped mint fails"
        assert (!decide (BridgeBackedPolicy [0, 1] unrestrictedTable)) "default allow fails"
        assert (!decide (BridgeBackedPolicy [9] backedTable)) "minting a bridged resource fails"
        -- A burn destroys bridged supply as surely as a mint creates it.
        let burnTable : PolicyTable :=
          { rows := [{ signer := 7, rule := { grants := [{ kind := 2 }], otherKinds := false } }]
          , default := .deny }
        assert (!decide (BridgeBackedPolicy [0, 1] burnTable)) "unscoped burn fails"
        assert (decide (BridgeBackedPolicy [0, 1]
          { burnTable with rows := [{ signer := 7, rule :=
              { grants := [{ kind := 2, resources := some [9] }], otherKinds := false } }] }))
          "a burn scoped off the bridged resources passes"
    }
  , { name := "faultProofOnly refuses the bulk kinds whatever the rules grant (AD.5)"
    , body := do
        assert (adjudicableTable.permits 7 (.transfer 0 7 8 1)) "a granted kind passes"
        assert (bulkTable.permits 7 (.transfer 0 7 8 1)) "the flag leaves other grants alone"
        assert (!bulkTable.permits 7 (.distributeOthers 0 7 1)) "a granted bulk kind is refused"
        -- Negative control: the same grants without the flag admit it.
        assert ({ bulkTable with faultProofOnly := false }.permits 7 (.distributeOthers 0 7 1))
          "without the flag the grant decides"
        assert (unrestrictedTable.permits 7 (.proportionalDilute 0 7 1))
          "the unrestricted table admits bulk kinds"
        assert (!{ unrestrictedTable with faultProofOnly := true }.permits 7
          (.proportionalDilute 0 7 1)) "the flag refuses them on an allow-all table"
        assert (bulkTable.toPolicy.faultProofOnly) "toPolicy carries the flag"
        assert (!unrestrictedTable.toPolicy.faultProofOnly) "and its absence"
    }
  , { name := "bulkTags is the complement of FaultProofAdjudicable on the sample"
    , body := do
        for act in sampleActions do
          assert (FaultProofAdjudicable act == !bulkTags.contains act.tag)
            s!"tag {act.tag}"
    }
  , { name := "a default grant binds every signer's reserveSwap"
    , body := do
        assert (boundSwapTable.permits 7 (.reserveSwap 0 1 7 5 1 3)) "own swap against the reserve"
        assert (!boundSwapTable.permits 7 (.reserveSwap 0 1 8 5 1 3)) "someone else's swap"
        assert (!boundSwapTable.permits 7 (.reserveSwap 0 1 7 5 1 4)) "a non-reserve counterparty"
        assert (boundSwapTable.permits 7 (.transfer 0 8 2 5)) "other kinds stay open"
    }
  , { name := "the binary's table: what it authorises, and what it refuses"
    , body := do
        let t := binaryTable
        for a in sampleSigners do
          for act in sampleActions do
            assert (unrestrictedTable.permits a act) "unrestricted"
            assert (t.permits a act == decide (a ≠ gasPoolActor ∧ a ≠ ammReserveActor ∧
                act.tag ∉ unbackedMoverTags ∧ signerBinding a act)) s!"binary table, signer {a}"
        assert (decide (BridgeBackedPolicy bridgedResources t)) "bridge-backed"
        assert (!t.permits 7 (.mint 0 7 5)) "no minting of bridged ETH"
        assert (!t.permits 7 (.mint 9 7 5)) "nor of any other resource"
        assert (!t.permits 7 (.burn 1 7 5)) "no burning of bridged BOLD"
        assert (t.permits 7 (.transfer 0 7 8 5)) "control: transfers pass"
        assert (!t.permits 7 (.transfer 0 8 7 5)) "no transfer of another actor's balance"
        assert (!t.permits 7 (.withdraw 0 8 5 Bridge.EthAddress.zero 2))
          "no withdrawal of another actor's balance"
        assert (!t.permits 7 (.replaceKey 8 ByteArray.empty)) "no rotation of another actor's key"
        assert (t.permits 7 (.replaceKey 7 ByteArray.empty)) "control: own key rotation passes"
        assert (!t.permits 7 (.reserveSwap 0 1 7 5 1 gasPoolActor))
          "no swap against a reserve other than the AMM's"
        assert (t.permits 7 (.reserveSwap 0 1 7 5 1 ammReserveActor)) "control: own swap passes"
        assert (t.permits 7 (.sellBudget 5)) "anyone sells its own budget"
        for a in [gasPoolActor, ammReserveActor] do
          assert (!t.permits a (.transfer 0 a 7 1) && !t.permits a (.sellBudget 1))
            "the pool and the reserve sign nothing"
    }
  , { name := "API pins"
    , body := do
        let _ : ∀ (t : PolicyTable) (a : ActorId) (act : Action),
            t.toPolicy.authorized a act ↔ t.permits a act = true :=
          @PolicyTable.toPolicy_authorized_iff
        let _ : ∀ (t : PolicyTable) (a : ActorId) (act : Action),
            (∀ row ∈ t.rows, row.signer ≠ a) →
              t.permits a act = (t.kindAdmitted act && t.default.allows a act) :=
          @PolicyTable.permits_of_no_row
        let _ : ∀ (bridged : List ResourceId) (t : PolicyTable),
            BridgeBackedPolicy bridged t → ∀ (a : ActorId) (act : Action) (r : ResourceId),
            r ∈ bridged → act.resource? = some r → act.tag ∈ unbackedMoverTags →
            ¬ t.toPolicy.authorized a act :=
          @bridgeBacked_forbids_unbacked_mover
        let _ : ∀ (t : PolicyTable), t.faultProofOnly = true →
            ∀ (a : ActorId) (act : Action), act.tag ∈ bulkTags →
            ¬ t.toPolicy.authorized a act :=
          @faultProofOnly_forbids_bulk
        let _ : ∀ (a : Action), FaultProofAdjudicable a = true ↔ a.tag ∉ bulkTags :=
          @faultProofAdjudicable_eq_true_iff_tag
        let _ : ∀ (t : PolicyTable), t.faultProofOnly = true →
            ∀ (a : ActorId) (act : Action), t.toPolicy.authorized a act →
            FaultProofAdjudicable act = true :=
          @faultProofOnly_authorized_adjudicable
        let _ : ∀ (t : PolicyTable), t.toPolicy.faultProofOnly = t.faultProofOnly :=
          @PolicyTable.toPolicy_faultProofOnly
        let _ : ∀ (t : PolicyTable), t.faultProofOnly = false → ∀ (signer : ActorId) (act : Action),
            t.permits signer act = (t.ruleFor signer).allows signer act :=
          @PolicyTable.permits_of_not_faultProofOnly
        let _ : ∀ (t : PolicyTable) (signer : ActorId) (act : Action),
            t.permits signer act = true ↔
              t.kindAdmitted act = true ∧ (t.ruleFor signer).allows signer act = true :=
          @PolicyTable.permits_eq_true_iff
        let _ : ∀ {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
            {d : ByteArray} {es : ExtendedState} {st : LedgerAction},
            Bridge.BridgeAdmissibleWith verify P d es st → P.faultProofOnly = true →
            st.action.tag ∉ bulkTags :=
          @Bridge.BridgeAdmissibleWith.not_bulk_of_faultProofOnly
        let _ : ∀ {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
            {d : ByteArray} {es : ExtendedState} {st : LedgerAction},
            Bridge.BridgeAdmissibleWith verify P d es st → P.faultProofOnly = true →
            FaultProofAdjudicable st.action = true :=
          @bridgeAdmissible_adjudicable
        let _ : ∀ (cfg : Runtime.RuntimeConfig), cfg.policy.faultProofOnly = true →
            ∀ (es es' : ExtendedState) (idx : Nat) (st : LedgerAction),
            Runtime.runtimeStep cfg es idx st = .ok es' → FaultProofAdjudicable st.action = true :=
          @runtimeStep_ok_adjudicable
        let _ : ∀ (cfg : Runtime.RuntimeConfig), cfg.policy.faultProofOnly = true →
            ∀ (p : Runtime.ReplayPoint) (log : List (Nat × LedgerAction)) (st : LedgerAction),
            st ∈ Runtime.runtimeFoldLogged cfg p log → FaultProofAdjudicable st.action = true :=
          @runtimeFoldLogged_adjudicable
        let _ : ∀ (a : ActorId) (act : Action),
            binaryTable.toPolicy.authorized a act ↔
              a ≠ gasPoolActor ∧ a ≠ ammReserveActor ∧ act.tag ∉ unbackedMoverTags ∧
                signerBinding a act :=
          @binaryTable_authorized_iff
        let _ : ∀ (a : ActorId) (act : Action),
            binaryRule.allows a act = true ↔ act.tag ∉ unbackedMoverTags ∧
              signerBinding a act :=
          @binaryRule_allows
        let _ : BridgeBackedPolicy bridgedResources binaryTable := binaryTable_bridgeBacked
        let _ : binaryTable.toPolicy.faultProofOnly = true := binaryTable_faultProofOnly
        let _ : PoolGuardedPolicy binaryTable.toPolicy := binaryTable_poolGuarded
        let _ : ∀ (a : ActorId) (act : Action),
            unrestrictedTable.toPolicy.authorized a act ↔
              AuthorityPolicy.unrestricted.authorized a act :=
          @unrestrictedTable_agrees
        pure ()
    }
  ]

end LegalKernel.Test.Authority.PolicyTableTests
