-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel
import LegalKernel.Test.Framework
import LegalKernel.Test.MockCrypto
import LegalKernel.Test.Runtime.BridgeAdmission

/-!
# Tests for `Bridge.SupplyClass` and `Bridge.RuntimeAccounting` (plan CB.1, CB.3, CB.4)

* CB.1: on a sample spanning every supply-moving kind, an action is
  unbacked exactly when its tag is an unbacked mover, and bridge-backed
  exactly when it is a `BridgeAction`; neutral actions leave both the
  bridge ledger and per-resource supply unchanged.
* CB.3/CB.4: a runtime trace from an empty bridged genesis through a
  deposit, a transfer, an unbacked mint on an unbridged resource, a
  second transfer and a withdrawal keeps `totalWithdrawn + TotalSupply = totalDeposited`
  and the escrow identity at the bridged resource after every step.
* API pins with full type ascriptions for every theorem of both modules.
-/

namespace LegalKernel.Test.Bridge
namespace RuntimeAccountingTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.FaultProof
open LegalKernel.Test
open LegalKernel.Test.MockCrypto

/-- Actions covering the three supply classes. -/
def sampleActions : List Action :=
  [ .transfer 0 1 2 5, .freezeResource 0, .mint 0 1 5, .burn 0 1 5, .reward 0 1 5
  , .distributeOthers 0 1 5, .proportionalDilute 0 1 5, .deposit 0 1 5 0
  , .depositWithFee 1 5 1 0 0, .withdraw 0 1 5 EthAddress.zero 2 ]

/-- The bridge actions, as `Action`s. -/
def bridgeActions : List Action :=
  [ (BridgeAction.deposit 0 1 5 0).toAction
  , (BridgeAction.depositWithFee 1 5 1 0 0).toAction
  , (BridgeAction.withdraw 0 1 5 EthAddress.zero 2).toAction ]

/-- A state with one balance of resource `0`. -/
def fundedState : State := setBalance genesisState 0 1 10

/-- CB.1 value-level agreement. -/
def supplyClassAgreement : TestCase := {
  name := "CB.1: supply class agrees with unbackedMoverTags and BridgeAction"
  body := do
    for a in sampleActions do
      assertEq (expected := decide (a.tag ∈ unbackedMoverTags))
        (actual := a.supplyClass == .unbacked) s!"unbacked iff mover tag: {repr a}"
      assertEq (expected := bridgeActions.contains a)
        (actual := a.supplyClass == .bridgeBacked) s!"bridge-backed iff BridgeAction: {repr a}"
    assertThat ((sampleActions.filter (·.supplyClass == .unbacked)).length == 5)
      "control: the sample holds all five unbacked kinds"
}

/-- A neutral action leaves the ledger and supply alone. -/
def neutralStep : TestCase := {
  name := "CB.1: a neutral transfer leaves the bridge ledger and supply unchanged"
  body := do
    let a : Action := .transfer 0 1 2 5
    assertThat (a.supplyClass == .neutral) "transfer is neutral"
    let s' := step_impl fundedState (Action.toTransition a 1)
    assertEq (expected := TotalSupply fundedState 0) (actual := TotalSupply s' 0)
      "supply of resource 0 unchanged"
    assertThat (getBalance s' 0 2 == 5) "control: the transfer moved value"
    let bs := ExtendedState.empty.bridge
    assertEq (hashEncodable (applyActionToBridgeState bs a 0)).toList (hashEncodable bs).toList
      "bridge ledger unchanged"
}

/-- The bridge-admission genesis with no balances: resource `1` is
    bridged, so supply must start at zero. -/
def bridgedGenesis : ExtendedState :=
  { Runtime.BridgeAdmission.es0 with base := emptyState }

/-- The step configuration of the bridge-admission fixtures. -/
def traceCfg : RuntimeConfig :=
  { verify := mockVerify, policy := Runtime.BridgeAdmission.policy,
    deploymentId := Runtime.BridgeAdmission.testDeploymentId }

/-- Whether the conservation equation and the escrow identity hold at
    resource `r`. -/
def ledgerBalanced (es : ExtendedState) (r : ResourceId) : Bool :=
  totalWithdrawn es r + TotalSupply es.base r == totalDeposited es r &&
    totalDeposited es r == totalWithdrawn es r + bridgeEscrowBalance es r

/-- CB.3/CB.4 along an admitted runtime trace. -/
def runtimeTrace : TestCase := {
  name := "CB.3/CB.4: conservation and the escrow identity hold along a runtime trace"
  body := do
    let rcp := EthAddress.zero
    let signed (a : Action) (es : ExtendedState) : LedgerAction :=
      Runtime.BridgeAdmission.mkSignedAction a 10 es
    let steps : List (ExtendedState → LedgerAction) :=
      [ fun _ => Runtime.BridgeAdmission.recorded (.deposit 1 10 5000 7)
      , signed (.transfer 1 10 ammReserveActor 2000)
      , signed (.mint 3 10 3000)
      , signed (.transfer 3 10 ammReserveActor 500)
      , signed (.withdraw 1 10 1000 rcp 2) ]
    assertThat (ledgerBalanced bridgedGenesis 1) "genesis is balanced"
    let mut es := bridgedGenesis
    let mut idx := 0
    for entry in steps do
      match runtimeStep traceCfg es idx (entry es) with
      | .error e => throw <| IO.userError s!"step {idx} rejected: {repr e}"
      | .ok es' =>
        es := es'
        idx := idx + 1
        assertThat (ledgerBalanced es 1) s!"balanced after step {idx}"
    assertEq (expected := 5000) (actual := totalDeposited es 1) "deposited"
    assertEq (expected := 1000) (actual := totalWithdrawn es 1) "withdrawn"
    assertEq (expected := 4000) (actual := TotalSupply es.base 1) "supply"
    assertEq (expected := 3000) (actual := TotalSupply es.base 3)
      "control: the mint moved supply off the bridged resource"
    assertEq (expected := 2000) (actual := getBalance es.base 1 ammReserveActor)
      "control: the transfer paid the reserve"
}

/-- Full-type pins of every theorem in both modules. -/
def apiPins : TestCase := {
  name := "CB.1/CB.3/CB.4: term-level API stability"
  body := do
    let _ : ∀ (a : Action), a.supplyClass = .unbacked ↔ a.tag ∈ unbackedMoverTags :=
      @supplyClass_unbacked_iff
    let _ : ∀ (t : Transition) [IsConservative t] (s : State) (r : ResourceId),
        TotalSupply (step_impl s t) r = TotalSupply s r :=
      @totalSupply_step_impl_of_conservative
    let _ : ∀ (a : Action) (signer : ActorId) (s : State),
        a.supplyClass = .neutral → ∀ (r : ResourceId),
          TotalSupply (step_impl s (Action.toTransition a signer)) r = TotalSupply s r :=
      @totalSupply_step_of_neutral
    let _ : ∀ (a : Action), a.supplyClass = .bridgeBacked → ∃ ba : BridgeAction, a = ba.toAction :=
      @exists_bridgeAction_of_bridgeBacked
    let _ : ∀ (verify : PublicKey → ByteArray → Signature → Bool) (P : AuthorityPolicy)
        (d : ByteArray) (es : ExtendedState) (st : LedgerAction) (idx : Nat)
        (h : BridgeAdmissibleWith verify P d es st),
        st.action.supplyClass = .bridgeBacked → ∀ (r : ResourceId),
          WithdrawalsMonotonic es →
            totalWithdrawn es r + TotalSupply es.base r = totalDeposited es r →
              let es' := apply_bridge_admissible_with verify P d es st idx h
              totalWithdrawn es' r + TotalSupply es'.base r = totalDeposited es' r :=
      @bridgeConserves_step_of_bridgeBacked
    let _ : ∀ {bridged : List ResourceId} {es es' : ExtendedState},
        es.base = es'.base → es.bridge = es'.bridge →
          BridgeGenesisOk bridged es → BridgeGenesisOk bridged es' :=
      @bridgeGenesisOk_congr
    let _ : ∀ (bs : BridgeState) (a : Action) (idx : Nat),
        a.supplyClass ≠ .bridgeBacked → applyActionToBridgeState bs a idx = bs :=
      @applyActionToBridgeState_of_not_bridgeBacked
    let _ : ∀ (a : Action) (signer : ActorId) (s : State),
        a.supplyClass = .unbacked →
          ∃ ρ, a.resource? = some ρ ∧ ∀ r, ρ ≠ r →
            TotalSupply (step_impl s (Action.toTransition a signer)) r = TotalSupply s r :=
      @totalSupply_step_of_unbacked
    let _ : ∀ (bridged : List ResourceId) (t : PolicyTable), BridgeBackedPolicy bridged t →
        ∀ (verify : PublicKey → ByteArray → Signature → Bool) (d : ByteArray)
          (es : ExtendedState) (st : LedgerAction) (idx : Nat)
          (h : BridgeAdmissibleWith verify t.toPolicy d es st),
          BridgeGenesisOk bridged es →
            BridgeGenesisOk bridged (apply_bridge_admissible_with verify t.toPolicy d es st idx h) :=
      @bridgeGenesisOk_step
    let _ : ∀ (bridged : List ResourceId) (t : PolicyTable), BridgeBackedPolicy bridged t →
        ∀ (verify : PublicKey → ByteArray → Signature → Bool) (d : ByteArray)
          {es es' : ExtendedState}, AdmissibleReachable verify t.toPolicy d es es' →
            BridgeGenesisOk bridged es → BridgeGenesisOk bridged es' :=
      @bridgeGenesisOk_of_admissibleReachable
    let _ : ∀ (cfg : RuntimeConfig) (bridged : List ResourceId) (t : PolicyTable),
        cfg.policy = t.toPolicy → BridgeBackedPolicy bridged t →
          ∀ (p q : ReplayPoint), RuntimeReachable cfg p q →
            BridgeGenesisOk bridged p.state → BridgeGenesisOk bridged q.state :=
      @chain_conserves
    let _ : ∀ (cfg : RuntimeConfig) (bridged : List ResourceId) (t : PolicyTable),
        cfg.policy = t.toPolicy → BridgeBackedPolicy bridged t →
          ∀ (genesis : ExtendedState), BridgeGenesisOk bridged genesis →
            ∀ (log : List (Nat × LedgerAction)), BridgeGenesisOk bridged (runtimeReplay cfg genesis log) :=
      @bridgeGenesisOk_runtimeReplay
    let _ : ∀ (cfg : RuntimeConfig) (bridged : List ResourceId) (t : PolicyTable),
        cfg.policy = t.toPolicy → BridgeBackedPolicy bridged t →
          ∀ (genesis : ExtendedState), BridgeGenesisOk bridged genesis →
            ∀ (log : List (Nat × LedgerAction)) (r : ResourceId), r ∈ bridged →
              totalWithdrawn (runtimeReplay cfg genesis log) r ≤
                totalDeposited (runtimeReplay cfg genesis log) r :=
      @chain_solvent
    let _ : ∀ (cfg : RuntimeConfig) (bridged : List ResourceId) (t : PolicyTable),
        cfg.policy = t.toPolicy → BridgeBackedPolicy bridged t →
          ∀ (genesis : ExtendedState), BridgeGenesisOk bridged genesis →
            ∀ (log : List (Nat × LedgerAction)) (r : ResourceId), r ∈ bridged →
              let es := runtimeReplay cfg genesis log
              totalDeposited es r = totalWithdrawn es r + bridgeEscrowBalance es r :=
      @chain_accounting_equation
    pure ()
}

/-- The suite. -/
def tests : List TestCase := [supplyClassAgreement, neutralStep, runtimeTrace, apiPins]

end RuntimeAccountingTests
end LegalKernel.Test.Bridge
