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
import LegalKernel.Meta.Witnesses

/-!
# Tests for `LegalKernel.Bridge.RuntimePoolDrain` (remediation plan CB.5)

* Under the binary's table, a runtime trace of two capped pool
  transfers and a stranger's attempt to transfer the pool's balance
  logs only the pool's own transfers and stays within the bound.
* Negative control: under an unrestricted policy the stranger's
  transfer is logged and drains past the bound, which is what
  `PoolGuardedPolicy` rules out.
* The CB.5 headline witnesses run real traces: each logs three steps.
* API pins with full type ascriptions.
-/

namespace LegalKernel.Test.Bridge
namespace RuntimePoolDrainTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.MockCrypto
open LegalKernel.Meta.Witnesses (binaryPoolCfg witnessGenesis poolWitnessLog replayWitnessLog
  depositReplayWitnessLog)

/-- The pool's caps: 100 wei of ETH and 50 of BOLD per transfer. -/
def gasCfg : GasPoolConfig := { maxDrainPerActionEth := 100, maxDrainPerActionBold := 50 }

/-- A signer with no row. -/
def stranger : ActorId := 7

/-- The deployment id the fixtures sign under. -/
def deploymentId : ByteArray := ByteArray.mk #[0x5C, 0xB5]

/-- The pool holds 1000 ETH; the pool and the stranger are registered. -/
def es0 : ExtendedState :=
  { base := setBalance emptyState 0 gasPoolActor 1000
  , nonces := NonceState.empty
  , registry := (KeyRegistry.empty.register gasPoolActor (mockPubKey gasPoolActor.toNat)).register
      stranger (mockPubKey stranger.toNat)
  , budgets := (BudgetState.empty.credit gasPoolActor 10).credit stranger 10 }

/-- A runtime configuration under `policy`. -/
def cfgOf (policy : AuthorityPolicy) : RuntimeConfig :=
  { verify := mockVerify, policy := policy, deploymentId := deploymentId }

/-- A signed action at an explicit nonce. -/
def signedAt (action : Action) (signer : ActorId) (nonce : Nonce) : SignedAction :=
  ⟨action, signer, nonce,
    mockSign (mockPubKey signer.toNat) (signingInput action signer nonce deploymentId)⟩

/-- Two capped pool transfers to the sequencer, and between them a
    stranger's transfer of the pool's balance to itself. -/
def submissions : List (Nat × LedgerAction) :=
  [ (0, signedAt (.transfer 0 gasPoolActor sequencerActor 100) gasPoolActor 0)
  , (1, signedAt (.transfer 0 gasPoolActor stranger 900) stranger 0)
  , (2, signedAt (.transfer 0 gasPoolActor sequencerActor 60) gasPoolActor 1) ]

/-- The bound holds along the binary's trace, and the theft is refused. -/
def binaryTrace : TestCase := {
  name := "CB.5: the binary's trace drains the pool within the cap"
  body := do
    let cfg := cfgOf (binaryTable (some gasCfg) none).toPolicy
    let q := runtimeFold cfg ⟨0, es0⟩ submissions
    assertEq (2 : Nat) (runtimeFoldLogged cfg ⟨0, es0⟩ submissions).length
      "the stranger's transfer is not logged"
    let after := getBalance q.state.base 0 gasPoolActor
    assertEq (840 : Amount) after "the pool paid 160 to the sequencer"
    assert (decide (1000 ≤ after + q.idx * legCap 100 50 0))
      "1000 ≤ 840 + 3 × 100"
    assertEq (0 : Amount) (getBalance q.state.base 0 stranger) "the stranger got nothing"
}

/-- Negative control: without `PoolGuardedPolicy` the bound fails. -/
def unrestrictedTrace : TestCase := {
  name := "CB.5: negative control — an unrestricted policy lets a stranger drain the pool"
  body := do
    let cfg := cfgOf AuthorityPolicy.unrestricted
    let q := runtimeFold cfg ⟨0, es0⟩ submissions
    assertEq (900 : Amount) (getBalance q.state.base 0 stranger) "the theft was logged"
    let after := getBalance q.state.base 0 gasPoolActor
    assert (! decide (1000 ≤ after + q.idx * legCap 100 50 0))
      "the drain exceeds the step count times the cap"
}

/-- The witnesses' traces are not vacuous: three steps of each log are
    accepted. -/
def witnessTraces : TestCase := {
  name := "CB.5: the headline witnesses run three-step runtime traces"
  body := do
    let fold := fun log => (runtimeFoldLogged binaryPoolCfg ⟨0, witnessGenesis⟩ log).length
    assertEq (3 : Nat) (fold poolWitnessLog) "pool drain: three pool transfers, theft refused"
    assertEq (3 : Nat) (fold replayWitnessLog) "replay: the repeated transfer is not logged"
    assertEq (3 : Nat) (fold depositReplayWitnessLog) "deposits: the re-signed id is refused"
    let q := runtimeFold binaryPoolCfg ⟨0, witnessGenesis⟩ poolWitnessLog
    assertEq (825 : Amount) (getBalance q.state.base 0 gasPoolActor) "the pool paid 175"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "CB.5: API stability (runtime pool drain)"
  body := do
    let _ : AuthorityPolicy → ResourceId → Prop := @PoolGuardedPolicy
    let _ : ∀ {cfg : RuntimeConfig} {p q : ReplayPoint}, RuntimeReachable cfg p q →
        p.idx ≤ q.idx := @runtimeReachable_idx_le
    let _ : ∀ (cfg : RuntimeConfig) (mEth mBold : Amount) (rLeg : ResourceId),
        (∀ act, cfg.policy.authorized gasPoolActor act →
          gasPoolActorAuthorized mEth mBold gasPoolActor act) →
        PoolGuardedPolicy cfg.policy rLeg →
        ∀ (p q : ReplayPoint), RuntimeReachable cfg p q →
        getBalance p.state.base rLeg gasPoolActor ≤
          getBalance q.state.base rLeg gasPoolActor +
            (q.idx - p.idx) * legCap mEth mBold rLeg :=
      @pool_drain_bounded_on_runtime_trace
    let _ : ∀ (gas : Option GasPoolConfig) (amm : Option AmmReserveConfig) (rLeg : ResourceId),
        PoolGuardedPolicy (binaryTable gas amm).toPolicy rLeg := @binaryTable_poolGuarded
    let _ : ∀ (cfg : GasPoolConfig) (amm : Option AmmReserveConfig) (act : Action),
        (binaryTable (some cfg) amm).toPolicy.authorized gasPoolActor act →
        gasPoolActorAuthorized cfg.maxDrainPerActionEth cfg.maxDrainPerActionBold
          gasPoolActor act := @binaryTable_pool_authorized
    pure ()
}

/-- All runtime pool-drain tests. -/
def tests : List TestCase := [binaryTrace, unrestrictedTrace, witnessTraces, apiPins]

end RuntimePoolDrainTests
end LegalKernel.Test.Bridge
