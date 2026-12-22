-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Disputes.IncentivizedEndToEnd — Phase-6
incentive-integration acceptance test.

WU 6.17.  Verifies the integrated pipeline (planted illegal tx →
file with stake → check evidence → verdict → rollback or stake
forfeit) preserves the kernel-level invariants and produces correct
balance changes.

Test scenarios:

  1. Planted illegal tx → upheld → rollback.
  2. Planted illegal tx → rejected → stake forfeit.
  3. `StakingPolicy.disabled` short-circuit.
  4. `Event.rewardIssued` emission for a `reward` action.
  5. Frivolous-dispute deterrence: rejected dispute forfeits stake.
  6. `proposeAndApplyVerdict` on the same fixtures.

Note on the `Verify`-opaque caveat: `applyVerdict` and the staking
helpers are exercised directly, without the runtime layer's signature
chain.
-/

import LegalKernel.Disputes.Verdict
import LegalKernel.Disputes.Staking
import LegalKernel.Events.Extract
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Runtime
open LegalKernel.Disputes
open LegalKernel.Events
open LegalKernel.Test

namespace LegalKernel.Test.Disputes.IncentivizedEndToEndTests

/-! ## Test fixtures (multi-actor, 2-resource setup) -/

/-- The sender of the planted illegal transfer. -/
def sender : ActorId := 10

/-- The receiver. -/
def receiver : ActorId := 20

/-- The challenger who files the dispute. -/
def challenger : ActorId := 30

/-- First adjudicator (stake 30 in `fundedGenesis`). -/
def adjudicator1 : ActorId := 40

/-- Second adjudicator (stake 40 in `fundedGenesis`). -/
def adjudicator2 : ActorId := 41

/-- Third adjudicator (stake 50 in `fundedGenesis`). -/
def adjudicator3 : ActorId := 42

/-- Escrow actor that receives challenger stakes during open
    disputes. -/
def escrow : ActorId := 99

/-- Treasury actor that receives forfeited stakes on rejected /
    inconclusive verdicts. -/
def treasury : ActorId := 100

/-- A genesis state with funded balances:
      sender=100, receiver=0,
      challenger=50, adjudicators 30/40/50,
      escrow=0, treasury=0
    All balances in resource 0; resource 1 is empty initially. -/
def fundedGenesis : ExtendedState where
  base :=
    let s0 := setBalance emptyState 0 sender 100
    let s1 := setBalance s0 0 challenger 50
    let s2 := setBalance s1 0 adjudicator1 30
    let s3 := setBalance s2 0 adjudicator2 40
    setBalance s3 0 adjudicator3 50
  nonces := NonceState.empty
  registry := KeyRegistry.empty.register challenger ⟨#[0xAA]⟩

/-- The planted dispute: `challenger` files
    `preconditionFalse 1` (against log entry 1, which is the
    planted illegal tx). -/
def plantedDispute : Dispute :=
  { challenger := challenger
    claim      := .preconditionFalse 1
    evidence   := ⟨#[]⟩
    nonce      := 0
    sig        := ⟨#[]⟩ }

/-- Pre-dispute log: legitimate transfer (50) + planted illegal
    transfer (200, which would fail the precondition). -/
def preDisputeLog : List LogEntry :=
  let entry0 : LogEntry :=
    { prevHash := ⟨#[]⟩
      signedAction := { action := .transfer 0 sender receiver 50
                        signer := sender, nonce := 0, sig := ⟨#[]⟩ }
      postStateHash := ⟨#[]⟩ }
  let entry1 : LogEntry :=
    { prevHash := ⟨#[]⟩
      signedAction := { action := .transfer 0 sender receiver 200  -- ILLEGAL
                        signer := sender, nonce := 1, sig := ⟨#[]⟩ }
      postStateHash := ⟨#[]⟩ }
  [entry0, entry1]

/-- Full log including the dispute at index 2. -/
def plantedLog : List LogEntry :=
  let entry2 : LogEntry :=
    { prevHash := ⟨#[]⟩
      signedAction := { action := .dispute plantedDispute
                        signer := challenger, nonce := 0, sig := ⟨#[]⟩ }
      postStateHash := ⟨#[]⟩ }
  preDisputeLog ++ [entry2]

/-- An upheld verdict against the dispute at index 2. -/
def upheldVerdict : Verdict :=
  { disputeId := 2, outcome := .upheld
    rationale := ⟨#[]⟩
    signatures := [(adjudicator1, ⟨#[]⟩), (adjudicator2, ⟨#[]⟩),
                   (adjudicator3, ⟨#[]⟩)] }

/-- A rejected verdict variant. -/
def rejectedVerdict : Verdict :=
  { upheldVerdict with outcome := .rejected }

/-- An unrestricted authority policy for the test. -/
def Pall : AuthorityPolicy := AuthorityPolicy.unrestricted

/-! ## Test 1: planted illegal tx → upheld → rollback -/

/-- Sub-suite: upheld verdict. -/
def upheldRollbackTests : List TestCase :=
  [ { name := "E2E: applyVerdict (.upheld) computes the rollback target"
    , body := do
        match Disputes.applyVerdictUnchecked Pall fundedGenesis fundedGenesis plantedLog upheldVerdict with
        | .ok rolledBack =>
          -- The rollback target is replay of log[0..0] = entry 0 only.
          -- Entry 0 is `transfer 0 sender receiver 50`, applied via
          -- kernelOnlyReplay.  So sender should have 50 (=100-50),
          -- receiver should have 50 (=0+50).
          let sBal := getBalance rolledBack.base 0 sender
          let rBal := getBalance rolledBack.base 0 receiver
          assertEq (50 : Amount) sBal s!"sender balance after rollback"
          assertEq (50 : Amount) rBal s!"receiver balance after rollback"
        | .error e =>
          throw <| IO.userError s!"applyVerdict should succeed, got {repr e}"
    }
  ]

/-! ## Test 2: rejected verdict → stake forfeit -/

/-- Sub-suite: rejected + staking. -/
def rejectedStakingTests : List TestCase :=
  [ { name := "E2E: rejected → stake forfeit transfer emitted"
    , body := do
        let sp : StakingPolicy :=
          { stakeResource := 0, stakeAmount := 30
            escrowActor := escrow, treasuryActor := treasury }
        let actions := stakeResolutionActions sp rejectedVerdict
        assertEq (1 : Nat) actions.length "1 forfeit transfer"
        match actions with
        | [Action.transfer r s r' amt] =>
          assertEq (0 : ResourceId) r "stake resource"
          assertEq escrow s "from escrow"
          assertEq treasury r' "to treasury"
          assertEq (30 : Amount) amt "stake amount"
        | _ => throw <| IO.userError s!"unexpected: {repr actions}"
    }
  , { name := "E2E: applyVerdict (.rejected) leaves state unchanged"
    , body := do
        match Disputes.applyVerdictUnchecked Pall fundedGenesis fundedGenesis plantedLog rejectedVerdict with
        | .ok unchanged =>
          assertEq (100 : Amount) (getBalance unchanged.base 0 sender) "sender unchanged"
          assertEq (50 : Amount) (getBalance unchanged.base 0 challenger) "challenger unchanged"
        | .error e => throw <| IO.userError s!"unexpected {repr e}"
    }
  ]

/-! ## Test 3: disabled staking short-circuit -/

/-- Sub-suite: disabled staking. -/
def disabledStakingTests : List TestCase :=
  [ { name := "E2E: StakingPolicy.disabled → no filing actions"
    , body := do
        let actions := stakeFilingActions StakingPolicy.disabled challenger
        assertEq (0 : Nat) actions.length "disabled → []"
    }
  , { name := "E2E: StakingPolicy.disabled → no resolution actions on rejected"
    , body := do
        let actions := stakeResolutionActions StakingPolicy.disabled rejectedVerdict
        assertEq (0 : Nat) actions.length "disabled → []"
    }
  , { name := "E2E: fileDisputeStaked under disabled policy passes through"
    , body := do
        match fileDisputeStaked StakingPolicy.disabled fundedGenesis preDisputeLog
                                 plantedDispute with
        | .ok (_, stakingActions) =>
          assertEq (0 : Nat) stakingActions.length "no staking actions"
        | .error e => throw <| IO.userError s!"unexpected {repr e}"
    }
  ]

/-! ## Test 4: Event.rewardIssued emission -/

/-- Sub-suite: rewardIssued event verification. -/
def eventEmissionTests : List TestCase :=
  [ { name := "E2E: extractEvents on .reward emits both balanceChanged + rewardIssued"
    , body := do
        let preState : ExtendedState :=
          { fundedGenesis with nonces := NonceState.empty }
        let post : ExtendedState :=
          { base := setBalance fundedGenesis.base 0 challenger 150  -- +100
          , nonces := { next := (∅ : Std.TreeMap _ _ _).insert challenger 1 }
          , registry := fundedGenesis.registry }
        let st : SignedAction :=
          { action := .reward 0 challenger 100, signer := challenger
            nonce := 0, sig := ⟨#[]⟩ }
        let evs := extractEvents preState post st
        -- 4 events post-GP.6.4: balanceChanged + rewardIssued +
        -- budgetConsumed (signer is challenger, non-bridge, so
        -- the genesis policy's actionCost=1 fires) + nonceAdvanced.
        assertEq (4 : Nat) evs.length "4 events"
        let rewardIssued := evs.filter Event.isRewardIssued
        assertEq (1 : Nat) rewardIssued.length "1 rewardIssued event"
    }
  ]

/-! ## Test 5: frivolous-dispute deterrence -/

/-- Sub-suite: frivolous-dispute deterrence. -/
def frivolousDisputeTests : List TestCase :=
  [ { name := "E2E: frivolous (rejected) dispute forfeits stake"
    , body := do
        let sp : StakingPolicy :=
          { stakeResource := 0, stakeAmount := 30
            escrowActor := escrow, treasuryActor := treasury }
        -- Filing emits the stake transfer.
        let filingActs := stakeFilingActions sp challenger
        assertEq (1 : Nat) filingActs.length "filing emits 1 transfer"
        -- Resolution on rejected verdict emits the treasury transfer.
        let resolvingActs := stakeResolutionActions sp rejectedVerdict
        assertEq (1 : Nat) resolvingActs.length "rejected resolution emits 1 transfer"
    }
  , { name := "E2E: upheld verdict implicitly returns stake (per D1)"
    , body := do
        let sp : StakingPolicy :=
          { stakeResource := 0, stakeAmount := 30
            escrowActor := escrow, treasuryActor := treasury }
        -- Resolution on upheld verdict emits NO transfer (rollback handles it).
        let resolvingActs := stakeResolutionActions sp upheldVerdict
        assertEq (0 : Nat) resolvingActs.length "upheld resolution emits []"
    }
  ]

/-! ## Layer 3 (C.10): proposeAndApplyVerdict

These tests exercise the default-safe combined entry point
`proposeAndApplyVerdict` on the same fixtures.  The
quorum check is satisfied by `qpZero` (`required = 0`); the
opaque `Verify` is never invoked. -/

/-- A quorum policy with zero required signatures (vacuous). -/
def qpZero : QuorumPolicy where
  approvedAdjudicators := [adjudicator1, adjudicator2, adjudicator3]
  required             := 0

/-- A 1-entry log + dispute with `oracleMisreported 0 ⟨#[]⟩` (an
    in-range claim under `OraclePolicy.alwaysUpheld`).  Used so the
    verdict's outcome can be `.upheld` and `proposeVerdict` accepts. -/
def oracleDispute : Dispute :=
  { challenger := challenger
    claim      := .oracleMisreported 0 ⟨#[]⟩
    evidence   := ⟨#[]⟩
    nonce      := 0
    sig        := ⟨#[]⟩ }

/-- Sub-suite: proposeAndApply on the same fixtures. -/
def proposeAndApplyIncentivizedTests : List TestCase :=
  [ { name := "E2E: proposeAndApplyVerdict (.upheld) returns rolled-back state"
    , body := do
        match proposeAndApplyVerdict Pall OraclePolicy.alwaysRejects qpZero
                                      fundedGenesis fundedGenesis
                                      plantedLog upheldVerdict with
        | .ok rolledBack =>
          assertEq (50 : Amount) (getBalance rolledBack.base 0 sender)
            "sender balance after rollback"
          assertEq (50 : Amount) (getBalance rolledBack.base 0 receiver)
            "receiver balance after rollback"
        | .error e =>
          throw <| IO.userError s!"proposeAndApplyVerdict should succeed, got {repr e}"
    }
  ]

/-! ## Aggregate -/

/-- All Phase-6 incentive-integration end-to-end tests. -/
def tests : List TestCase :=
  upheldRollbackTests ++ rejectedStakingTests ++ disabledStakingTests ++
  eventEmissionTests ++ frivolousDisputeTests ++ proposeAndApplyIncentivizedTests

end LegalKernel.Test.Disputes.IncentivizedEndToEndTests
