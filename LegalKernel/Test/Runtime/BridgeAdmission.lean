-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Runtime.BridgeAdmission — RB.3 acceptance tests for
the bridge-aware runtime admission gate.

Closes the pre-RB gap where `processSignedActionWith` consumed an
`AdmissibleWith` witness and applied via `apply_admissible_with_budget`,
leaving the `ExtendedState.bridge` field unchanged for `deposit` /
`withdraw` actions.  Post-RB.3, the runtime dispatches on
`BridgeAdmissibleWith` (which adds that deposits, and only deposits,
come from L1's record, and that their ids are fresh) and
applies via `apply_bridge_admissible_with_budget` (which atomically
updates the kernel state, advances the budget, and writes the
bridge-state mutation).

Coverage:

  * Happy-path deposit: the runtime step admits a
    recorded deposit, advances the kernel state (recipient
    credited), and marks the `depositId` as consumed in
    `bridge.consumed`.
  * Replay-rejection: a second deposit with the same `depositId` is
    rejected at admission.
  * Happy-path withdrawal: a properly-signed user-initiated
    withdrawal appends a `PendingWithdrawal` entry at the runtime's
    `logIndex` to `bridge.pending` and bumps `bridge.nextWdId`.
  * Impersonation: a `deposit` that anybody signs or queues, account 0
    with a registered key included, is rejected.
  * Non-bridge action regression: `transfer` / `mint` continue to
    work through the bridge-aware runtime, with the bridge field
    unchanged (regression guard for the runtime-wiring change).

`processPure` mirrors `processSignedActionWith` post-RB.3, so the
tests below using the production-IO entry point also pin
`processPure`'s behaviour transitively.
-/

import LegalKernel
import LegalKernel.Test.Framework
import LegalKernel.Test.MockCrypto

namespace LegalKernel.Test.Runtime
namespace BridgeAdmission

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.MockCrypto

/-! ## Test fixtures -/

/-- The deployment id used by every test in this suite.  Non-empty
    so the AR.2 deployment-binding cannot accidentally collapse to
    the back-compat `ByteArray.empty` shape. -/
def testDeploymentId : ByteArray :=
  ByteArray.mk #[0xCA, 0xFE, 0xBA, 0xBE]

/-- The bridge actor's public key (mock).  Registered at id `0`
    (the canonical `bridgeActor` `ActorId`) in every fixture. -/
def bridgePubKey : PublicKey := mockPubKey 0

/-- Unrestricted authority policy: every signer is authorised for
    every action.  The RB.3 wiring tests focus on
    `BridgeAdmissibleWith` enforcement, not authorisation; the
    unrestricted policy keeps the test surface minimal. -/
def policy : AuthorityPolicy := AuthorityPolicy.unrestricted

/-- Conditional removeFile: deletes the log path if it exists,
    otherwise does nothing.  Needed because rejected-action tests
    never create the log file (the runtime only appends on `.ok`),
    so unconditional `IO.FS.removeFile` would fail. -/
def safeRemoveFile (path : System.FilePath) : IO Unit := do
  if (← path.pathExists) then IO.FS.removeFile path

/-- Genesis extended state: bridge actor (id `0`) and a user actor
    (id `10`) both registered; user holds 100 of resource 1; bridge
    state is empty; every budget is large enough that the budget gate
    does not interfere with the bridge-admission tests.

    The `bridge`, `localPolicies`, and `budgets` fields are
    initialised EXPLICITLY (rather than via the `ExtendedState`
    structure's defaults) so the test fixture is robust against
    future refactoring that might change those defaults.  In
    particular, the `bridge := BridgeState.empty` line is the
    load-bearing precondition for `depositReplayRejected`: if
    `bridge.consumed` were non-empty at fixture construction, the
    first deposit in the test could be silently rejected at the
    deposit-id-freshness conjunct, masking the test's actual
    intent. -/
def es0 : ExtendedState :=
  let base0 : State := setBalance emptyState 1 10 100
  let registry := (KeyRegistry.empty.register 0 bridgePubKey).register 10 (mockPubKey 10)
  { base          := base0
  , nonces        := NonceState.empty
  , registry      := registry
  , bridge        := BridgeState.empty
  , localPolicies := LocalPolicies.empty
  , budgets       := BudgetState.empty.credit 10 100 }

/-- Build a `RuntimeState` with the test fixture pre-populated. -/
def mkRuntimeState (path : System.FilePath) : RuntimeState :=
  { CommittedState.of es0 with
    policy       := policy
  , prevHash     := zeroHash
  , logIndex     := 0
  , next         := 0
  , logPath      := path
  , deploymentId := testDeploymentId }

/-- Build a mock-signed `SignedAction` for the given action.  Uses
    the test `mockSign` adaptor so the signature passes
    `mockVerify` under the test deployment id. -/
def mkSignedAction (action : Action) (signer : ActorId) (es : ExtendedState) :
    SignedAction :=
  let nonce := expectsNonce es signer
  let msg := signingInput action signer nonce {} testDeploymentId
  let sig := mockSign (mockPubKey signer.toNat) msg
  ⟨action, signer, nonce, sig, {}⟩

/-- A deposit as L1's record holds it. -/
def recorded (action : Action) : LedgerAction := ⟨action, bridgeActor, .deposited⟩

/-! ## RB.3 — Happy-path bridge actions through `processSignedActionWith` -/

/-- `st` at place `position` of the log. -/
def step (es : ExtendedState) (position : Nat) (st : LedgerAction) :
    Except ProcessError ExtendedState :=
  runtimeStep { verify := mockVerify, policy, deploymentId := testDeploymentId } es position st

/-- `step`, expecting acceptance. -/
def accepted (es : ExtendedState) (position : Nat) (st : LedgerAction) : IO ExtendedState := do
  match step es position st with
  | .ok es' => pure es'
  | .error e => throw <| IO.userError s!"unexpectedly rejected: {repr e}"

/-- A deposit from L1's record credits its recipient and marks its id as
    consumed, with what it brought in. -/
def depositMarksConsumed : TestCase := {
  name := "RB.3: a deposit credits its recipient and marks its id consumed"
  body := do
    let es ← accepted es0 0 (recorded (.deposit 1 10 50 42))
    assertEq (expected := 150) (actual := getBalance es.base 1 10) "recipient credited"
    match es.bridge.consumed[(42 : DepositId)]? with
    | some rec =>
      assertEq (expected := (1 : Nat)) (actual := rec.resource.toNat) "its resource"
      assertEq (expected := (50 : Nat)) (actual := rec.amount) "its amount"
    | none => throw <| IO.userError "the id is not marked consumed"
    assertEq (expected := 0) (actual := expectsNonce es bridgeActor) "a deposit uses no nonce"
}

/-- A second deposit with the same id is rejected. -/
def depositReplayRejected : TestCase := {
  name := "RB.3: a deposit with a consumed id is rejected"
  body := do
    let st := recorded (.deposit 1 10 25 99)
    let es ← accepted es0 0 st
    assertThat (step es 1 st matches .error .notAdmissible) "the same deposit again"
}

/-- A properly-signed user-initiated withdrawal appends a
    `PendingWithdrawal` entry to `bridge.pending`, bumps
    `bridge.nextWdId`, and records the runtime's `logIndex` in
    the new entry's `position` field.  Pre-RB.3 this test would
    have passed at the kernel layer but the pending entry would
    NOT have been created — the assertions on `bridge.nextWdId`,
    `bridge.pending.size`, AND the pending entry's
    `(resource, recipient, amount, maxFee, position)` shape below are
    the regression guards. -/
def withdrawAppendsToPending : TestCase := {
  name := "RB.3: withdraw through processSignedActionWith appends pending entry"
  body := do
    let tmp := s!"/tmp/knomosis-rb3-withdraw-{(← IO.monoNanosNow)}.log"
    let rs := mkRuntimeState (System.FilePath.mk tmp)
    -- User actor (signer 10) withdraws 20 of resource 1 to L1 address zero.
    let rcp : Bridge.EthAddress := Bridge.EthAddress.zero
    let st := mkSignedAction (.withdraw 1 10 20 rcp 2) 10 es0
    match (← processSignedActionWith mockVerify testDeploymentId rs st) with
    | .ok pr =>
      -- Kernel-side effect: sender debited.
      assertEq (expected := 80) (actual := getBalance pr.state.state.base 1 10)
        "sender debited at kernel layer"
      -- Bridge-side effect (RB.3): pending entry created, nextWdId advanced.
      assertEq (expected := 1) (actual := pr.state.state.bridge.nextWdId)
        "bridge.nextWdId advanced from 0 to 1"
      assertEq (expected := 1) (actual := pr.state.state.bridge.pending.size)
        "bridge.pending has exactly one entry"
      -- Bridge-side effect (RB.3): pending entry shape matches the
      -- withdraw action's parameters, with position sourced from
      -- the runtime's `rs.logIndex` (= 0 here, since this is the
      -- first action in the log).
      match pr.state.state.bridge.pending[(0 : Bridge.WithdrawalId)]? with
      | some wd =>
        assertEq (expected := (1 : Nat)) (actual := wd.resource.toNat) "wd.resource"
        assertEq (expected := (20 : Nat)) (actual := wd.amount) "wd.amount"
        assertEq (expected := (2 : Nat)) (actual := wd.maxFee) "wd.maxFee"
        assertEq (expected := (0 : Nat)) (actual := wd.position)
          "wd.position = rs.logIndex"
        assertThat (wd.recipient.toBytes.toList = rcp.toBytes.toList)
          "wd.recipient bytes match"
      | none =>
        throw <| IO.userError "pending entry at index 0 missing"
    | .error e =>
      throw <| IO.userError s!"withdraw unexpectedly rejected: {repr e}"
    safeRemoveFile (System.FilePath.mk tmp)
}

/-! ## RB.3 — Negative paths (admission rejections) -/

/-- A deposit that did not come from L1's record is rejected, whoever
    signs or queues it: account 0 has a key in `es0` and may do anything
    under `policy`. -/
def forgedDepositRejected : TestCase := {
  name := "RB.3: a deposit anybody signs or queues is rejected (impersonation guard)"
  body := do
    for signer in [10, bridgeActor] do
      for st in [(mkSignedAction (.deposit 1 10 50 42) signer es0 : LedgerAction),
          ⟨.deposit 1 10 50 42, signer, .queued⟩] do
        assertThat (step es0 0 st matches .error .notAdmissible) s!"a deposit by {signer}"
}

/-- L1's record is a source of deposits and of nothing else. -/
def onlyDepositsRecorded : TestCase := {
  name := "RB.3: an action that is no deposit is rejected as one"
  body := do
    for action in [Action.mint 1 10 5, .replaceKey 10 (mockPubKey 999)] do
      assertThat (step es0 0 (recorded action) matches .error .notAdmissible) s!"kind {action.tag}"
}

/-! ## RB.3 — Non-bridge actions regression -/

/-- A `transfer` action (non-bridge) is unaffected by the RB.3
    wiring change: it still succeeds, advances the kernel state,
    and leaves the bridge state unchanged.  Regression guard for
    the runtime-wiring update. -/
def transferUnaffectedByBridgeWiring : TestCase := {
  name := "RB.3: non-bridge transfer still works (regression guard)"
  body := do
    let tmp := s!"/tmp/knomosis-rb3-transfer-{(← IO.monoNanosNow)}.log"
    let rs := mkRuntimeState (System.FilePath.mk tmp)
    let st := mkSignedAction (.transfer 1 10 0 30) 10 es0
    match (← processSignedActionWith mockVerify testDeploymentId rs st) with
    | .ok pr =>
      -- Kernel-side effect.
      assertEq (expected := 70) (actual := getBalance pr.state.state.base 1 10)
        "sender debited"
      -- Bridge state unchanged (transfer is bridge-state-identity).
      assertEq (expected := 0) (actual := pr.state.state.bridge.nextWdId)
        "bridge.nextWdId unchanged by transfer"
      assertEq (expected := 0) (actual := pr.state.state.bridge.consumed.size)
        "bridge.consumed unchanged by transfer"
    | .error e =>
      throw <| IO.userError s!"transfer unexpectedly rejected: {repr e}"
    safeRemoveFile (System.FilePath.mk tmp)
}

/-- A `mint` action (non-bridge) is unaffected by the RB.3 wiring
    change. -/
def mintUnaffectedByBridgeWiring : TestCase := {
  name := "RB.3: non-bridge mint still works (regression guard)"
  body := do
    let tmp := s!"/tmp/knomosis-rb3-mint-{(← IO.monoNanosNow)}.log"
    let rs := mkRuntimeState (System.FilePath.mk tmp)
    let st := mkSignedAction (.mint 1 10 30) 10 es0
    match (← processSignedActionWith mockVerify testDeploymentId rs st) with
    | .ok pr =>
      assertEq (expected := 130) (actual := getBalance pr.state.state.base 1 10)
        "mint credited"
      assertEq (expected := 0) (actual := pr.state.state.bridge.nextWdId)
        "bridge.nextWdId unchanged by mint"
    | .error e =>
      throw <| IO.userError s!"mint unexpectedly rejected: {repr e}"
    safeRemoveFile (System.FilePath.mk tmp)
}

/-! ## RB.3 — Multi-action bridge-state threading -/

/-- Two deposits with different ids, then a withdrawal, which records its
    own place in the log. -/
def multiStepBridgeChain : TestCase := {
  name := "RB.3: multi-step chain threads bridge state across actions"
  body := do
    let es ← accepted es0 0 (recorded (.deposit 1 10 30 100))
    let es ← accepted es 1 (recorded (.deposit 1 10 20 200))
    assertEq (expected := 150) (actual := getBalance es.base 1 10) "both credited"
    assertThat (es.bridge.isConsumed 100 && es.bridge.isConsumed 200) "both ids consumed"
    let es ← accepted es 2 (mkSignedAction (.withdraw 1 10 50 EthAddress.zero 2) 10 es)
    assertEq (expected := 100) (actual := getBalance es.base 1 10) "sender debited"
    assertEq (expected := 1) (actual := es.bridge.nextWdId) "one withdrawal"
    assertEq (expected := some 2)
      (actual := es.bridge.pending[(0 : WithdrawalId)]?.map (·.position)) "its place in the log"
}

/-! ## RB.3 — Term-level API stability -/

/-- `apply_bridge_admissible_with_budget` is term-level callable
    with the expected signature.  Pins the function's type so
    future refactors that change its shape fail at build time. -/
def applyBridgeAdmissibleWithBudgetAPI : TestCase := {
  name := "RB.2: apply_bridge_admissible_with_budget API stability"
  body := do
    let _proof :
        ∀ (_verify : PublicKey → ByteArray → Signature → Bool)
          (_P : AuthorityPolicy) (_d : ByteArray) (_es : ExtendedState)
          (_st : LedgerAction) (_position : Nat)
          (_h : BridgeAdmissibleWith _verify _P _d _es _st),
          Option ExtendedState :=
      apply_bridge_admissible_with_budget
    pure ()
}

/-- `BridgeAdmissibleWith.decidable` is term-level callable.  Pins
    the umbrella Decidable instance so future refactors that break
    the case-analysis chain fail at build time. -/
def bridgeAdmissibleDecidableAPI : TestCase := {
  name := "RB.1: BridgeAdmissibleWith.decidable API stability"
  body := do
    let _proof :
        ∀ (_verify : PublicKey → ByteArray → Signature → Bool)
          (_P : AuthorityPolicy) (_d : ByteArray) (_es : ExtendedState)
          (_st : LedgerAction),
          Decidable (BridgeAdmissibleWith _verify _P _d _es _st) :=
      fun _verify _P _d _es _st => inferInstance
    pure ()
}

/-- All RB.3 bridge-admission runtime tests. -/
def tests : List TestCase :=
  [ depositMarksConsumed
  , depositReplayRejected
  , withdrawAppendsToPending
  , forgedDepositRejected
  , onlyDepositsRecorded
  , transferUnaffectedByBridgeWiring
  , mintUnaffectedByBridgeWiring
  , multiStepBridgeChain
  , applyBridgeAdmissibleWithBudgetAPI
  , bridgeAdmissibleDecidableAPI
  ]

end BridgeAdmission
end LegalKernel.Test.Runtime
