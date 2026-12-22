-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Runtime.LoopHappyPath — Audit-3.3 / 3.4 happy-path
runtime test suite.

Pre-Audit-3.3, every `processSignedAction` test that didn't
explicitly *expect* failure would fail (because `Verify` returns
`false` in the test runtime).  Audit-3.3's `processSignedActionWith`
parameterised over `verify` lets us exercise the green path with
`mockVerify` from `Test/MockCrypto.lean`.

This suite covers:

  * A single transfer admissible chain (mint → transfer → balance check).
  * Cross-actor isolation under happy-path admissibility (two actors,
    independent nonce advancement).
  * Multi-action chain via `processBatchWith`.
  * The runtime's log-append + replay round-trip under `mockVerify`.
-/

import LegalKernel
import LegalKernel.Test.Framework
import LegalKernel.Test.MockCrypto

namespace LegalKernel.Test.Runtime
namespace LoopHappyPath

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.MockCrypto

/-! ## Test fixtures -/

/-- Demo authority policy used by every happy-path test in this
    suite: every signer is authorised for every action. -/
def policy : AuthorityPolicy := AuthorityPolicy.unrestricted

/-- Deployment id used by every happy-path test in this suite.
    Non-empty so cross-deployment-replay rejection tests are
    meaningful. -/
def testDeploymentId : ByteArray :=
  ByteArray.mk #[0xCA, 0xFE, 0xBA, 0xBE]

/-- Pre-state: actor 10 holds 100 at resource 1; actor 20 holds
    50.  Both actors registered with mock pubkeys. -/
def es0 : ExtendedState :=
  let base0 : State :=
    setBalance (setBalance emptyState 1 10 100) 1 20 50
  let registry := (KeyRegistry.empty.register 10 (mockPubKey 10)).register 20 (mockPubKey 20)
  { base := base0
  , nonces := NonceState.empty
  , registry := registry
  -- Budget-enabled runtime path: give a non-zero free tier at an
  -- epoch strictly greater than the default cell epoch so the first
  -- admission normalises each signer's budget above zero.
  , budgetPolicy := .bounded 10 1 1 0 }

/-- Build a mockSign-valid `SignedAction` for the given action,
    signer (whose nonce is `expectsNonce es signer`), against
    `testDeploymentId`. -/
def mkSignedAction (action : Action) (signer : ActorId) (es : ExtendedState) :
    SignedAction :=
  let nonce := expectsNonce es signer
  let msg := signingInput action signer nonce testDeploymentId
  let sig := mockSign (mockPubKey signer.toNat) msg
  ⟨action, signer, nonce, sig⟩

/-! ## Tests -/

/-- A single transfer succeeds via the parameterized happy path.
    Actor 10 transfers 30 to actor 20 at resource 1.  Post-state
    balances are 70 and 80, nonce advances. -/
def transferHappyPath : TestCase := {
  name := "transfer admissible via mockVerify, post-state correct"
  body := do
    let st := mkSignedAction (.transfer 1 10 20 30) 10 es0
    -- Construct the admissibility witness via the Decidable instance.
    if h : AdmissibleWith mockVerify policy testDeploymentId es0 st then
      let es1 := apply_admissible_with mockVerify policy testDeploymentId es0 st h
      assertEq (expected := 70) (actual := getBalance es1.base 1 10) "sender post-balance"
      assertEq (expected := 80) (actual := getBalance es1.base 1 20) "receiver post-balance"
      assertEq (expected := 1) (actual := expectsNonce es1 10) "sender nonce advanced"
      assertEq (expected := 0) (actual := expectsNonce es1 20) "receiver nonce unchanged"
    else
      throw <| IO.userError "AdmissibleWith mockVerify rejected a should-be-admissible transfer"
}

/-- Mint succeeds via the parameterized happy path.  Actor 10
    mints 50 at resource 1.  Post-state balance is 150. -/
def mintHappyPath : TestCase := {
  name := "mint admissible via mockVerify, post-state correct"
  body := do
    let st := mkSignedAction (.mint 1 10 50) 10 es0
    if h : AdmissibleWith mockVerify policy testDeploymentId es0 st then
      let es1 := apply_admissible_with mockVerify policy testDeploymentId es0 st h
      assertEq (expected := 150) (actual := getBalance es1.base 1 10) "minted balance"
    else
      throw <| IO.userError "AdmissibleWith mockVerify rejected a should-be-admissible mint"
}

/-- Reward succeeds via the parameterized happy path.  Actor 20
    receives 25 at resource 1.  Post-state balance is 75. -/
def rewardHappyPath : TestCase := {
  name := "reward admissible via mockVerify, post-state correct"
  body := do
    let st := mkSignedAction (.reward 1 20 25) 10 es0
    if h : AdmissibleWith mockVerify policy testDeploymentId es0 st then
      let es1 := apply_admissible_with mockVerify policy testDeploymentId es0 st h
      assertEq (expected := 75) (actual := getBalance es1.base 1 20) "rewarded balance"
    else
      throw <| IO.userError "AdmissibleWith mockVerify rejected a should-be-admissible reward"
}

/-- Cross-actor isolation: a transfer by actor 10 advances actor
    10's nonce but leaves actor 20's nonce unchanged. -/
def crossActorNonceIsolation : TestCase := {
  name := "cross-actor nonce isolation under happy-path admissibility"
  body := do
    let st := mkSignedAction (.transfer 1 10 20 30) 10 es0
    if h : AdmissibleWith mockVerify policy testDeploymentId es0 st then
      let es1 := apply_admissible_with mockVerify policy testDeploymentId es0 st h
      assertEq (expected := 1) (actual := expectsNonce es1 10) "actor 10 nonce"
      assertEq (expected := 0) (actual := expectsNonce es1 20) "actor 20 nonce"
    else
      throw <| IO.userError "happy-path admissibility unexpectedly failed"
}

/-- Multi-step chain: actor 10 transfers, then actor 10 mints.
    The second action uses the post-first-action state, including
    the advanced nonce. -/
def twoStepChain : TestCase := {
  name := "two-step chain by same actor under happy-path admissibility"
  body := do
    let st1 := mkSignedAction (.transfer 1 10 20 30) 10 es0
    if h1 : AdmissibleWith mockVerify policy testDeploymentId es0 st1 then
      let es1 := apply_admissible_with mockVerify policy testDeploymentId es0 st1 h1
      assertEq (expected := 70) (actual := getBalance es1.base 1 10) "step 1: sender bal"
      let st2 := mkSignedAction (.mint 1 10 50) 10 es1
      if h2 : AdmissibleWith mockVerify policy testDeploymentId es1 st2 then
        let es2 := apply_admissible_with mockVerify policy testDeploymentId es1 st2 h2
        assertEq (expected := 120) (actual := getBalance es2.base 1 10) "step 2: post-mint bal"
        assertEq (expected := 2) (actual := expectsNonce es2 10) "actor 10 nonce after 2 steps"
      else
        throw <| IO.userError "step 2 admissibility unexpectedly failed"
    else
      throw <| IO.userError "step 1 admissibility unexpectedly failed"
}

/-- Replay protection at the value level: after applying an action,
    re-applying the *same* SignedAction is no longer admissible
    (the nonce no longer matches). -/
def replayProtection : TestCase := {
  name := "replay protection: same SignedAction inadmissible after apply"
  body := do
    let st := mkSignedAction (.transfer 1 10 20 30) 10 es0
    if h : AdmissibleWith mockVerify policy testDeploymentId es0 st then
      let es1 := apply_admissible_with mockVerify policy testDeploymentId es0 st h
      -- Try to apply the same SignedAction again.  Should be inadmissible.
      if AdmissibleWith mockVerify policy testDeploymentId es1 st then
        throw <| IO.userError "replay was accepted (should have been rejected)"
      else
        pure ()
    else
      throw <| IO.userError "initial application unexpectedly inadmissible"
}

/-- The runtime's `processSignedActionWith` happy path: the function
    returns `.ok` (not `.error .notAdmissible`) and writes a log
    entry to a tempfile. -/
def processSignedActionWithHappyPath : TestCase := {
  name := "processSignedActionWith returns .ok on admissible chain"
  body := do
    let tmp := s!"/tmp/knomosis-audit3-loophappy-{(← IO.monoNanosNow)}.log"
    let rs0 : RuntimeState :=
      { CommittedState.of es0 with
        policy       := policy
      , prevHash     := zeroHash
      , logIndex     := 0
      , logPath      := System.FilePath.mk tmp
      , deploymentId := testDeploymentId }
    let st := mkSignedAction (.transfer 1 10 20 30) 10 es0
    let result ← processSignedActionWith mockVerify testDeploymentId rs0 st
    match result with
    | .ok pr =>
      -- Post-state has the right balance.
      assertEq (expected := 70) (actual := getBalance pr.state.state.base 1 10)
        "post-process sender balance"
      -- Log index advanced.
      assertEq (expected := 1) (actual := pr.state.logIndex) "logIndex advanced"
    | .error e =>
      throw <| IO.userError s!"processSignedActionWith should have succeeded; got: {repr e}"
    -- Cleanup.
    IO.FS.removeFile tmp
}

/-! ## GP.3.2 — Budget-bounded admission gate (production path)

These tests pin the value-level behaviour of `processSignedActionWith`
under the GP.3.2 budget gate: with a low free-tier and the same actor
submitting back-to-back actions, the gate must fire on budget
exhaustion (NOT on the upstream admissibility check). -/

/-- Genesis-default `ExtendedState` (`.bounded 0 1 0`) rejects EVERY
    signed action at the budget gate because freeTier=0 and
    `EpochBudgetState.consume` floors balance at freeTier on
    `lastSeenEpoch < currentEpoch` (false when both are 0).

    This pins the "deny-by-default" safety posture introduced by
    Workstream-GP: a deployment that bootstraps with
    `ExtendedState.empty` (or omits `budgetPolicy` from a struct
    literal) admits nothing until budget state is explicitly
    configured.  Future code that "relaxes" the genesis default to
    something more permissive must update this test in lockstep —
    the test name + assertion make the security cost of any such
    change visible. -/
def genesisDefaultDeniesAdmission : TestCase := {
  name := "GP.3.2: ExtendedState.empty (.bounded 0 1 0 0) denies all admission via budget gate"
  body := do
    -- Register actor 10 + fund a balance so admissibility passes at
    -- every conjunct EXCEPT the budget gate.
    let base0 : State := setBalance emptyState 1 10 100
    let registry := KeyRegistry.empty.register 10 (mockPubKey 10)
    let esGenesisDefault : ExtendedState :=
      -- Deliberately OMIT budgetPolicy / epochBudgets to test that
      -- the defaults bite.
      { base := base0, nonces := NonceState.empty, registry := registry }
    -- Confirm the default policy literally.
    assertEq (BudgetPolicy.bounded 0 1 0 0) esGenesisDefault.budgetPolicy
      "ExtendedState default budgetPolicy must be .bounded 0 1 0"
    -- Try to submit a valid (mock-signed, admissible-at-kernel)
    -- action.  The budget gate must reject.
    let tmp := s!"/tmp/knomosis-gp32-genesisdeny-{(← IO.monoNanosNow)}.log"
    let rs0 : RuntimeState :=
      { CommittedState.of esGenesisDefault with
        policy       := policy
      , prevHash     := zeroHash
      , logIndex     := 0
      , logPath      := System.FilePath.mk tmp
      , deploymentId := testDeploymentId }
    let st := mkSignedAction (.transfer 1 10 20 5) 10 esGenesisDefault
    match (← processSignedActionWith mockVerify testDeploymentId rs0 st) with
    | .ok _ =>
      throw <| IO.userError "BUG: genesis default admitted an action (budget gate not firing?)"
    | .error .budgetRejected =>
      -- Expected: the budget gate fires (NOT base admissibility).
      -- Verify the log file was NOT written.
      if (← System.FilePath.mk tmp |>.pathExists) then
        IO.FS.removeFile tmp
        throw <| IO.userError "BUG: log was written despite rejection"
    | .error .notAdmissible =>
      throw <| IO.userError
        "BUG: genesis-default rejection was .notAdmissible (expected .budgetRejected)"
}

/-- A `RuntimeState` with the production deploymentId + a budget
    policy that grants exactly ONE budget unit per actor per epoch.
    Used by the GP.3.2 budget-exhaustion tests below. -/
def es0_oneShot : ExtendedState :=
  { es0 with budgetPolicy := .bounded 1 1 1 0 }

/-- The first admissible action under `.bounded 1 1 1 0` succeeds:
    the actor's normalised budget is `max 0 1 = 1`, consume 1 → 0,
    action applies. -/
def budgetGateFirstActionSucceeds : TestCase := {
  name := "GP.3.2: first action under .bounded 1 1 1 0 succeeds via processSignedActionWith"
  body := do
    let tmp := s!"/tmp/knomosis-gp32-firstsuccess-{(← IO.monoNanosNow)}.log"
    let rs0 : RuntimeState :=
      { CommittedState.of es0_oneShot with
        policy       := policy
      , prevHash     := zeroHash
      , logIndex     := 0
      , logPath      := System.FilePath.mk tmp
      , deploymentId := testDeploymentId }
    let st := mkSignedAction (.transfer 1 10 20 30) 10 es0_oneShot
    match (← processSignedActionWith mockVerify testDeploymentId rs0 st) with
    | .ok pr =>
      assertEq (expected := 70) (actual := getBalance pr.state.state.base 1 10)
        "first action applied (sender debited)"
      assertEq (expected := 1) (actual := pr.state.logIndex) "logIndex advanced"
    | .error e =>
      throw <| IO.userError s!"first action under bounded budget unexpectedly rejected: {repr e}"
    IO.FS.removeFile tmp
}

/-- After the first action exhausts the per-epoch budget, the same
    signer's second action is rejected by the budget gate, even
    though signature + nonce would be valid. -/
def budgetGateExhaustionRejects : TestCase := {
  name := "GP.3.2: second action under .bounded 1 1 1 0 rejected by budget gate"
  body := do
    let tmp := s!"/tmp/knomosis-gp32-exhausted-{(← IO.monoNanosNow)}.log"
    let rs0 : RuntimeState :=
      { CommittedState.of es0_oneShot with
        policy       := policy
      , prevHash     := zeroHash
      , logIndex     := 0
      , logPath      := System.FilePath.mk tmp
      , deploymentId := testDeploymentId }
    let st1 := mkSignedAction (.transfer 1 10 20 5) 10 es0_oneShot
    match (← processSignedActionWith mockVerify testDeploymentId rs0 st1) with
    | .ok pr =>
      -- Now actor 10's budget is exhausted (was 1, consumed 1 = 0).
      -- A second SIGNED action with the freshly-advanced nonce should
      -- be rejected by the budget gate.
      let st2 := mkSignedAction (.transfer 1 10 20 5) 10 pr.state.state
      match (← processSignedActionWith mockVerify testDeploymentId pr.state st2) with
      | .ok _ =>
        throw <| IO.userError "BUG: second action accepted despite exhausted budget"
      | .error .budgetRejected =>
        -- Expected: budget gate fires.  Verify post-rejection state
        -- is unchanged from the first action's outcome.
        assertEq (expected := 1) (actual := pr.state.logIndex)
          "logIndex unchanged by rejected second action"
      | .error .notAdmissible =>
        throw <| IO.userError
          "BUG: budget-exhaustion rejection was .notAdmissible (expected .budgetRejected)"
    | .error e =>
      throw <| IO.userError s!"first action setup failed: {repr e}"
    IO.FS.removeFile tmp
}

/-- The budget gate is signer-keyed: even when actor 10's budget is
    exhausted, actor 20 retains their full per-epoch budget and can
    still admit an action.  This is the cross-actor-isolation
    property of the budget gate. -/
def budgetGateOtherActorUnaffected : TestCase := {
  name := "GP.3.2: budget exhaustion is signer-keyed (other actor unaffected)"
  body := do
    let tmp := s!"/tmp/knomosis-gp32-isolation-{(← IO.monoNanosNow)}.log"
    let rs0 : RuntimeState :=
      { CommittedState.of es0_oneShot with
        policy       := policy
      , prevHash     := zeroHash
      , logIndex     := 0
      , logPath      := System.FilePath.mk tmp
      , deploymentId := testDeploymentId }
    -- Actor 10 exhausts their budget.
    let st1 := mkSignedAction (.transfer 1 10 20 5) 10 es0_oneShot
    match (← processSignedActionWith mockVerify testDeploymentId rs0 st1) with
    | .ok pr1 =>
      -- Actor 20's budget is fresh (max 0 1 = 1 after normalise).
      let st2 := mkSignedAction (.transfer 1 20 10 3) 20 pr1.state.state
      match (← processSignedActionWith mockVerify testDeploymentId pr1.state st2) with
      | .ok pr2 =>
        assertEq (expected := 2) (actual := pr2.state.logIndex) "logIndex advanced twice"
      | .error e =>
        throw <| IO.userError s!"actor 20's first action unexpectedly rejected: {repr e}"
    | .error e =>
      throw <| IO.userError s!"actor 10's setup action failed: {repr e}"
    IO.FS.removeFile tmp
}

/-! ## GP.6.2 epoch advancement (OQ-GP-4) -/

/-- `BudgetPolicy.advanceEpoch` increments the epoch by one exactly
    when `logIndex` crosses a positive multiple of the policy's
    `epochLength`; `epochLength = 0` is the identity. -/
def advanceEpochFormula : TestCase := {
  name := "GP.6.2: BudgetPolicy.advanceEpoch increments at epoch boundaries"
  body := do
    for idx in [0, 100] do
      assertEq (BudgetPolicy.bounded 5 1 7 0) (BudgetPolicy.advanceEpoch (.bounded 5 1 7 0) idx)
        s!"epochLength 0 is the identity (idx {idx})"
    for (idx, epoch) in [(0, 7), (1, 7), (2, 7), (3, 8), (4, 7), (6, 8)] do
      assertEq (BudgetPolicy.bounded 5 1 epoch 3)
        (BudgetPolicy.advanceEpoch (.bounded 5 1 7 3) idx) s!"epochLength 3, idx {idx}"
}

/-- `es0_oneShot` with one-entry epochs. -/
def es0_ticking : ExtendedState :=
  { es0 with budgetPolicy := .bounded 1 1 1 1 }

/-- End-to-end epoch advancement: with one-entry epochs every admitted
    action lands in a fresh epoch, so the per-epoch free tier is lazily
    replenished and a SINGLE actor can act repeatedly — whereas
    `budgetGateExhaustionRejects` (epoch length 0) shows the second
    action rejected.

    Each state is `stepFunction` of the one before, which is what the
    dispute game adjudicates (`runtimeStep_ok_eq`; the second and third
    entries cross a boundary).  The entry list replays to the same
    final state, and fails from a genesis whose policy commits to
    another epoch length. -/
def epochAdvanceReplenishesAndReplays : TestCase := {
  name := "GP.6.2: epoch advancement replenishes free tier + replays deterministically"
  body := do
    let tmp := s!"/tmp/knomosis-gp62-epoch-{(← IO.monoNanosNow)}.log"
    let mut rs : RuntimeState :=
      { CommittedState.of es0_ticking with
        policy       := policy
      , prevHash     := zeroHash
      , logIndex     := 0
      , logPath      := System.FilePath.mk tmp
      , deploymentId := testDeploymentId }
    let mut entries : List LogEntry := []
    for i in [0, 1, 2] do
      let st := mkSignedAction (.transfer 1 10 20 1) 10 rs.state
      match (← processSignedActionWith mockVerify testDeploymentId rs st) with
      | .error e => throw <| IO.userError s!"action {i} rejected: {repr e}"
      | .ok pr =>
        assertEq (hashEncodable (FaultProof.stepFunction rs.state st i)).toList
          (hashEncodable pr.state.state).toList s!"entry {i} is stepFunction of the state before"
        assertEq (BudgetPolicy.bounded 1 1 (1 + i) 1) pr.state.state.budgetPolicy
          s!"entry {i} ran in epoch {1 + i}"
        rs := pr.state
        entries := entries ++ [pr.entry]
    match replayWith mockVerify testDeploymentId policy es0_ticking entries with
    | .error e => throw <| IO.userError s!"replay failed: {repr e}"
    | .ok st =>
      assertEq (hashEncodable rs.state).toList (hashEncodable st.state).toList
        "replay reproduces the runtime final state"
    match replayWith mockVerify testDeploymentId policy es0_oneShot entries with
    | .ok _ =>
      throw <| IO.userError "BUG: a genesis with another epoch length replayed the log"
    | .error _ => pure ()
    IO.FS.removeFile tmp
}

/-! ## GP.9.1 — Refund-on-exit through the production runtime entry

These pin the `RuntimeState.refundRate` threading (`Loop.lean`,
`processSignedActionWith` → `apply_bridge_admissible_with_budget …
rs.refundRate`): the runtime admits a signed `claimBudgetRefund` ONLY
when it carries the deployment's calibrated rate, pays the claimant from
the pool, retires the budget, and writes the log entry — the
binary-level "click-to-withdraw" end-to-end.  The second case pins the
fail-safe: omitting the rate (the default `fun _ => 0`) makes the
runtime reject the very same refund. -/

/-- The refund claimant (a regular user actor). -/
def refundClaimant : ActorId := 10

/-- Pre-state for the refund tests: the gas pool (`Bridge.gasPoolActor`)
    holds 5000 at the ETH-leg resource 0, the claimant holds 100 there
    and carries 100 purchased budget units, registered with a mock
    pubkey, under a `bounded 10 1 0` policy (so `refundableBudget = 100 −
    (1 + 10) = 89`). -/
def esRefund : ExtendedState :=
  { base := setBalance (setBalance emptyState 0 Bridge.gasPoolActor 5000) 0 refundClaimant 100
  , nonces := NonceState.empty
  , registry := KeyRegistry.empty.register refundClaimant (mockPubKey refundClaimant.toNat)
  , epochBudgets := EpochBudgetState.empty.topUp refundClaimant 0 0 100
  , budgetPolicy := .bounded 10 1 0 0 }

/-- The deployment's active ETH-leg refund rate (5 wei / budget unit;
    refunds disabled at every other resource). -/
def refundRateActive : BudgetPricing :=
  { refundRateEth := 5, mintPriceEth := 5, refundCapEth := 1000000 }

/-- GP.9.1: a signed `claimBudgetRefund` is admitted through the runtime
    entry when `RuntimeState.refundRate` carries the active rate; the
    claimant is paid `89 × 5` from the pool and the budget is retired to
    the free tier. -/
def refundThroughRuntimeAdmitted : TestCase := {
  name := "GP.9.1: processSignedActionWith admits a refund under the active rate (click-to-withdraw)"
  body := do
    let tmp := s!"/tmp/knomosis-gp91-refund-{(← IO.monoNanosNow)}.log"
    let rs0 : RuntimeState :=
      { CommittedState.of esRefund with
        policy := policy, prevHash := zeroHash, logIndex := 0
      , logPath := System.FilePath.mk tmp, deploymentId := testDeploymentId
      , pricing := refundRateActive }
    let st := mkSignedAction (.claimBudgetRefund 0 89 5 Bridge.gasPoolActor) refundClaimant esRefund
    let result ← processSignedActionWith mockVerify testDeploymentId rs0 st
    match result with
    | .ok pr =>
      assertEq (expected := 545) (actual := getBalance pr.state.state.base 0 refundClaimant)
        "claimant paid 89 × 5 (100 → 545)"
      assertEq (expected := 4555) (actual := getBalance pr.state.state.base 0 Bridge.gasPoolActor)
        "pool debited 89 × 5 (5000 → 4555)"
      assertEq (expected := 10)
        (actual := pr.state.state.epochBudgets.currentBudget refundClaimant 0 10)
        "budget retired to the free tier (anti-drain)"
      assertEq (expected := 1) (actual := pr.state.logIndex) "logIndex advanced"
      -- The rate is preserved into the next runtime state, so a
      -- multi-step refund chain stays enabled.
      assert (decide (pr.state.pricing.refundRate 0 = 5)) "refundRate preserved into rs'"
    | .error e =>
      throw <| IO.userError s!"refund should be admitted under the active rate; got: {repr e}"
    IO.FS.removeFile tmp
}

/-- GP.9.1: the SAME signed refund is REJECTED through the runtime entry
    when `RuntimeState.refundRate` is the disabled default — base
    admissible, but the budget gate refuses (the rate pin fails), so the
    runtime returns `.budgetRejected` and writes no log entry. -/
def refundThroughRuntimeRejectedByDefault : TestCase := {
  name := "GP.9.1: processSignedActionWith rejects the refund under the disabled default rate"
  body := do
    let tmp := s!"/tmp/knomosis-gp91-refund-off-{(← IO.monoNanosNow)}.log"
    -- rs0 OMITS refundRate ⇒ defaults to `fun _ => 0` (refunds disabled).
    let rs0 : RuntimeState :=
      { CommittedState.of esRefund with
        policy := policy, prevHash := zeroHash, logIndex := 0
      , logPath := System.FilePath.mk tmp, deploymentId := testDeploymentId }
    let st := mkSignedAction (.claimBudgetRefund 0 89 5 Bridge.gasPoolActor) refundClaimant esRefund
    match (← processSignedActionWith mockVerify testDeploymentId rs0 st) with
    | .ok _ => throw <| IO.userError "refund must be rejected when the runtime rate is disabled"
    | .error .budgetRejected => pure ()
    | .error e => throw <| IO.userError s!"expected budgetRejected; got: {repr e}"
    if ← (System.FilePath.mk tmp).pathExists then IO.FS.removeFile tmp
}

/-! ## Term-level API stability -/

/-- Term-level: `processSignedActionWith` is callable. -/
def processSignedActionWithAPI : TestCase := {
  name := "processSignedActionWith API stability"
  body := do
    let _proof :
      ∀ (_verify : PublicKey → ByteArray → Signature → Bool)
        (_d : ByteArray) (_rs : RuntimeState) (_st : SignedAction),
        IO (Except ProcessError ProcessResult) :=
      processSignedActionWith
    pure ()
}

/-- All tests in the LoopHappyPath suite. -/
def tests : List TestCase :=
  [ transferHappyPath
  , mintHappyPath
  , rewardHappyPath
  , crossActorNonceIsolation
  , twoStepChain
  , replayProtection
  , processSignedActionWithHappyPath
  , processSignedActionWithAPI
  -- GP.3.2 budget gate (production path):
  , budgetGateFirstActionSucceeds
  , budgetGateExhaustionRejects
  , budgetGateOtherActorUnaffected
  , genesisDefaultDeniesAdmission
  -- GP.6.2 epoch advancement (OQ-GP-4):
  , advanceEpochFormula
  , epochAdvanceReplenishesAndReplays
  -- GP.9.1 refund-on-exit (click-to-withdraw through the runtime):
  , refundThroughRuntimeAdmitted
  , refundThroughRuntimeRejectedByDefault
  ]

end LoopHappyPath
end LegalKernel.Test.Runtime
