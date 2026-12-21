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
import LegalKernel.Test.Runtime.LoopHappyPath

/-!
# Tests for `LegalKernel.Runtime.Step` (remediation plan RX.1, RX.2)

* The IO loop (`processSignedActionWith`), the pure step
  (`runtimeStep`), the fold (`runtimeReplay`) and the replay tool
  (`replayWith`) reach the same state on the runtime fixtures of
  `LoopHappyPath`, including across budget-epoch boundaries.
* A rejected submission is skipped without consuming a log index.
* The two rejection kinds are distinguished.
* A fault-proof-only policy refuses a bulk action the same policy
  without the flag admits, and the log the fold writes holds only the
  accepted submissions (AD.5).
* API pins with full type ascriptions.
-/

namespace LegalKernel.Test.Runtime
namespace StepTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.MockCrypto
open LegalKernel.Test.Runtime.LoopHappyPath

/-- The step configuration of the `LoopHappyPath` fixtures. -/
def cfg (epochLength : Nat) : RuntimeConfig :=
  { verify := mockVerify, policy := policy, deploymentId := testDeploymentId,
    epochLength := epochLength }

/-- Run `processSignedActionWith` over the actions `mk` builds from the
    successive states, returning the final runtime state and every
    submitted action (accepted or not). -/
def runLoop (rs0 : RuntimeState) (mks : List (ExtendedState → SignedAction)) :
    IO (RuntimeState × List SignedAction) := do
  let mut rs := rs0
  let mut sent : List SignedAction := []
  for mk in mks do
    let st := mk rs.state
    sent := sent ++ [st]
    match (← processSignedActionWith mockVerify testDeploymentId rs st) with
    | .ok pr => rs := pr.state
    | .error _ => pure ()
  return (rs, sent)

/-- The fixture runs: (genesis, epochLength, actions).  Each action is
    built against the state it is submitted at, so its nonce is
    fresh; the third run resubmits a stale action, which is rejected. -/
def fixtures : List (String × ExtendedState × Nat × List (ExtendedState → SignedAction)) :=
  [ ("transfer chain", es0, 0,
      [ fun es => mkSignedAction (.transfer 1 10 20 5) 10 es
      , fun es => mkSignedAction (.transfer 1 20 10 3) 20 es
      , fun es => mkSignedAction (.transfer 1 10 20 1) 10 es ])
  , ("epoch boundaries (epochLength 1)", es0_oneShot, 1,
      [ fun es => mkSignedAction (.transfer 1 10 20 1) 10 es
      , fun es => mkSignedAction (.transfer 1 10 20 1) 10 es
      , fun es => mkSignedAction (.transfer 1 10 20 1) 10 es ])
  , ("budget exhaustion and a stale resubmission", es0_oneShot, 0,
      [ fun es => mkSignedAction (.transfer 1 10 20 1) 10 es
      , fun es => mkSignedAction (.transfer 1 10 20 1) 10 es
      , fun es => mkSignedAction (.transfer 1 20 10 1) 20 es
      , fun _  => mkSignedAction (.transfer 1 20 10 1) 20 es0_oneShot ]) ]

/-- On every fixture the IO loop, `runtimeReplay` over the submissions,
    and `replayWith` over the written log agree on the final state, and
    the fold's index equals the number of log entries. -/
def loopFoldReplayAgree : TestCase := {
  name := "RX.1/RX.2: IO loop, runtimeReplay and replayWith agree on every fixture"
  body := do
    for (label, genesis, epochLength, mks) in fixtures do
      let tmp := s!"/tmp/knomosis-rx-step-{(← IO.monoNanosNow)}.log"
      let rs0 : RuntimeState :=
        { policy := policy, state := genesis, prevHash := zeroHash, logIndex := 0
        , logPath := System.FilePath.mk tmp, deploymentId := testDeploymentId
        , epochLength := epochLength }
      let (rs, sent) ← runLoop rs0 mks
      let folded := runtimeFold (cfg epochLength) ⟨0, genesis⟩ sent
      assertEq (hashEncodable rs.state).toList (hashEncodable folded.state).toList
        s!"{label}: runtimeReplay = IO loop"
      assertEq rs.logIndex folded.idx s!"{label}: fold index = log length"
      let (entries, _, err?) ← readAllEntries (System.FilePath.mk tmp)
      assert err?.isNone s!"{label}: the log decodes cleanly"
      assertEq rs.logIndex entries.length s!"{label}: one log entry per acceptance"
      match replayWith mockVerify testDeploymentId policy genesis entries epochLength with
      | .error e => throw <| IO.userError s!"{label}: replayWith failed: {repr e}"
      | .ok st =>
        assertEq (hashEncodable rs.state).toList (hashEncodable st).toList
          s!"{label}: replayWith = IO loop"
      if (← (System.FilePath.mk tmp).pathExists) then IO.FS.removeFile tmp
}

/-- The third fixture has rejections: the accepted count is strictly
    below the submission count, so skipping (not stopping) matters. -/
def rejectionsAreSkipped : TestCase := {
  name := "RX.2: a rejected submission is skipped without consuming an index"
  body := do
    let st1 := mkSignedAction (.transfer 1 10 20 1) 10 es0_oneShot
    -- Under `.bounded 1 1 1` with no epoch advance, the second action by
    -- actor 10 is budget-rejected; actor 20's action is then accepted
    -- at index 1, not 2.
    match runtimeStep (cfg 0) es0_oneShot 0 st1 with
    | .error e => throw <| IO.userError s!"first action rejected: {repr e}"
    | .ok es1 =>
      let st2 := mkSignedAction (.transfer 1 10 20 1) 10 es1
      let st3 := mkSignedAction (.transfer 1 20 10 1) 20 es1
      let p := runtimeFold (cfg 0) ⟨0, es0_oneShot⟩ [st1, st2, st3]
      assertEq 2 p.idx "two of three accepted"
      match runtimeStep (cfg 0) es1 1 st3 with
      | .error e => throw <| IO.userError s!"third action rejected: {repr e}"
      | .ok es3 =>
        assertEq (hashEncodable es3).toList (hashEncodable p.state).toList
          "the third action ran at index 1 on the state after the first"
}

/-- `runtimeStep` distinguishes a budget rejection from a base
    admissibility failure. -/
def rejectionKinds : TestCase := {
  name := "RX.1: runtimeStep classifies budget and admissibility rejections"
  body := do
    -- Genesis default `.bounded 0 1 0`: admissible, but no budget.
    let esDeny : ExtendedState := { es0 with budgetPolicy := .bounded 0 1 0 }
    let st := mkSignedAction (.transfer 1 10 20 1) 10 esDeny
    match runtimeStep (cfg 0) esDeny 0 st with
    | .error .budgetRejected => pure ()
    | .error e => throw <| IO.userError s!"expected budgetRejected, got {repr e}"
    | .ok _ => throw <| IO.userError "BUG: deny-all budget admitted an action"
    -- A wrong nonce fails base admissibility.
    let stale := { st with nonce := st.nonce + 7 }
    match runtimeStep (cfg 0) es0 0 stale with
    | .error .notAdmissible => pure ()
    | .error e => throw <| IO.userError s!"expected notAdmissible, got {repr e}"
    | .ok _ => throw <| IO.userError "BUG: a wrong nonce was admitted"
}

/-- AD.5: a fault-proof-only deployment refuses a bulk action at
    admission, and only the accepted submissions are logged. -/
def faultProofOnlyExcludesBulk : TestCase := {
  name := "AD.5: a fault-proof-only policy refuses bulk actions; the log holds only accepted ones"
  body := do
    let bulk := mkSignedAction (.distributeOthers 1 10 1) 10 es0
    let xfer := mkSignedAction (.transfer 1 10 20 1) 10 es0
    let fpCfg : RuntimeConfig := { cfg 0 with policy := { policy with faultProofOnly := true } }
    -- Negative control: without the flag the bulk action is admitted.
    match runtimeStep (cfg 0) es0 0 bulk with
    | .ok _ => pure ()
    | .error e => throw <| IO.userError s!"control: bulk action rejected: {repr e}"
    match runtimeStep fpCfg es0 0 bulk with
    | .error .notAdmissible => pure ()
    | .error e => throw <| IO.userError s!"expected notAdmissible, got {repr e}"
    | .ok _ => throw <| IO.userError "BUG: a fault-proof-only policy admitted distributeOthers"
    -- The bulk submission is skipped; the transfer (same nonce) is logged.
    let logged := runtimeFoldLogged fpCfg ⟨0, es0⟩ [bulk, xfer]
    assertEq 1 logged.length "one submission logged"
    assert (logged.all (fun st => FaultProof.FaultProofAdjudicable st.action))
      "every logged action is adjudicable"
    assertEq (runtimeFold fpCfg ⟨0, es0⟩ [bulk, xfer]).idx logged.length
      "the fold's index counts the logged submissions"
    -- Without the flag the bulk action is logged, which spends the
    -- nonce, so the transfer behind it is stale and skipped.
    assertEq [6] ((runtimeFoldLogged (cfg 0) ⟨0, es0⟩ [bulk, xfer]).map (·.action.tag))
      "without the flag the bulk action is the logged one"
    -- The binary's table: fault-proof-only unless opted out.
    let binCfg (allow : Bool) : RuntimeConfig :=
      { cfg 0 with policy := (Bridge.deploymentTableFor none none allow).toPolicy }
    match runtimeStep (binCfg false) es0 0 bulk with
    | .error .notAdmissible => pure ()
    | _ => throw <| IO.userError "BUG: the binary's default table admitted distributeOthers"
    match runtimeStep (binCfg true) es0 0 bulk with
    | .ok _ => pure ()
    | .error e => throw <| IO.userError s!"--allow-bulk-actions table rejected it: {repr e}"
    match runtimeStep (binCfg false) es0 0 xfer with
    | .ok _ => pure ()
    | .error e => throw <| IO.userError s!"the default table rejected a transfer: {repr e}"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "RX.1/RX.2: API stability"
  body := do
    let _ : RuntimeConfig → ExtendedState → Nat → SignedAction →
        Except ProcessError ExtendedState := @runtimeStep
    let _ : RuntimeConfig → ReplayPoint → List SignedAction → ReplayPoint := @runtimeFold
    let _ : RuntimeConfig → ExtendedState → List SignedAction → ExtendedState :=
      @runtimeReplay
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : SignedAction),
        runtimeStep cfg es idx st = .ok es' ↔
          ∃ h : Bridge.BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId
                  (cfg.effectiveState es idx) st,
            Bridge.apply_bridge_admissible_with_budget cfg.verify cfg.policy
              cfg.deploymentId (cfg.effectiveState es idx) st idx h cfg.pricing =
              some es' := @runtimeStep_ok_iff
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (l₁ l₂ : List SignedAction),
        runtimeFold cfg p (l₁ ++ l₂) = runtimeFold cfg (runtimeFold cfg p l₁) l₂ :=
      @runtimeFold_append
    let _ : ∀ (cfg : RuntimeConfig) (genesis : ExtendedState) (l₁ l₂ : List SignedAction),
        runtimeReplay cfg genesis (l₁ ++ l₂) =
          (runtimeFold cfg (runtimeFold cfg ⟨0, genesis⟩ l₁) l₂).state :=
      @runtimeReplay_append
    let _ : ∀ (cfg : RuntimeConfig) (genesis : ExtendedState) (log : List SignedAction)
        (st : SignedAction) (es' : ExtendedState),
        runtimeStep cfg (runtimeReplay cfg genesis log)
          (runtimeFold cfg ⟨0, genesis⟩ log).idx st = .ok es' →
        runtimeReplay cfg genesis (log ++ [st]) = es' := @runtimeReplay_snoc_ok
    let _ : RuntimeConfig → ReplayPoint → List SignedAction → List SignedAction :=
      @runtimeFoldLogged
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (l : List SignedAction),
        (runtimeFold cfg p l).idx = p.idx + (runtimeFoldLogged cfg p l).length :=
      @runtimeFold_idx_eq
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (l : List SignedAction)
        (st : SignedAction), st ∈ runtimeFoldLogged cfg p l →
        ∃ (es : ExtendedState) (idx : Nat) (es' : ExtendedState),
          runtimeStep cfg es idx st = .ok es' := @runtimeFoldLogged_accepted
    pure ()
}

/-- All tests in this suite. -/
def tests : List TestCase :=
  [ loopFoldReplayAgree, rejectionsAreSkipped, rejectionKinds, faultProofOnlyExcludesBulk,
    apiPins ]

end StepTests
end LegalKernel.Test.Runtime
