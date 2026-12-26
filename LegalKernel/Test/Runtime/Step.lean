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
  `LoopHappyPath`.
* The exported roots and the steps' bundles are the runtime's own at
  every log index (RX.4).
* A rejected submission is skipped without consuming a log index.
* The rejection kinds are distinguished, and a signer's limits hold to the
  unit and to the turn.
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
def cfg : RuntimeConfig :=
  { verify := mockVerify, policy := policy, deploymentId := testDeploymentId }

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

/-- The fixture runs: (genesis, actions).  Each action is
    built against the state it is submitted at, so its nonce is
    fresh; the third run resubmits a stale action, which is rejected. -/
def fixtures : List (String × ExtendedState × List (ExtendedState → SignedAction)) :=
  [ ("transfer chain", es0,
      [ fun es => mkSignedAction (.transfer 1 10 20 5) 10 es
      , fun es => mkSignedAction (.transfer 1 20 10 3) 20 es
      , fun es => mkSignedAction (.transfer 1 10 20 1) 10 es ])
  , ("budget exhaustion and a stale resubmission", es0_oneShot,
      [ fun es => mkSignedAction (.transfer 1 10 20 1) 10 es
      , fun es => mkSignedAction (.transfer 1 10 20 1) 10 es
      , fun es => mkSignedAction (.transfer 1 20 10 1) 20 es
      , fun _  => mkSignedAction (.transfer 1 20 10 1) 20 es0_oneShot ])
  , ("withdrawals", es0,
      [ fun es => mkSignedAction (.withdraw 1 10 5 ⟨0xAB, by decide⟩ 2) 10 es
      , fun es => mkSignedAction (.withdraw 1 20 1 ⟨0xCD, by decide⟩ 2) 20 es ])
  ]

/-- On every fixture the IO loop, `runtimeReplay` over the submissions,
    and `replayWith` over the written log agree on the final state. -/
def loopFoldReplayAgree : TestCase := {
  name := "RX.1/RX.2: IO loop, runtimeReplay and replayWith agree on every fixture"
  body := do
    for (label, genesis, mks) in fixtures do
      let tmp := s!"/tmp/knomosis-rx-step-{(← IO.monoNanosNow)}.log"
      let rs0 : RuntimeState :=
        { CommittedState.of genesis with
          policy := policy, rates := onePerSlot, prevHash := zeroHash, logIndex := 0, next := 0
        , logPath := System.FilePath.mk tmp, deploymentId := testDeploymentId }
      let (rs, sent) ← runLoop rs0 mks
      let folded := runtimeFold cfg ⟨0, genesis⟩ (sent.zipIdx.map fun (st, k) => (k, priced st))
      assertEq (hashEncodable rs.state).toList (hashEncodable folded.state).toList
        s!"{label}: runtimeReplay = IO loop"
      let .ok (entries, _, err?) ← readAllEntries (System.FilePath.mk tmp)
        | throw <| IO.userError s!"{label}: the log is refused"
      assertThat err?.isNone s!"{label}: the log decodes cleanly"
      assertEq rs.logIndex entries.length s!"{label}: one log entry per acceptance"
      match replayWith mockVerify testDeploymentId policy genesis entries with
      | .error e => throw <| IO.userError s!"{label}: replayWith failed: {repr e}"
      | .ok st =>
        assertEq (hashEncodable rs.state).toList (hashEncodable st.state).toList
          s!"{label}: replayWith = IO loop"
      if (← (System.FilePath.mk tmp).pathExists) then IO.FS.removeFile tmp
}

/-- RX.4: what the exporters publish for a log is what the runtime
    committed to.  At every log index of every fixture, the replayed
    prefix (`Main.lean`'s `withReplayedPrefix`) has the runtime state's
    root, which is `canonicalCommitAt`; and the step's bundle built
    from it names the next runtime root and verifies against this one. -/
def exportsMatchRuntime : TestCase := {
  name := "RX.4: exported roots and bundles are the runtime's, at every log index"
  body := do
    for (label, genesis, mks) in fixtures do
      let mut rs : RuntimeState :=
        { CommittedState.of genesis with
          policy := policy, rates := onePerSlot, prevHash := zeroHash, logIndex := 0, next := 0
        , logPath := System.FilePath.mk "/dev/null", deploymentId := testDeploymentId }
      let mut log : List LogEntry := []
      let mut roots : List FaultProof.StateCommit := [FaultProof.commitExtendedState genesis]
      for mk in mks do
        match runtimeStep cfg rs.state rs.next (priced (mk rs.state)) with
        | .error _ => pure ()
        | .ok es' =>
          let next := rs.toCommittedState.advance es' (priced (mk rs.state))
          let entry : LogEntry :=
            { prevHash := rs.prevHash, position := rs.next, action := priced (mk rs.state)
            , postStateHash := next.root }
          rs := rs.advance next entry
          log := log ++ [entry]
          roots := roots ++ [FaultProof.commitExtendedState es']
      for (root, idx) in roots.zipIdx do
        let .ok preState := replayWith mockVerify testDeploymentId policy genesis (log.take idx)
          | throw <| IO.userError s!"{label}: the prefix {idx} does not replay"
        assertEq root.toList (FaultProof.commitExtendedState preState.state).toList
          s!"{label}: exported root {idx} = runtime root"
        match log[idx]?, roots[idx + 1]? with
        | some entry, some post =>
          assertEq post.toList entry.postStateHash.toList
            s!"{label}: entry {idx} records the published root of its post-state"
          let forged := log.set idx { entry with postStateHash := zeroHash }
          match replayWith mockVerify testDeploymentId policy genesis forged with
          | .error (.postHashMismatch i) => assertEq idx i s!"{label}: refused at the forged entry"
          | _ => throw <| IO.userError s!"{label}: a forged root at entry {idx} was not refused"
          assertEq (some post.toList)
            ((FaultProof.verifierPostRootMulti root entry.action idx
                (FaultProof.stepMultiBundle preState.state entry.action)).map (·.toList))
            s!"{label}: bundle {idx} verifies against the exported pre-root"
        | _, _ => pure ()
}

/-- The third fixture has rejections: the accepted count is strictly
    below the submission count, so skipping (not stopping) matters. -/
def rejectionsAreSkipped : TestCase := {
  name := "RX.2: a rejected submission is skipped"
  body := do
    let st1 := mkSignedAction (.transfer 1 10 20 1) 10 es0_oneShot |> priced
    -- Actor 10 holds one unit, so its second action is budget-rejected; actor 20's is then accepted.
    match runtimeStep cfg es0_oneShot 0 st1 with
    | .error e => throw <| IO.userError s!"first action rejected: {repr e}"
    | .ok es1 =>
      let st2 := mkSignedAction (.transfer 1 10 20 1) 10 es1 |> priced
      let st3 := mkSignedAction (.transfer 1 20 10 1) 20 es1 |> priced
      let submitted : List (Nat × LedgerAction) := [(0, st1), (1, st2), (2, st3)]
      let p := runtimeFold cfg ⟨0, es0_oneShot⟩ submitted
      assertEq 2 (runtimeFoldLogged cfg ⟨0, es0_oneShot⟩ submitted).length "two of three accepted"
      match runtimeStep cfg es1 2 st3 with
      | .error e => throw <| IO.userError s!"third action rejected: {repr e}"
      | .ok es3 =>
        assertEq (hashEncodable es3).toList (hashEncodable p.state).toList
          "the third action ran on the state after the first"
}

/-- `runtimeStep` distinguishes a budget rejection from a base
    admissibility failure. -/
def rejectionKinds : TestCase := {
  name := "RX.1: runtimeStep classifies budget and admissibility rejections"
  body := do
    -- Admissible, but the signer holds no budget.
    let esDeny : ExtendedState := { es0 with budgets := BudgetState.empty }
    let st := mkSignedAction (.transfer 1 10 20 1) 10 esDeny
    match runtimeStep cfg esDeny 0 (priced st) with
    | .error .budgetRejected => pure ()
    | .error e => throw <| IO.userError s!"expected budgetRejected, got {repr e}"
    | .ok _ => throw <| IO.userError "BUG: an unpaid action was admitted"
    -- A wrong nonce fails base admissibility.
    let stale : SignedAction := { st with nonce := st.nonce + 7 }
    match runtimeStep cfg es0 0 stale with
    | .error .notAdmissible => pure ()
    | .error e => throw <| IO.userError s!"expected notAdmissible, got {repr e}"
    | .ok _ => throw <| IO.userError "BUG: a wrong nonce was admitted"
}

/-- A signer's limits hold exactly: the action runs at its limits and not
    one unit or one turn past them.  Its nonce stays free, so the same action
    under other limits runs then; and a relay-only one runs
    in a relayed batch and in no posting. -/
def signedLimits : TestCase := {
  name := "a signer's limits hold to the unit and to the turn"
  body := do
    let at_ (limits : Limits) := mkSignedAction (.transfer 1 10 20 1) 10 es0 limits
    let charge := UInt64.ofNat (priced (at_ {})).terms.charge
    let limits : Limits := { maxCharge := charge, lastTurn := 2 }
    let lastSlot := 3 * Governance.slotsPerTurn - 1
    let refused (label : String) (limits : Limits) (idx : Nat) : IO Unit :=
      match runtimeStep cfg es0 idx (priced (at_ limits)) with
      | .error e => assertEq (repr ProcessError.pastLimits).pretty (repr e).pretty label
      | .ok _ => throw <| IO.userError s!"{label}: it ran"
    refused "one unit too dear" { limits with maxCharge := charge - 1 } lastSlot
    refused "one turn too late" limits (lastSlot + 1)
    refused "relay only" { limits with relayOnly := true } lastSlot
    let submitted := [(lastSlot, { limits with maxCharge := charge - 1 }), (lastSlot, limits)]
      |>.map fun (idx, l) => (idx, priced (at_ l))
    assertEq 1 (runtimeFoldLogged cfg ⟨0, es0⟩ submitted).length "signed again, it runs"
    let relayed := (at_ { limits with relayOnly := true }).toLedger
      { (priced (at_ {})).terms with relayed := true }
    assertThat (runtimeStep cfg es0 lastSlot relayed).isOk "relayed"
}

/-- AD.5: a fault-proof-only deployment refuses a bulk action at
    admission, and only the accepted submissions are logged. -/
def faultProofOnlyExcludesBulk : TestCase := {
  name := "AD.5: a fault-proof-only policy refuses bulk actions; the log holds only accepted ones"
  body := do
    let bulk := mkSignedAction (.distributeOthers 1 10 1) 10 es0
    let xfer := mkSignedAction (.transfer 1 10 20 1) 10 es0
    let fpCfg : RuntimeConfig := { cfg with policy := { policy with faultProofOnly := true } }
    -- Negative control: without the flag the bulk action is admitted.
    match runtimeStep cfg es0 0 bulk with
    | .ok _ => pure ()
    | .error e => throw <| IO.userError s!"control: bulk action rejected: {repr e}"
    match runtimeStep fpCfg es0 0 bulk with
    | .error .notAdmissible => pure ()
    | .error e => throw <| IO.userError s!"expected notAdmissible, got {repr e}"
    | .ok _ => throw <| IO.userError "BUG: a fault-proof-only policy admitted distributeOthers"
    -- The bulk submission is skipped; the transfer (same nonce) is logged.
    let submitted : List (Nat × LedgerAction) := [(0, bulk), (1, xfer)]
    let logged := runtimeFoldLogged fpCfg ⟨0, es0⟩ submitted
    assertEq 1 logged.length "one submission logged"
    assertThat (logged.all (fun st => FaultProof.FaultProofAdjudicable st.action))
      "every logged action is adjudicable"
    -- Without the flag the bulk action is logged, which spends the
    -- nonce, so the transfer behind it is stale and skipped.
    assertEq [6] ((runtimeFoldLogged cfg ⟨0, es0⟩ submitted).map (·.action.tag))
      "without the flag the bulk action is the logged one"
    -- The binary's table: fault-proof-only and bridge-backed.
    let binCfg : RuntimeConfig :=
      { cfg with policy := Bridge.binaryTable.toPolicy }
    match runtimeStep binCfg es0 0 bulk with
    | .error .notAdmissible => pure ()
    | _ => throw <| IO.userError "BUG: the binary's table admitted distributeOthers"
    match runtimeStep binCfg es0 0 xfer with
    | .ok _ => pure ()
    | .error e => throw <| IO.userError s!"the default table rejected a transfer: {repr e}"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "RX.1/RX.2: API stability"
  body := do
    let _ : RuntimeConfig → ExtendedState → Nat → LedgerAction →
        Except ProcessError ExtendedState := @runtimeStep
    let _ : RuntimeConfig → ReplayPoint → List (Nat × LedgerAction) → ReplayPoint := @runtimeFold
    let _ : RuntimeConfig → ExtendedState → List (Nat × LedgerAction) → ExtendedState :=
      @runtimeReplay
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : LedgerAction),
        runtimeStep cfg es idx st = .ok es' ↔
          ∃ h : Bridge.BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId
                  es st,
            Bridge.apply_bridge_admissible_with_budget cfg.verify cfg.policy
              cfg.deploymentId es st idx h =
              some es' := @runtimeStep_ok_iff
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (l₁ l₂ : List (Nat × LedgerAction)),
        runtimeFold cfg p (l₁ ++ l₂) = runtimeFold cfg (runtimeFold cfg p l₁) l₂ :=
      @runtimeFold_append
    let _ : ∀ (cfg : RuntimeConfig) (genesis : ExtendedState) (l₁ l₂ : List (Nat × LedgerAction)),
        runtimeReplay cfg genesis (l₁ ++ l₂) =
          (runtimeFold cfg (runtimeFold cfg ⟨0, genesis⟩ l₁) l₂).state :=
      @runtimeReplay_append
    let _ : ∀ (cfg : RuntimeConfig) (genesis : ExtendedState) (log : List (Nat × LedgerAction))
        (pos : Nat) (st : LedgerAction) (es' : ExtendedState),
        (runtimeFold cfg ⟨0, genesis⟩ log).idx ≤ pos →
        runtimeStep cfg (runtimeReplay cfg genesis log) pos st = .ok es' →
        runtimeReplay cfg genesis (log ++ [(pos, st)]) = es' := @runtimeReplay_snoc_ok
    let _ : RuntimeConfig → ReplayPoint → List (Nat × LedgerAction) → List LedgerAction :=
      @runtimeFoldLogged
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (l : List (Nat × LedgerAction)),
        p.idx + (runtimeFoldLogged cfg p l).length ≤ (runtimeFold cfg p l).idx :=
      @runtimeFold_idx_ge
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (l : List (Nat × LedgerAction))
        (st : LedgerAction), st ∈ runtimeFoldLogged cfg p l →
        ∃ (es : ExtendedState) (idx : Nat) (es' : ExtendedState),
          runtimeStep cfg es idx st = .ok es' := @runtimeFoldLogged_accepted
    let _ : ∀ (cfg : RuntimeConfig) (genesis : ExtendedState) (cs' : CommittedState)
        (entries : List LogEntry),
        replayWith cfg.verify cfg.deploymentId cfg.policy genesis entries =
          .ok cs' →
        runtimeReplay cfg genesis (entries.map LogEntry.placed) = cs'.state :=
      @replayWith_ok_eq_runtimeReplay
    let _ : ∀ (cfg : RuntimeConfig) (genesis : ExtendedState) (cs' : CommittedState)
        (entries : List LogEntry),
        replayWith cfg.verify cfg.deploymentId cfg.policy genesis entries =
          .ok cs' →
        (∀ l₁ e l₂, entries = l₁ ++ e :: l₂ →
          StepKeysDistinct (runtimeReplay cfg genesis (l₁.map LogEntry.placed))
            e.action) →
        cs'.root = FaultProof.commitExtendedState cs'.state ∧
          ∀ l₁ e l₂, entries = l₁ ++ e :: l₂ →
            e.postStateHash = FaultProof.commitExtendedState
              (runtimeReplay cfg genesis ((l₁ ++ [e]).map LogEntry.placed)) :=
      @replayWith_ok_postStateHash
    pure ()
}

/-- All tests in this suite. -/
def tests : List TestCase :=
  [ loopFoldReplayAgree, exportsMatchRuntime, rejectionsAreSkipped, rejectionKinds, signedLimits, faultProofOnlyExcludesBulk,
    apiPins ]

end StepTests
end LegalKernel.Test.Runtime
