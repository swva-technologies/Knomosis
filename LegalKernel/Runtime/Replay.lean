-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.Replay — replay tool: genesis + log → final state.

Phase 5 WU 5.5.  Implements the replay function that an auditor or a
freshly-bootstrapped replica uses to recover the deployment's state
from a transition log.

Genesis Plan §8.7 acceptance: "the current state $s_n$ is reproducible
from $s_0$ and the log, bit-for-bit, by replay."

The replay tool is **independent** of the runtime: it reads the same
log file the runtime writes, but it does NOT call the runtime's
`apply_admissible` directly through the runtime binary — instead it
re-runs `apply_admissible` from a clean process, producing a state
that the runtime did not influence.  The acceptance test compares
the replay tool's `StateHash` against the runtime's: a mismatch is a
non-determinism bug.

**Determinism property.**  The kernel's `apply_admissible` is a pure
Lean function (no IO, no global state, no concurrency).  Replay
calls it on the same inputs in the same order, so equal logs produce
equal final states — a property of `replay`'s type, not a lemma.  This is what the
Phase-5 acceptance gate requires.

**Admissibility witness reconstruction.**  Each `LogEntry` carries
the `SignedAction` but not the `Admissible` proof — the kernel
discharged that proof at apply time, and the proof is irrelevant
once the action has been applied.  Replay reconstructs the
admissibility witness by re-running the same admissibility checks
against the current replay state.  If a log entry fails the check
during replay, the log itself is corrupt (the runtime would have
rejected it in the first place); replay returns a `ReplayError`.

This module is **not** part of the trusted computing base.  Bugs
here can produce wrong replay results (a deployment-level
diagnostic problem) but cannot violate any kernel invariant.
-/

import LegalKernel.Authority.SignedAction
import LegalKernel.Bridge.Admissible
import LegalKernel.Encoding.State
import LegalKernel.Runtime.Hash
import LegalKernel.Runtime.LogFile
import LegalKernel.Runtime.Step

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Encoding

/-! ## Replay errors

Distinguish `chainBroken` (entry's `prevHash` doesn't match
predecessor) from `notAdmissible` (action wasn't admissible at the
recovered state) from `postHashMismatch` (the recorded
`postStateHash` doesn't match the recomputed one).  All three
indicate log corruption — none can occur on a log produced by an
honest runtime — but they distinguish *which kind* of corruption,
which is useful for diagnostics. -/

/-- Errors that replay can produce. -/
inductive ReplayError where
  /-- An entry's `prevHash` did not match its predecessor's
      `LogEntry.hash`.  Indicates either a corrupt log file or a
      reordering attack. -/
  | chainBroken (atIndex : Nat)
  /-- The signed action at index `atIndex` was not admissible at the
      replayed state.  Indicates either a bug in the runtime (it
      applied an inadmissible action) or a forged log. -/
  | notAdmissible (atIndex : Nat)
  /-- The recorded `postStateHash` did not match the recomputed
      hash of the replay's intermediate state.  Indicates a
      non-deterministic computation between the runtime and the
      replay tool — i.e. a kernel bug. -/
  | postHashMismatch (atIndex : Nat)
  deriving Repr

/-! ## The replay function

`replay genesisState policy entries` re-runs each log entry against
the policy + initial state, producing the final state.  Returns an
`Except` so callers can distinguish success from per-step
diagnostics.

AR.2.4 / M-1 amendment.  The replay-tool entry points
(`replayStep` / `replayLoop` / `replay` / `replayFromSeed`)
threaded the admissibility check through the back-compat
`Admissible.decidable` alias (which fixes the deploymentId at
`ByteArray.empty`).  This is unsound for cross-deployment auditing:
a log signed under deployment `d₁` would be accepted by a replay
tool checking under any other deployment.

The `*With` family below is the resource-aware entry: each function
takes the deploymentId explicitly and routes through
`AdmissibleWith.decidable verify P d`.  The legacy non-`With`
versions remain as in-tree helpers (used by tests that operate at
the empty deploymentId), but the `knomosis-replay` audit binary
(`Replay.lean` at the repository root) uses `replayWith` and
refuses to start without an explicit `--deployment-id` flag. -/

/-- Internal step (parameterised): apply one log entry to the
    current replay state, producing the next state.  Same
    semantics as `replayStep`, with the `verify` function and
    deploymentId threaded explicitly so cross-deployment-replay
    rejection becomes a first-class property.

    RB.3 (2026-05-22, bridge-aware runtime admission gate):
    dispatches on `BridgeAdmissibleWith` (not the weaker
    `AdmissibleWith`) and applies via
    `apply_bridge_admissible_with_budget` so the bridge state
    (`bridge.consumed`, `bridge.pending`, `bridge.nextWdId`) is
    advanced atomically with the kernel state.  Replays of old
    logs that did NOT enforce the bridge conjuncts at production
    time may now reject at the admission step (e.g. duplicate
    `depositId`, re-registration of an existing actor,
    bridge-only action signed by a non-bridge actor); this is the
    intended security fix and is recorded in
    `docs/dev_history/unified_gas_pool_plan.md` §RB.  The
    `l2LogIndex` threaded into the bridge-state advance is the
    log-entry's own `idx`.

    RX.1: the state advance IS `runtimeStep`, the function the
    runtime's IO loop runs, so the replay tool and the runtime cannot
    disagree on the post-state; this function adds only the chain and
    post-hash checks around it. -/
def replayStepWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray)
    (P : AuthorityPolicy) (state : ExtendedState) (prevHash : ContentHash)
    (e : LogEntry) (idx : Nat)
    (pricing : BudgetPricing := {}) :
    Except ReplayError ExtendedState :=
  -- 1. Chain check.
  if e.prevHash.toList ≠ prevHash.toList then
    .error (.chainBroken idx)
  else
    -- 2. The runtime's own step (RX.1): epoch advance for entry `idx`,
    --    bridge-aware admission, budget gate and bridge-state advance,
    --    exactly as the producing runtime ran it.
    match runtimeStep { verify, policy := P, deploymentId := d, pricing }
            state idx e.signedAction with
    | .ok nextState =>
      -- 3. Post-state hash check.
      if (hashEncodable nextState).toList ≠ e.postStateHash.toList then
        .error (.postHashMismatch idx)
      else
        .ok nextState
    | .error _ =>
      .error (.notAdmissible idx)

/-- Internal step: apply one log entry to the current replay state,
    producing the next state.

    Verifies (in order):
      1. The entry's `prevHash` matches the predecessor hash chain.
      2. The signed action is admissible at the current state.
      3. The recomputed post-state hash matches the recorded one.

    Each check fails fast with a precise diagnostic; the next
    check only runs if the previous succeeded.  This ordering
    matters: a chain-broken entry should never reach the
    admissibility check (it might be a forgery designed to provoke
    an admissibility-side-effect). -/
def replayStep
    (P : AuthorityPolicy) (state : ExtendedState) (prevHash : ContentHash)
    (e : LogEntry) (idx : Nat) :
    Except ReplayError ExtendedState :=
  replayStepWith Verify ByteArray.empty P state prevHash e idx

/-- Internal recursive replay (parameterised). -/
def replayLoopWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray)
    (P : AuthorityPolicy)
    (pricing : BudgetPricing := {}) :
    Nat → ContentHash → ExtendedState → List LogEntry →
    Except ReplayError ExtendedState
  | _idx, _prevHash, state, []      => .ok state
  | idx,  prevHash,  state, e :: rest =>
    -- GP.9.1 / CB.6: thread `pricing` (the producer's trusted budget→gas
    -- rate) into every step so a refund-containing log admits/rejects
    -- identically on replay.
    match replayStepWith verify d P state prevHash e idx pricing with
    | .ok state'  =>
      replayLoopWith verify d P pricing (idx + 1) (LogEntry.hash e) state' rest
    | .error err  => .error err

/-- Internal recursive replay: walk through the entries in order,
    threading the running state and predecessor hash. -/
def replayLoop
    (P : AuthorityPolicy) :
    Nat → ContentHash → ExtendedState → List LogEntry →
    Except ReplayError ExtendedState :=
  replayLoopWith Verify ByteArray.empty P

/-- AR.2.4 — replay the log against the genesis state under policy
    `P` and deploymentId `d`.  Returns the final `ExtendedState`
    on success.  On error, the diagnostic carries the index where
    replay failed and the failure type.  This is the
    auditor-binary entry point: `knomosis-replay` calls it with the
    operator-supplied `--deployment-id` flag.

    The starting predecessor hash is `zeroHash`: the first log
    entry's `prevHash` field must be `zeroHash` for a fresh
    deployment.  If the deployment started from a snapshot, the
    caller passes the snapshot's seed hash via `replayFromSeedWith`. -/
def replayWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray)
    (P : AuthorityPolicy) (genesis : ExtendedState) (entries : List LogEntry)
    (pricing : BudgetPricing := {}) :
    Except ReplayError ExtendedState :=
  replayLoopWith verify d P pricing 0 zeroHash genesis entries

/-- Replay the log against the genesis state under policy `P`.

    Returns the final `ExtendedState` on success.  On error, the
    diagnostic carries the index where replay failed (counted from
    0) and the failure type.

    The starting predecessor hash is `zeroHash`: the first log
    entry's `prevHash` field must be `zeroHash` for a fresh
    deployment.  If the deployment started from a snapshot, the
    caller passes the snapshot's seed hash via `replayFromSeed`
    below.

    AR.2.4: kept for back-compat with test harnesses that operate
    at the empty deploymentId; `knomosis-replay` (the audit binary)
    uses `replayWith` directly. -/
def replay
    (P : AuthorityPolicy) (genesis : ExtendedState) (entries : List LogEntry)
    (pricing : BudgetPricing := {}) :
    Except ReplayError ExtendedState :=
  replayWith Verify ByteArray.empty P genesis entries pricing

/-- AR.2.4 — parameterised seed-replay.  Like `replayWith` but
    starts from a non-genesis `(seedHash, seedState)`.  Used by
    the snapshot-bootstrap path when an attestor-supplied snapshot
    is in play. -/
def replayFromSeedWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray)
    (P : AuthorityPolicy) (seedHash : ContentHash) (seedState : ExtendedState)
    (entries : List LogEntry) (startIdx : Nat := 0)
    (pricing : BudgetPricing := {}) :
    Except ReplayError ExtendedState :=
  -- GP.6.2: `startIdx` is the ABSOLUTE log index of the first tail
  -- entry (the snapshot's `baseIdx`).  The budget epoch advances on
  -- absolute indices, so a snapshot-restored replica computes the
  -- same effective epochs as a from-genesis replay.  GP.9.1 / CB.6: `pricing`
  -- is threaded identically so refund admission is replay-deterministic.
  replayLoopWith verify d P pricing startIdx seedHash seedState entries

/-- Like `replay`, but starts from a non-genesis seed hash and state.
    Used by the snapshot tool (WU 5.12): a replica restored from a
    snapshot resumes replay at the snapshot's `(seedHash, state)`
    rather than from genesis.  AR.2.4 back-compat alias. -/
def replayFromSeed
    (P : AuthorityPolicy) (seedHash : ContentHash) (seedState : ExtendedState)
    (entries : List LogEntry) (startIdx : Nat := 0) :
    Except ReplayError ExtendedState :=
  replayFromSeedWith Verify ByteArray.empty P seedHash seedState entries startIdx

/-! ## Hash-only replay

Sometimes the auditor only cares about the final `StateHash`
(matching the runtime's recorded hash), not the full state.  This
wrapper packages the `replay >>= hashEncodable` composition so the
caller doesn't have to assemble it. -/

/-- Replay that returns just the final `StateHash`.  Equivalent to
    `(replay …).map hashEncodable`.  Used by the WU 5.5 binary's
    primary output mode (the auditor sees only the hex hash, not
    the underlying `ExtendedState`). -/
def replayHash
    (P : AuthorityPolicy) (genesis : ExtendedState) (entries : List LogEntry) :
    Except ReplayError ContentHash :=
  match replay P genesis entries with
  | .ok finalState => .ok (hashEncodable finalState)
  | .error e       => .error e

/-! ## Determinism (the §8.7 / §10.4 acceptance gate)

`replay` is a pure Lean function: same inputs → same output.  This
is what allows an auditor running the replay tool on a separate
machine (or at a separate time) to reproduce the runtime's
`StateHash` byte-for-byte. -/

/-- Empty-log replay returns the genesis state.  Trivial but
    documents the acceptance condition for a fresh deployment. -/
theorem replay_empty (P : AuthorityPolicy) (genesis : ExtendedState) :
    replay P genesis [] = .ok genesis := rfl

/-! ## The replay is the runtime's fold

An accepted replay reached the state `runtimeReplay` reaches on the
same submissions, so whatever is computed from it (the exporters' roots
and bundles, the auditor's hash) is computed from the state the runtime
committed to. -/

/-- A replay that accepts every entry is `runtimeFold` over the logged
    submissions, one index per entry.  Strategy: induction on the
    entries; the accepting branch of `replayStepWith` is the accepting
    branch of `runtimeStep`. -/
theorem replayLoopWith_ok_eq_runtimeFold (cfg : RuntimeConfig) (idx : Nat)
    (prevHash : ContentHash) (es es' : ExtendedState) (entries : List LogEntry)
    (hok : replayLoopWith cfg.verify cfg.deploymentId cfg.policy cfg.pricing idx prevHash es
             entries = .ok es') :
    runtimeFold cfg ⟨idx, es⟩ (entries.map (·.signedAction)) = ⟨idx + entries.length, es'⟩ := by
  induction entries generalizing idx prevHash es with
  | nil => cases hok; rfl
  | cons e rest ih =>
    simp only [replayLoopWith] at hok
    split at hok
    · rename_i state' hstep
      have hrun : runtimeStep cfg es idx e.signedAction = .ok state' := by
        simp only [replayStepWith] at hstep
        split at hstep
        · cases hstep
        · split at hstep
          · rename_i nextState hnext
            split at hstep
            · cases hstep
            · cases hstep; exact hnext
          · cases hstep
      simp only [List.map_cons, runtimeFold, hrun, List.length_cons]
      rw [ih (idx + 1) _ state' hok]
      simp only [ReplayPoint.mk.injEq, and_true]
      omega
    · cases hok

/-- An accepted replay from genesis is `runtimeReplay`. -/
@[api] theorem replayWith_ok_eq_runtimeReplay (cfg : RuntimeConfig)
    (genesis es' : ExtendedState) (entries : List LogEntry)
    (hok : replayWith cfg.verify cfg.deploymentId cfg.policy genesis entries cfg.pricing =
             .ok es') :
    runtimeReplay cfg genesis (entries.map (·.signedAction)) = es' := by
  unfold runtimeReplay
  rw [replayLoopWith_ok_eq_runtimeFold cfg 0 zeroHash genesis es' entries hok]

end Runtime
end LegalKernel
