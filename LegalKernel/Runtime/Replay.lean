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
the replay tool's state root against the runtime's: a mismatch is a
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
import LegalKernel.Runtime.CommittedState
import LegalKernel.Runtime.Hash
import LegalKernel.Runtime.LogFile
import LegalKernel.Runtime.Reachable

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.FaultProof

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
      root of the replay's intermediate state.  Indicates a
      non-deterministic computation between the runtime and the
      replay tool — i.e. a kernel bug. -/
  | postHashMismatch (atIndex : Nat)
  deriving Repr

/-! ## The replay function

`replayWith` re-runs each log entry from the genesis state, under an
explicit verifier, deployment id, policy and price list, and returns the
final state or the first entry that fails and why.  The deployment id is
always the caller's: a log signed under one deployment must not replay
under another (AR.2.4). -/

/-- Internal step (parameterised): apply one log entry to the
    current replay state, producing the next state.  The chain check
    comes first, so a chain-broken entry never reaches admission; the
    post-state root is checked last, from the state's tree updated in the
    cells the action writes (RX.5a).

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
    (P : AuthorityPolicy) (cs : CommittedState) (prevHash : ContentHash)
    (e : LogEntry) (idx : Nat)
    (pricing : BudgetPricing := {}) :
    Except ReplayError CommittedState :=
  -- 1. Chain check.
  if e.prevHash.toList ≠ prevHash.toList then
    .error (.chainBroken idx)
  else
    -- 2. The runtime's own step (RX.1): epoch advance for entry `idx`,
    --    bridge-aware admission, budget gate and bridge-state advance,
    --    exactly as the producing runtime ran it.
    match runtimeStep { verify, policy := P, deploymentId := d, pricing }
            cs.state idx e.signedAction with
    | .ok nextState =>
      -- 3. Post-state root check.
      let next := cs.advance nextState e.signedAction
      if next.root ≠ e.postStateHash then
        .error (.postHashMismatch idx)
      else
        .ok next
    | .error _ =>
      .error (.notAdmissible idx)

/-- Internal recursive replay (parameterised). -/
def replayLoopWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray)
    (P : AuthorityPolicy)
    (pricing : BudgetPricing := {}) :
    Nat → ContentHash → CommittedState → List LogEntry →
    Except ReplayError CommittedState
  | _idx, _prevHash, cs, []        => .ok cs
  | idx,  prevHash,  cs, e :: rest =>
    -- GP.9.1 / CB.6: thread `pricing` (the producer's trusted budget→gas
    -- rate) into every step so a refund-containing log admits/rejects
    -- identically on replay.
    match replayStepWith verify d P cs prevHash e idx pricing with
    | .ok cs'     =>
      replayLoopWith verify d P pricing (idx + 1) (LogEntry.hash e) cs' rest
    | .error err  => .error err

/-- AR.2.4 — replay the log against the genesis state under policy
    `P` and deploymentId `d`.  Returns the final state with
    its tree on success.  On error, the diagnostic carries the index where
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
    Except ReplayError CommittedState :=
  replayLoopWith verify d P pricing 0 zeroHash (.of genesis) entries

/-- AR.2.4 — parameterised seed-replay.  Like `replayWith` but
    starts from a non-genesis `(seedHash, seed)`.  Used by
    the snapshot-bootstrap path when an attestor-supplied snapshot
    is in play. -/
def replayFromSeedWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray)
    (P : AuthorityPolicy) (seedHash : ContentHash) (seed : CommittedState)
    (entries : List LogEntry) (startIdx : Nat := 0)
    (pricing : BudgetPricing := {}) :
    Except ReplayError CommittedState :=
  -- GP.6.2: `startIdx` is the ABSOLUTE log index of the first tail
  -- entry (the snapshot's `baseIdx`).  The budget epoch advances on
  -- absolute indices, so a snapshot-restored replica computes the
  -- same effective epochs as a from-genesis replay.  GP.9.1 / CB.6: `pricing`
  -- is threaded identically so refund admission is replay-deterministic.
  replayLoopWith verify d P pricing startIdx seedHash seed entries

/-! ## The replay is the runtime's fold

An accepted replay reached the state `runtimeReplay` reaches on the
same submissions, so whatever is computed from it (the exporters' roots
and bundles, the auditor's root) is computed from the state the runtime
committed to. -/

/-- An accepted entry is an accepted runtime step whose post-state has
    the recorded root. -/
theorem replayStepWith_ok (cfg : RuntimeConfig) (cs cs' : CommittedState)
    (prevHash : ContentHash) (e : LogEntry) (idx : Nat)
    (hok : replayStepWith cfg.verify cfg.deploymentId cfg.policy cs prevHash e idx cfg.pricing =
             .ok cs') :
    ∃ es', runtimeStep cfg cs.state idx e.signedAction = .ok es' ∧
      cs' = cs.advance es' e.signedAction ∧ cs'.root = e.postStateHash := by
  simp only [replayStepWith] at hok
  split at hok
  · cases hok
  · split at hok
    · next es' hrun =>
      split at hok
      · cases hok
      · next h_root => cases hok; exact ⟨es', hrun, rfl, Decidable.not_not.mp h_root⟩
    · cases hok

/-- A replay that accepts every entry is `runtimeFold` over the logged
    submissions, one index per entry.  Strategy: induction on the
    entries; the accepting branch of `replayStepWith` is the accepting
    branch of `runtimeStep`. -/
theorem replayLoopWith_ok_eq_runtimeFold (cfg : RuntimeConfig) (idx : Nat)
    (prevHash : ContentHash) (cs cs' : CommittedState) (entries : List LogEntry)
    (hok : replayLoopWith cfg.verify cfg.deploymentId cfg.policy cfg.pricing idx prevHash cs
             entries = .ok cs') :
    runtimeFold cfg ⟨idx, cs.state⟩ (entries.map (·.signedAction)) =
      ⟨idx + entries.length, cs'.state⟩ := by
  induction entries generalizing idx prevHash cs with
  | nil => cases hok; rfl
  | cons e rest ih =>
    simp only [replayLoopWith] at hok
    split at hok
    · next cs₁ hstep =>
      obtain ⟨es₁, hrun, rfl, _⟩ := replayStepWith_ok cfg cs cs₁ prevHash e idx hstep
      simp only [List.map_cons, runtimeFold, hrun, List.length_cons]
      rw [show es₁ = (cs.advance es₁ e.signedAction).state from rfl, ih (idx + 1) _ _ hok]
      simp only [ReplayPoint.mk.injEq, and_true]
      omega
    · cases hok

/-- An accepted replay from genesis is `runtimeReplay`. -/
@[api] theorem replayWith_ok_eq_runtimeReplay (cfg : RuntimeConfig)
    (genesis : ExtendedState) (cs' : CommittedState) (entries : List LogEntry)
    (hok : replayWith cfg.verify cfg.deploymentId cfg.policy genesis entries cfg.pricing =
             .ok cs') :
    runtimeReplay cfg genesis (entries.map (·.signedAction)) = cs'.state := by
  unfold runtimeReplay
  rw [show genesis = (CommittedState.of genesis).state from rfl,
    replayLoopWith_ok_eq_runtimeFold cfg 0 zeroHash _ cs' entries hok]

/-! ## The log records the published roots (RX.5a) -/

/-- An accepted replay from a state's own tree ends on the final state's
    own tree, and each entry records the published root of the state it
    reached.  `h_keys` is per step: no key collision among the cells that
    entry writes and the cells the state before it holds.  Strategy:
    induction on the entries; `CommittedState.advance_of` carries the
    tree over one step. -/
theorem replayLoopWith_ok_committed (cfg : RuntimeConfig) (idx : Nat)
    (prevHash : ContentHash) (es : ExtendedState) (cs' : CommittedState)
    (entries : List LogEntry)
    (hok : replayLoopWith cfg.verify cfg.deploymentId cfg.policy cfg.pricing idx prevHash
             (.of es) entries = .ok cs')
    (h_keys : ∀ l₁ e l₂, entries = l₁ ++ e :: l₂ →
      StepKeysDistinct (runtimeFold cfg ⟨idx, es⟩ (l₁.map (·.signedAction))).state
        e.signedAction) :
    cs' = .of cs'.state ∧ ∀ l₁ e l₂, entries = l₁ ++ e :: l₂ →
      e.postStateHash = commitExtendedState
        (runtimeFold cfg ⟨idx, es⟩ ((l₁ ++ [e]).map (·.signedAction))).state := by
  induction entries generalizing idx prevHash es with
  | nil => cases hok; exact ⟨rfl, fun l₁ e l₂ h => by simp at h⟩
  | cons e rest ih =>
    simp only [replayLoopWith] at hok
    split at hok
    · next cs₁ hstep =>
      obtain ⟨es₁, hrun, h_cs, h_root⟩ := replayStepWith_ok cfg _ cs₁ prevHash e idx hstep
      have h_own : cs₁ = .of es₁ := by
        rw [h_cs, runtimeStep_ok_eq cfg _ es₁ idx _ hrun]
        exact CommittedState.advance_of es e.signedAction idx (h_keys [] e rest rfl)
      subst h_own
      have hrun : runtimeStep cfg es idx e.signedAction = .ok es₁ := hrun
      obtain ⟨h_end, h_rest⟩ := ih (idx + 1) _ es₁ hok fun l₁ e' l₂ h => by
        have := h_keys (e :: l₁) e' l₂ (by rw [h]; rfl)
        simpa only [List.map_cons, runtimeFold, hrun] using this
      refine ⟨h_end, fun l₁ e' l₂ h => ?_⟩
      cases l₁ with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj h
        simp only [List.nil_append, List.map_cons, List.map_nil, runtimeFold, hrun]
        rw [← h_root, CommittedState.root_of]
      | cons e₀ l₁ =>
        obtain ⟨rfl, h_tail⟩ := List.cons.inj h
        simpa only [List.cons_append, List.map_cons, runtimeFold, hrun] using
          h_rest l₁ e' l₂ h_tail
    · cases hok

/-- **Every entry of an accepted log records the published state root**
    of the state it reached, so a root submitted to L1 can be checked
    against the log and the log against L1. -/
@[api] theorem replayWith_ok_postStateHash (cfg : RuntimeConfig) (genesis : ExtendedState)
    (cs' : CommittedState) (entries : List LogEntry)
    (hok : replayWith cfg.verify cfg.deploymentId cfg.policy genesis entries cfg.pricing =
             .ok cs')
    (h_keys : ∀ l₁ e l₂, entries = l₁ ++ e :: l₂ →
      StepKeysDistinct (runtimeReplay cfg genesis (l₁.map (·.signedAction))) e.signedAction) :
    cs'.root = commitExtendedState cs'.state ∧ ∀ l₁ e l₂, entries = l₁ ++ e :: l₂ →
      e.postStateHash =
        commitExtendedState (runtimeReplay cfg genesis ((l₁ ++ [e]).map (·.signedAction))) := by
  obtain ⟨h_own, h_roots⟩ := replayLoopWith_ok_committed cfg 0 zeroHash genesis cs' entries hok
    h_keys
  exact ⟨by rw [h_own, CommittedState.root_of]; rfl, h_roots⟩

/-! ## A restart resumes the run (RX.7)

The converse: the log the runtime writes replays without error, to the
runtime's state.  A restart is `replayWith` on that log followed by more
submissions, so it reaches the state an uninterrupted run reaches. -/

/-- The entry for `st`, accepted into `cs'` after an entry that hashes
    to `prevHash`. -/
def acceptedEntry (prevHash : ContentHash) (st : SignedAction) (cs' : CommittedState) :
    LogEntry :=
  { prevHash, signedAction := st, postStateHash := cs'.root }

/-- The log `processSignedActionWith` writes for a run of submissions
    from `cs` at index `idx`, after an entry that hashes to `prevHash`. -/
def runtimeLog (cfg : RuntimeConfig) :
    Nat → ContentHash → CommittedState → List SignedAction → List LogEntry
  | _, _, _, [] => []
  | idx, prevHash, cs, st :: rest =>
    match runtimeStep cfg cs.state idx st with
    | .ok es' =>
      let cs' := cs.advance es' st
      let entry := acceptedEntry prevHash st cs'
      entry :: runtimeLog cfg (idx + 1) (LogEntry.hash entry) cs' rest
    | .error _ => runtimeLog cfg idx prevHash cs rest

/-- The runtime's log replays to the runtime's state.  Strategy:
    induction on the submissions; an accepted one passes the chain check
    and the root check by construction of its entry. -/
theorem replayLoopWith_runtimeLog (cfg : RuntimeConfig) (idx : Nat) (cs : CommittedState)
    (prevHash : ContentHash) (l : List SignedAction) :
    ∃ cs', replayLoopWith cfg.verify cfg.deploymentId cfg.policy cfg.pricing idx prevHash cs
        (runtimeLog cfg idx prevHash cs l) = .ok cs' ∧
      cs'.state = (runtimeFold cfg ⟨idx, cs.state⟩ l).state := by
  induction l generalizing idx cs prevHash with
  | nil => exact ⟨cs, rfl, rfl⟩
  | cons st rest ih =>
    simp only [runtimeLog, runtimeFold]
    cases hstep : runtimeStep cfg cs.state idx st with
    | error _ => exact ih idx cs prevHash
    | ok es' =>
      simp only [replayLoopWith, replayStepWith, acceptedEntry, ne_eq, not_true_eq_false,
        if_false, hstep]
      exact ih (idx + 1) (cs.advance es' st) _

/-- One entry per index the fold consumes. -/
theorem runtimeLog_length (cfg : RuntimeConfig) (idx : Nat) (cs : CommittedState)
    (prevHash : ContentHash) (l : List SignedAction) :
    idx + (runtimeLog cfg idx prevHash cs l).length = (runtimeFold cfg ⟨idx, cs.state⟩ l).idx := by
  induction l generalizing idx cs prevHash with
  | nil => rfl
  | cons st rest ih =>
    simp only [runtimeLog, runtimeFold]
    cases runtimeStep cfg cs.state idx st with
    | error _ => exact ih idx cs prevHash
    | ok es' =>
      have := ih (idx + 1) (cs.advance es' st)
        (LogEntry.hash (acceptedEntry prevHash st (cs.advance es' st)))
      simp only [List.length_cons]
      exact (by omega : idx + (_ + 1) = idx + 1 + _).trans this

/-- **A restart from the log is invisible.**  Whatever was submitted
    before the restart, the log replays without error, and continuing
    from the replayed state at the log's length reaches the state of the
    uninterrupted run.  The configuration is the same on both sides:
    that is what the log's sidecars contribute (`Runtime.LogConfig`). -/
@[api] theorem restart_resumes (cfg : RuntimeConfig) (genesis : ExtendedState)
    (before after : List SignedAction) :
    ∃ cs, replayWith cfg.verify cfg.deploymentId cfg.policy genesis
              (runtimeLog cfg 0 zeroHash (.of genesis) before) cfg.pricing = .ok cs ∧
      (runtimeFold cfg ⟨(runtimeLog cfg 0 zeroHash (.of genesis) before).length, cs.state⟩
          after).state = runtimeReplay cfg genesis (before ++ after) := by
  obtain ⟨cs, hok, h_state⟩ := replayLoopWith_runtimeLog cfg 0 (.of genesis) zeroHash before
  refine ⟨cs, hok, ?_⟩
  have hlen := runtimeLog_length cfg 0 (.of genesis) zeroHash before
  simp only [Nat.zero_add] at hlen
  rw [hlen, h_state, runtimeReplay_append]
  rfl

end Runtime
end LegalKernel
