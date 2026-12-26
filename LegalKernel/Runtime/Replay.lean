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

None can occur on a log an honest runtime wrote.  They say which kind of
corruption a log has; each names the position of the entry. -/

/-- Errors that replay can produce. -/
inductive ReplayError where
  /-- An entry's `prevHash` did not match its predecessor's
      `LogEntry.hash`.  Indicates either a corrupt log file or a
      reordering attack. -/
  | chainBroken (position : Nat)
  /-- An entry's position is not after its predecessor's. -/
  | outOfOrder (position : Nat)
  /-- The action was not admissible at the replayed state.  Indicates
      either a bug in the runtime (it applied an inadmissible action) or a
      forged log. -/
  | notAdmissible (position : Nat)
  /-- The recorded `postStateHash` did not match the recomputed
      root of the replay's intermediate state.  Indicates a
      non-deterministic computation between the runtime and the
      replay tool — i.e. a kernel bug. -/
  | postHashMismatch (position : Nat)
  deriving Repr

/-! ## The replay function

`replayWith` re-runs each log entry from the genesis state, under an
explicit verifier, deployment id, policy and price list, and returns the
final state or the first entry that fails and why.  The deployment id is
always the caller's: a log signed under one deployment must not replay
under another (AR.2.4). -/

/-- Apply one log entry to the current replay state, where `next` is the
    first position not used up.  The chain and the order come first, so a
    chain-broken entry never reaches admission; the post-state root is
    checked last, from the state's tree updated in the cells the action
    writes (RX.5a).

    The state advance IS `runtimeStep`, the function the runtime's IO loop
    runs, so the replay tool and the runtime cannot disagree on the
    post-state. -/
def replayStepWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray)
    (P : AuthorityPolicy) (cs : CommittedState) (prevHash : ContentHash)
    (e : LogEntry) (next : Nat) :
    Except ReplayError CommittedState :=
  if e.prevHash.toList ≠ prevHash.toList then
    .error (.chainBroken e.position)
  else if e.position < next then
    .error (.outOfOrder e.position)
  else
    match runtimeStep { verify, policy := P, deploymentId := d }
            cs.state e.position e.action with
    | .ok nextState =>
      let next := cs.advance nextState e.action
      if next.root ≠ e.postStateHash then
        .error (.postHashMismatch e.position)
      else
        .ok next
    | .error _ =>
      .error (.notAdmissible e.position)

/-- Internal recursive replay (parameterised). -/
def replayLoopWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray)
    (P : AuthorityPolicy)
    :
    Nat → ContentHash → CommittedState → List LogEntry →
    Except ReplayError CommittedState
  | _next, _prevHash, cs, []        => .ok cs
  | next,  prevHash,  cs, e :: rest =>
    match replayStepWith verify d P cs prevHash e next with
    | .ok cs'     =>
      replayLoopWith verify d P (e.position + 1) (LogEntry.hash e) cs' rest
    | .error err  => .error err

/-- AR.2.4 — replay the log against the genesis state under policy
    `P` and deploymentId `d`.  Returns the final state with
    its tree on success.  On error, the diagnostic carries the position
    where replay failed and the failure type.  This is the
    auditor-binary entry point: `knomosis-replay` calls it with the
    operator-supplied `--deployment-id` flag.

    The starting predecessor hash is `zeroHash`: the first log
    entry's `prevHash` field must be `zeroHash` for a fresh
    deployment.  If the deployment started from a snapshot, the
    caller passes the snapshot's seed hash via `replayFromSeedWith`. -/
def replayWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray)
    (P : AuthorityPolicy) (genesis : ExtendedState) (entries : List LogEntry) :
    Except ReplayError CommittedState :=
  replayLoopWith verify d P 0 zeroHash (.of genesis) entries

/-- AR.2.4 — parameterised seed-replay.  Like `replayWith` but
    starts from a non-genesis `(seedHash, seed)`, where `next` is the
    first position after the entries `seed` includes.  Used by
    the snapshot-bootstrap path when an attestor-supplied snapshot
    is in play. -/
def replayFromSeedWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray)
    (P : AuthorityPolicy) (seedHash : ContentHash) (seed : CommittedState)
    (entries : List LogEntry) (next : Nat := 0) :
    Except ReplayError CommittedState :=
  replayLoopWith verify d P next seedHash seed entries

/-! ## The replay is the runtime's fold

An accepted replay reached the state `runtimeReplay` reaches on the
same actions, so whatever is computed from it (the exporters' roots
and bundles, the auditor's root) is computed from the state the runtime
committed to. -/

/-- An entry as the runtime's fold takes it. -/
def LogEntry.placed (e : LogEntry) : Nat × LedgerAction := (e.position, e.action)

/-- An accepted entry is an accepted runtime step, at a position not used
    up, whose post-state has the recorded root. -/
theorem replayStepWith_ok (cfg : RuntimeConfig) (cs cs' : CommittedState)
    (prevHash : ContentHash) (e : LogEntry) (next : Nat)
    (hok : replayStepWith cfg.verify cfg.deploymentId cfg.policy cs prevHash e next =
             .ok cs') :
    ∃ es', next ≤ e.position ∧ runtimeStep cfg cs.state e.position e.action = .ok es' ∧
      cs' = cs.advance es' e.action ∧ cs'.root = e.postStateHash := by
  simp only [replayStepWith] at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · next h_next =>
      split at hok
      · next es' hrun =>
        split at hok
        · cases hok
        · next h_root =>
          cases hok
          exact ⟨es', Nat.le_of_not_lt h_next, hrun, rfl, Decidable.not_not.mp h_root⟩
      · cases hok

/-- A replay that accepts every entry is `runtimeFold` over the log.
    Strategy: induction on the entries; the accepting branch of
    `replayStepWith` is the accepting branch of `runtimeStep`. -/
theorem replayLoopWith_ok_eq_runtimeFold (cfg : RuntimeConfig) (next : Nat)
    (prevHash : ContentHash) (cs cs' : CommittedState) (entries : List LogEntry)
    (hok : replayLoopWith cfg.verify cfg.deploymentId cfg.policy next prevHash cs
             entries = .ok cs') :
    (runtimeFold cfg ⟨next, cs.state⟩ (entries.map LogEntry.placed)).state = cs'.state := by
  induction entries generalizing next prevHash cs with
  | nil => cases hok; rfl
  | cons e rest ih =>
    simp only [replayLoopWith] at hok
    split at hok
    · next cs₁ hstep =>
      obtain ⟨es₁, h_next, hrun, rfl, _⟩ := replayStepWith_ok cfg cs cs₁ prevHash e next hstep
      simp only [List.map_cons, LogEntry.placed, runtimeFold, ite_eq_left h_next, hrun]
      exact ih (e.position + 1) _ _ hok
    · cases hok

/-- An accepted replay from genesis is `runtimeReplay`. -/
@[api] theorem replayWith_ok_eq_runtimeReplay (cfg : RuntimeConfig)
    (genesis : ExtendedState) (cs' : CommittedState) (entries : List LogEntry)
    (hok : replayWith cfg.verify cfg.deploymentId cfg.policy genesis entries =
             .ok cs') :
    runtimeReplay cfg genesis (entries.map LogEntry.placed) = cs'.state :=
  replayLoopWith_ok_eq_runtimeFold cfg 0 zeroHash _ cs' entries hok

/-! ## The log records the published roots (RX.5a) -/

/-- An accepted replay from a state's own tree ends on the final state's
    own tree, and each entry records the published root of the state it
    reached.  `h_keys` is per step: no key collision among the cells that
    entry writes and the cells the state before it holds.  Strategy:
    induction on the entries; `CommittedState.advance_of` carries the
    tree over one step. -/
theorem replayLoopWith_ok_committed (cfg : RuntimeConfig) (next : Nat)
    (prevHash : ContentHash) (es : ExtendedState) (cs' : CommittedState)
    (entries : List LogEntry)
    (hok : replayLoopWith cfg.verify cfg.deploymentId cfg.policy next prevHash
             (.of es) entries = .ok cs')
    (h_keys : ∀ l₁ e l₂, entries = l₁ ++ e :: l₂ →
      StepKeysDistinct (runtimeFold cfg ⟨next, es⟩ (l₁.map LogEntry.placed)).state
        e.action) :
    cs' = .of cs'.state ∧ ∀ l₁ e l₂, entries = l₁ ++ e :: l₂ →
      e.postStateHash = commitExtendedState
        (runtimeFold cfg ⟨next, es⟩ ((l₁ ++ [e]).map LogEntry.placed)).state := by
  induction entries generalizing next prevHash es with
  | nil => cases hok; exact ⟨rfl, fun l₁ e l₂ h => by simp at h⟩
  | cons e rest ih =>
    simp only [replayLoopWith] at hok
    split at hok
    · next cs₁ hstep =>
      obtain ⟨es₁, h_next, hrun, h_cs, h_root⟩ :=
        replayStepWith_ok cfg _ cs₁ prevHash e next hstep
      have h_own : cs₁ = .of es₁ := by
        rw [h_cs, runtimeStep_ok_eq cfg _ es₁ _ _ hrun]
        exact CommittedState.advance_of es e.action e.position (h_keys [] e rest rfl)
      subst h_own
      have hrun : runtimeStep cfg es e.position e.action = .ok es₁ := hrun
      have h_fold (l : List LogEntry) :
          runtimeFold cfg ⟨next, es⟩ ((e :: l).map LogEntry.placed) =
            runtimeFold cfg ⟨e.position + 1, es₁⟩ (l.map LogEntry.placed) := by
        simp only [List.map_cons, LogEntry.placed, runtimeFold, ite_eq_left h_next, hrun]
      obtain ⟨h_end, h_rest⟩ := ih (e.position + 1) _ es₁ hok fun l₁ e' l₂ h => by
        have := h_keys (e :: l₁) e' l₂ (by rw [h]; rfl)
        rwa [h_fold] at this
      refine ⟨h_end, fun l₁ e' l₂ h => ?_⟩
      cases l₁ with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj h
        rw [List.nil_append, h_fold, ← h_root, CommittedState.root_of]
        rfl
      | cons e₀ l₁ =>
        obtain ⟨rfl, h_tail⟩ := List.cons.inj h
        rw [List.cons_append, h_fold]
        exact h_rest l₁ e' l₂ h_tail
    · cases hok

/-- **Every entry of an accepted log records the published state root**
    of the state it reached, so a root submitted to L1 can be checked
    against the log and the log against L1. -/
@[api] theorem replayWith_ok_postStateHash (cfg : RuntimeConfig) (genesis : ExtendedState)
    (cs' : CommittedState) (entries : List LogEntry)
    (hok : replayWith cfg.verify cfg.deploymentId cfg.policy genesis entries =
             .ok cs')
    (h_keys : ∀ l₁ e l₂, entries = l₁ ++ e :: l₂ →
      StepKeysDistinct (runtimeReplay cfg genesis (l₁.map LogEntry.placed)) e.action) :
    cs'.root = commitExtendedState cs'.state ∧ ∀ l₁ e l₂, entries = l₁ ++ e :: l₂ →
      e.postStateHash =
        commitExtendedState (runtimeReplay cfg genesis ((l₁ ++ [e]).map LogEntry.placed)) := by
  obtain ⟨h_own, h_roots⟩ := replayLoopWith_ok_committed cfg 0 zeroHash genesis cs' entries hok
    h_keys
  exact ⟨by rw [h_own, CommittedState.root_of]; rfl, h_roots⟩

/-! ## A restart resumes the run (RX.7)

The converse: the log the runtime writes replays without error, to the
runtime's state.  A restart is `replayWith` on that log followed by more
actions, so it reaches the state an uninterrupted run reaches. -/

/-- The entry for `st`, accepted at `position` into `cs'`, after an entry
    that hashes to `prevHash`. -/
def acceptedEntry (prevHash : ContentHash) (position : Nat) (st : LedgerAction)
    (cs' : CommittedState) : LogEntry :=
  { prevHash, position, action := st, postStateHash := cs'.root }

/-- The log the runtime writes for a list of actions and where it ends:
    from `cs`, with `next` the first position not used up, after an entry
    that hashes to `prevHash`. -/
def runtimeLog (cfg : RuntimeConfig) :
    Nat → ContentHash → CommittedState → List (Nat × LedgerAction) →
      List LogEntry × CommittedState
  | _, _, cs, [] => ([], cs)
  | next, prevHash, cs, (pos, st) :: rest =>
    if next ≤ pos then
      match runtimeStep cfg cs.state pos st with
      | .ok es' =>
        let cs' := cs.advance es' st
        let entry := acceptedEntry prevHash pos st cs'
        let (entries, last) := runtimeLog cfg (pos + 1) (LogEntry.hash entry) cs' rest
        (entry :: entries, last)
      | .error _ => runtimeLog cfg next prevHash cs rest
    else runtimeLog cfg next prevHash cs rest

/-- What a list's last entry gives, one entry earlier. -/
private theorem getLast?_cons_getD (e : LogEntry) (entries : List LogEntry) (next : Nat) :
    ((e :: entries).getLast?.map (·.position + 1)).getD next =
      (entries.getLast?.map (·.position + 1)).getD (e.position + 1) := by
  cases entries <;> rfl

/-- What the runtime logs replays to where the runtime ended, which is
    where the fold ends.  Strategy: induction on the actions; an accepted
    one passes every check by construction of its entry. -/
theorem replayLoopWith_runtimeLog (cfg : RuntimeConfig) (next : Nat) (prevHash : ContentHash)
    (cs : CommittedState) (l : List (Nat × LedgerAction)) :
    let logged := runtimeLog cfg next prevHash cs l
    replayLoopWith cfg.verify cfg.deploymentId cfg.policy next prevHash cs logged.1 =
        .ok logged.2 ∧
      runtimeFold cfg ⟨next, cs.state⟩ l =
        ⟨(logged.1.getLast?.map (·.position + 1)).getD next, logged.2.state⟩ := by
  induction l generalizing next cs prevHash with
  | nil => exact ⟨rfl, rfl⟩
  | cons e rest ih =>
    obtain ⟨pos, st⟩ := e
    simp only [runtimeLog, runtimeFold]
    split
    · next h_pos =>
      cases hstep : runtimeStep cfg cs.state pos st with
      | error _ => exact ih next prevHash cs
      | ok es' =>
        obtain ⟨h_replay, h_fold⟩ := ih (pos + 1)
          (LogEntry.hash (acceptedEntry prevHash pos st (cs.advance es' st))) (cs.advance es' st)
        constructor
        · simp only [replayLoopWith, replayStepWith, acceptedEntry, ne_eq, not_true_eq_false,
            ite_false, Nat.not_lt.mpr h_pos, hstep]
          exact h_replay
        · refine Eq.trans h_fold ?_
          rw [ReplayPoint.mk.injEq]
          exact ⟨(getLast?_cons_getD (acceptedEntry prevHash pos st (cs.advance es' st)) _ next).symm,
            rfl⟩
    · exact ih next prevHash cs

/-- **A restart from the log is invisible.**  Whatever was run before the
    restart, the log replays without error, and continuing from the
    replayed state after the log's last position reaches the state of the
    uninterrupted run.  The configuration is the same on both sides:
    that is what the log's sidecars contribute (`Runtime.LogConfig`). -/
@[api] theorem restart_resumes (cfg : RuntimeConfig) (genesis : ExtendedState)
    (before after : List (Nat × LedgerAction)) :
    let log := (runtimeLog cfg 0 zeroHash (.of genesis) before).1
    ∃ cs, replayWith cfg.verify cfg.deploymentId cfg.policy genesis log = .ok cs ∧
      (runtimeFold cfg ⟨nextPosition log, cs.state⟩ after).state =
        runtimeReplay cfg genesis (before ++ after) := by
  obtain ⟨hok, h_fold⟩ := replayLoopWith_runtimeLog cfg 0 zeroHash (.of genesis) before
  refine ⟨_, hok, ?_⟩
  rw [runtimeReplay_append,
    show runtimeFold cfg ⟨0, genesis⟩ before = _ from h_fold]
  rfl

end Runtime
end LegalKernel
