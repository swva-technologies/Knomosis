-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.SignedAction
import LegalKernel.Bridge.Admissible
import LegalKernel.Runtime.Decide
import LegalKernel.Meta.Attributes

/-!
# LegalKernel.Runtime.Step — the runtime's one pure step

Genesis Plan §8.2 (admissibility) and §8.7 (replay); remediation plan
RX.1 and RX.2.

`runtimeStep cfg es idx st` is the whole of what the runtime does to
the state for one submitted `SignedAction` at log index `idx`:

1. advance the budget epoch for `idx`
   (`ExtendedState.withAdvancedEpoch`, the identity when
   `cfg.epochLength = 0`);
2. decide `BridgeAdmissibleWith` on the advanced state;
3. apply the budget-gated bridge-aware step
   (`apply_bridge_admissible_with_budget`), whose `none` is a budget
   rejection.

`Runtime.Loop.processSignedActionWith` is this function plus the log
append, `Runtime.Loop.processPure` is it plus the log entry it would
write, and `Runtime.Replay.replayStepWith` is it plus the chain and
post-hash checks.  So the IO loop, the pure step and the replay tool
cannot disagree on the state; RX.4 moves the exporter onto
`runtimeReplay` as well.

`runtimeFold` folds `runtimeStep` over a submission list, skipping a
rejected submission without consuming a log index, exactly as the
runtime does (a rejected submission is never logged).  On a log, every
entry was accepted, so the fold advances the index once per entry.
`runtimeReplay cfg genesis log` is its final state from index 0.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge

/-! ## Configuration -/

/-- Everything `runtimeStep` needs besides the state: the deployment's
    authority policy and identifier, its budget-epoch schedule, its
    trusted refund rate and the signature verifier (`Verify` in
    production, `mockVerify` in tests).  None of it is state: a
    restart re-reads it from flags and sidecars (RX.7). -/
structure RuntimeConfig where
  /-- The signature verifier. -/
  verify       : PublicKey → ByteArray → Signature → Bool
  /-- The deployment's `AuthorityPolicy`. -/
  policy       : AuthorityPolicy
  /-- The deployment identifier bound into every signing input. -/
  deploymentId : ByteArray
  /-- Admitted log entries per budget epoch; `0` disables advancement. -/
  epochLength  : Nat := 0
  /-- The trusted per-resource budget-to-gas refund rate (GP.9.1). -/
  pricing : BudgetPricing := {}

/-! ## Errors -/

/-- Errors that `runtimeStep` (and so `processSignedAction`) can
    produce.  Each variant corresponds to an admissibility-clause
    failure. -/
inductive ProcessError where
  /-- The submitted `SignedAction` failed the base
      `BridgeAdmissibleWith` check (signature, nonce, authority, or a
      bridge conjunct).  The specific clause is not distinguished
      here; a deployment can compute the failing clause via the
      per-clause extractors in `Authority/SignedAction.lean`. -/
  | notAdmissible
  /-- GP.6.2: the action was base-admissible but the GP.3.2 per-actor
      budget gate refused it (`apply_bridge_admissible_with_budget`
      returned `none`): an exhausted epoch budget, or one of the
      named safety-gate rejections (`topUpActionBudget_gasCheck`,
      `depositWithFee_signerCheck`, `topUpActionBudgetFor_gate`).
      Distinguished from `notAdmissible` so the runtime can surface
      the wire-stable `"InsufficientBudget"` reason (OQ-GP-3) across
      the `knomosis-host` `CommandKernel` boundary instead of a
      generic exit-status string. -/
  | budgetRejected
  deriving Repr, DecidableEq

/-! ## The step -/

/-- The state the admission gate and the step see for an action at log
    index `idx`: the committed state with its budget epoch advanced. -/
def RuntimeConfig.effectiveState (cfg : RuntimeConfig) (es : ExtendedState)
    (idx : Nat) : ExtendedState :=
  es.withAdvancedEpoch cfg.epochLength idx

/-- The runtime's one pure step: epoch advance, admission decision and
    budgeted bridge-aware apply for the `SignedAction` `st` submitted
    at log index `idx`. -/
def runtimeStep (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat)
    (st : SignedAction) : Except ProcessError ExtendedState :=
  let esEff := cfg.effectiveState es idx
  if h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId esEff st then
    match apply_bridge_admissible_with_budget cfg.verify cfg.policy cfg.deploymentId
            esEff st idx h cfg.pricing with
    | some es' => .ok es'
    | none     => .error .budgetRejected
  else
    .error .notAdmissible

/-- A successful step was admissible at the epoch-advanced state, and
    its result is the budgeted apply under that admissibility proof.
    Strategy: unfold the `dite`; the negative branch is an error, and
    in the positive branch the `match` returns `.ok` only on `some`. -/
@[api] theorem runtimeStep_ok_iff (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction) :
    runtimeStep cfg es idx st = .ok es' ↔
      ∃ h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId
              (cfg.effectiveState es idx) st,
        apply_bridge_admissible_with_budget cfg.verify cfg.policy cfg.deploymentId
          (cfg.effectiveState es idx) st idx h cfg.pricing = some es' := by
  unfold runtimeStep
  by_cases hAdm : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId
                    (cfg.effectiveState es idx) st
  · rw [dif_pos hAdm]
    constructor
    · intro hok
      refine ⟨hAdm, ?_⟩
      revert hok
      cases apply_bridge_admissible_with_budget cfg.verify cfg.policy cfg.deploymentId
              (cfg.effectiveState es idx) st idx hAdm cfg.pricing with
      | none => intro hok; cases hok
      | some x => intro hok; cases hok; rfl
    · rintro ⟨_, happ⟩
      rw [happ]
  · rw [dif_neg hAdm]
    constructor
    · intro hok; cases hok
    · rintro ⟨h, _⟩; exact absurd h hAdm

/-! ## The fold -/

/-- A point in a replay: the next log index and the state reached. -/
structure ReplayPoint where
  /-- The index the next accepted submission is logged at. -/
  idx   : Nat
  /-- The state reached. -/
  state : ExtendedState

/-- Fold `runtimeStep` over a submission list from `p`.  An accepted
    submission advances the state and the index; a rejected one is
    skipped and consumes no index, as the runtime never logs it. -/
def runtimeFold (cfg : RuntimeConfig) : ReplayPoint → List SignedAction → ReplayPoint
  | p, [] => p
  | p, st :: rest =>
    match runtimeStep cfg p.state p.idx st with
    | .ok es'  => runtimeFold cfg ⟨p.idx + 1, es'⟩ rest
    | .error _ => runtimeFold cfg p rest

/-- The submissions `runtimeFold` accepts, in order: exactly what the
    runtime appends to its log (`Runtime.Loop.processSignedActionWith`
    writes an entry on `.ok` only). -/
def runtimeFoldLogged (cfg : RuntimeConfig) : ReplayPoint → List SignedAction → List SignedAction
  | _, [] => []
  | p, st :: rest =>
    match runtimeStep cfg p.state p.idx st with
    | .ok es'  => st :: runtimeFoldLogged cfg ⟨p.idx + 1, es'⟩ rest
    | .error _ => runtimeFoldLogged cfg p rest

/-- The log index the fold reaches is its starting index plus the
    number of logged submissions.  Strategy: induction on the
    submissions, generalising the starting point. -/
@[api] theorem runtimeFold_idx_eq (cfg : RuntimeConfig) (p : ReplayPoint)
    (l : List SignedAction) :
    (runtimeFold cfg p l).idx = p.idx + (runtimeFoldLogged cfg p l).length := by
  induction l generalizing p with
  | nil => rfl
  | cons st rest ih =>
    simp only [runtimeFold, runtimeFoldLogged]
    split
    · rw [ih]; simp only [List.length_cons]; omega
    · exact ih p

/-- The fold advances the log index by at most one per submission.
    Strategy: induction on the submissions, generalising the starting
    point. -/
@[api] theorem runtimeFold_idx_le (cfg : RuntimeConfig) (p : ReplayPoint)
    (l : List SignedAction) : (runtimeFold cfg p l).idx ≤ p.idx + l.length := by
  induction l generalizing p with
  | nil => exact Nat.le_refl _
  | cons st rest ih =>
    simp only [runtimeFold, List.length_cons]
    split
    · next es' _ => have := ih ⟨p.idx + 1, es'⟩; dsimp only at this; omega
    · have := ih p; omega

/-- Every logged submission was accepted by `runtimeStep` at some point
    of the fold.  Strategy: induction on the submissions; a logged
    entry is either the head (accepted at `p`) or logged by the rest. -/
@[api] theorem runtimeFoldLogged_accepted (cfg : RuntimeConfig) (p : ReplayPoint)
    (l : List SignedAction) (st : SignedAction) (hmem : st ∈ runtimeFoldLogged cfg p l) :
    ∃ (es : ExtendedState) (idx : Nat) (es' : ExtendedState),
      runtimeStep cfg es idx st = .ok es' := by
  induction l generalizing p with
  | nil => simp [runtimeFoldLogged] at hmem
  | cons hd rest ih =>
    simp only [runtimeFoldLogged] at hmem
    split at hmem
    · rename_i es' hok
      rcases List.mem_cons.mp hmem with heq | hrest
      · subst heq; exact ⟨p.state, p.idx, es', hok⟩
      · exact ih _ hrest
    · exact ih p hmem

/-- The state a runtime reaches from `genesis` after the submissions
    `log`, starting at log index 0. -/
def runtimeReplay (cfg : RuntimeConfig) (genesis : ExtendedState)
    (log : List SignedAction) : ExtendedState :=
  (runtimeFold cfg ⟨0, genesis⟩ log).state

/-- The fold over a concatenation is the fold over the second part
    from where the first part ended.  Strategy: induction on the first
    list, generalising the starting point. -/
theorem runtimeFold_append (cfg : RuntimeConfig) (p : ReplayPoint)
    (l₁ l₂ : List SignedAction) :
    runtimeFold cfg p (l₁ ++ l₂) = runtimeFold cfg (runtimeFold cfg p l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => rfl
  | cons st rest ih =>
    simp only [List.cons_append, runtimeFold]
    split <;> exact ih _

/-- `runtimeReplay` over a concatenation continues the fold from the
    point the first part reached. -/
@[api] theorem runtimeReplay_append (cfg : RuntimeConfig) (genesis : ExtendedState)
    (l₁ l₂ : List SignedAction) :
    runtimeReplay cfg genesis (l₁ ++ l₂) =
      (runtimeFold cfg (runtimeFold cfg ⟨0, genesis⟩ l₁) l₂).state := by
  unfold runtimeReplay
  rw [runtimeFold_append]

/-- Replaying one more accepted submission is one more `runtimeStep`
    at the index the prefix reached. -/
@[api] theorem runtimeReplay_snoc_ok (cfg : RuntimeConfig) (genesis : ExtendedState)
    (log : List SignedAction) (st : SignedAction) (es' : ExtendedState)
    (hok : runtimeStep cfg (runtimeReplay cfg genesis log)
             (runtimeFold cfg ⟨0, genesis⟩ log).idx st = .ok es') :
    runtimeReplay cfg genesis (log ++ [st]) = es' := by
  rw [runtimeReplay_append]
  unfold runtimeReplay at hok
  simp only [runtimeFold, hok]

end Runtime
end LegalKernel
