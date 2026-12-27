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

1. decide `BridgeAdmissibleWith`;
2. apply the budget-gated bridge-aware step
   (`apply_bridge_admissible_with_budget`), whose `none` is a budget
   rejection.

`Runtime.Loop.processSignedActionWith` is this function plus the log
append, `Runtime.Loop.processPure` is it plus the log entry it would
write, and `Runtime.Replay.replayStepWith` is it plus the chain and
post-hash checks.  So the IO loop, the pure step, the replay tool and
the exporters (which replay through it) cannot disagree on the state.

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
open LegalKernel.Governance
open LegalKernel.Bridge

/-! ## Configuration -/

/-- Everything `runtimeStep` needs besides the state: the deployment's
    authority policy and identifier, and the signature verifier
    (`Verify` in production, `mockVerify` in tests).  None of it is state: a
    restart re-reads it from flags and sidecars (RX.7). -/
structure RuntimeConfig where
  /-- The signature verifier. -/
  verify       : PublicKey → ByteArray → Signature → Bool
  /-- The deployment's `AuthorityPolicy`. -/
  policy       : AuthorityPolicy
  /-- The deployment identifier bound into every signing input. -/
  deploymentId : ByteArray

/-! ## Errors -/

/-- Errors that `runtimeStep` (and so `processSignedAction`) can
    produce.  Each variant corresponds to an admissibility-clause
    failure. -/
inductive ProcessError where
  /-- The submitted `SignedAction` failed the base
      `BridgeAdmissibleWith` check (signature, nonce, authority, or a
      bridge conjunct), or the rooms, the swap rounds or the deals
      refused it (`nextGovernance`, `nextSwaps`, `nextDeals`).  The specific clause is not distinguished
      here; a deployment can compute the failing clause via the
      per-clause extractors in `Authority/SignedAction.lean`. -/
  | notAdmissible
  /-- The action was base-admissible, but its signer cannot pay for it
      or one of the gates in front of the budgets refused it
      (`widthGate`, `topUpGate`).
      Distinguished from `notAdmissible` so the runtime can surface
      the wire-stable `"InsufficientBudget"` reason (OQ-GP-3) across
      the `knomosis serve` boundary (`docs/abi.md` §8.2) instead of a
      generic exit-status string. -/
  | budgetRejected
  /-- The action would cost more than its signer agreed to, or comes after
      the last turn it may run in (`limitsGate`).  Signed again with other
      limits it may run. -/
  | pastLimits
  deriving Repr, DecidableEq

/-! ## The step -/

/-- The runtime's one pure step: admission decision and budgeted
    bridge-aware apply for the `SignedAction` `st` submitted at log
    index `idx`. -/
def runtimeStep (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat)
    (st : LedgerAction) : Except ProcessError ExtendedState :=
  if h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es st then
    match apply_bridge_admissible_with_budget cfg.verify cfg.policy cfg.deploymentId
            es st idx h with
    | some es' => .ok es'
    | none     =>
      match limitsGate st (turnOf idx), nextGovernance (turnOf idx) st.action st.signer es.governance,
          nextSwaps (turnOf idx) st.action st.signer es.base es.swaps,
          nextDeals (turnOf idx) st.action st.signer es.deals with
      | false, _, _, _               => .error .pastLimits
      | true, some _, some _, some _ => .error .budgetRejected
      | true, _, _, _                => .error .notAdmissible
  else
    .error .notAdmissible

/-- A successful step was admissible, and its result is the budgeted
    apply under that admissibility proof.  Strategy: unfold the `dite`;
    the negative branch is an error, and in the positive branch the
    `match` returns `.ok` only on `some`. -/
@[api] theorem runtimeStep_ok_iff (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : LedgerAction) :
    runtimeStep cfg es idx st = .ok es' ↔
      ∃ h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es st,
        apply_bridge_admissible_with_budget cfg.verify cfg.policy cfg.deploymentId
          es st idx h = some es' := by
  unfold runtimeStep
  split
  · rename_i h
    split
    · rename_i happ; simp [happ, h]
    · rename_i happ
      cases limitsGate st (turnOf idx) <;>
        cases nextGovernance (turnOf idx) st.action st.signer es.governance <;>
        cases nextSwaps (turnOf idx) st.action st.signer es.base es.swaps <;>
        cases nextDeals (turnOf idx) st.action st.signer es.deals <;> simp [happ]
  · rename_i h; simp [h]

/-! ## The fold -/

/-- A point in a run: the first position not used up, and the state
    reached. -/
structure ReplayPoint where
  /-- The next action stands here or later. -/
  idx   : Nat
  /-- The state reached. -/
  state : ExtendedState

/-- Fold `runtimeStep` over actions with their positions in the ledger's
    list, from `p`.  An accepted action advances the state and uses its
    position up.  A refused one is skipped, as the runtime never logs it,
    and so is one whose position was used up before. -/
def runtimeFold (cfg : RuntimeConfig) : ReplayPoint → List (Nat × LedgerAction) → ReplayPoint
  | p, [] => p
  | p, (pos, st) :: rest =>
    if p.idx ≤ pos then
      match runtimeStep cfg p.state pos st with
      | .ok es'  => runtimeFold cfg ⟨pos + 1, es'⟩ rest
      | .error _ => runtimeFold cfg p rest
    else runtimeFold cfg p rest

/-- The actions `runtimeFold` accepts, in order: exactly what the runtime
    appends to its log. -/
def runtimeFoldLogged (cfg : RuntimeConfig) :
    ReplayPoint → List (Nat × LedgerAction) → List LedgerAction
  | _, [] => []
  | p, (pos, st) :: rest =>
    if p.idx ≤ pos then
      match runtimeStep cfg p.state pos st with
      | .ok es'  => st :: runtimeFoldLogged cfg ⟨pos + 1, es'⟩ rest
      | .error _ => runtimeFoldLogged cfg p rest
    else runtimeFoldLogged cfg p rest

/-- **Induction along a fold.**  What holds at the end of every list, and
    carries over an accepted action and over a skipped one, holds of every
    run and of what it logs.  Strategy: induction on the list, with the
    fold's cases. -/
theorem runtimeFold_induction {cfg : RuntimeConfig}
    {motive : ReplayPoint → ReplayPoint → List LedgerAction → Prop}
    (nil : ∀ p, motive p p [])
    (step : ∀ p pos st es' q logged, p.idx ≤ pos → runtimeStep cfg p.state pos st = .ok es' →
      motive ⟨pos + 1, es'⟩ q logged → motive p q (st :: logged))
    (p : ReplayPoint) (l : List (Nat × LedgerAction)) :
    motive p (runtimeFold cfg p l) (runtimeFoldLogged cfg p l) := by
  induction l generalizing p with
  | nil => exact nil p
  | cons e rest ih =>
    obtain ⟨pos, st⟩ := e
    simp only [runtimeFold, runtimeFoldLogged]
    split
    · next h_pos =>
      split
      · next es' hok => exact step p pos st es' _ _ h_pos hok (ih _)
      · exact ih p
    · exact ih p

/-- A run uses up at least one position for each action it logs. -/
@[api] theorem runtimeFold_idx_ge (cfg : RuntimeConfig) (p : ReplayPoint)
    (l : List (Nat × LedgerAction)) :
    p.idx + (runtimeFoldLogged cfg p l).length ≤ (runtimeFold cfg p l).idx :=
  runtimeFold_induction (motive := fun p q logged => p.idx + logged.length ≤ q.idx)
    (fun _ => Nat.le_refl _)
    (fun p pos _ _ q logged h_pos _ (ih : pos + 1 + logged.length ≤ q.idx) =>
      show p.idx + (logged.length + 1) ≤ q.idx by omega) p l

/-- A run ends no later than after the last position in its list. -/
@[api] theorem runtimeFold_idx_le (cfg : RuntimeConfig) (p : ReplayPoint)
    (l : List (Nat × LedgerAction)) (bound : Nat) (h_start : p.idx ≤ bound)
    (h : ∀ e ∈ l, e.1 < bound) : (runtimeFold cfg p l).idx ≤ bound := by
  induction l generalizing p with
  | nil => exact h_start
  | cons e rest ih =>
    obtain ⟨pos, st⟩ := e
    have h_rest := fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [runtimeFold]
    split
    · split
      · exact ih _ (h (pos, st) List.mem_cons_self) h_rest
      · exact ih p h_start h_rest
    · exact ih p h_start h_rest

/-- Every logged action was accepted by `runtimeStep` at some point of the
    fold. -/
@[api] theorem runtimeFoldLogged_accepted (cfg : RuntimeConfig) (p : ReplayPoint)
    (l : List (Nat × LedgerAction)) (st : LedgerAction)
    (hmem : st ∈ runtimeFoldLogged cfg p l) :
    ∃ (es : ExtendedState) (idx : Nat) (es' : ExtendedState),
      runtimeStep cfg es idx st = .ok es' :=
  runtimeFold_induction
    (motive := fun _ _ logged => ∀ st ∈ logged, ∃ es idx es', runtimeStep cfg es idx st = .ok es')
    (fun _ _ h => nomatch h)
    (fun p pos _ es' _ _ _ hok ih st hmem => by
      rcases List.mem_cons.mp hmem with rfl | h
      · exact ⟨p.state, pos, es', hok⟩
      · exact ih st h) p l st hmem

/-- Every logged action was in the list. -/
theorem runtimeFoldLogged_mem {cfg : RuntimeConfig} {p : ReplayPoint}
    {l : List (Nat × LedgerAction)} {st : LedgerAction} (h : st ∈ runtimeFoldLogged cfg p l) :
    ∃ e ∈ l, e.2 = st := by
  induction l generalizing p with
  | nil => nomatch h
  | cons e rest ih =>
    have later {p : ReplayPoint} (h : st ∈ runtimeFoldLogged cfg p rest) :
        ∃ e' ∈ e :: rest, e'.2 = st :=
      (ih h).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    simp only [runtimeFoldLogged] at h
    split at h
    · split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨e, List.mem_cons_self, rfl⟩
        · exact later h
      · exact later h
    · exact later h

/-- The state a runtime reaches from `genesis` over `log`. -/
def runtimeReplay (cfg : RuntimeConfig) (genesis : ExtendedState)
    (log : List (Nat × LedgerAction)) : ExtendedState :=
  (runtimeFold cfg ⟨0, genesis⟩ log).state

/-- The fold over a concatenation is the fold over the second part from
    where the first part ended.  Strategy: induction on the first list,
    generalising the starting point. -/
theorem runtimeFold_append (cfg : RuntimeConfig) (p : ReplayPoint)
    (l₁ l₂ : List (Nat × LedgerAction)) :
    runtimeFold cfg p (l₁ ++ l₂) = runtimeFold cfg (runtimeFold cfg p l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, runtimeFold]
    repeat' split
    all_goals exact ih _

/-- `runtimeReplay` over a concatenation continues the fold from the
    point the first part reached. -/
@[api] theorem runtimeReplay_append (cfg : RuntimeConfig) (genesis : ExtendedState)
    (l₁ l₂ : List (Nat × LedgerAction)) :
    runtimeReplay cfg genesis (l₁ ++ l₂) =
      (runtimeFold cfg (runtimeFold cfg ⟨0, genesis⟩ l₁) l₂).state := by
  unfold runtimeReplay
  rw [runtimeFold_append]

/-- Replaying one more accepted action, at a position not used up, is one
    more `runtimeStep`. -/
@[api] theorem runtimeReplay_snoc_ok (cfg : RuntimeConfig) (genesis : ExtendedState)
    (log : List (Nat × LedgerAction)) (pos : Nat) (st : LedgerAction) (es' : ExtendedState)
    (h_pos : (runtimeFold cfg ⟨0, genesis⟩ log).idx ≤ pos)
    (hok : runtimeStep cfg (runtimeReplay cfg genesis log) pos st = .ok es') :
    runtimeReplay cfg genesis (log ++ [(pos, st)]) = es' := by
  rw [runtimeReplay_append]
  unfold runtimeReplay at hok
  simp only [runtimeFold, ite_eq_left h_pos, hok]

end Runtime
end LegalKernel
