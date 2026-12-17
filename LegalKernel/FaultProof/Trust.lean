-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.Trust — composite trust-model upgrade
theorems for Workstream H.

This module consolidates the load-bearing trust-model theorems
(#232 composite, #233 inequality form, #257 single-honest-
challenger composite, #266 terminal-disagreement-implies-
sequencer-loss).

The disagreement-persistence machinery (per-round) lives in
`Honesty.lean`.  The trace-level composites that chained it with
the former `Convergence.lean` were deleted by remediation unit
GM.1: they ranged over `ResponseTrace`, a trace type admitting the
empty trace, so they held vacuously.  The multi-round statement is
rebuilt over the dispute-protocol model by workstream EP.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.FaultProof.Honesty

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Disputes
open LegalKernel.Runtime

/-! ## #266 — Terminal disagreement implies sequencer loss

The crux: at the terminal (single-step) range, an honest
challenger's disagreement-with-truth invariant means the
sequencer's claimed `range.high.commit` differs from truth.
The L1 step VM (per #225 coherence) recomputes the truth at
single-step termination, so the contract rules against the
sequencer.

The Lean-side content here is the inequality of the claimed
post-commit and the truth. -/

/-- #266 — Terminal disagreement implies the sequencer's claim
    at the terminal range's high index differs from truth.  This
    is a **direct projection** of the second conjunct of the
    `inDisagreementWithTruth` invariant: by definition, that
    invariant carries `high.commit ≠ truth high.idx`.  The
    composition with the L1 step VM's coherence theorem (#225,
    in `Coherence.lean`) is what establishes the L1 contract's
    rule-against-sequencer outcome at termination; this theorem
    only ships the type-level inequality. -/
theorem terminal_disagreement_implies_sequencer_claim_wrong
    (truth : LogIndex → StateCommit)
    (gs : LegalKernel.FaultProof.GameState)
    (h_disagree : inDisagreementWithTruth truth gs) :
    gs.range.high.commit ≠ truth gs.range.high.idx :=
  h_disagree.2

/-- #266 strengthened — the corollary in the contrapositive
    form: if the sequencer's high-commit equals the truth at
    `range.high.idx`, then the disagreement invariant has
    already broken (which an honest player never lets happen). -/
theorem sequencer_high_truthful_breaks_disagreement
    (truth : LogIndex → StateCommit)
    (gs : LegalKernel.FaultProof.GameState)
    (h_high_truthful : gs.range.high.commit = truth gs.range.high.idx) :
    ¬ inDisagreementWithTruth truth gs := by
  intro ⟨_, h_neq⟩
  exact h_neq h_high_truthful

/-! ## #233 — Inequality form (the standalone version)

`#233_state_root_invalidity_inequality` packages the wrongness
claim in a standalone form.  Used downstream by the `Witness`
module to construct the propositional witness without requiring
the caller to repeat the disagreement-trifecta proof. -/

/-- #233 — Inequality form: if the sequencer's submitted state
    root differs from the truth at `revertFromIdx`, then the
    canonical commit (`truth revertFromIdx`) is provably distinct
    from the sequencer's claim.  Trivially true; the value of
    this theorem is documenting the standalone inequality form
    that downstream witness construction depends on. -/
theorem state_root_invalidity_inequality
    (truth : LogIndex → StateCommit)
    (revertFromIdx : LogIndex) (sequencerClaim : StateCommit)
    (h_wrong : sequencerClaim ≠ truth revertFromIdx) :
    truth revertFromIdx ≠ sequencerClaim := by
  intro h_eq
  exact h_wrong h_eq.symm

/-- #233 corollary — the dispatch from the disagreement
    invariant at terminal range to the standalone inequality.
    Provides the bridge from the game-state-level trifecta to
    the witness-level state-root inequality. -/
theorem disagreement_to_state_root_invalidity
    (truth : LogIndex → StateCommit)
    (gs : LegalKernel.FaultProof.GameState)
    (h_disagree : inDisagreementWithTruth truth gs) :
    truth gs.range.high.idx ≠ gs.range.high.commit := by
  intro h_eq
  exact h_disagree.2 h_eq.symm

end FaultProof
end LegalKernel
