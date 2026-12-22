-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.Step — `KernelStep`, `kernelStepApply`,
and the multi-step composition machinery (Workstream H §12 /
WUs H.1.1 + H.1.2 + H.1.6).

A `KernelStep` is the first-class data form of one kernel step's
inputs and outputs: pre-state commit + signed action + post-state
commit + per-cell Merkle proofs.  This is what the L1 step VM
(`KnomosisStepVM.executeStep`) consumes when bisection narrows to a
single disputed step.

This module ships the type and the basic `kernelStepApply`
function.

This module is **not** part of the trusted computing base.  Bugs
here would weaken the L1 fault-proof game's correctness but
cannot violate any kernel invariant.
-/

import LegalKernel.Authority.SignedAction
import LegalKernel.FaultProof.Coherence
import LegalKernel.FaultProof.Cell
import LegalKernel.FaultProof.StateCells
import LegalKernel.FaultProof.Terminate

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority

variable {H : ByteArray → ByteArray}

/-! ## `KernelStep` (§12.1.1) -/

/-- The inputs and outputs of one kernel step.  Sufficient for
    the L1 step VM to verify the step's correctness given Merkle
    proofs for the touched cells.

    `preStateCommit` and `postStateCommit` are 32-byte hashes
    binding the pre-state and the claimed post-state.
    `signedAction` is the action being applied.  `cellProofs` is
    the per-cell Merkle proof bundle for each cell the step
    reads or writes (the L1 step VM consults this to load the
    relevant cells without holding the full state). -/
structure KernelStep where
  /-- The 32-byte commit of the pre-state. -/
  preStateCommit  : StateCommit
  /-- The signed action being applied. -/
  signedAction    : SignedAction
  /-- The 32-byte commit of the claimed post-state. -/
  postStateCommit : StateCommit
  /-- The entry's log index: the one the runtime applies it at.  A
      withdrawal records it and the budget epoch turns on it.  On L1
      the game supplies `g.low.idx` rather than reading it from the
      caller. -/
  l2LogIndex      : Nat
  /-- The step's DEDUPLICATING PRE-ROOT MULTIPROOF: the frontier's
      cells with their proven pre-values, in any order, and the single
      shared wire. -/
  bundle          : MultiBundle
  deriving Repr

/-! ## `kernelStepApply` (§12.1.2)

`kernelStepApply` is the Lean model of
`KnomosisFaultProofGame.terminateOnSingleStep`'s call into the step
VM: it folds the step's DERIVED cell writes into the pre-state root
and returns the post-state root.

It routes through `verifierPostRootMulti`, which is what
`KnomosisStepVMRoot.executeStepToRootMulti` computes: the cell list and
every cell's value DERIVED from the proven pre-values, then folded.
A responder supplies openings, not values. -/

/-- The Merkle-state-aware step function.  Given the pre-state ROOT,
    the action, the log index and the step's multiproof bundle,
    **compute** the post-state root.

    Returns `none` on any refusal: a non-adjudicable action, a
    bundle whose cells are not the step's frontier, a missing or
    malformed pre-value, or a wire whose pre side does not reproduce
    the pre-root.  A failing law precondition is NOT a refusal —
    it is a no-op, and the fold still lands on the resulting root.

    `step.postStateCommit` is deliberately **not** consulted: it is
    the claim under dispute, and a function that returned it would
    make the single-step adjudication self-affirming. -/
def kernelStepApply (H : ByteArray → ByteArray) (step : KernelStep) : Option StateCommit :=
  verifierPostRootMultiWith H step.preStateCommit step.signedAction.action
    step.signedAction.signer step.l2LogIndex step.bundle

/-- `kernelStepApply` agrees with the claim exactly when the claim is
    the root the fold reaches.  The correctness of the claim is an
    explicit hypothesis rather than something the function assumes —
    folding it into the definition is what made the adjudication
    vacuous. -/
theorem kernelStepApply_eq_claim_iff_correct (step : KernelStep) :
    kernelStepApply H step = some step.postStateCommit ↔
      verifierPostRootMultiWith H step.preStateCommit step.signedAction.action
        step.signedAction.signer step.l2LogIndex
        step.bundle = some step.postStateCommit :=
  Iff.rfl

/-- A step that returns a root was given a well-shaped bundle. -/
theorem bundleShapeOk_of_kernelStepApply {step : KernelStep} {r : StateCommit}
    (h : kernelStepApply H step = some r) :
    bundleShapeOk H step.preStateCommit step.signedAction.action
      step.signedAction.signer step.bundle = true := by
  unfold kernelStepApply verifierPostRootMultiWith at h
  split at h
  · next h_ok => exact (Bool.and_eq_true_iff.mp h_ok).2
  · cases h

/-- **An empty bundle is refused.**  Every step writes the signer's
    nonce and epoch budget, so the verifier's cell list is never empty
    and an empty bundle fails the shape check. -/
theorem kernelStepApply_empty_bundle_refused
    (pre : StateCommit) (sa : SignedAction) (claim : StateCommit)
    (idx : Nat) (wire : SmtMultiProof) :
    kernelStepApply H
        { preStateCommit := pre, signedAction := sa,
          postStateCommit := claim, l2LogIndex := idx,
          bundle := { cells := [], proof := wire } } = none := by
  unfold kernelStepApply verifierPostRootMultiWith
  -- The frontier leads with the budget-policy cell on every variant, so
  -- it is never empty and an empty submission fails the shape check.
  simp [bundleShapeOk, verifierWriteCells, frontierShapeOk_nil_of_cons]

/-! ## Decidability -/

/-- Named decidable instance for `kernelStepApply step = some commit`. -/
instance instDecidableKernelStepApplySome
    (step : KernelStep) (commit : StateCommit) :
    Decidable (kernelStepApply H step = some commit) :=
  inferInstance

/-! ## The canonical `KernelStep` -/

/-- The canonical `KernelStep` derived from a pre-state + signed
    action.  This is what the responding party builds for
    `terminateOnSingleStep`. -/
def buildKernelStep (H : ByteArray → ByteArray) 
    (es : ExtendedState) (st : SignedAction) (l2LogIndex : Nat) : KernelStep where
  preStateCommit  := commitExtendedStateWith H es
  signedAction    := st
  postStateCommit := commitExtendedStateWith H (stepFunction es st l2LogIndex)
  l2LogIndex      := l2LogIndex
  bundle          := stepMultiBundleWith H es st

/-- **The canonical step's `kernelStepApply` IS the verifier on the
    honest bundle.**

    This is the statement that ties the Lean game model to the L1
    contract: the right-hand side is exactly what
    `KnomosisStepVMRoot.executeStepToRootMulti` computes, argument for
    argument, and the openings are the ones
    `TerminateBundle.buildTerminateBundle` emits.

    `verifierPostRootMulti_complete` says that verifier lands on the
    root the honest sequencer published. -/
theorem kernelStepApply_canonical
    (es : ExtendedState) (st : SignedAction) (l2LogIndex : Nat) :
    kernelStepApply H (buildKernelStep H es st l2LogIndex) =
      verifierPostRootMultiWith H (commitExtendedStateWith H es) st.action st.signer
        l2LogIndex (stepMultiBundleWith H es st) := rfl

end FaultProof
end LegalKernel
