-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.Coherence — the per-step reference commitment
and the canonical cell-proof bundle (Workstream H WUs H.1.2 + H.1.3).

`recomputeCommitment es st idx` is the commitment of the state one
step produces: `commitExtendedState` of `productionApplyBudget`, the
total form of the runtime's entry point.  The L1 step VM reaches the
same root cell by cell (`Terminate.stepMultiFold_eq_commit_post`), and
the cross-stack corpus checks the two byte for byte.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.Disputes.Evidence
import LegalKernel.FaultProof.Cell
import LegalKernel.FaultProof.Commit
import LegalKernel.FaultProof.StepVariants
import LegalKernel.FaultProof.ProductionApply
import LegalKernel.FaultProof.Verify
import LegalKernel.Runtime.LogFile

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Disputes
open LegalKernel.Runtime

/-! ## `recomputeCommitment` -/

/-- The commitment of the state one step produces.

    The step is `productionApplyBudget`, the total form of the entry
    point the runtime advances state through; wherever that entry point
    admits, it returns exactly this state
    (`apply_bridge_admissible_with_budget_eq`).  The `l2LogIndex` is the
    step's own position in the log, which the bridge leg records on a
    withdrawal. -/
def recomputeCommitment
    (es : ExtendedState) (st : SignedAction) (l2LogIndex : Nat) : StateCommit :=
  commitExtendedState (productionApplyBudget es st l2LogIndex)

/-! ## Reduction lemmas -/

/-- `recomputeCommitment`'s defining equation, as a rewrite rule.

    Stated because `rfl` between it and its unfolding is not cheap:
    both sides mention `commitExtendedState`, whose body is the
    depth-256 SMT recursion, and the elaborator will try to evaluate
    that before noticing the two sides share a head. -/
theorem recomputeCommitment_def
    (es : ExtendedState) (st : SignedAction) (l2LogIndex : Nat) :
    recomputeCommitment es st l2LogIndex
      = commitExtendedState (productionApplyBudget es st l2LogIndex) := rfl

/-! ## The canonical cell-proof bundle

`buildCellProofsForAction` is the full canonical bundle for a
state + action: one cell proof per required cell tag, every
witness state equal to the pre-state.

The `KernelStep` layer built on top of it — `buildKernelStep`,
`buildKernelStep_verifies`, and the `kernelStepApply` reduction —
lives in `Step.lean`, not here.  `kernelStepApply` computes its
result through `StepVMCoherence.stepVMHash`, so `Step` imports
`StepVMCoherence`, which imports `Observer`, which imports this
module.  Keeping `KernelStep`-shaped declarations here would
require `Coherence` to import `Step` and close the cycle. -/

/-- Build the full canonical cell-proof bundle for a state +
    action: one cell proof per required cell tag, all witness
    states equal to the pre-state.

    Each proof carries its **SMT opening** in `proofData`
    (`buildCellProofWithOpening`), not just the witness state.  The
    witness state is what the Lean-side `verifyCellProof` checks
    against; the opening is what an L1 verifier — which cannot hold an
    `ExtendedState` — needs in order to check the same cell against the
    published root.  Emitting both keeps the two verifiers checking one
    bundle rather than two shapes. -/
def buildCellProofsForAction
    (es : ExtendedState) (st : SignedAction) : CellProofBundle :=
  { proofs := (Authority.Action.requiredCells st.action st.signer).map
                (fun t => buildCellProofWithOpening es t) }

/-- The canonical bundle verifies against the pre-state commit. -/
theorem buildCellProofsForAction_verifies
    (es : ExtendedState) (st : SignedAction) :
    verifyCellProofs (commitExtendedState es)
      (buildCellProofsForAction es st) = true := by
  unfold buildCellProofsForAction
  exact verifyCellProofs_complete_for_opening_bundle es _

end FaultProof
end LegalKernel
