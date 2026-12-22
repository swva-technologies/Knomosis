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
(Workstream H WU H.1.2).

`recomputeCommitment es st idx` is the commitment of the state one
step produces: `commitExtendedState` of `productionApplyBudget`, the
total form of the runtime's entry point.  The L1 step VM reaches the
same root cell by cell (`Terminate.stepMultiPostRoot_eq_commit_post`), and
the cross-stack corpus checks the two byte for byte.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.Disputes.Evidence
import LegalKernel.FaultProof.Cell
import LegalKernel.FaultProof.StateCells
import LegalKernel.FaultProof.StepVariants
import LegalKernel.FaultProof.ProductionApply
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
  commitExtendedState (stepFunction es st l2LogIndex)

end FaultProof
end LegalKernel
