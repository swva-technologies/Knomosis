-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.LawClassification — `IsConservative` /
`IsMonotonic` classification for the two fault-proof action
constructors.

Workstream H §12.1.  Both `faultProofChallenge` and
`faultProofResolution` compile to `Laws.freezeResource 0` at the
kernel level (advisory L2 actions whose authoritative effect lives
in the L1 game contract).  Mirrors the Phase-6 dispute-pipeline
pattern (`Disputes.LawClassification`): identification lemmas
followed by typeclass instances followed by a composite summary
theorem.

Lets deployments include the fault-proof pipeline alongside
existing `ConservativeLawSet` / `MonotonicLawSet` typeclass
firewalls without breaking either invariant — the kernel-level
state advance for any fault-proof action is identity, so no
supply change can occur.

This module is **not** part of the trusted computing base.  Bugs
here would be type-level only (the typeclass synthesis would fail
or succeed wrongly); the kernel's invariant proofs are unaffected.
-/

import LegalKernel.Authority.Action
import LegalKernel.Conservation
import LegalKernel.Disputes.Types
import LegalKernel.Laws.Freeze
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Laws

/-! ## Identification lemmas -/

/-- Workstream H: `Action.faultProofChallenge` compiles to
    `Laws.freezeResource 0`.  The `bindingHash` /
    `disputedStartIdx` / `disputedEndIdx` / `challengerCommit`
    fields are payload only; they don't affect the kernel-level
    transition. -/
@[api] theorem faultProofChallenge_toTransition_eq_freezeResource_zero
    (bh : ByteArray) (sIdx eIdx : Disputes.LogIndex)
    (cc : ByteArray) (signer : ActorId) :
    Action.toTransition (.faultProofChallenge bh sIdx eIdx cc) signer =
      Laws.freezeResource 0 := rfl

/-- Workstream H: `Action.faultProofResolution` compiles to
    `Laws.freezeResource 0`. -/
@[api] theorem faultProofResolution_toTransition_eq_freezeResource_zero
    (bh : ByteArray) (gid : Nat) (winner : ActorId)
    (rfi : Disputes.LogIndex) (signer : ActorId) :
    Action.toTransition (.faultProofResolution bh gid winner rfi) signer =
      Laws.freezeResource 0 := rfl

/-! ## `IsConservative` instances -/

/-- The compiled transition for `.faultProofChallenge` is
    conservative — the kernel-level advance is identity, so no
    resource's total supply changes. -/
instance faultProofChallenge_compiled_isConservative
    (bh : ByteArray) (sIdx eIdx : Disputes.LogIndex)
    (cc : ByteArray) (signer : ActorId) :
    IsConservative (Action.toTransition
                      (.faultProofChallenge bh sIdx eIdx cc) signer) := by
  rw [faultProofChallenge_toTransition_eq_freezeResource_zero]
  exact freezeResource_isConservative 0

/-- The compiled transition for `.faultProofResolution` is
    conservative. -/
instance faultProofResolution_compiled_isConservative
    (bh : ByteArray) (gid : Nat) (winner : ActorId)
    (rfi : Disputes.LogIndex) (signer : ActorId) :
    IsConservative (Action.toTransition
                      (.faultProofResolution bh gid winner rfi) signer) := by
  rw [faultProofResolution_toTransition_eq_freezeResource_zero]
  exact freezeResource_isConservative 0

/-! ## `IsMonotonic` instances -/

/-- The compiled transition for `.faultProofChallenge` is monotonic. -/
instance faultProofChallenge_compiled_isMonotonic
    (bh : ByteArray) (sIdx eIdx : Disputes.LogIndex)
    (cc : ByteArray) (signer : ActorId) :
    IsMonotonic (Action.toTransition
                   (.faultProofChallenge bh sIdx eIdx cc) signer) := by
  rw [faultProofChallenge_toTransition_eq_freezeResource_zero]
  exact freezeResource_isMonotonic 0

/-- The compiled transition for `.faultProofResolution` is monotonic. -/
instance faultProofResolution_compiled_isMonotonic
    (bh : ByteArray) (gid : Nat) (winner : ActorId)
    (rfi : Disputes.LogIndex) (signer : ActorId) :
    IsMonotonic (Action.toTransition
                   (.faultProofResolution bh gid winner rfi) signer) := by
  rw [faultProofResolution_toTransition_eq_freezeResource_zero]
  exact freezeResource_isMonotonic 0

/-! ## Composite summary -/

/-- Workstream H summary: every fault-proof action constructor's
    compiled transition is both conservative and monotonic.  The
    four conjuncts are each typeclass-resolvable separately (see
    the `instance` declarations above); this theorem packages them
    for use in deployment-level proofs that want to assert "the
    fault-proof pipeline doesn't break my law-set's classification". -/
theorem fault_proof_pipeline_actions_classification (signer : ActorId) :
    (∀ bh sIdx eIdx cc,
        IsConservative (Action.toTransition
                          (.faultProofChallenge bh sIdx eIdx cc) signer)) ∧
    (∀ bh gid winner rfi,
        IsConservative (Action.toTransition
                          (.faultProofResolution bh gid winner rfi) signer)) ∧
    (∀ bh sIdx eIdx cc,
        IsMonotonic (Action.toTransition
                       (.faultProofChallenge bh sIdx eIdx cc) signer)) ∧
    (∀ bh gid winner rfi,
        IsMonotonic (Action.toTransition
                       (.faultProofResolution bh gid winner rfi) signer)) :=
  ⟨fun bh sIdx eIdx cc =>
      faultProofChallenge_compiled_isConservative bh sIdx eIdx cc signer,
   fun bh gid w rfi =>
      faultProofResolution_compiled_isConservative bh gid w rfi signer,
   fun bh sIdx eIdx cc =>
      faultProofChallenge_compiled_isMonotonic bh sIdx eIdx cc signer,
   fun bh gid w rfi =>
      faultProofResolution_compiled_isMonotonic bh gid w rfi signer⟩

end FaultProof
end LegalKernel
