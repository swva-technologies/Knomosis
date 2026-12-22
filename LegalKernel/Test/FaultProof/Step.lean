-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.FaultProof.Step — value-level tests for the
`KernelStep` type and `kernelStepApply` semantics.

These used to run on a hand-built step with an EMPTY opening bundle,
which the old `kernelStepApply` accepted (`verifyCellProofs` is
`List.all`, vacuously true on `[]`).  The verifier re-derives the cell
list and every one of the twenty-five variants writes the signer's
nonce and epoch budget, so an empty bundle now fails the shape check —
and a step has to be a REAL one, over a real state, to be applied at
all.  That is what makes the chain tests below thread genuine roots
rather than values the test put there itself.
-/

import LegalKernel.FaultProof.Step
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.FaultProof
open LegalKernel.Runtime (hashBytes)
open LegalKernel.Authority
open LegalKernel.Test

namespace LegalKernel.Test.FaultProof.Step

/-- A populated state with a policy whose free tier admits a consume. -/
private def base : ExtendedState :=
  let st : LegalKernel.State :=
    { balances := (∅ : Std.TreeMap ResourceId BalanceMap compare).insert 1
                    ((((∅ : BalanceMap).insert 7 100).insert 8 40).insert 9 25) }
  { base          := st
  , nonces        := { next := (∅ : Std.TreeMap ActorId Nonce compare).insert 7 3 }
  , registry      := (∅ : KeyRegistry).insert 7 (ByteArray.mk #[1, 2, 3])
  , bridge        := { LegalKernel.Bridge.BridgeState.empty with nextWdId := 5 }
  , epochBudgets  := (∅ : EpochBudgetState).insert 7
                       { lastSeenEpoch := 2, budgetBalance := 50 }
  , budgetPolicy  := .bounded 100 1 2 0 }

private def someSignedAction : SignedAction :=
  { action := .transfer 1 7 8 30, signer := 7, nonce := 3, sig := ByteArray.empty }

/-- The canonical step from `base`, and the state it advances to. -/
private def firstStep : KernelStep := buildKernelStep hashBytes base someSignedAction 0

private def afterFirst : ExtendedState :=
  productionApplyBudget base someSignedAction 0

/-- Tests for the `KernelStep` data type and `kernelStepApply`. -/
def tests : List TestCase :=
  [ { name := "kernelStepApply computes the canonical step's post-root"
    , body := do
        -- The step VM's whole job, on a real step.  It is `some`, and
        -- it is the root the honest sequencer publishes.
        match kernelStepApply hashBytes firstStep with
        | none   => assert false "the canonical step must apply"
        | some c =>
          assertEq (expected := (commitExtendedState afterFirst).toList)
            (actual := c.toList)
            "kernelStepApply lands on the published post-root"
    }
  , { name := "kernelStepApply does NOT return the claim"
    , body := do
        -- The regression for the original vacuity: the body used to
        -- return `step.postStateCommit` verbatim, so a responder could
        -- carry any claim and win.  Feed it a step whose claim is
        -- nonsense and check the output ignores it.
        let lying : KernelStep := { firstStep with
          postStateCommit := ByteArray.mk (Array.replicate 32 (0xEE : UInt8)) }
        assertEq (expected := kernelStepApply hashBytes firstStep |>.map ByteArray.toList)
          (actual := kernelStepApply hashBytes lying |>.map ByteArray.toList)
          "the claim must not influence the computed root"
    }
  , { name := "an empty opening bundle is REFUSED"
    , body := do
        -- It used to verify vacuously.  The multiproof frontier always
        -- leads with the budget-policy cell, so it is never
        -- empty and an empty submission fails the shape check before a
        -- byte of the wire is read.
        let empty : KernelStep := { firstStep with
          bundle := { firstStep.bundle with cells := [] } }
        assertEq (expected := true) (actual := (kernelStepApply hashBytes empty).isNone)
          "an empty bundle must not apply"
    }
  , { name := "API stability: kernelStepApply is the verifier"
    , body := do
        let _proof : ∀ (es : ExtendedState) (st : SignedAction) (idx : Nat),
            kernelStepApply hashBytes (buildKernelStep hashBytes es st idx)
              = verifierPostRootMulti (commitExtendedState es) st.action
                  st.signer idx (stepMultiBundle es st) :=
          fun es st idx => kernelStepApply_canonical es st idx
        pure ()
    }
  ]

end LegalKernel.Test.FaultProof.Step
