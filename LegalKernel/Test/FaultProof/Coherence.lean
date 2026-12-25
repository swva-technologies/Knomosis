-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.FaultProof.Coherence — value-level tests for the
per-step reference commitment and the step's kernel leg.
-/

import LegalKernel.FaultProof.Coherence
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.FaultProof
open LegalKernel.Authority
open LegalKernel.Test

namespace LegalKernel.Test.FaultProof.Coherence

/-- A trivial signed action (freezeResource 0 — no-op at kernel
    level).  Used for shape tests. -/
private def trivialSignedAction : SignedAction :=
  { action := .freezeResource 0
  , signer := 1
  , nonce  := 0
  , sig    := ByteArray.empty, limits := {} }

/-- A `depositWithFee` signed action crediting actor 10 with 30 wei and
    paying 20 wei to the pools, 8 of them to the swap pool. -/
private def depositWithFeeSignedAction : SignedAction :=
  { action := .depositWithFee 10 30 20 42 8
  , signer := Bridge.bridgeActor
  , nonce  := 0
  , sig    := ByteArray.empty, limits := {} }

/-- A `topUpActionBudget` signed action: signer 50 buys itself 30
    units. -/
private def topUpActionBudgetSignedAction : SignedAction :=
  { action := .topUpActionBudget 50 30
  , signer := 50
  , nonce  := 0
  , sig    := ByteArray.empty, limits := {} }

/-- Tests for `recomputeCommitment` and the kernel leg of the step. -/
def tests : List TestCase :=
  [ { name := "recomputeCommitment is deterministic"
    , body := do
        let es := ExtendedState.empty
        let st := trivialSignedAction
        let r₁ := recomputeCommitment es st 0
        let r₂ := recomputeCommitment es st 0
        assertEq (expected := r₁) (actual := r₂)
                 "recomputeCommitment is deterministic"
    }
  , { name := "recomputeCommitment has 32-byte output"
    , body := do
        let es := ExtendedState.empty
        let st := trivialSignedAction
        let r := recomputeCommitment es st 0
        assertEq (expected := 32) (actual := r.size)
                 "recomputeCommitment is 32 bytes"
    }
  , { name := "the kernel leg of depositWithFee credits its three parties in ETH"
    , body := do
        let es : ExtendedState :=
          { ExtendedState.empty with
              base := LegalKernel.setBalance (LegalKernel.setBalance ExtendedState.empty.base 0 10 5) 1 10 77 }
        let post := kernelCoreApply es depositWithFeeSignedAction
        assertEq (expected := 35) (actual := LegalKernel.getBalance post.base 0 10) "recipient + 30"
        assertEq (expected := 12)
          (actual := LegalKernel.getBalance post.base 0 Bridge.gasPoolActor) "gas pool + (20 - 8)"
        assertEq (expected := 8)
          (actual := LegalKernel.getBalance post.base 0 Bridge.ammReserveActor) "swap pool + 8"
        assertEq (expected := 77) (actual := LegalKernel.getBalance post.base 1 10)
          "BOLD is untouched"
        assertEq (expected := 1) (actual := Authority.expectsNonce post Bridge.bridgeActor)
          "the signer's nonce advances"
    }
  , { name := "a deposit to the gas pool itself credits both legs to one cell"
    , body := do
        let st : SignedAction := { depositWithFeeSignedAction with
          action := .depositWithFee Bridge.gasPoolActor 30 20 99 0 }
        let post := kernelCoreApply ExtendedState.empty st
        assertEq (expected := 50)
          (actual := LegalKernel.getBalance post.base 0 Bridge.gasPoolActor) "30 + 20"
    }
  , { name := "the kernel leg of topUpActionBudget moves the units' price to the gas pool"
    , body := do
        let es : ExtendedState :=
          { ExtendedState.empty with
              base := LegalKernel.setBalance ExtendedState.empty.base 0 50 (100 * weiPerBudgetUnit) }
        let post := kernelCoreApply es topUpActionBudgetSignedAction
        assertEq (expected := 70 * weiPerBudgetUnit)
          (actual := LegalKernel.getBalance post.base 0 50) "signer - 30 units"
        assertEq (expected := 30 * weiPerBudgetUnit)
          (actual := LegalKernel.getBalance post.base 0 Bridge.gasPoolActor) "gas pool + 30 units"
        assertEq (expected := 1) (actual := Authority.expectsNonce post 50)
          "the signer's nonce advances"
    }
  , { name := "recomputeCommitment is the published root of the production step"
    , body := do
        let es : ExtendedState :=
          { ExtendedState.empty with
              base := LegalKernel.setBalance ExtendedState.empty.base 0 50 (100 * weiPerBudgetUnit) }
        for st in [depositWithFeeSignedAction, topUpActionBudgetSignedAction] do
          assertEq (expected := commitExtendedState (productionApplyBudget es st 0))
            (actual := recomputeCommitment es st 0) (repr st.action).pretty
    }
  ]

end LegalKernel.Test.FaultProof.Coherence
