-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.Admissible — Workstream C.0 acceptance tests.

Drives the `BridgeAdmissibleWith` predicate, the
`apply_bridge_admissible_with` entry point, and the
`applyActionToBridgeState` helper at term-level + value-level.

Term-level API stability is checked via `#check`-shape `let _proof
:= @theorem_name; pure ()` patterns: the elaborator forces
`theorem_name`'s signature to match the binding's expected type,
so a signature drift fails the test at build time before the
`IO Unit` body even runs.
-/

import LegalKernel.Bridge.Admissible
import LegalKernel.FaultProof.StepVariants
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.Bridge
open LegalKernel.Authority
open LegalKernel.Test

namespace LegalKernel.Test.Bridge.AdmissibleTests

/-- Tests for the bridge admissibility layer. -/
def tests : List TestCase :=
  [ { name := "applyActionToBridgeState counts deposits of both kinds"
    , body := do
        let bs := [Action.deposit 1 10 100 0, .depositWithFee 10 50 50 1 20].foldl
          (applyActionToBridgeState · · 0) BridgeState.empty
        assertEq (expected := 2) (actual := bs.nextDeposit) "both counted"
        assertEq (expected := 0) (actual := bs.pending.size) "nothing is withdrawn"
    }
  , { name := "applyActionToBridgeState: topUpActionBudget is identity"
    , body := do
        -- topUpActionBudget is user-initiated, no L1 attestation, so
        -- it MUST NOT mutate BridgeState.
        let bs := applyActionToBridgeState BridgeState.empty
                    (.topUpActionBudget 10 50) 0
        assertEq (expected := (0 : Nat)) (actual := bs.nextDeposit) "no deposit counted"
        assertEq (expected := (0 : Nat)) (actual := bs.nextWdId) "nextWdId unchanged"
    }
  , { name := "applyActionToBridgeState: withdraw appends to pending"
    , body := do
        let bs := applyActionToBridgeState BridgeState.empty
                    (.withdraw 1 10 50 EthAddress.zero 2) 0
        assertEq (expected := (1 : Nat)) (actual := bs.nextWdId) "nextWdId bumped"
        assertEq (expected := (1 : Nat)) (actual := bs.pending.size) "pending size"
    }
  , { name := "applyActionToBridgeState: transfer is identity"
    , body := do
        let bs := applyActionToBridgeState BridgeState.empty (.transfer 1 2 3 4) 0
        assertEq (expected := (0 : Nat)) (actual := bs.nextWdId) "unchanged"
    }
  , { name := "Two withdrawals get sequential ids 0, 1"
    , body := do
        let bs0 := applyActionToBridgeState BridgeState.empty
                     (.withdraw 1 10 50 EthAddress.zero 2) 0
        let bs1 := applyActionToBridgeState bs0
                     (.withdraw 1 11 75 EthAddress.zero 2) 1
        assertEq (expected := (2 : Nat)) (actual := bs1.nextWdId) "next is 2"
        assertEq (expected := (2 : Nat)) (actual := bs1.pending.size) "pending size 2"
    }
  -- The cell a deposit declares it writes is the one the step moves.
  , { name := "depositWithFee writes the deposit counter"
    , body := do
        let action : Action := .depositWithFee 10 30 20 0 5
        assertThat ((action.writeCells 7).contains .bridgeNextDeposit) "declared"
        assertEq (expected := 1)
          (actual := (applyActionToBridgeState BridgeState.empty action 0).nextDeposit) "moved"
    }
  -- Term-level API checks: `#check`-shape elaboration tests that
  -- catch any signature drift in the named theorems at build time.
  , { name := "apply_admissible_with_preserves_bridge: term-level API"
    , body := do
        let _t : ∀ (verify : PublicKey → ByteArray → Signature → Bool)
                   (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
                   (st : LedgerAction) (h : AdmissibleWith verify P d es st),
                   (apply_admissible_with verify P d es st h).bridge = es.bridge :=
          apply_admissible_with_preserves_bridge
        pure ()
    }
  , { name := "apply_admissible_preserves_bridge: term-level API"
    , body := do
        let _t : ∀ (P : AuthorityPolicy) (es : ExtendedState) (st : LedgerAction)
                   (h : Admissible P es st),
                   (apply_admissible P es st h).bridge = es.bridge :=
          apply_admissible_preserves_bridge
        pure ()
    }
  , { name := "BridgeAdmissibleWith.toAdmissibleWith: term-level API"
    , body := do
        let _t : ∀ {verify : PublicKey → ByteArray → Signature → Bool}
                   {P : AuthorityPolicy} {d : ByteArray}
                   {es : ExtendedState} {st : LedgerAction},
                   BridgeAdmissibleWith verify P d es st →
                   AdmissibleWith verify P d es st :=
          @BridgeAdmissibleWith.toAdmissibleWith
        pure ()
    }
  , { name := "BridgeAdmissibleWith.nextDeposit_eq: term-level API"
    , body := do
        let _t : ∀ {verify : PublicKey → ByteArray → Signature → Bool}
                   {P : AuthorityPolicy} {d : ByteArray} {es : ExtendedState}
                   {st : LedgerAction}, BridgeAdmissibleWith verify P d es st →
                   ∀ {id : DepositId}, st.depositId? = some id → es.bridge.nextDeposit = id :=
          @BridgeAdmissibleWith.nextDeposit_eq
        pure ()
    }
  , { name := "applyActionToBridgeState identity on LP actions"
    , body := do
        let bs := BridgeState.empty
        let p : Authority.LocalPolicy := { clauses := [] }
        let bs1 := applyActionToBridgeState bs (.declareLocalPolicy p) 0
        let bs2 := applyActionToBridgeState bs .revokeLocalPolicy 0
        assertEq bs.nextWdId bs1.nextWdId "declareLocalPolicy preserves nextWdId"
        assertEq bs.nextWdId bs2.nextWdId "revokeLocalPolicy preserves nextWdId"
    }
  , { name := "withdraw_bumps_nextWdId: term-level API (audit-1)"
    , body := do
        let _t :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (depId : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.LedgerAction) (idx : Nat)
              (h : LegalKernel.Bridge.BridgeAdmissibleWith verify P depId es st)
              (r : LegalKernel.ResourceId) (sender : LegalKernel.ActorId)
              (amount : LegalKernel.Amount) (rcp : LegalKernel.Bridge.EthAddress)
              (maxFee : LegalKernel.Amount),
              st.action = LegalKernel.Authority.Action.withdraw r sender amount rcp maxFee →
                (LegalKernel.Bridge.apply_bridge_admissible_with verify P depId es st idx
                        h).bridge.nextWdId =
                  es.bridge.nextWdId + 1 :=
          @withdraw_bumps_nextWdId
        pure ()
    }
  ]

end LegalKernel.Test.Bridge.AdmissibleTests
