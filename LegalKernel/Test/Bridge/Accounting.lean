-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.Accounting: the bridge's running sums
(`totalDeposited`, `totalWithdrawn`) and the escrow between them, on
small ledgers.
-/

import LegalKernel.Bridge.Accounting
import LegalKernel.Bridge.Admissible
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.Bridge
open LegalKernel.Authority
open LegalKernel.Test

namespace LegalKernel.Test.Bridge.AccountingTests

/-- The empty state after the bridge effect of each action in turn. -/
def ledger (actions : List Action) : ExtendedState :=
  { ExtendedState.empty with
    bridge := actions.foldl (fun bs a => applyActionToBridgeState bs a 0) BridgeState.empty }

/-- Two deposits at resource 0, the second with a fee; one deposit and
    one withdrawal at resource 1; two transfers. -/
def mixed : ExtendedState :=
  ledger [.deposit 0 10 100 1, .transfer 0 10 20 50, .depositWithFee 10 60 40 2 5,
    .deposit 1 10 70 3, .withdraw 1 10 30 EthAddress.zero 2, .transfer 1 10 20 10]

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "the empty ledger holds nothing"
    , body := do
        for r in [0, 1] do
          assertEq (expected := 0) (actual := totalDeposited ExtendedState.empty r) s!"in {r}"
          assertEq (expected := 0) (actual := totalWithdrawn ExtendedState.empty r) s!"out {r}" }
  , { name := "each sum counts its own resource, a fee deposit by both legs"
    , body := do
        assertEq (expected := 200) (actual := totalDeposited mixed 0) "100 + (60 + 40)"
        assertEq (expected := 70) (actual := totalDeposited mixed 1) "one deposit"
        assertEq (expected := 0) (actual := totalDeposited mixed 2) "untouched resource"
        assertEq (expected := 0) (actual := totalWithdrawn mixed 0) "nothing left"
        assertEq (expected := 30) (actual := totalWithdrawn mixed 1) "one withdrawal" }
  , { name := "the escrow is what came in minus what left"
    , body := do
        assertEq (expected := 200) (actual := bridgeEscrowBalance mixed 0) "resource 0"
        assertEq (expected := 40) (actual := bridgeEscrowBalance mixed 1) "70 - 30"
        assertEq (expected := totalDeposited mixed 1)
          (actual := totalWithdrawn mixed 1 + bridgeEscrowBalance mixed 1) "the equation" }
  , { name := "bridge_accounting_equation: term-level API"
    , body := do
        let _t : ∀ (es : ExtendedState) (r : ResourceId),
            totalWithdrawn es r ≤ totalDeposited es r →
            totalDeposited es r = totalWithdrawn es r + bridgeEscrowBalance es r :=
          @bridge_accounting_equation
        pure () } ]

end LegalKernel.Test.Bridge.AccountingTests
