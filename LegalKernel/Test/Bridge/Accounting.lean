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
(`credited`, `totalWithdrawn`) and the escrow between them, on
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

/-- Two deposits at resource 0, the second with a fee; one deposit and
    one withdrawal at resource 1; two transfers. -/
def actions : List Action :=
  [.deposit 0 10 100 0, .transfer 0 10 20 50, .depositWithFee 10 60 40 1 5,
    .deposit 1 10 70 2, .withdraw 1 10 30 EthAddress.zero 2, .transfer 1 10 20 10]

/-- The empty state after the bridge effect of each. -/
def mixed : ExtendedState :=
  { ExtendedState.empty with
    bridge := actions.foldl (applyActionToBridgeState · · 0) BridgeState.empty }

/-- What they credited. -/
def deposited (r : ResourceId) : Nat := credited (actions.map (⟨·, bridgeActor, .deposited⟩)) r

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "the empty ledger holds nothing"
    , body := do
        for r in [0, 1] do
          assertEq (expected := 0) (actual := totalWithdrawn ExtendedState.empty r) s!"out {r}" }
  , { name := "each sum counts its own resource, a fee deposit by both legs"
    , body := do
        assertEq (expected := 200) (actual := deposited 0) "100 + (60 + 40)"
        assertEq (expected := 70) (actual := deposited 1) "one deposit"
        assertEq (expected := 0) (actual := deposited 2) "untouched resource"
        assertEq (expected := 0) (actual := totalWithdrawn mixed 0) "nothing left"
        assertEq (expected := 30) (actual := totalWithdrawn mixed 1) "one withdrawal" }
  , { name := "the escrow is what came in minus what left"
    , body := do
        assertEq (expected := 200) (actual := bridgeEscrowBalance (deposited 0) mixed 0) "resource 0"
        assertEq (expected := 40) (actual := bridgeEscrowBalance (deposited 1) mixed 1) "70 - 30" }
  , { name := "bridge_accounting_equation: term-level API"
    , body := do
        let _t : ∀ {deposited : Nat} (es : ExtendedState) (r : ResourceId),
            totalWithdrawn es r ≤ deposited →
            deposited = totalWithdrawn es r + bridgeEscrowBalance deposited es r :=
          @bridge_accounting_equation
        pure () } ]

end LegalKernel.Test.Bridge.AccountingTests
