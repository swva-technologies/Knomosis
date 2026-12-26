-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel
import LegalKernel.Test.Framework
import LegalKernel.Meta.Witnesses

/-!
# Tests for `LegalKernel.Runtime.CanonicalReachable` (plan unit BD.3)

* The log-index clause is needed: from index `2^64` one withdrawal
  leaves a record whose index does not fit.
* API pins with full type ascriptions.
-/

namespace LegalKernel.Test.Runtime
namespace CanonicalReachableTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Meta.Witnesses (acceptAllCfg nonceWitnessGenesis)

/-- Actor `7` holds five units of resource `0`. -/
def funded : ExtendedState :=
  { nonceWitnessGenesis with base := setBalance genesisState 0 7 5 }

/-- Actor `7` withdraws one unit. -/
def withdrawOne : SignedAction :=
  { action := .withdraw 0 7 1 EthAddress.zero 2, signer := 7, nonce := 0, sig := ⟨#[]⟩, limits := {} }

/-- The log index a withdrawal records fits its head only while the
    trace has index room. -/
def indexRoom : TestCase := {
  name := "BD.3: the log index needs room, since a withdrawal records it"
  body := do
    for (idx, fits) in [(0, true), (2 ^ 64 - 1, true), (2 ^ 64, false)] do
      match runtimeStep acceptAllCfg funded idx withdrawOne with
      | .error _ => assertThat false s!"the withdrawal at index {idx} is accepted"
      | .ok es' =>
        match es'.bridge.pending[(0 : WithdrawalId)]? with
        | none => assertThat false "the withdrawal is recorded"
        | some w => assertThat (decide (w.position < 256 ^ 8) == fits) s!"index {idx}"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "BD.3: API stability"
  body := do
    let _ : ∀ (cfg : RuntimeConfig) (p q : ReplayPoint),
        ExtendedState.CanonicalBounds p.state → HeadRoom p (q.idx - p.idx) →
        RuntimeReachable cfg p q → ExtendedState.CanonicalBounds q.state :=
      @canonicalBounds_of_runtimeReachable
    let _ : ∀ (cfg : RuntimeConfig) (p q : ReplayPoint),
        StateCellsWellFormed p.state → RuntimeReachable cfg p q →
        StateCellsWellFormed q.state := @stateCellsWellFormed_of_runtimeReachable
    let _ : ∀ (cfg : RuntimeConfig) (p q₁ q₂ : ReplayPoint),
        StateCellsWellFormed p.state → RuntimeReachable cfg p q₁ →
        RuntimeReachable cfg p q₂ →
        CollisionFreeOn (stateCommitSmtPreimages hashBytes q₁.state q₂.state) (cutHash hashBytes) →
        commitExtendedState q₁.state = commitExtendedState q₂.state →
        ∀ t : CellTag, getCellValue q₁.state t = getCellValue q₂.state t :=
      @commitExtendedState_determines_reached_cells
    let _ : ∀ {p : ReplayPoint} {k k' : Nat}, HeadRoom p k → k' ≤ k → HeadRoom p k' :=
      @HeadRoom.mono
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (l : List (Nat × LedgerAction))
        (bound : Nat), p.idx ≤ bound → (∀ e ∈ l, e.1 < bound) →
        (runtimeFold cfg p l).idx ≤ bound := @runtimeFold_idx_le
    pure ()
}

/-- All canonical-reachability tests. -/
def tests : List TestCase := [ indexRoom, apiPins ]

end CanonicalReachableTests
end LegalKernel.Test.Runtime
