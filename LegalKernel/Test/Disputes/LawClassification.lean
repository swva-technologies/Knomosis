-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Disputes.LawClassification — runtime tests for the
Phase-6 incentive-integration amendment's dispute-action
classification.

Exercises:

  * The four `_toTransition_eq_freezeResource_zero` lemmas as
    `rfl` checks.
  * Typeclass resolution for the eight `IsConservative` /
    `IsMonotonic` instances.
  * Term-level API stability for the composite summary theorem.
-/

import LegalKernel.Disputes.LawClassification
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Disputes
open LegalKernel.Laws
open LegalKernel.Test

namespace LegalKernel.Test.Disputes.LawClassificationTests

/-! ## Test fixtures -/

/-- A trivial Dispute fixture for the typeclass-resolution probes. -/
def fixtureDispute : Dispute :=
  { challenger := 1
    claim      := .preconditionFalse 0
    evidence   := ⟨#[]⟩
    nonce      := 0
    sig        := ⟨#[]⟩ }

/-- A trivial Verdict fixture. -/
def fixtureVerdict : Verdict :=
  { disputeId := 0, outcome := .upheld
    rationale := ⟨#[]⟩, signatures := [] }

/-! ## `_toTransition_eq_freezeResource_zero` API stability -/

/-- Sub-suite: identification lemmas. -/
def identificationLemmaTests : List TestCase :=
  [ { name := "dispute_toTransition_eq_freezeResource_zero rfl"
    , body := do
        let _proof : Action.toTransition (.dispute fixtureDispute) 10 =
                     Laws.freezeResource 0 :=
          dispute_toTransition_eq_freezeResource_zero fixtureDispute 10
        pure ()
    }
  , { name := "disputeWithdraw_toTransition_eq_freezeResource_zero rfl"
    , body := do
        let _proof : Action.toTransition (.disputeWithdraw 5) 10 =
                     Laws.freezeResource 0 :=
          disputeWithdraw_toTransition_eq_freezeResource_zero 5 10
        pure ()
    }
  , { name := "verdict_toTransition_eq_freezeResource_zero rfl"
    , body := do
        let _proof : Action.toTransition (.verdict fixtureVerdict) 10 =
                     Laws.freezeResource 0 :=
          verdict_toTransition_eq_freezeResource_zero fixtureVerdict 10
        pure ()
    }
  , { name := "rollback_toTransition_eq_freezeResource_zero rfl"
    , body := do
        let _proof : Action.toTransition (.rollback 7) 10 =
                     Laws.freezeResource 0 :=
          rollback_toTransition_eq_freezeResource_zero 7 10
        pure ()
    }
  ]

/-! ## Typeclass-resolution checks

Each test below confirms that `inferInstance` resolves the
`IsConservative` and `IsMonotonic` instances for the four dispute
action constructors. -/

/-- Sub-suite: typeclass resolution. -/
def typeclassResolutionTests : List TestCase :=
  [ { name := "IsConservative resolves for .dispute"
    , body := do
        let _ : IsConservative (Action.toTransition (.dispute fixtureDispute) 10) :=
          inferInstance
        pure ()
    }
  , { name := "IsConservative resolves for .disputeWithdraw"
    , body := do
        let _ : IsConservative (Action.toTransition (.disputeWithdraw 0) 10) :=
          inferInstance
        pure ()
    }
  , { name := "IsConservative resolves for .verdict"
    , body := do
        let _ : IsConservative (Action.toTransition (.verdict fixtureVerdict) 10) :=
          inferInstance
        pure ()
    }
  , { name := "IsConservative resolves for .rollback"
    , body := do
        let _ : IsConservative (Action.toTransition (.rollback 0) 10) :=
          inferInstance
        pure ()
    }
  , { name := "IsMonotonic resolves for .dispute"
    , body := do
        let _ : IsMonotonic (Action.toTransition (.dispute fixtureDispute) 10) :=
          inferInstance
        pure ()
    }
  , { name := "IsMonotonic resolves for .disputeWithdraw"
    , body := do
        let _ : IsMonotonic (Action.toTransition (.disputeWithdraw 0) 10) :=
          inferInstance
        pure ()
    }
  , { name := "IsMonotonic resolves for .verdict"
    , body := do
        let _ : IsMonotonic (Action.toTransition (.verdict fixtureVerdict) 10) :=
          inferInstance
        pure ()
    }
  , { name := "IsMonotonic resolves for .rollback"
    , body := do
        let _ : IsMonotonic (Action.toTransition (.rollback 0) 10) :=
          inferInstance
        pure ()
    }
  ]

/-! ## Composite summary API stability -/

/-- Sub-suite: composite summary. -/
def compositeSummaryTests : List TestCase :=
  [ { name := "dispute_pipeline_actions_classification API stability"
    , body := do
        let _proof :
            (∀ d : Dispute,    IsConservative (Action.toTransition (.dispute d) 10)) ∧
            (∀ idx : LogIndex, IsConservative (Action.toTransition (.disputeWithdraw idx) 10)) ∧
            (∀ v : Verdict,    IsConservative (Action.toTransition (.verdict v) 10)) ∧
            (∀ idx : LogIndex, IsConservative (Action.toTransition (.rollback idx) 10)) ∧
            (∀ d : Dispute,    IsMonotonic    (Action.toTransition (.dispute d) 10)) ∧
            (∀ idx : LogIndex, IsMonotonic    (Action.toTransition (.disputeWithdraw idx) 10)) ∧
            (∀ v : Verdict,    IsMonotonic    (Action.toTransition (.verdict v) 10)) ∧
            (∀ idx : LogIndex, IsMonotonic    (Action.toTransition (.rollback idx) 10)) :=
          dispute_pipeline_actions_classification 10
        pure ()
    }
  ]

/-! ## Aggregate -/

/-- All Phase-6 incentive-integration law-classification tests. -/
def tests : List TestCase :=
  identificationLemmaTests ++ typeclassResolutionTests ++ compositeSummaryTests

end LegalKernel.Test.Disputes.LawClassificationTests
