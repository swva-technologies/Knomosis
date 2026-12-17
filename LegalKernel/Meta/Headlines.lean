-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.Attributes
import LegalKernel.Meta.Vacuity
import LegalKernel.Kernel
import LegalKernel.RBMapLemmas

/-!
# Headline tags for the trusted core

Remediation plan §7.2, unit QG.0.  `Kernel.lean` and `RBMapLemmas.lean`
are under the two-reviewer rule and no remediation unit edits them, so
their headline theorems are tagged here, from outside.  Every other
headline carries `@[headline]` in its own file.

Each headline with a hypothesis in `Prop` carries a non-vacuity witness
(QG.2): a concrete instance at which all of its hypotheses hold at once.
-/

namespace LegalKernel

attribute [headline TCB "Refinement"] impl_refines_spec
attribute [headline TCB "No silent illegality"] impl_noop_if_not_pre
attribute [headline TCB "Certified ≡ executable"] apply_certified_eq_step_impl
attribute [headline TCB "Invariant preservation"] invariant_preservation
attribute [headline TCB "Compositionality"] invariants_compose
attribute [headline TCB "Reachability"] Reachable.refl Reachable.trans
attribute [headline TCB "Per-law-set invariant"] invariant_preservation_via_laws
attribute [headline TCB "RBMap lemmas"]
  RBMap.find?_insert_self RBMap.find?_insert_other
  RBMap.sumValues_insert_absent RBMap.sumValues_insert_present

/-! ## Witnesses (QG.2) -/

namespace HeadlineWitness

/-- The empty state. -/
def emptyState : State := { balances := ∅ }

/-- A transition that is always admissible and credits nothing. -/
def alwaysAdmissible : Transition :=
  { pre := fun _ => True, decPre := fun _ => inferInstance, apply_impl := id }

/-- A transition that is never admissible. -/
def neverAdmissible : Transition :=
  { pre := fun _ => False, decPre := fun _ => inferInstance, apply_impl := id }

/-- The trivially true invariant. -/
def trivialInvariant : State → Prop := fun _ => True

/-- A one-entry map from `Nat` to `Nat`. -/
def oneEntry : Std.TreeMap Nat Nat compare := (∅ : Std.TreeMap Nat Nat compare).insert 0 5

end HeadlineWitness

open HeadlineWitness

/-- `impl_refines_spec`'s precondition holds for an always-admissible
    transition. -/
@[witness_for impl_refines_spec]
theorem impl_refines_spec_witness : witness_type% impl_refines_spec :=
  ⟨emptyState, alwaysAdmissible, trivial, trivial⟩

/-- `impl_noop_if_not_pre`'s negated precondition holds for a
    never-admissible transition. -/
@[witness_for impl_noop_if_not_pre]
theorem impl_noop_if_not_pre_witness : witness_type% impl_noop_if_not_pre :=
  ⟨emptyState, neverAdmissible, fun h => h, trivial⟩

/-- The trivial invariant is initial and preserved. -/
@[witness_for invariant_preservation]
theorem invariant_preservation_witness : witness_type% invariant_preservation :=
  ⟨trivialInvariant, emptyState, trivial, fun _ _ _ _ => trivial, emptyState, .base, trivial⟩

/-- Two trivial invariants compose. -/
@[witness_for invariants_compose]
theorem invariants_compose_witness : witness_type% invariants_compose :=
  ⟨trivialInvariant, trivialInvariant, emptyState, trivial, trivial,
    fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, emptyState, .base, trivial⟩

/-- Two reachability steps chain: a one-step run followed by another. -/
@[witness_for Reachable.trans]
theorem reachable_trans_witness : witness_type% Reachable.trans :=
  ⟨emptyState, step_impl emptyState alwaysAdmissible,
    step_impl (step_impl emptyState alwaysAdmissible) alwaysAdmissible,
    .step _ _ .base trivial, .step _ _ .base trivial, trivial⟩

/-- The trivial invariant is preserved by a one-law law set. -/
@[witness_for invariant_preservation_via_laws]
theorem invariant_preservation_via_laws_witness :
    witness_type% invariant_preservation_via_laws :=
  ⟨trivialInvariant, [alwaysAdmissible], emptyState, trivial,
    fun _ _ _ _ _ => trivial, emptyState, .base, trivial⟩

/-- `compare` on `Nat` is a transitive comparator. -/
@[witness_for RBMap.find?_insert_self]
theorem find?_insert_self_witness : witness_type% RBMap.find?_insert_self :=
  ⟨Nat, Nat, compare, inferInstance, ∅, 0, 0, trivial⟩

/-- Distinct keys `0 ≠ 1` under a lawful comparator. -/
@[witness_for RBMap.find?_insert_other]
theorem find?_insert_other_witness : witness_type% RBMap.find?_insert_other :=
  ⟨Nat, Nat, compare, inferInstance, inferInstance, ∅, 0, 1, 0, by decide, trivial⟩

/-- Key `0` is absent from the empty map. -/
@[witness_for RBMap.sumValues_insert_absent]
theorem sumValues_insert_absent_witness : witness_type% RBMap.sumValues_insert_absent :=
  ⟨Nat, compare, inferInstance, inferInstance, inferInstance, inferInstance, ∅, 0, 7,
    by simp, trivial⟩

/-- Key `0` maps to `5` in `oneEntry`. -/
@[witness_for RBMap.sumValues_insert_present]
theorem sumValues_insert_present_witness : witness_type% RBMap.sumValues_insert_present :=
  ⟨Nat, compare, inferInstance, inferInstance, inferInstance, inferInstance, oneEntry, 0, 5, 9,
    by simp [oneEntry], trivial⟩

end LegalKernel
