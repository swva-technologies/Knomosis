-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.Attributes

/-!
# Fixture for the declaration-registry self-test (QG.0)

Loaded by `LegalKernel.Test.Meta.Registry` through `importModules`, so
the walker is tested against tags read back from a compiled `.olean`,
exactly as the gates read them.  Not imported by any umbrella.
-/

namespace LegalKernel.Test.Meta.RegistryFixture

/-- A headline with one satisfiable hypothesis. -/
@[headline Fixture "registry fixture"]
theorem fixture_headline (n : Nat) (h : 0 < n) : n ≠ 0 :=
  Nat.pos_iff_ne_zero.mp h

/-- Its witness: the hypotheses are inhabited at `n = 1`. -/
@[witness_for fixture_headline]
theorem fixture_headline_witness : ∃ (n : Nat) (_ : 0 < n), True :=
  ⟨1, Nat.one_pos, trivial⟩

/-- A theorem tagged `@[api]`. -/
@[api]
theorem fixture_api : (1 : Nat) + 1 = 2 := rfl

/-- An untagged theorem. -/
theorem fixture_untagged : (2 : Nat) + 2 = 4 := rfl

/-- A non-canonical axiom, for the axiom-sweep negative control (QG.1).
    Test-only: `axiom_sweep` skips test modules, and the self-test loads
    this module explicitly to check the sweep flags its consumer. -/
axiom fixtureAxiom : (0 : Nat) = 0

/-- A theorem whose footprint leaves the canonical three axioms. -/
theorem fixture_uses_axiom : (0 : Nat) = 0 := fixtureAxiom

end LegalKernel.Test.Meta.RegistryFixture
