-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Tools.DeclRegistry

/-!
# Axiom sweep

Remediation plan §7.2, unit QG.1.  Runs Lean's own `collectAxioms`
over every theorem in every non-test module and reports each one whose
footprint leaves the canonical three: `propext`, `Classical.choice`,
`Quot.sound`.  A `sorry` anywhere in a proof's dependency cone shows up
here as `sorryAx`, and `native_decide` as `Lean.ofReduceBool`, however
either is spelled in source — which is why this, not the textual
`count_sorries`, is the authoritative check.
`LegalKernel/Test/AxiomFootprint.lean` keeps only the headline pins.
-/

namespace LegalKernel.Tools.AxiomSweep

open Lean LegalKernel.Tools.DeclRegistry

/-- The axioms a theorem may depend on. -/
def canonicalAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- The axioms `decl` depends on, in `env`. -/
def axiomsOf (env : Environment) (decl : Name) : Array Name :=
  let ((), s) := (CollectAxioms.collect decl).run env |>.run {}
  s.axioms

/-- One theorem whose footprint leaves the canonical set. -/
structure Violation where
  /-- The theorem. -/
  decl : Name
  /-- Its declaring module. -/
  module : Name
  /-- The non-canonical axioms it depends on. -/
  extra : Array Name
  deriving Inhabited

/-- Every non-canonical footprint among `decls`. -/
def sweep (env : Environment) (decls : Array DeclInfo) : Array Violation :=
  decls.filterMap fun d =>
    let extra := (axiomsOf env d.name).filter (!canonicalAxioms.contains ·)
    if extra.isEmpty then none else some { decl := d.name, module := d.module, extra }

end LegalKernel.Tools.AxiomSweep
