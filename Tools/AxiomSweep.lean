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

The sweep also fails on any `axiom` DECLARED in the project, test
modules included.  A footprint check skips test modules, so without
this a test file could declare an axiom and nothing would notice; the
no-custom-axioms rule has no test exception.
-/

namespace LegalKernel.Tools.AxiomSweep

open Lean LegalKernel.Tools.DeclRegistry

/-- The axioms a theorem may depend on. -/
def canonicalAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- The axioms `decl` depends on, in `env`. -/
def axiomsOf (env : Environment) (decl : Name) : Array Name :=
  let _ : MonadEnv (StateM Environment) := { getEnv := get, modifyEnv := modify }
  (collectAxioms (m := StateM Environment) decl).run' env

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

/-- Every axiom declared in the project's own sources, or in no module
    at all (added to `env` in memory), with its module when it has one.
    Lean's own axioms live in the toolchain's modules and are not
    reported. -/
def declaredAxioms (env : Environment) : Array (Name × Option Name) := Id.run do
  let roots := sourceDirs.map Name.mkSimple
  let mut out : Array (Name × Option Name) := #[]
  for (name, info) in env.constants.toList do
    if let .axiomInfo _ := info then
      match moduleOf? env name with
      | none => out := out.push (name, none)
      | some m =>
        if roots.contains m.getRoot then out := out.push (name, some m)
  pure (out.qsort (·.1.toString < ·.1.toString))

end LegalKernel.Tools.AxiomSweep
