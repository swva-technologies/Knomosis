-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Lean

/-!
Knomosis.Axioms: what the proofs of this package may rest on (MV.1a).

`#assert_axioms` fails the build when a theorem of the package depends on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`, whatever it
came through: the EVM, the certificate checker, Mathlib or our own code.  A
`sorry` shows up as `sorryAx`, and `native_decide` as an axiom of its own.
It also fails on an axiom declared here.  `Tools/AxiomSweep.lean` does the
same for the kernel.
-/

namespace Knomosis

open Lean Elab Command

/-- The axioms a theorem may depend on. -/
def canonicalAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Fail unless every theorem of the package rests on the canonical axioms only. -/
elab "#assert_axioms" : command => do
  let env ← getEnv
  let ours := env.constants.fold (init := #[]) fun out name info =>
    match env.getModuleIdxFor? name with
    | some i => if (env.header.moduleNames[i]!).getRoot == `Knomosis then out.push info else out
    | none => out
  let mut theorems := 0
  for info in ours do
    if info matches .axiomInfo _ then logError m!"{info.name} is an axiom"
    if info matches .thmInfo _ then
      theorems := theorems + 1
      let extra := (← collectAxioms info.name).filter (!canonicalAxioms.contains ·)
      unless extra.isEmpty do logError m!"{info.name} depends on {extra.toList}"
  if theorems == 0 then logError "no theorem of the package is imported"

end Knomosis
