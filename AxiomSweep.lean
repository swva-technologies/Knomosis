-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
AxiomSweep — entrypoint for `lake exe axiom_sweep` (remediation plan
QG.1).  See `Tools/AxiomSweep.lean`.

Exit codes:
  * 0 — every non-test theorem depends only on propext,
    Classical.choice and Quot.sound.
  * 1 — at least one does not (each is listed with its extra axioms).
-/

import Tools.AxiomSweep

open LegalKernel.Tools.DeclRegistry LegalKernel.Tools.AxiomSweep

/-- CLI entrypoint. -/
def main : IO UInt32 := do
  let mods ← discoverModules
  let env ← loadEnvironment (mods ++ (← discoverTestModules))
  let decls := (theorems env).filter (!isTestModule ·.module)
  let bad := sweep env decls
  let declared := declaredAxioms env
  for (a, m) in declared do
    IO.eprintln s!"{m.getD `unknown}: declares axiom {a}"
  if bad.isEmpty && declared.isEmpty then
    IO.println s!"axiom_sweep: PASS — {decls.size} theorem(s), all within propext / Classical.choice / Quot.sound; no axiom declared in any module, tests included."
    pure 0
  else
    for v in bad do
      IO.eprintln s!"{v.module}: {v.decl} depends on {v.extra.toList}"
    IO.eprintln s!"axiom_sweep: FAIL — {bad.size} of {decls.size} theorem(s) leave the canonical axioms; {declared.size} axiom(s) declared."
    pure 1
