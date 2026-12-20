-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
VacuityGate — entrypoint for `lake exe vacuity_gate` (remediation plan
QG.2).  See `Tools/VacuityGate.lean` for the rule.

  lake exe vacuity_gate                 failing mode
  lake exe vacuity_gate --report-only   list findings, exit 0

Exit codes: 0 when every headline passes (or --report-only); 1 when a
headline has Prop hypotheses and no witness of the derived type.
-/

import Tools.VacuityGate

open LegalKernel.Tools.DeclRegistry LegalKernel.Tools.VacuityGate

/-- CLI entrypoint. -/
def main (args : List String) : IO UInt32 := do
  let reportOnly := args.contains "--report-only"
  let env ← loadEnvironment (← discoverModules)
  let verdicts ← checkAll env
  let failing := verdicts.filterMap fun v => v.finding.map (v.headline, ·)
  for (n, f) in failing do
    IO.eprintln (renderFinding n f)
  let summary := s!"{verdicts.size} headline(s), {failing.size} without a valid witness"
  if failing.isEmpty then
    IO.println s!"vacuity_gate: PASS — {summary}."
    pure 0
  else if reportOnly then
    IO.println s!"vacuity_gate: REPORT — {summary} (report-only mode)."
    pure 0
  else
    IO.eprintln s!"vacuity_gate: FAIL — {summary}."
    pure 1
