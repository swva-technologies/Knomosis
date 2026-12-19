-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
/-
HeadlineTable — entrypoint for the `headline_table` executable
(remediation plan TR.4).  The renderer lives in `Tools/HeadlineTable.lean`.

  lake exe headline_table           rewrite the table in CLAUDE.md and AGENTS.md
  lake exe headline_table --check   exit 1 if either file differs from the output

Both modes also exit 1 when an `@[headline_owed]` theorem is not carried
in `docs/audits/register.yaml` under its unit's `DEBT-witness-<unit>`.

Exit codes: 0 on success; 1 on drift (`--check`); 2 on a usage error
or missing markers.
-/

import Tools.HeadlineTable

open LegalKernel.Tools.DeclRegistry LegalKernel.Tools.HeadlineTable

/-- The files carrying the generated table (byte-identical twins). -/
def targets : List System.FilePath := ["CLAUDE.md", "AGENTS.md"]

/-- CLI entrypoint. -/
def main (args : List String) : IO UInt32 := do
  let check ← match args with
    | [] => pure false
    | ["--check"] => pure true
    | _ =>
      IO.eprintln "usage: headline_table [--check]"
      return 2
  let env ← loadEnvironment (← discoverModules)
  let es := entries env
  let region := render es
  let mut drift := false
  for (u, n) in missingDebt (← IO.FS.readFile "docs/audits/register.yaml") es do
    IO.eprintln s!"headline_table: owed headline {n} has no `decl:` under DEBT-witness-{u} in docs/audits/register.yaml"
    drift := true
  for f in targets do
    let doc ← IO.FS.readFile f
    let some updated := splice doc region
      | IO.eprintln s!"headline_table: {f} lacks the table markers"; return 2
    if updated != doc then
      if check then
        IO.eprintln s!"headline_table: {f} is out of date; run `lake exe headline_table`"
        drift := true
      else
        IO.FS.writeFile f updated
        IO.println s!"headline_table: rewrote {f}"
  if drift then return 1
  if check then IO.println "headline_table: PASS — table matches the headline attributes."
  pure 0
