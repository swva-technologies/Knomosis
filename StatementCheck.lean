-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
/-
StatementCheck — entrypoint for the `statement_check` executable
(remediation plan QG.10).  The logic lives in `Tools/StatementCheck.lean`.

  lake exe statement_check           fail if any headline's statement differs from
                                     docs/planning/statements/headlines.md
  lake exe statement_check --write   regenerate the file (changed entries -> proposed)

Exit codes: 0 when every statement matches; 1 on a difference; 2 on a
usage error.
-/

import Tools.StatementCheck

open LegalKernel.Tools.DeclRegistry LegalKernel.Tools.StatementCheck

/-- CLI entrypoint.  `unsafe` because loading environment extensions
    runs their initialisers. -/
unsafe def main (args : List String) : IO UInt32 := do
  let write ← match args with
    | [] => pure false
    | ["--write"] => pure true
    | _ =>
      IO.eprintln "usage: statement_check [--write]"
      return 2
  -- Load WITH environment extensions so the delaborator sees the
  -- notations and unexpanders: the statements are for human review.
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let env ← Lean.importModules ((← discoverModules).map fun m => { module := m }) {}
    (loadExts := true)
  let actual ← (taggedHeadlines env).mapM fun n => do
    pure (n, ← runMeta env (render n))
  let file ← if ← statementsPath.pathExists then
      pure (parse (← IO.FS.readFile statementsPath))
    else pure #[]
  if write then
    IO.FS.writeFile statementsPath (renderFile (regenerate file actual))
    IO.println s!"statement_check: wrote {actual.size} statement(s) to {statementsPath}"
    return 0
  let findings := compare file actual
  for f in findings do IO.eprintln (renderFinding f)
  if findings.isEmpty then
    let approved := (file.filter (·.status == "approved")).size
    IO.println s!"statement_check: PASS — {actual.size} statement(s) match ({approved} approved)."
    pure 0
  else
    IO.eprintln s!"statement_check: FAIL — {findings.size} finding(s)."
    pure 1
