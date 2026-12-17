-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
ConsumerReport — entrypoint for the `consumer_report` executable
(remediation plan QG.3).  The analysis lives in
`Tools/ConsumerReport.lean`.

  lake exe consumer_report            print the list and its count; exit 0
  lake exe consumer_report --fail     exit 1 when the list is non-empty
  lake exe consumer_report --summary  count only

Exit codes: 0 on success (or report mode), 1 on a non-empty list with
`--fail`, 2 on a usage error.
-/

import Tools.ConsumerReport

open LegalKernel.Tools.DeclRegistry LegalKernel.Tools.ConsumerReport

/-- CLI entrypoint. -/
def main (args : List String) : IO UInt32 := do
  let (fail, quiet) ← match args with
    | [] => pure (false, false)
    | ["--fail"] => pure (true, false)
    | ["--summary"] => pure (false, true)
    | _ =>
      IO.eprintln "usage: consumer_report [--fail | --summary]"
      return 2
  let env ← loadEnvironment ((← discoverModules) ++ (← discoverTestModules))
  let us := usages env
  let bad := unconsumed us
  if !quiet then
    for u in bad do IO.println (renderUsage u)
  let testOnly := (bad.filter fun u => !(testUsers u).isEmpty).size
  IO.println s!"consumer_report: {bad.size} of {us.size} theorem(s) are neither @[headline] nor @[api] and have no consumer outside their module, directly or through a consumed lemma chain ({testOnly} pinned only by tests)"
  pure (if fail && !bad.isEmpty then 1 else 0)
