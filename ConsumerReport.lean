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
  lake exe consumer_report --check    ratchet against tools/consumer_report_baseline.txt:
                                      exit 1 on a new unconsumed theorem or a stale entry
  lake exe consumer_report --write-baseline   regenerate the baseline (shrinking only)
  lake exe consumer_report --summary  count only

Exit codes: 0 on success (or report mode), 1 on a non-empty list with
`--fail` or a ratchet violation with `--check`, 2 on a usage error.
-/

import Tools.ConsumerReport

open LegalKernel.Tools.DeclRegistry LegalKernel.Tools.ConsumerReport

/-- CLI entrypoint. -/
def main (args : List String) : IO UInt32 := do
  let mode ← match args with
    | [] => pure "report"
    | ["--fail"] => pure "fail"
    | ["--summary"] => pure "summary"
    | ["--check"] => pure "check"
    | ["--write-baseline"] => pure "write"
    | _ =>
      IO.eprintln "usage: consumer_report [--fail | --summary | --check | --write-baseline]"
      return 2
  let env ← loadEnvironment ((← discoverModules) ++ (← discoverTestModules))
  let us := usages env
  let bad := unconsumed us
  if mode == "report" || mode == "fail" then
    for u in bad do IO.println (renderUsage u)
  let testOnly := (bad.filter fun u => !(testUsers u).isEmpty).size
  IO.println s!"consumer_report: {bad.size} of {us.size} theorem(s) are neither @[headline] nor @[api] and have no consumer outside their module, directly or through a consumed lemma chain ({testOnly} pinned only by tests)"
  let names := bad.map (·.decl.name)
  match mode with
  | "fail" => pure (if bad.isEmpty then 0 else 1)
  | "write" =>
    -- Refuse to grow the baseline: regenerating may only drop entries.
    if ← baselinePath.pathExists then
      let (fresh, _) := ratchet (parseBaseline (← IO.FS.readFile baselinePath)) names
      unless fresh.isEmpty do
        for n in fresh do IO.eprintln s!"  new unconsumed: {n}"
        IO.eprintln "consumer_report: refusing to add new entries to the baseline"
        return 1
    IO.FS.writeFile baselinePath (renderBaseline names)
    IO.println s!"consumer_report: wrote {names.size} entries to {baselinePath}"
    pure 0
  | "check" =>
    let (fresh, stale) := ratchet (parseBaseline (← IO.FS.readFile baselinePath)) names
    for n in fresh do
      IO.eprintln s!"  new unconsumed theorem: {n} — consume it, tag it @[api] or @[headline], or delete it"
    for n in stale do
      IO.eprintln s!"  stale baseline entry: {n} — no longer unconsumed; run `lake exe consumer_report --write-baseline`"
    if fresh.isEmpty && stale.isEmpty then
      IO.println s!"consumer_report: PASS — no new unconsumed theorem; {names.size} baseline entries remain"
      pure 0
    else
      IO.eprintln s!"consumer_report: FAIL — {fresh.size} new, {stale.size} stale"
      pure 1
  | _ => pure 0
