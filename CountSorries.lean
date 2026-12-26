-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
CountSorries — entrypoint wrapper for the `count_sorries`
executable.  See `Tools/CountSorries.lean` for the masking lexer,
the sorry-in-proof-position patterns, and the kernel-TCB file list.

The audit logic lives in the `LegalKernel.Tools.CountSorries`
namespace so that the test driver can import it alongside the other
audit libraries; a root-level `main` in the library module would
collide with every sibling gate's entry point.  This wrapper is the
`lean_exe` root, mirroring `NamingAudit.lean` / `DeferralAudit.lean`.

Exit codes:
  * 0 — no first-party Lean file has a `sorry` in proof position.
  * 1 — at least one does, or the pattern-detector self-check
    regressed.
-/

import Tools.CountSorries

open LegalKernel.Tools.CountSorries
open LegalKernel.Tools

/-- CLI entrypoint.  Reports per-file sorry counts; fails (exit 1) if
    any kernel-TCB file has a non-zero count, in which case the
    matching lines are echoed to stderr for the failing reviewer.

    AR.14: runs the pattern-detector self-check before the file
    scan so a regression in `isSorryProofPosition` fails fast
    rather than scanning the codebase under a broken detector. -/
def main : IO UInt32 := do
  -- AR.14 self-check.
  let failures := selfCheckPatternDetector
  if !failures.isEmpty then
    IO.eprintln "count_sorries: FAIL — pattern-detector self-check regressed:"
    for f in failures do
      IO.eprintln f
    return 1
  let counts ← aggregate
  let total := counts.foldl (fun acc p => acc + p.snd) (0 : Nat)
  IO.println s!"count_sorries: {total} sorry/sorries across {counts.length} file(s)."
  for (path, n) in counts do
    IO.println s!"  {path}: {n}"
  -- QG.1: any `sorry` in any first-party file fails the gate; the
  -- kernel-TCB files are reported first because they are the ones
  -- that also trigger the two-reviewer rule.
  for tcbPath in kernelTcbFiles do
    let ms ← fileMatches tcbPath
    if ms.length > 0 then
      IO.eprintln s!"count_sorries: kernel-TCB file '{tcbPath}' has {ms.length} sorry/sorries"
  if total > 0 then
    for (path, _) in counts do
      for (n, line) in ← fileMatches path do
        IO.eprintln s!"{path}:{n}: {line}"
    IO.eprintln s!"count_sorries: FAIL — {total} sorry/sorries in first-party sources."
    pure 1
  else
    IO.println "count_sorries: PASS — no first-party Lean file has a sorry in proof position."
    pure 0
