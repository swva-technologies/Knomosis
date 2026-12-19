-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
ApiStabilityAudit — entrypoint wrapper for the
`api_stability_audit` executable.  See `Tools/ApiStabilityAudit.lean`
for the detection rule.  There is no allowlist.

Exit codes:
  * 0 — no unascribed API pin.
  * 1 — at least one unascribed pin.
-/

import Tools.ApiStabilityAudit

open LegalKernel.Tools.ApiStabilityAudit

/-- CLI entrypoint. -/
def main : IO UInt32 := do
  let (violations, files) ← aggregate
  if violations.isEmpty then
    IO.println s!"api_stability_audit: PASS — {files} test file(s) scanned; \
                  no unascribed API pin."
    pure 0
  else
    IO.eprintln s!"api_stability_audit: FAIL — {violations.length} \
                   API pin(s) with no type ascription:"
    for v in violations do
      IO.eprintln v.format
    IO.eprintln ""
    IO.eprintln "A `let _ := @thm` binding pins only that the NAME exists."
    IO.eprintln "CLAUDE.md's API-stability guarantee is that elaboration"
    IO.eprintln "fails when a signature changes, which requires the type:"
    IO.eprintln ""
    IO.eprintln "    let _proof : <the theorem's full type> := thm"
    pure 1
