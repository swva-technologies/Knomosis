-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
-/

/-
LegalKernel.Runtime.BudgetSidecar — GP.6.2 budget-config persistence.

The per-actor budget gate's configuration (`BudgetPolicy`,
which carries the epoch length) participates in every log entry's
post-state hash.  An operator who restarts `knomosis process` /
`replay` with a DIFFERENT budget config than the one a log was
created under therefore hits an opaque `postStateHash` mismatch deep
in replay.  To turn that into a CLEAR, actionable error, the runtime
persists the budget config in a sidecar file next to the log, and every
log-touching command runs under it (`Runtime.LogConfig`).

Design:

  * **Sidecar path**: `<logPath>.budgetcfg`.
  * **Format** (one line, ASCII): `knomosis-budget/v1 <ft> <ac> <ce>
    <epochLength>` where the four fields are the bounded policy's
    `freeTier` / `actionCost` / `currentEpoch` and the epoch length.
  * **Read** (`load`): `Runtime.LogConfig.resolve` refuses a command
    whose flags differ from the sidecar, and reads the setting back when
    no flag gives it.
  * **Write** (`writeSidecarIfAbsent`): the writer (`process`) records
    the config after a successful bootstrap, but ONLY for a
    non-default config — a default (`bounded 0 1 0 0`, no advancement)
    deployment creates no sidecar, preserving the pre-GP.6.2 on-disk
    footprint byte-for-byte.

The pure `encode` / `decode` round-trip + `isDefault` predicate are
unit-tested; the IO orchestration is exercised by the
`integration-budget-sidecar` suite.
-/

import LegalKernel.Authority.Nonce

namespace LegalKernel.Runtime.BudgetSidecar

open LegalKernel.Authority

/-- The magic prefix identifying a v1 budget-config sidecar line. -/
def magic : String := "knomosis-budget/v1"

/-- `true` iff this is the genesis-default config (nothing to protect:
    a default deployment writes no sidecar). -/
def isDefault (p : BudgetPolicy) : Bool :=
  p == .bounded 0 1 0 0

/-- The sidecar file path for a given log path: `<logPath>.budgetcfg`. -/
def sidecarPath (logPath : System.FilePath) : System.FilePath :=
  System.FilePath.mk (logPath.toString ++ ".budgetcfg")

/-- Encode a policy to its canonical one-line sidecar form
    (newline-terminated). -/
def encode : BudgetPolicy → String
  | .bounded freeTier actionCost currentEpoch epochLength =>
    s!"{magic} {freeTier} {actionCost} {currentEpoch} {epochLength}\n"

/-- Decode a sidecar line back to a `BudgetPolicy`, through the clamping
    smart constructor.  Returns `none`
    on a missing / wrong magic prefix, the wrong field count, or any
    non-`Nat` field.  Tolerant of trailing whitespace / a trailing
    newline. -/
def decode (s : String) : Option BudgetPolicy :=
  -- Normalise line endings to spaces, then split + drop empties so a
  -- trailing newline / CRLF / repeated spaces don't corrupt the last
  -- token.
  let cleaned := (s.replace "\n" " ").replace "\r" " "
  let toks := cleaned.splitOn " " |>.filter (· ≠ "")
  match toks with
  | [m, ftStr, acStr, ceStr, elStr] =>
    if m ≠ magic then none
    else match ftStr.toNat?, acStr.toNat?, ceStr.toNat?, elStr.toNat? with
      | some ft, some ac, some ce, some el =>
        some (.mkBounded ft ac ce el)
      | _, _, _, _ => none
  | _ => none

-- NOTE: the `decode (encode p) = some p` round-trip holds for every
-- policy with a positive action cost, but a closed-form Lean proof would have to reason
-- about decimal `Nat` rendering + `String.splitOn`, which is
-- disproportionately painful.  Per the project's value-level test
-- convention it is pinned by the `integration-budget-sidecar` suite
-- (`budgetSidecarRoundTrip`) across a range of configs instead.

/-- A human-readable rendering of a config's defining CLI flags, for
    error messages. -/
def describeFlags : BudgetPolicy → String
  | .bounded freeTier actionCost currentEpoch epochLength =>
    s!"--budget-policy bounded --free-tier {freeTier} --action-cost {actionCost} " ++
    s!"--current-epoch {currentEpoch} --epoch-length {epochLength}"

/-- IO: the persisted budget policy.  `ok none` when no sidecar exists
    (the default policy), `ok (some p)` when it decodes, and an error
    when it is corrupt (never silently run under another policy). -/
def load (logPath : System.FilePath) :
    IO (Except String (Option BudgetPolicy)) := do
  let path := sidecarPath logPath
  if ← path.pathExists then
    let contents ← IO.FS.readFile path
    match decode contents with
    | none =>
      pure (.error
        s!"budget-config sidecar {path} is corrupt or unrecognised; \
           expected `{magic} <freeTier> <actionCost> <currentEpoch> <epochLength>`")
    | some cfg => pure (.ok (some cfg))
  else
    pure (.ok none)

/-- IO: write the sidecar iff it does NOT already exist AND the config
    is non-default.  Called by the writer (`process`) after a
    successful bootstrap, so a default-config deployment never creates
    a sidecar (preserving the pre-GP.6.2 on-disk footprint). -/
def writeSidecarIfAbsent (logPath : System.FilePath) (current : BudgetPolicy) :
    IO Unit := do
  if isDefault current then
    pure ()
  else
    let path := sidecarPath logPath
    unless ← path.pathExists do
      IO.FS.writeFile path (encode current)

end LegalKernel.Runtime.BudgetSidecar
