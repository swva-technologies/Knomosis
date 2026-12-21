-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
-/

/-
LegalKernel.Runtime.BudgetPricingSidecar — persistence of the
deployment's budget price list (GP.9.1 refunds, CB.6 pricing).

The admission gate prices every budget top-up and every
`claimBudgetRefund` against the deployment's `Authority.BudgetPricing`
(refund rate, mint price floor and per-action refund cap per gas leg),
supplied by the operator through the `--wei-per-budget-unit-*`,
`--budget-unit-price-*` and `--max-refund-per-action-*` CLI flags.
The price list is NOT part of the committed state, but it decides which
logged top-ups and refunds are admissible: a log produced under one
price list replays differently under another.  To turn that into a
CLEAR error, the runtime persists the price list next to the log and
cross-checks it on every log-touching command (including the
fault-proof oracle's `replay-up-to` / `export-cell-proofs`, so the
off-chain observer never recomputes a state commit under the wrong
prices), exactly as `BudgetSidecar` does for the budget config.

  * **Sidecar path**: `<logPath>.budgetpricingcfg`.
  * **Format** (one line, ASCII): `knomosis-budget-pricing/v1
    <refundEth> <refundBold> <priceEth> <priceBold> <capEth> <capBold>`.
  * **Check** (`checkConsistent`): if the sidecar exists, the current
    price list MUST equal it, else a precise error names the expected
    flags.  Absent sidecar ⇒ no constraint.
  * **Write** (`writeSidecarIfAbsent`): the writer (`process`) records
    the price list after a successful bootstrap, defaults included, so a
    log produced with refunds off cannot later be served by a
    refunds-on binary (an escalation: budget minted while refunds were
    off was never priced against a refund).
  * **Retired format**: a `<logPath>.refundratecfg` sidecar (the
    pre-CB.6 refund-rate-only format) is refused.  That log was admitted
    without the mint price floor, so this binary would reject its cheap
    top-ups on replay and diverge; it fails loudly instead.

The pure `encode` / `decode` round-trip is unit-tested; the IO
orchestration is exercised by the `runtime-budget-pricing-sidecar`
suite.
-/

import LegalKernel.Authority.BudgetPricing

namespace LegalKernel.Runtime.BudgetPricingSidecar

open LegalKernel LegalKernel.Authority

/-- The magic prefix identifying a v1 budget-pricing sidecar line. -/
def magic : String := "knomosis-budget-pricing/v1"

/-- The sidecar file path for a given log path:
    `<logPath>.budgetpricingcfg`. -/
def sidecarPath (logPath : System.FilePath) : System.FilePath :=
  System.FilePath.mk (logPath.toString ++ ".budgetpricingcfg")

/-- The retired pre-CB.6 sidecar path, `<logPath>.refundratecfg`,
    refused by every reader (see the module docstring). -/
def retiredSidecarPath (logPath : System.FilePath) : System.FilePath :=
  System.FilePath.mk (logPath.toString ++ ".refundratecfg")

/-- Encode a price list to its canonical one-line sidecar form
    (newline-terminated). -/
def encode (p : BudgetPricing) : String :=
  s!"{magic} {p.refundRateEth} {p.refundRateBold} {p.mintPriceEth} \
     {p.mintPriceBold} {p.refundCapEth} {p.refundCapBold}\n"

/-- Decode a sidecar line back to a price list.  Returns `none` on a
    missing / wrong magic prefix, the wrong field count, a non-`Nat`
    field, or a zero mint price (unrepresentable in `BudgetPricing`).
    Tolerant of trailing whitespace / a trailing newline / CRLF. -/
def decode (s : String) : Option BudgetPricing :=
  let cleaned := (s.replace "\n" " ").replace "\r" " "
  let toks := cleaned.splitOn " " |>.filter (· ≠ "")
  match toks with
  | [m, a, b, c, d, e, f] =>
    if m ≠ magic then none
    else match a.toNat?, b.toNat?, c.toNat?, d.toNat?, e.toNat?, f.toNat? with
      | some a, some b, some c, some d, some e, some f =>
          match BudgetPricing.ofFlags a b c d e f with
          | .ok p => some p
          | .error _ => none
      | _, _, _, _, _, _ => none
  | _ => none

-- The `decode (encode p) = some p` round-trip holds for every price
-- list; a closed-form proof would reason about decimal `Nat` rendering
-- and `String.splitOn`, so it is pinned by the
-- `runtime-budget-pricing-sidecar` suite across a range of price lists.

/-- A human-readable rendering of a price list's defining CLI flags,
    for error messages. -/
def describeFlags (p : BudgetPricing) : String :=
  s!"--wei-per-budget-unit-eth {p.refundRateEth} \
     --wei-per-budget-unit-bold {p.refundRateBold} \
     --budget-unit-price-eth {p.mintPriceEth} \
     --budget-unit-price-bold {p.mintPriceBold} \
     --max-refund-per-action-eth {p.refundCapEth} \
     --max-refund-per-action-bold {p.refundCapBold}"

/-- The error for a log carrying the retired refund-rate sidecar. -/
def retiredError (logPath : System.FilePath) : String :=
  s!"{retiredSidecarPath logPath} is a pre-CB.6 refund-rate sidecar: this \
     log was admitted without the budget mint price floor, so replaying it \
     here would reject its top-ups and diverge.  Start a new log."

/-- The error for an undecodable sidecar. -/
def corruptError (path : System.FilePath) : String :=
  s!"budget-pricing sidecar {path} is corrupt or unrecognised; expected \
     `{magic} <refundEth> <refundBold> <priceEth> <priceBold> <capEth> \
     <capBold>` with both prices at least 1"

/-- IO: LOAD the persisted price list.  `ok none` when no sidecar
    exists, `ok (some p)` when it decodes, `error` on a corrupt sidecar
    or a retired refund-rate sidecar (an auditor must fail loudly, never
    audit under the wrong prices).  Used by the auditor path
    (`knomosis-replay`), which takes no pricing flags. -/
def load (logPath : System.FilePath) :
    IO (Except String (Option BudgetPricing)) := do
  if ← (retiredSidecarPath logPath).pathExists then
    return .error (retiredError logPath)
  let path := sidecarPath logPath
  if ← path.pathExists then
    let contents ← IO.FS.readFile path
    match decode contents with
    | none => pure (.error (corruptError path))
    | some p => pure (.ok (some p))
  else
    pure (.ok none)

/-- IO: cross-check the current price list against any existing
    sidecar.  Absent → `.ok ()`; present and equal → `.ok ()`; present
    and different → `.error` naming the expected flags; corrupt or
    retired → `.error`. -/
def checkConsistent (logPath : System.FilePath) (current : BudgetPricing) :
    IO (Except String Unit) := do
  match ← load logPath with
  | .error msg => pure (.error msg)
  | .ok none => pure (.ok ())
  | .ok (some persisted) =>
    if persisted = current then
      pure (.ok ())
    else
      pure (.error
        s!"budget-pricing mismatch: this log was created with \
           `{describeFlags persisted}`, but the current invocation uses \
           `{describeFlags current}`.  Re-run with the original flags (the \
           price list decides which top-ups and refunds are admissible; \
           replaying under different prices rejects them and diverges).")

/-- IO: write the sidecar iff it does NOT already exist.  Called by the
    writer (`process`) after a successful bootstrap; records the default
    price list too (see the module docstring). -/
def writeSidecarIfAbsent (logPath : System.FilePath) (current : BudgetPricing) :
    IO Unit := do
  let path := sidecarPath logPath
  unless ← path.pathExists do
    IO.FS.writeFile path (encode current)

end LegalKernel.Runtime.BudgetPricingSidecar
