-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
-/

/-
LegalKernel.Test.Runtime.BudgetPricingSidecar — the budget-pricing
sidecar (GP.9.1 refunds, CB.6 pricing).  Covers the `BudgetPricing`
per-leg accessors and `ofFlags` validation, the pure `encode` /
`decode` round-trip (standing in for the closed-form theorem), and the
IO `checkConsistent` / `writeSidecarIfAbsent` / `load` orchestration,
including the refusal of a retired pre-CB.6 refund-rate sidecar.
-/

import LegalKernel.Test.Framework
import LegalKernel.Runtime.BudgetPricingSidecar

open LegalKernel LegalKernel.Authority
open LegalKernel.Runtime
open LegalKernel.Runtime.BudgetPricingSidecar
open LegalKernel.Test

namespace LegalKernel.Test.Runtime.BudgetPricingSidecarTests

/-- `ofFlags` on values known to be valid (both prices at least 1). -/
def mk (a b c d e f : Nat) : BudgetPricing :=
  match BudgetPricing.ofFlags a b c d e f with
  | .ok p => p
  | .error _ => {}

/-- A spread of price lists: the default, single-leg refunds, both
    legs, and large / u64-boundary values. -/
def samples : List BudgetPricing :=
  [ {}
  , mk 5 0 5 1 500 0
  , mk 0 3000 1 3000 0 3000000
  , mk 1000000000000 0 1000000000000 3000000000000000 7 9
  , mk 0 18446744073709551615 18446744073709551615 1 18446744073709551615 0 ]

/-- The per-leg accessors and the defaults. -/
def pricingAccessors : TestCase := {
  name := "BudgetPricing: per-leg accessors, defaults, positive price everywhere"
  body := do
    let p := mk 5 0 7 4000 50 60
    assertEq (expected := 5) (actual := p.refundRate 0) "ETH refund rate"
    assertEq (expected := 0) (actual := p.refundRate 1) "BOLD refund rate"
    assertEq (expected := 0) (actual := p.refundRate 2) "off-leg refund rate is 0"
    assertEq (expected := 7) (actual := p.mintPrice 0) "ETH mint price"
    assertEq (expected := 4000) (actual := p.mintPrice 1) "BOLD mint price"
    assertEq (expected := 1) (actual := p.mintPrice 9) "off-leg mint price is 1"
    assertEq (expected := 50) (actual := p.refundCap 0) "ETH refund cap"
    assertEq (expected := 60) (actual := p.refundCap 1) "BOLD refund cap"
    assertEq (expected := 0) (actual := p.refundCap 2) "off-leg refund cap is 0"
    let d : BudgetPricing := {}
    assertEq (expected := 0) (actual := d.refundRate 0) "default: refunds off"
    assertEq (expected := 1) (actual := d.mintPrice 0) "default ETH price 1"
    assertEq (expected := 1) (actual := d.mintPrice 1) "default BOLD price 1"
    assertEq (expected := 0) (actual := d.refundCap 1) "default: no refund cap"
    assert (d = BudgetPricing.disabled) "disabled is the default"
}

/-- `ofFlags` refuses a zero mint price on either leg. -/
def pricingOfFlagsRejectsZeroPrice : TestCase := {
  name := "BudgetPricing.ofFlags refuses a zero mint price"
  body := do
    assert ((BudgetPricing.ofFlags 0 0 0 1 0 0) matches .error _) "zero ETH price refused"
    assert ((BudgetPricing.ofFlags 0 0 1 0 0 0) matches .error _) "zero BOLD price refused"
    assert ((BudgetPricing.ofFlags 0 0 1 1 0 0) matches .ok _) "unit prices accepted"
    assert ((BudgetPricing.ofFlags 1 1 1 1 0 0) matches .error _) "refunds on both legs refused"
}

/-- `decode (encode p) = some p` across the sample spread. -/
def roundTrip : TestCase := {
  name := "BudgetPricingSidecar.decode (encode p) = some p (round-trip)"
  body := do
    for p in samples do
      match decode (encode p) with
      | some p' => assert (p = p') s!"round-trip for {repr p}"
      | none => throw <| IO.userError s!"decode failed for encode {repr p}"
}

/-- A trailing newline, CRLF and extra spaces decode cleanly. -/
def tolerantDecode : TestCase := {
  name := "BudgetPricingSidecar.decode tolerates whitespace / CRLF"
  body := do
    let expected := mk 5 0 5 3000 10 20
    assert (decode s!"{magic} 5 0 5 3000 10 20\n" == some expected) "trailing newline"
    assert (decode s!"{magic} 5 0 5 3000 10 20\r\n" == some expected) "CRLF"
    assert (decode s!"{magic}  5 0   5 3000 10   20  " == some expected) "extra spaces"
}

/-- `decode` rejects a wrong magic, the wrong field count, a non-Nat,
    a zero mint price, and the retired two-rate line. -/
def decodeRejects : TestCase := {
  name := "BudgetPricingSidecar.decode rejects malformed lines"
  body := do
    assert (decode "wrong/magic 1 1 1 1 1 1" |>.isNone) "wrong magic rejected"
    assert (decode s!"{magic} 1 1 1 1 1" |>.isNone) "too few fields rejected"
    assert (decode s!"{magic} 1 1 1 1 1 1 1" |>.isNone) "too many fields rejected"
    assert (decode s!"{magic} 1 1 x 1 1 1" |>.isNone) "non-Nat field rejected"
    assert (decode s!"{magic} 1 1 0 1 1 1" |>.isNone) "zero ETH price rejected"
    assert (decode "knomosis-refund-rate/v1 5 3000" |>.isNone) "retired format rejected"
    assert (decode "" |>.isNone) "empty rejected"
}

/-- A unique temp path under `/tmp` for IO tests. -/
def tmpLog : IO System.FilePath := do
  pure (System.FilePath.mk s!"/tmp/knomosis-budgetpricing-{(← IO.monoNanosNow)}.log")

/-- Every price list writes a sidecar, the default included; a matching
    check passes and any differing field fails. -/
def writeAndCheck : TestCase := {
  name := "BudgetPricingSidecar.write/check: every price list recorded and enforced"
  body := do
    let logA ← tmpLog
    match (← checkConsistent logA (mk 5 0 5 1 10 0)) with
    | .ok () => pure ()
    | .error m => throw <| IO.userError s!"absent sidecar should be OK, got: {m}"
    -- The default is recorded, so a later refunds-on binary is refused.
    let logD ← tmpLog
    writeSidecarIfAbsent logD {}
    assert (← (sidecarPath logD).pathExists) "default price list must record a sidecar"
    match (← checkConsistent logD {}) with
    | .ok () => pure ()
    | .error m => throw <| IO.userError s!"default should re-check clean, got: {m}"
    match (← checkConsistent logD (mk 5 0 5 1 10 0)) with
    | .ok () => throw <| IO.userError "BUG: refunds enabled on a refunds-off log"
    | .error _ => pure ()
    IO.FS.removeFile (sidecarPath logD)
    let log ← tmpLog
    let p := mk 5 0 5 3000 10 20
    writeSidecarIfAbsent log p
    match (← checkConsistent log p) with
    | .ok () => pure ()
    | .error m => throw <| IO.userError s!"matching price list should pass, got: {m}"
    for q in [mk 6 0 5 3000 10 20, mk 0 1 5 3000 10 20, mk 5 0 4 3000 10 20,
              mk 5 0 5 2 10 20, mk 5 0 5 3000 11 20, mk 5 0 5 3000 10 0] do
      match (← checkConsistent log q) with
      | .ok () => throw <| IO.userError s!"BUG: mismatched price list accepted: {repr q}"
      | .error _ => pure ()
    -- A second write never clobbers.
    writeSidecarIfAbsent log (mk 99 0 99 99 99 99)
    match (← load log) with
    | .ok (some q) => assert (q = p) "original price list preserved (no clobber)"
    | _ => throw <| IO.userError "sidecar should load"
    IO.FS.removeFile (sidecarPath log)
}

/-- `load`: absent → none, present → some, corrupt → error, and a
    retired `.refundratecfg` sidecar → error even with no new sidecar. -/
def loadCases : TestCase := {
  name := "BudgetPricingSidecar.load: absent, present, corrupt, retired"
  body := do
    let logA ← tmpLog
    match (← load logA) with
    | .ok none => pure ()
    | _ => throw <| IO.userError "absent sidecar should load as none"
    let logC ← tmpLog
    IO.FS.writeFile (sidecarPath logC) "garbage\n"
    match (← load logC) with
    | .error _ => pure ()
    | _ => throw <| IO.userError "BUG: corrupt sidecar loaded"
    match (← checkConsistent logC {}) with
    | .error _ => pure ()
    | _ => throw <| IO.userError "BUG: corrupt sidecar passed the check"
    IO.FS.removeFile (sidecarPath logC)
    let logR ← tmpLog
    IO.FS.writeFile (retiredSidecarPath logR) "knomosis-refund-rate/v1 0 0\n"
    match (← load logR) with
    | .error _ => pure ()
    | _ => throw <| IO.userError "BUG: a retired refund-rate sidecar was accepted"
    match (← checkConsistent logR {}) with
    | .error _ => pure ()
    | _ => throw <| IO.userError "BUG: a retired refund-rate sidecar passed the check"
    IO.FS.removeFile (retiredSidecarPath logR)
}

/-- The budget-pricing sidecar suite. -/
def tests : List TestCase :=
  [ pricingAccessors
  , pricingOfFlagsRejectsZeroPrice
  , roundTrip
  , tolerantDecode
  , decodeRejects
  , writeAndCheck
  , loadCases ]

end LegalKernel.Test.Runtime.BudgetPricingSidecarTests
