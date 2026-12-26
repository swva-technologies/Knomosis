-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.ClaimWatch: what an honest party says of
the claims in random runs (remediation plan DG.4b).

Each row of `claim_watch.json` is a claim in some state of the chain, with
what a watcher knows then: the marker, the settled root before the period,
the period's segments and the ledger's own roots.  Beside it is what `watch`
sends.  `runtime/knomosis-l1/tests/claim_watch.rs` holds the watcher to it.

The column formats are:

* a root is a number, as in the runs, in hex;
* elements are roots, but for the `blank` ones at the end, which are left out;
* what may be missing is a list of one or none;
* a verdict is `[]`, `[0]` for a false start, or `[1, turn, segment]`.

This module is non-TCB.
-/

import LegalKernel.FaultProof.ClaimWatch
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Gen.ClaimRuns

namespace LegalKernel.Test.Bridge.CrossCheck.ClaimWatch

open LegalKernel.FaultProof
open LegalKernel.FaultProof.ClaimChain
open LegalKernel.Test
open LegalKernel.Test.Gen.ClaimRuns

/-- A list of numbers. -/
def nums (xs : List Nat) : Json := .arr (xs.map .num)

/-- A root. -/
def rootJson (root : Nat) : Json := .str (String.ofList (Nat.toDigits 16 root))

/-- Elements, but for the blank ones at the end. -/
def elementsJson (elements : List Nat) : Json :=
  .arr ((elements.reverse.dropWhile (· = blank)).reverse.map rootJson)

/-- What is sent, as a row has it. -/
def verdict : Option (Transaction Nat) → List Nat
  | some (.refute _ s) => [1, s.turn, s.segment]
  | some _ => [0]
  | none => []

/-- A claim, what is known of it, and what `watch` says. -/
def row (c : Chain) (k : ClaimChain.Claim Nat) : Json :=
  let start := trueRoot (ledger c) c k.period
  .obj
    [ ("period", .num k.period)
    , ("marker", .num c.marker)
    , ("start", rootJson k.start)
    , ("complete", .num k.since.isSome.toNat)
    , ("blobs", .num (k.elements.length / 4096))
    , ("elements", elementsJson (k.elements.filterMap id))
    , ("settled", .arr ((c.rootBefore k.period).toList.map rootJson))
    , ("segments", nums ((List.range periodTurns).map (c.segments k.period)))
    , ("trueStart", rootJson start)
    , ("trueElements", elementsJson (elementsFrom (ledger c) c k.period start))
    , ("verdict", nums (verdict (watch (ledger c) c k))) ]

/-- The claims of a run, each when something changed that a watcher looks
    at.  Long ones are left out, for the file's size. -/
def rowsOf (r : GenRun) : List Json := Id.run do
  let mut c := init 0
  let mut rows : Array Json := #[]
  for (block, t) in r.ts do
    if let some next := c.step (refuter (ledger r.final)) block t then
      let settled := c.marker ≠ next.marker
      for k in next.claims do
        let changed := settled || !c.claims.any fun k' =>
          k'.bond = k.bond ∧ k'.period = k.period ∧ k'.elements.length = k.elements.length ∧
            k'.since = k.since
        if changed ∧ next.marker ≤ k.period + 1 ∧ k.period ≤ 8 ∧
            (elementsFrom (ledger next) next k.period 0).length ≤ 190 then
          rows := rows.push (row next k)
      c := next
  return rows.toList

/-- The rows. -/
def rows : List Json := ((genRuns 41 75).flatMap rowsOf)

/-- The fixture's JSON value. -/
def buildFixture (rows : List Json) : Json :=
  .obj [ ("identifier", .str "knomosis-claim-watch/v1"), ("rows", .arr rows) ]

/-- All tests. -/
def tests : List TestCase :=
  [ { name := "claim_watch.json has every verdict"
    , body := do
        let rows := rows
        let encoded := rows.map Json.encode
        for (verdict, least) in [("[]", 20), ("[0]", 5), ("[1,", 10)] do
          let have_ := encoded.countP fun row => (row.splitOn s!"\"verdict\":{verdict}").length > 1
          assertThat (have_ ≥ least) s!"{have_} rows with {verdict}"
        writeFixture "claim_watch.json" ((buildFixture rows).encode ++ "\n")
    } ]

end LegalKernel.Test.Bridge.CrossCheck.ClaimWatch
