-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Runtime.ActionCostSidecar: the action-cost sidecar's
format, and what it refuses.
-/

import LegalKernel.Runtime.ActionCostSidecar
import LegalKernel.Test.Framework

namespace LegalKernel.Test.Runtime.ActionCostSidecarTests

open LegalKernel.Runtime.ActionCostSidecar
open LegalKernel.Test

/-- A fresh log path under `/tmp`. -/
def tmpLog : IO System.FilePath := do
  pure (System.FilePath.mk s!"/tmp/knomosis-actioncost-{(← IO.monoNanosNow)}.log")

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "a cost survives the round trip"
    , body := do
        for cost in [1, 2, 1000000, 256 ^ 8 - 1] do
          assertEq (some cost) (decode (encode cost)) s!"{cost}" }
  , { name := "a malformed line or a zero cost is refused"
    , body := do
        for line in ["", "7", s!"{magic}", s!"{magic} 0", s!"{magic} x", s!"{magic} 1 2",
            "knomosis-budget/v1 7"] do
          assertEq none (decode line) line }
  , { name := "only a cost other than the default is written, and never over another"
    , body := do
        let log ← tmpLog
        writeSidecarIfAbsent log 1
        match ← load log with
        | .ok none => pure ()
        | _ => throw (IO.userError "the default cost wrote a sidecar")
        writeSidecarIfAbsent log 7
        writeSidecarIfAbsent log 9
        match ← load log with
        | .ok (some 7) => pure ()
        | _ => throw (IO.userError "expected the first cost written")
        IO.FS.writeFile (sidecarPath log) "garbage\n"
        match ← load log with
        | .error _ => pure ()
        | .ok _ => throw (IO.userError "a corrupt sidecar loaded")
        IO.FS.removeFile (sidecarPath log) } ]

end LegalKernel.Test.Runtime.ActionCostSidecarTests
