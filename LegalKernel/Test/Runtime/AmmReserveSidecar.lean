-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Test.Framework
import LegalKernel.Runtime.AmmReserveSidecar

/-!
LegalKernel.Test.Runtime.AmmReserveSidecar — the `<log>.ammreservecfg`
sidecar (remediation plan PT.2): the line codec, read-back when the
flag is absent, and the write discipline (only when on, never
clobbering).  Genesis Plan §8.2.
-/

open LegalKernel
open LegalKernel.Bridge
open LegalKernel.Runtime.AmmReserveSidecar
open LegalKernel.Test

namespace LegalKernel.Test.Runtime.AmmReserveSidecarTests

/-- A fresh log path under `/tmp`. -/
def tmpLog : IO System.FilePath := do
  pure (System.FilePath.mk s!"/tmp/knomosis-ammreservesidecar-{(← IO.monoNanosNow)}.log")

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "AmmReserveSidecar: decode (encode c) = some c, tolerant of whitespace"
    , body := do
        assert (decode (encode {}) == some {}) "round trip"
        assert (decode (magic ++ "\r\n  ") == some {}) "CRLF and spaces"
    }
  , { name := "AmmReserveSidecar: malformed lines are refused"
    , body := do
        for bad in ["", "knomosis-ammreserve/v2", "knomosis-gaspool/v1 1 2",
                    magic ++ " extra"] do
          assert (decode bad == none) s!"refuses {bad}"
    }
  , { name := "AmmReserveSidecar: load is none without a sidecar, some with one, error if corrupt"
    , body := do
        let log ← tmpLog
        match (← load log) with
        | .ok none => pure ()
        | _ => throw <| IO.userError "absent sidecar should load as none"
        writeSidecarIfAbsent log (some {})
        match (← load log) with
        | .ok (some _) => pure ()
        | _ => throw <| IO.userError "present sidecar should load as some"
        IO.FS.removeFile (sidecarPath log)
        let bad ← tmpLog
        IO.FS.writeFile (sidecarPath bad) "garbage\n"
        match (← load bad) with
        | .error _ => pure ()
        | .ok _ => throw <| IO.userError "BUG: corrupt sidecar loaded"
        IO.FS.removeFile (sidecarPath bad)
    }
  , { name := "AmmReserveSidecar: the flag wins, else the sidecar is read back"
    , body := do
        let log ← tmpLog
        match (← effective log none) with
        | .ok none => pure ()
        | _ => throw <| IO.userError "no flag, no sidecar: off"
        match (← effective log (some {})) with
        | .ok (some _) => pure ()
        | _ => throw <| IO.userError "flag given: on"
        writeSidecarIfAbsent log (some {})
        match (← effective log none) with
        | .ok (some _) => pure ()
        | _ => throw <| IO.userError "BUG: a forgotten flag dropped the persisted setting"
        IO.FS.removeFile (sidecarPath log)
    }
  , { name := "AmmReserveSidecar: off writes nothing, and a write never clobbers"
    , body := do
        let log ← tmpLog
        writeSidecarIfAbsent log none
        assert (!(← (sidecarPath log).pathExists)) "off writes no sidecar"
        IO.FS.writeFile (sidecarPath log) "garbage\n"
        writeSidecarIfAbsent log (some {})
        assert ((← IO.FS.readFile (sidecarPath log)) == "garbage\n") "no clobber"
        IO.FS.removeFile (sidecarPath log)
    }
  ]

end LegalKernel.Test.Runtime.AmmReserveSidecarTests
