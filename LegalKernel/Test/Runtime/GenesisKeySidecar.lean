-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Test.Framework
import LegalKernel.Runtime.GenesisKeySidecar

/-!
# Tests for the genesis key registry flag and sidecar

Genesis Plan §8.2.  Covers entry parsing (shape, SEC1 prefix, actor
range, repeated actors), the sidecar round-trip, the genesis stamping
(the identity on no keys), and the IO check / write orchestration.
-/

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Runtime.GenesisKeySidecar
open LegalKernel.Test

namespace LegalKernel.Test.Runtime.GenesisKeySidecarTests

/-- A well-formed compressed key: `02` followed by 32 bytes of `11`. -/
def keyA : String := "02" ++ String.ofList ((List.replicate 64 '1'))

/-- A second well-formed key with the odd prefix. -/
def keyB : String := "03" ++ String.ofList ((List.replicate 64 'a'))

/-- Render a parse result for comparison: `(actor, hex)` pairs. -/
def shown (keys : List GenesisKey) : List (Nat × String) :=
  keys.map (fun (a, pk) => (a.toNat, encodeHex pk))

/-- `true` iff the parse failed. -/
def failed (r : Except String (List GenesisKey)) : Bool :=
  match r with
  | .error _ => true
  | .ok _ => false

/-- A unique log path under `/tmp`. -/
def scratchLog : IO System.FilePath := do
  pure (System.FilePath.mk s!"/tmp/knomosis-genesiskeys-{(← IO.monoNanosNow)}.log")

/-- The test list. -/
def tests : List TestCase :=
  [ { name := "parseEntries accepts compressed keys"
    , body := do
        match parseEntries [s!"10:{keyA}", s!"0:{keyB}"] with
        | .ok keys =>
          assertEq [(10, keyA), (0, keyB)] (shown keys) "both entries, in order"
        | .error e => throw <| IO.userError e
    }
  , { name := "parseEntries refuses malformed entries"
    , body := do
        assert (failed (parseEntries ["10"])) "no colon"
        assert (failed (parseEntries [s!"x:{keyA}"])) "non-numeric actor"
        assert (failed (parseEntries [s!"18446744073709551616:{keyA}"])) "actor past 64 bits"
        assert (failed (parseEntries ["10:02ab"])) "short key"
        assert (failed (parseEntries ["10:04" ++ String.ofList (List.replicate 64 '1')]))
          "uncompressed prefix"
        assert (failed (parseEntries ["10:0" ++ String.ofList (List.replicate 65 '1')]))
          "odd-length hex"
        assert (failed (parseEntries [s!"10:{keyA}", s!"10:{keyB}"])) "repeated actor"
    }
  , { name := "the sidecar round-trips, in ascending actor order"
    , body := do
        match parseEntries [s!"10:{keyA}", s!"0:{keyB}"] with
        | .ok keys =>
          match decode (encode keys) with
          | some keys' => assertEq [(0, keyB), (10, keyA)] (shown keys') "canonical order"
          | none => throw <| IO.userError "decode failed"
          assert ((encode keys).startsWith magic) "magic prefix"
          assert ((decode "knomosis-genesiskeys/v0 0:00").isNone) "wrong magic"
        | .error e => throw <| IO.userError e
    }
  , { name := "withGenesisKeys registers each key and is the identity on none"
    , body := do
        match parseEntries [s!"10:{keyA}"] with
        | .ok keys =>
          let es := withGenesisKeys ExtendedState.empty keys
          assertEq (some keyA) ((es.registry.lookup 10).map encodeHex) "actor 10 registered"
          assert ((es.registry.lookup 11).isNone) "actor 11 not registered"
          assert ((withGenesisKeys ExtendedState.empty []).registry.isEmpty) "no keys, empty registry"
        | .error e => throw <| IO.userError e
    }
  , { name := "checkConsistent and writeSidecarIfAbsent"
    , body := do
        let log ← scratchLog
        let some keys := (parseEntries [s!"10:{keyA}"]).toOption
          | throw <| IO.userError "parse"
        let some other := (parseEntries [s!"10:{keyB}"]).toOption
          | throw <| IO.userError "parse"
        writeSidecarIfAbsent log []
        assert (!(← (sidecarPath log).pathExists)) "no keys, no sidecar"
        writeSidecarIfAbsent log keys
        assert (← (sidecarPath log).pathExists) "keys, sidecar written"
        match ← checkConsistent log keys with
        | .ok () => pure ()
        | .error e => throw <| IO.userError s!"same keys refused: {e}"
        match ← checkConsistent log other with
        | .ok () => throw <| IO.userError "a different key accepted"
        | .error _ => pure ()
        match ← checkConsistent log [] with
        | .ok () => throw <| IO.userError "dropping the keys accepted"
        | .error _ => pure ()
        match ← load log with
        | .ok loaded => assertEq [(10, keyA)] (shown loaded) "auditor reload"
        | .error e => throw <| IO.userError e
        IO.FS.removeFile (sidecarPath log)
    }
  ]

end LegalKernel.Test.Runtime.GenesisKeySidecarTests
