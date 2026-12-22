-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Runtime.LogConfig
import LegalKernel.Test.Framework

/-!
# Tests for `LegalKernel.Runtime.LogConfig` (remediation plan RX.4)

* A command given no settings runs under the ones the log was created
  with; one given the same settings is accepted.
* A setting that differs from the log's is refused, one test per
  setting.
* A log without sidecars imposes nothing, and a corrupt sidecar is
  refused with or without flags.
* The genesis state carries every setting.
-/

namespace LegalKernel.Test.Runtime.LogConfigTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Runtime
open LegalKernel.Test

/-- A unique log path for IO tests. -/
def tmpLog : IO System.FilePath := do
  pure (System.FilePath.mk s!"/tmp/knomosis-logconfig-{(← IO.monoNanosNow)}.log")

/-- A compressed key whose last byte is `b`. -/
def key (b : UInt8) : PublicKey := ByteArray.mk (#[0x02] ++ Array.replicate 31 0 ++ #[b])

/-- A configuration with every setting off its default. -/
def full : LogConfig where
  budgetPolicy := some (.bounded 10 2 1 5)
  gasPool      := some { maxDrainPerActionEth := 1000, maxDrainPerActionBold := 3000 }
  ammReserve   := some {}
  pricing      := (BudgetPricing.ofFlags 5 0 5 3000 10 0).toOption
  genesisKeys  := [(10, key 1), (11, key 2)]

/-- The settings, comparably. -/
def shown (c : LogConfig) : String :=
  s!"{repr c.budgetPolicy} {repr c.gasPool} {c.ammReserve.isSome} {repr c.pricing} \
     {(GenesisKeySidecar.registryOf c.genesisKeys).toList.map
        (fun (a, k) => (a, GenesisKeySidecar.encodeHex k))}"

/-- Remove every sidecar of `log`. -/
def cleanup (log : System.FilePath) : IO Unit := do
  for p in [BudgetSidecar.sidecarPath log, GasPoolSidecar.sidecarPath log,
            AmmReserveSidecar.sidecarPath log, BudgetPricingSidecar.sidecarPath log,
            GenesisKeySidecar.sidecarPath log] do
    if ← p.pathExists then IO.FS.removeFile p

/-- `resolve`, as an IO failure on error. -/
def resolved (log : System.FilePath) (given : LogConfig) : IO LogConfig := do
  match ← given.resolve log with
  | .ok c => pure c
  | .error e => throw <| IO.userError s!"resolve refused: {e}"

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "a log's settings are read back, and accepted when repeated"
    , body := do
        let log ← tmpLog
        full.writeSidecarsIfAbsent log
        assertEq (shown full) (shown (← resolved log {})) "no flags: the log's settings"
        assertEq (shown full) (shown (← resolved log full)) "the same flags"
        let swapped := { full with genesisKeys := full.genesisKeys.reverse }
        assertEq (shown full) (shown (← resolved log swapped)) "the key order does not matter"
        cleanup log
    }
  , { name := "a setting that differs from the log's is refused"
    , body := do
        let log ← tmpLog
        full.writeSidecarsIfAbsent log
        let differing : List (String × LogConfig) :=
          [ ("free tier", { budgetPolicy := some (.bounded 99 2 1 5) })
          , ("epoch length", { budgetPolicy := some (.bounded 10 2 1 7) })
          , ("gas-pool cap", { gasPool := some { maxDrainPerActionEth := 999,
                                                 maxDrainPerActionBold := 3000 } })
          , ("price list", { pricing := some {} })
          , ("genesis key", { genesisKeys := [(10, key 3), (11, key 2)] })
          , ("missing genesis key", { genesisKeys := [(10, key 1)] }) ]
        for (what, given) in differing do
          match ← given.resolve log with
          | .ok _ => throw <| IO.userError s!"BUG: a different {what} was accepted"
          | .error _ => pure ()
        cleanup log
    }
  , { name := "a log without sidecars imposes nothing"
    , body := do
        let log ← tmpLog
        assertEq (shown {}) (shown (← resolved log {})) "defaults"
        assertEq (shown full) (shown (← resolved log full)) "the flags stand"
    }
  , { name := "a corrupt sidecar is refused, with flags or without"
    , body := do
        for path in [BudgetSidecar.sidecarPath, GasPoolSidecar.sidecarPath,
                     AmmReserveSidecar.sidecarPath, BudgetPricingSidecar.sidecarPath,
                     GenesisKeySidecar.sidecarPath] do
          let log ← tmpLog
          IO.FS.writeFile (path log) "garbage\n"
          for given in [({} : LogConfig), full] do
            match ← given.resolve log with
            | .ok _ => throw <| IO.userError s!"BUG: corrupt {path log} accepted"
            | .error _ => pure ()
          IO.FS.removeFile (path log)
    }
  , { name := "the genesis state carries every setting"
    , body := do
        let g := full.genesis
        assertEq (BudgetPolicy.bounded 10 2 1 5) g.budgetPolicy "budget policy"
        assertEq 2 g.localPolicies.size "gas-pool and AMM-reserve declarations"
        assertEq 2 g.registry.size "genesis keys"
        let d := ({} : LogConfig).genesis
        assertEq ExtendedState.empty.budgetPolicy d.budgetPolicy "default budget policy"
        assertEq 0 d.localPolicies.size "no declaration by default"
        assertEq 0 d.registry.size "no key by default"
    }
  ]

end LegalKernel.Test.Runtime.LogConfigTests
