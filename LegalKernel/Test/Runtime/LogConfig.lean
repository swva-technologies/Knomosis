-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Runtime.LogConfig
import LegalKernel.Runtime.Loop
import LegalKernel.Test.Framework
import LegalKernel.Test.MockCrypto

/-!
# Tests for `LegalKernel.Runtime.LogConfig` (remediation plan RX.4)

* A command given no settings runs under the ones the log was created
  with; one given the same settings is accepted.
* A setting that differs from the log's is refused, one test per
  setting.
* A log without sidecars imposes nothing, and a corrupt sidecar is
  refused with or without flags.
* The genesis state carries every setting.
* A thousand-action run interrupted by restarts, each of which knows
  only the log, reaches the uninterrupted run's state (RX.7).
-/

namespace LegalKernel.Test.Runtime.LogConfigTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.MockCrypto

/-- A unique log path for IO tests. -/
def tmpLog : IO System.FilePath := do
  pure (System.FilePath.mk s!"/tmp/knomosis-logconfig-{(← IO.monoNanosNow)}.log")

/-- A compressed key whose last byte is `b`. -/
def key (b : UInt8) : PublicKey := ByteArray.mk (#[0x02] ++ Array.replicate 31 0 ++ #[b])

/-- A configuration with every setting off its default. -/
def full : LogConfig where
  actionCost   := some 2
  gasPool      := some { maxDrainPerActionEth := 1000, maxDrainPerActionBold := 3000 }
  ammReserve   := some {}
  genesisKeys  := [(10, key 1), (11, key 2)]

/-- The settings, comparably. -/
def shown (c : LogConfig) : String :=
  s!"{repr c.actionCost} {repr c.gasPool} {c.ammReserve.isSome} \
     {(GenesisKeySidecar.registryOf c.genesisKeys).toList.map
        (fun (a, k) => (a, GenesisKeySidecar.encodeHex k))}"

/-- Remove every sidecar of `log`. -/
def cleanup (log : System.FilePath) : IO Unit := do
  for p in [ActionCostSidecar.sidecarPath log, GasPoolSidecar.sidecarPath log,
            AmmReserveSidecar.sidecarPath log, GenesisKeySidecar.sidecarPath log] do
    if ← p.pathExists then IO.FS.removeFile p

/-- `resolve`, as an IO failure on error. -/
def resolved (log : System.FilePath) (given : LogConfig) : IO LogConfig := do
  match ← given.resolve log with
  | .ok c => pure c
  | .error e => throw <| IO.userError s!"resolve refused: {e}"

/-- Two users, with mock keys. -/
def users : LogConfig :=
  { full with genesisKeys := [(10, mockPubKey 10), (11, mockPubKey 11)] }

/-- Entry `i` of the list: L1 deposits to fund the users, then signed
    transfers back and forth, with a withdrawal every tenth, and an overdraft
    (refused, so it takes no log index) every seventh. -/
def submission (i : Nat) (es : ExtendedState) : LedgerAction :=
  if i < 2 then
    ⟨.depositWithFee (if i = 0 then 10 else 11) 100000 (2000 * weiPerBudgetUnit) i 0,
      Bridge.bridgeActor, .queued⟩
  else
    let (a, b) : ActorId × ActorId := if i % 2 = 0 then (10, 11) else (11, 10)
    let action : Action := if i % 10 = 0 then .withdraw 0 a 3 Bridge.EthAddress.zero
      else .transfer 0 a b (if i % 7 = 0 then 10000000 else 5)
    ({ action, signer := a, nonce := expectsNonce es a
       sig := mockSign (mockPubKey a.toNat) ByteArray.empty } : SignedAction)

/-- Run `submission i` for `i` in `[lo, hi)`, writing the log. -/
def submitRange (rs0 : RuntimeState) (lo hi : Nat) : IO RuntimeState := do
  let mut rs := rs0
  for i in [lo:hi] do
    let action := submission i rs.state
    let position := action.placeFrom rs.next
    if let .ok state := runtimeStep (rs.config mockVerify) rs.state position action then
      let next := rs.toCommittedState.advance state action
      let entry := acceptedEntry rs.prevHash position action next
      appendEntry rs.logPath entry
      rs := rs.advance next entry
  return rs

/-- Bootstrap from the log at `log` with the settings `given`. -/
def start (log : System.FilePath) (given : LogConfig) : IO RuntimeState := do
  let c ← resolved log given
  let run := c.runtimeConfig (ByteArray.mk #[7])
  match ← bootstrapWith mockVerify run.policy c.genesis log run.deploymentId with
  | .ok (rs, none) => c.writeSidecarsIfAbsent log; pure rs
  | .ok (_, some _) => throw <| IO.userError "the log has a torn tail"
  | .error e => throw <| IO.userError s!"bootstrap failed: {repr e}"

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
          [ ("action cost", { actionCost := some 3 })
          , ("gas-pool cap", { gasPool := some { maxDrainPerActionEth := 999,
                                                 maxDrainPerActionBold := 3000 } })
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
        for path in [ActionCostSidecar.sidecarPath, GasPoolSidecar.sidecarPath,
                     AmmReserveSidecar.sidecarPath,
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
        assertEq 2 g.actionCost "action cost"
        assertEq 2 g.localPolicies.size "gas-pool and AMM-reserve declarations"
        assertEq 2 g.registry.size "genesis keys"
        let d := ({} : LogConfig).genesis
        assertEq ExtendedState.empty.actionCost d.actionCost "default action cost"
        assertEq 0 d.localPolicies.size "no declaration by default"
        assertEq 0 d.registry.size "no key by default"
    }
  , { name := "RX.7: restarts from log and sidecars are invisible over 1,000 actions"
    , body := do
        let log ← tmpLog
        let straight ← submitRange (← start log users) 0 1000
        cleanup log
        IO.FS.removeFile log
        let log ← tmpLog
        let mut rs ← submitRange (← start log users) 0 100
        for k in [1:10] do
          -- A new process: it is given the path of the log and no flag.
          rs ← submitRange (← start log {}) (100 * k) (100 * (k + 1))
        assertEq straight.logIndex rs.logIndex "log length"
        assert (straight.logIndex > 800 && straight.logIndex < 1000)
          "most submissions are accepted and some are refused"
        assertEq straight.prevHash.toList rs.prevHash.toList "log head hash"
        assertEq (hashEncodable straight.state).toList (hashEncodable rs.state).toList "state"
        cleanup log
        IO.FS.removeFile log
    }
  , { name := "API pins"
    , body := do
        let _ : ∀ (cfg : RuntimeConfig) (genesis : ExtendedState)
            (before after : List (Nat × LedgerAction)),
            let log := (runtimeLog cfg 0 zeroHash (.of genesis) before).1
            ∃ cs, replayWith cfg.verify cfg.deploymentId cfg.policy genesis log = .ok cs ∧
              (runtimeFold cfg ⟨nextPosition log, cs.state⟩ after).state =
                runtimeReplay cfg genesis (before ++ after) := @restart_resumes
        pure ()
    }
  ]

end LegalKernel.Test.Runtime.LogConfigTests
