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

* A command given no keys runs under the ones the log was created with;
  one given the same keys is accepted, and different ones are refused.
* A log without a sidecar imposes nothing, and a corrupt sidecar is
  refused with or without flags.
* The genesis state carries the keys.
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

/-- A configuration with two genesis keys. -/
def full : LogConfig where
  genesisKeys  := [(10, key 1), (11, key 2)]

/-- The settings, comparably. -/
def shown (c : LogConfig) : String :=
  toString <| (GenesisKeySidecar.registryOf c.genesisKeys).toList.map
    fun (a, k) => (a, HexFormat.bytesHex k)

/-- Remove `log`'s sidecar. -/
def cleanup (log : System.FilePath) : IO Unit := do
  let p := GenesisKeySidecar.sidecarPath log
  if ← p.pathExists then IO.FS.removeFile p

/-- `resolve`, as an IO failure on error. -/
def resolved (log : System.FilePath) (asked : LogConfig) : IO LogConfig := do
  match ← asked.resolve log with
  | .ok c => pure c
  | .error e => throw <| IO.userError s!"resolve refused: {e}"

/-- Two users, with mock keys. -/
def users : LogConfig where
  genesisKeys := [(10, mockPubKey 10), (11, mockPubKey 11)]

/-- Entry `i` of the list: L1 deposits to fund the users, then signed
    transfers back and forth, with a withdrawal every tenth, and an overdraft
    (refused, so it takes no log index) every seventh. -/
def submission (i : Nat) (es : ExtendedState) : LedgerAction :=
  if i < 2 then
    ⟨.depositWithFee (if i = 0 then 10 else 11) 100000 (2000 * weiPerBudgetUnit) i 0,
      Bridge.bridgeActor, .deposited⟩
  else
    let (a, b) : ActorId × ActorId := if i % 2 = 0 then (10, 11) else (11, 10)
    let action : Action := if i % 10 = 0 then .withdraw 0 a 3 Bridge.EthAddress.zero 2
      else .transfer 0 a b (if i % 7 = 0 then 10000000 else 5)
    ({ action, signer := a, nonce := expectsNonce es a
       sig := mockSign (mockPubKey a.toNat) ByteArray.empty, limits := {} } : SignedAction)

/-- Run `submission i` for `i` in `[lo, hi)`, writing the log. -/
def submitRange (rs0 : RuntimeState) (lo hi : Nat) : IO RuntimeState := do
  let mut rs := rs0
  for i in [lo:hi] do
    let action := submission i rs.state
    let position := rs.placeOf action
    if let .ok state := runtimeStep (rs.config mockVerify) rs.state position action then
      let next := rs.toCommittedState.advance state action
      let entry := acceptedEntry rs.prevHash position action next
      appendEntry rs.logPath entry
      rs := rs.advance next entry
  return rs

/-- Bootstrap from the log at `log` with the settings `asked`. -/
def start (log : System.FilePath) (asked : LogConfig) : IO RuntimeState := do
  let c ← resolved log asked
  let run := LogConfig.runtimeConfig (ByteArray.mk #[7])
  match ← bootstrapWith mockVerify run.policy c.genesis log run.deploymentId with
  | .ok (rs, none) => c.writeSidecarsIfAbsent log; pure rs
  | .ok (_, some _) => throw <| IO.userError "the log has a torn tail"
  | .error e => throw <| IO.userError s!"bootstrap failed: {repr e}"

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "a log's keys are read back, and accepted when repeated"
    , body := do
        let log ← tmpLog
        full.writeSidecarsIfAbsent log
        assertEq (shown full) (shown (← resolved log {})) "no flags: the log's settings"
        assertEq (shown full) (shown (← resolved log full)) "the same flags"
        let swapped := { full with genesisKeys := full.genesisKeys.reverse }
        assertEq (shown full) (shown (← resolved log swapped)) "the key order does not matter"
        cleanup log
    }
  , { name := "keys that differ from the log's is refused"
    , body := do
        let log ← tmpLog
        full.writeSidecarsIfAbsent log
        let differing : List (String × LogConfig) :=
          [ ("genesis key", { genesisKeys := [(10, key 3), (11, key 2)] })
          , ("missing genesis key", { genesisKeys := [(10, key 1)] }) ]
        for (what, asked) in differing do
          match ← asked.resolve log with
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
        let log ← tmpLog
        IO.FS.writeFile (GenesisKeySidecar.sidecarPath log) "garbage\n"
        for asked in [({} : LogConfig), full] do
          match ← asked.resolve log with
          | .ok _ => throw <| IO.userError "BUG: a corrupt sidecar was accepted"
          | .error _ => pure ()
        cleanup log
    }
  , { name := "the genesis state carries the keys"
    , body := do
        assertEq 2 full.genesis.registry.size "genesis keys"
        assertEq 0 ({} : LogConfig).genesis.registry.size "no key by default"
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
        assertThat (straight.logIndex > 800 && straight.logIndex < 1000)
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
