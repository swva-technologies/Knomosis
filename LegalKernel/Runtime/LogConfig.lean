-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.PolicyTables
import LegalKernel.Runtime.ActionCostSidecar
import LegalKernel.Runtime.AmmReserveSidecar
import LegalKernel.Runtime.GasPoolSidecar
import LegalKernel.Runtime.GenesisKeySidecar
import LegalKernel.Runtime.Step

/-!
# LegalKernel.Runtime.LogConfig — the configuration a log runs under

Genesis Plan §8.7 (replay); remediation plan RX.4.

A log can only be replayed from the genesis state, and under the policy,
that produced it.  Four settings decide those, each persisted in a
sidecar next to the log: the action cost, the gas-pool caps, the
AMM-reserve switch and the genesis keys.  `LogConfig` is the four
together, and it is the ONLY place the
binaries turn them into a genesis state (`genesis`) and a
`RuntimeConfig` (`runtimeConfig`).

Every command that touches a log goes through `LogConfig.resolve`, once:

  * a setting given on the command line must equal the log's sidecar,
    or the command refuses to run;
  * a setting not given is read back from the sidecar.

So a reader that carries none of the producer's flags (the
`knomosis-replay` auditor, the exporters, the fault-proof observer)
runs under the producer's configuration, and no command can replay a
log under a different one.  With neither a flag nor a sidecar the
default applies.

**What a restart relies on (RX.7).**  `Runtime.restart_resumes`
proves that replaying the runtime's log and continuing reaches the state
of the uninterrupted run, for one fixed genesis state and
`RuntimeConfig`.  The sidecars supply exactly that hypothesis: each belongs to the genesis state (the gas-pool and AMM settings also to
the policy), and every log entry's post-state hash covers it, so a lost
or altered sidecar makes the replay of a non-empty log fail rather than
diverge.

The deployment id is not a sidecar.  Signatures cover it, so a wrong one
makes the replay of a non-empty log fail.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Runtime

open LegalKernel.Authority

/-- The settings a log's states depend on.  `none` (and `[]` for the
    keys) is "not given": the default, or the log's own setting once
    `resolve` has read it back. -/
structure LogConfig where
  /-- What each action costs its signer (`ActionCostSidecar`). -/
  actionCost   : Option Nat := none
  /-- The gas-pool drain caps; `none` means no pool
      (`GasPoolSidecar`). -/
  gasPool      : Option Bridge.GasPoolConfig := none
  /-- The AMM-reserve switch (`AmmReserveSidecar`). -/
  ammReserve   : Option Bridge.AmmReserveConfig := none
  /-- The genesis key registry (`GenesisKeySidecar`). -/
  genesisKeys  : List GenesisKeySidecar.GenesisKey := []

namespace LogConfig

/-- The state the log starts from: the empty state with the action
    cost stamped in, the gas-pool and AMM-reserve actors' local
    policies declared, and the genesis keys registered.  Each is the
    identity when its setting is absent. -/
def genesis (c : LogConfig) : ExtendedState :=
  GenesisKeySidecar.withGenesisKeys
    (Bridge.ammReserveGenesisStateOfConfig
      (Bridge.gasPoolGenesisStateOfConfig
        { ExtendedState.empty with
            actionCost := c.actionCost.getD ExtendedState.empty.actionCost }
        c.gasPool)
      c.ammReserve)
    c.genesisKeys

/-- The deployment's policy as data: `Bridge.binaryTable` of the
    genesis settings (PT.2, AD.5, CB.2).  It is fault-proof-only and
    bridge-backed: every kind but the unbacked supply movers, on every
    resource, each transfer, withdrawal, key replacement and reserve
    swap only from its own principal; the gas pool adds the pool actor's
    row and the AMM reserve the reserve actor's.
    `Bridge.binaryTable_agrees` states what it authorises,
    `Bridge.binaryTable_bridgeBacked` that ETH and BOLD stay
    bridge-backed. -/
def policyTable (c : LogConfig) : PolicyTable :=
  Bridge.binaryTable c.gasPool c.ammReserve

/-- What `runtimeStep` runs under for this log in the deployment
    `deploymentId`, with the production verifier. -/
def runtimeConfig (c : LogConfig) (deploymentId : ByteArray) : RuntimeConfig where
  verify       := Verify
  policy       := c.policyTable.toPolicy
  deploymentId := deploymentId

/-- One setting's resolution: a given value must agree with the
    persisted one, and an absent one is read back. -/
def resolveSetting {α : Type} (given persisted : Option α)
    (agree : α → α → Bool) (mismatch : α → α → String) : Except String (Option α) :=
  match given, persisted with
  | none,   p      => .ok p
  | some g, none   => .ok (some g)
  | some g, some p => if agree g p then .ok (some g) else .error (mismatch p g)

/-- A resolution that succeeds on a log with a recorded setting yields
    the recorded one, for any faithful comparison: no flag can change
    it. -/
@[api] theorem resolveSetting_ok_persisted {α : Type} (given r : Option α) (p : α)
    (agree : α → α → Bool) (mismatch : α → α → String)
    (hagree : ∀ a b, agree a b = true → a = b)
    (hok : resolveSetting given (some p) agree mismatch = .ok r) : r = some p := by
  cases given with
  | none => cases hok; rfl
  | some g =>
    simp only [resolveSetting] at hok
    split at hok
    · rename_i h; cases hok; rw [hagree g p h]
    · cases hok

/-- The refusal for a setting that differs from the log's. -/
def mismatchError (name persisted given : String) : String :=
  s!"{name} mismatch: this log was created with `{persisted}`, but the current \
     invocation uses `{given}`.  The setting decides the log's states and cannot \
     change for an existing log; repeat the original flags or omit them."

/-- IO: the configuration a command on `logPath` runs under, given the
    settings on its command line (`{}` for none).  An error on a setting
    that differs from the log's, or on a corrupt sidecar. -/
def resolve (logPath : System.FilePath) (given : LogConfig) :
    IO (Except String LogConfig) := do
  let cost ← ActionCostSidecar.load logPath
  let gasPool ← GasPoolSidecar.load logPath
  let amm ← AmmReserveSidecar.load logPath
  let keys ← GenesisKeySidecar.load logPath
  return do
    let actionCost ← resolveSetting given.actionCost (← cost) (· == ·)
      (fun p g => mismatchError "action-cost" s!"--action-cost {p}" s!"--action-cost {g}")
    let gasPool ← resolveSetting given.gasPool (← gasPool) (· == ·)
      (fun p g => mismatchError "gas-pool-config"
        (GasPoolSidecar.describeFlags p) (GasPoolSidecar.describeFlags g))
    let ammReserve ← resolveSetting given.ammReserve (← amm) (· == ·)
      (fun _ _ => mismatchError "AMM-reserve" "--amm-reserve" "--amm-reserve")
    let nonEmpty := fun (ks : List GenesisKeySidecar.GenesisKey) =>
      if ks.isEmpty then none else some ks
    -- Compared as registries, so the order of the flags does not matter.
    let genesisKeys ← resolveSetting (nonEmpty given.genesisKeys) (nonEmpty (← keys))
      (fun g p => (GenesisKeySidecar.registryOf g).toList ==
                    (GenesisKeySidecar.registryOf p).toList)
      (fun p g => mismatchError "genesis-key"
        (GenesisKeySidecar.describeFlags p) (GenesisKeySidecar.describeFlags g))
    return { actionCost, gasPool, ammReserve
             genesisKeys := genesisKeys.getD [] }

/-- IO: record the settings next to the log, after a successful
    bootstrap.  Never overwrites an existing sidecar. -/
def writeSidecarsIfAbsent (logPath : System.FilePath) (c : LogConfig) : IO Unit := do
  if let some n := c.actionCost then ActionCostSidecar.writeSidecarIfAbsent logPath n
  GasPoolSidecar.writeSidecarIfAbsent logPath c.gasPool
  AmmReserveSidecar.writeSidecarIfAbsent logPath c.ammReserve
  GenesisKeySidecar.writeSidecarIfAbsent logPath c.genesisKeys

end LogConfig
end LegalKernel.Runtime
