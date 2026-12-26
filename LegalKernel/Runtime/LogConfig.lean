-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.PolicyTables
import LegalKernel.Runtime.GenesisKeySidecar
import LegalKernel.Runtime.Step

/-!
# LegalKernel.Runtime.LogConfig: the configuration a log runs under

Genesis Plan §8.7 (replay); remediation plan RX.4.

A log can only be replayed from the genesis state that produced it.  One
setting decides that state, the keys registered from the start, and it is
kept in a sidecar next to the log.  Everything else is the same for every
deployment, the policy (`Bridge.binaryTable`) included.  `LogConfig` is
the only place the binaries turn the setting into a genesis state
(`genesis`) and a `RuntimeConfig` (`runtimeConfig`).

Every command that touches a log goes through `LogConfig.resolve`, once:
keys given on the command line must be the log's, or the command refuses
to run; with none given they are read back.  So a reader that carries none
of the producer's flags (the `knomosis-replay` auditor, `replay-up-to`)
runs under the producer's configuration.

**What a restart relies on (RX.7).**  `Runtime.restart_resumes` proves
that replaying the runtime's log and continuing reaches the state of the
uninterrupted run, for one fixed genesis state and `RuntimeConfig`.  Every
log entry's post-state hash covers the keys, so a lost or altered sidecar
makes the replay of a non-empty log fail rather than diverge.  The
deployment id has no sidecar: signatures cover it, so a wrong one fails
the same way.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Runtime

open LegalKernel.Authority

/-- What a log's states depend on. -/
structure LogConfig where
  /-- The genesis key registry (`GenesisKeySidecar`).  Empty is "not
      given": the log's own, once `resolve` has read it back. -/
  genesisKeys : List GenesisKeySidecar.GenesisKey := []

namespace LogConfig

/-- The state the log starts from: the empty state with the genesis keys
    registered. -/
def genesis (c : LogConfig) : ExtendedState :=
  GenesisKeySidecar.withGenesisKeys ExtendedState.empty c.genesisKeys

/-- What `runtimeStep` runs under in the deployment `deploymentId`, with
    the production verifier. -/
def runtimeConfig (deploymentId : ByteArray) : RuntimeConfig where
  verify       := Verify
  policy       := Bridge.binaryTable.toPolicy
  deploymentId := deploymentId

/-- The keys a command runs under: given ones must be the log's, compared
    as registries, so that the order of the flags does not matter. -/
def resolveKeys (flags persisted : List GenesisKeySidecar.GenesisKey) :
    Except String (List GenesisKeySidecar.GenesisKey) :=
  if flags.isEmpty then .ok persisted
  else if persisted.isEmpty then .ok flags
  else if (GenesisKeySidecar.registryOf flags).toList ==
      (GenesisKeySidecar.registryOf persisted).toList then .ok persisted
  else .error s!"genesis-key mismatch: this log was created with \
    `{GenesisKeySidecar.describeFlags persisted}`, but the current invocation uses \
    `{GenesisKeySidecar.describeFlags flags}`.  The keys decide the log's states and \
    cannot change for an existing log; repeat the original flags or omit them."

/-- A resolution that succeeds on a log with recorded keys yields those: no
    flag can change them. -/
@[api] theorem resolveKeys_ok_persisted (flags persisted r : List GenesisKeySidecar.GenesisKey)
    (h_some : persisted ≠ []) (h : resolveKeys flags persisted = .ok r) : r = persisted := by
  unfold resolveKeys at h
  have h_nonempty : persisted.isEmpty = false := by simpa [List.isEmpty_iff] using h_some
  rw [h_nonempty] at h
  split at h
  · cases h; rfl
  · simp only [Bool.false_eq_true, ite_false] at h
    split at h <;> cases h
    rfl

/-- IO: the configuration a command on `logPath` runs under, given the
    settings on its command line (`{}` for none).  An error on keys that
    differ from the log's, or on a corrupt sidecar. -/
def resolve (logPath : System.FilePath) (asked : LogConfig) :
    IO (Except String LogConfig) := do
  let persisted ← GenesisKeySidecar.load logPath
  return do return { genesisKeys := ← resolveKeys asked.genesisKeys (← persisted) }

/-- IO: record the settings next to the log, after a successful
    bootstrap.  Never overwrites an existing sidecar. -/
def writeSidecarsIfAbsent (logPath : System.FilePath) (c : LogConfig) : IO Unit :=
  GenesisKeySidecar.writeSidecarIfAbsent logPath c.genesisKeys

end LogConfig
end LegalKernel.Runtime
