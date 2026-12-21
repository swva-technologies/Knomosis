-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-!
# Bulk-action opt-out persistence (remediation plan AD.5)

The `knomosis` binary's deployment table is fault-proof-only by default
(`Bridge.deploymentTableFor`): it admits neither of the two bulk actions
(`distributeOthers`, `proportionalDilute`) the one-step fault proof
cannot adjudicate.  `--allow-bulk-actions` opts a deployment out, for a
deployment that does not settle by fault proof.  The setting changes
the authority policy, so a log produced under it can only be replayed
under it, and the `knomosis-replay` auditor has no flags at all; it is
persisted next to the log like the AMM-reserve setting
(`AmmReserveSidecar`).

  * **Path**: `<logPath>.bulkactionscfg`.
  * **Format** (one line): `knomosis-bulk-actions/v1`.  The file's
    presence is the opt-out.
  * **Read back**: a log-touching command without the flag takes the
    setting from the sidecar (`load`), as the auditor does, so a
    forgotten flag cannot silently replay under the wrong policy.  With
    the flag and no sidecar, the run that creates the log writes it
    (`writeSidecarIfAbsent`, after a successful bootstrap).

Genesis Plan §8.2 (policy) and §7.5 (fault proofs).
-/


namespace LegalKernel.Runtime.BulkActionsSidecar

/-- The magic line identifying a v1 bulk-action opt-out sidecar. -/
def magic : String := "knomosis-bulk-actions/v1"

/-- The sidecar path for a log: `<logPath>.bulkactionscfg`. -/
def sidecarPath (logPath : System.FilePath) : System.FilePath :=
  System.FilePath.mk (logPath.toString ++ ".bulkactionscfg")

/-- The sidecar's contents (newline-terminated). -/
def encode : String := magic ++ "\n"

/-- Decode the sidecar: `true` exactly when the only token is the magic.
    Tolerates trailing whitespace and CRLF. -/
def decode (s : String) : Bool :=
  let cleaned := (s.replace "\n" " ").replace "\r" " "
  match cleaned.splitOn " " |>.filter (· ≠ "") with
  | [m] => m == magic
  | _ => false

/-- IO: the persisted setting.  `ok false` without a sidecar (the
    fault-proof-only default), `ok true` with a valid one, `error` with
    a corrupt one (never silently run under the wrong policy). -/
def load (logPath : System.FilePath) : IO (Except String Bool) := do
  let path := sidecarPath logPath
  if ← path.pathExists then
    if decode (← IO.FS.readFile path) then
      pure (.ok true)
    else
      pure (.error s!"bulk-action sidecar {path} is corrupt; expected `{magic}`")
  else
    pure (.ok false)

/-- IO: the setting a log-touching command runs under: the flag's if
    given, else the sidecar's. -/
def effective (logPath : System.FilePath) (flag : Bool) : IO (Except String Bool) := do
  if flag then pure (.ok true) else load logPath

/-- IO: record the opt-out after a successful bootstrap, only when it is
    on and no sidecar exists yet. -/
def writeSidecarIfAbsent (logPath : System.FilePath) (allowBulk : Bool) : IO Unit := do
  if allowBulk then
    let path := sidecarPath logPath
    unless ← path.pathExists do
      IO.FS.writeFile path encode

end LegalKernel.Runtime.BulkActionsSidecar
