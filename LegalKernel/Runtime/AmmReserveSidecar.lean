-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.AmmReservePolicy

/-!
# AMM-reserve config persistence (remediation plan PT.2)

`--amm-reserve` changes both halves of a deployment: the genesis state
(`ammReservePolicy` declared for `ammReserveActor`, which participates in
every post-state hash) and the authority policy (`Bridge.deploymentTable`).
A log produced with it can only be replayed with it, and the
`knomosis-replay` auditor has no flags at all, so the setting is
persisted next to the log like the gas-pool config
(`GasPoolSidecar`) and the genesis keys (`GenesisKeySidecar`).

  * **Path**: `<logPath>.ammreservecfg`.
  * **Format** (one line): `knomosis-ammreserve/v1`.  The config carries
    no parameters today; the file's presence is the setting.
  * **Read back**: a log-touching command without `--amm-reserve` takes
    the setting from the sidecar (`load`), as the auditor does, so a
    forgotten flag cannot silently replay under the wrong genesis or
    policy.  With the flag and no sidecar, the run is the one that
    creates the log (`writeSidecarIfAbsent`, after a successful
    bootstrap); with the flag on a log that has no sidecar but does
    have entries, replay's post-state-hash check still fails loudly.

Genesis Plan §8.2.
-/


namespace LegalKernel.Runtime.AmmReserveSidecar

open LegalKernel.Bridge (AmmReserveConfig)

/-- The magic line identifying a v1 AMM-reserve sidecar. -/
def magic : String := "knomosis-ammreserve/v1"

/-- The sidecar path for a log: `<logPath>.ammreservecfg`. -/
def sidecarPath (logPath : System.FilePath) : System.FilePath :=
  System.FilePath.mk (logPath.toString ++ ".ammreservecfg")

/-- The sidecar's contents (newline-terminated). -/
def encode (_ : AmmReserveConfig) : String := magic ++ "\n"

/-- Decode the sidecar: `some {}` exactly when the only token is the
    magic.  Tolerates trailing whitespace and CRLF. -/
def decode (s : String) : Option AmmReserveConfig :=
  let cleaned := (s.replace "\n" " ").replace "\r" " "
  match cleaned.splitOn " " |>.filter (· ≠ "") with
  | [m] => if m = magic then some {} else none
  | _ => none

/-- IO: the persisted setting.  `ok none` without a sidecar (the AMM
    reserve is off), `ok (some {})` with a valid one, `error` with a
    corrupt one (never silently run under the wrong genesis). -/
def load (logPath : System.FilePath) : IO (Except String (Option AmmReserveConfig)) := do
  let path := sidecarPath logPath
  if ← path.pathExists then
    match decode (← IO.FS.readFile path) with
    | some cfg => pure (.ok (some cfg))
    | none => pure (.error s!"AMM-reserve sidecar {path} is corrupt; expected `{magic}`")
  else
    pure (.ok none)

/-- IO: the setting a log-touching command runs under: the flag's if
    given, else the sidecar's. -/
def effective (logPath : System.FilePath) (flag : Option AmmReserveConfig) :
    IO (Except String (Option AmmReserveConfig)) := do
  match flag with
  | some cfg => pure (.ok (some cfg))
  | none => load logPath

/-- IO: record the setting after a successful bootstrap, only when the
    AMM reserve is on and no sidecar exists yet. -/
def writeSidecarIfAbsent (logPath : System.FilePath) (current : Option AmmReserveConfig) :
    IO Unit := do
  match current with
  | none => pure ()
  | some cfg =>
    let path := sidecarPath logPath
    unless ← path.pathExists do
      IO.FS.writeFile path (encode cfg)

end LegalKernel.Runtime.AmmReserveSidecar
