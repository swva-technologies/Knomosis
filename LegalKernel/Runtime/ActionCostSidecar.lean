-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.Nonce

/-!
LegalKernel.Runtime.ActionCostSidecar — the action cost a log runs
under, persisted next to it (Genesis Plan §8.7).

What an action costs its signer is part of the state every log entry's
hash covers, so a command that replayed the log under another cost would
fail deep in the replay.  `Runtime.LogConfig` reads this file first and
refuses a differing flag with a clear message.

The file is `<log>.actioncost`, one line, `knomosis-action-cost/v1 <n>`.
A log under the default cost has no such file.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Runtime.ActionCostSidecar

open LegalKernel.Authority

/-- The first word of the file. -/
def magic : String := "knomosis-action-cost/v1"

/-- The sidecar of a log. -/
def sidecarPath (logPath : System.FilePath) : System.FilePath :=
  System.FilePath.mk (logPath.toString ++ ".actioncost")

/-- The file's contents for a cost. -/
def encode (cost : Nat) : String := s!"{magic} {cost}\n"

/-- The cost a file records.  `none` unless it is the magic word and one
    positive number: a cost of zero would make every action free. -/
def decode (s : String) : Option Nat :=
  match s.trimAscii.toString.splitOn " " with
  | [m, n] => if m = magic then n.toNat?.filter (0 < ·) else none
  | _ => none

/-- IO: the recorded cost, `none` when there is no file, or an error
    when it is corrupt. -/
def load (logPath : System.FilePath) : IO (Except String (Option Nat)) := do
  let path := sidecarPath logPath
  if ← path.pathExists then
    match decode (← IO.FS.readFile path) with
    | some cost => return .ok (some cost)
    | none => return .error s!"action-cost sidecar {path} is corrupt; expected `{magic} <cost>`"
  else
    return .ok none

/-- IO: record a cost other than the default, never overwriting an
    existing file. -/
def writeSidecarIfAbsent (logPath : System.FilePath) (cost : Nat) : IO Unit := do
  let path := sidecarPath logPath
  unless cost == ExtendedState.empty.actionCost || (← path.pathExists) do
    IO.FS.writeFile path (encode cost)

end LegalKernel.Runtime.ActionCostSidecar
