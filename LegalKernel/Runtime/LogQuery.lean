-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.LogQuery: what the fault-proof tooling asks of a log
(Genesis Plan §15; docs/abi.md §8; remediation plan CK.1).

The `replay-up-to` and `export-*` subcommands and the `serve` process
answer the same four questions with the same text, from here.  Every
state behind an answer comes from `History.stateAt`, so it is the state a
replay from genesis reaches (`History.stateAt_eq_replayWith`).

This module is non-TCB.
-/

import LegalKernel.FaultProof.TerminateBundle
import LegalKernel.Runtime.History

namespace LegalKernel
namespace Runtime

open LegalKernel.FaultProof
open LegalKernel.FaultProof.TerminateBundle
open LegalKernel.Runtime.HexFormat

/-- A question about a log.  A batch `[prevEnd, stop)` is the half-open
    range of log indices one L1 submission covers. -/
inductive LogQuery where
  /-- The state root after the first `idx` entries. -/
  | stateRoot (idx : Nat)
  /-- The terminate bundle of entry `idx`, with its inclusion proof in
      the batch when one is given. -/
  | terminateBundle (idx : Nat) (batch : Option (Nat × Nat))
  /-- The two values `submitStateRoot` takes for a batch. -/
  | batchExport (prevEnd stop : Nat)
  /-- The inclusion proof of entry `idx` in a batch. -/
  | actionProof (prevEnd stop idx : Nat)
  deriving Repr, DecidableEq

/-- Why a question has no answer. -/
inductive QueryError where
  /-- The question names an index the log or the batch does not hold. -/
  | outOfRange (reason : String)
  /-- The log does not replay as far as the question needs. -/
  | replay (e : ReplayError)
  deriving Repr

/-- The refusal as one line of text. -/
def QueryError.message : QueryError → String
  | .outOfRange reason => reason
  | .replay e => s!"replay failed: {repr e}"

/-- `History.stateAt`, for an index the log reaches. -/
def History.stateWithin (cfg : RuntimeConfig) (h : History) (idx : Nat) :
    Except QueryError (CommittedState × History) :=
  if idx ≤ h.entries.size then
    (h.stateAt cfg idx).mapError .replay
  else
    .error (.outOfRange s!"idx {idx} > log length {h.entries.size}")

/-- Entry `idx`'s inclusion proof in the batch `[prevEnd, stop)`. -/
def History.batchBinding (h : History) (prevEnd stop idx : Nat) :
    Except QueryError BatchBinding :=
  match buildBatchBinding h.entries prevEnd stop idx with
  | some b => .ok b
  | none => .error (.outOfRange
      s!"idx {idx} is not inside batch [{prevEnd}, {stop}) of a {h.entries.size}-entry log")

/-- Entry `idx`. -/
def History.entryAt (h : History) (idx : Nat) : Except QueryError LogEntry :=
  match h.entries[idx]? with
  | some e => .ok e
  | none => .error (.outOfRange s!"idx {idx} >= log length {h.entries.size}")

/-- Answer `q` as one line of text, with the history that keeps the
    states reached on the way. -/
def LogQuery.answer (cfg : RuntimeConfig) (h : History) :
    LogQuery → Except QueryError (String × History)
  | .stateRoot idx => do
    let (cs, h) ← h.stateWithin cfg idx
    return (bytesHex cs.root, h)
  | .terminateBundle idx batch => do
    let entry ← h.entryAt idx
    let binding ← batch.mapM fun (prevEnd, stop) => h.batchBinding prevEnd stop idx
    let (cs, h) ← h.stateWithin cfg idx
    return (formatTerminateBundleJson s!"log[{idx}]" (buildTerminateBundle cs.state entry idx)
      binding, h)
  | .batchExport prevEnd stop => do
    if stop ≤ prevEnd then
      throw (.outOfRange s!"empty batch [{prevEnd}, {stop})")
    let (cs, h) ← h.stateWithin cfg stop
    return (formatBatchExportJson prevEnd stop cs.root
      (actionsRoot hashBytes prevEnd (h.entries.extract prevEnd stop).toList), h)
  | .actionProof prevEnd stop idx => do
    let entry ← h.entryAt idx
    return (formatActionProofExportJson (← h.batchBinding prevEnd stop idx) entry, h)

end Runtime
end LegalKernel
