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

The `replay-up-to` subcommand and the `serve` process answer with the
same text, from here.  The state behind an answer comes from
`History.stateAt`, so it is the state a replay from genesis reaches
(`History.stateAt_eq_replayWith`).

This module is non-TCB.
-/

import LegalKernel.Runtime.HexFormat
import LegalKernel.Runtime.History

namespace LegalKernel
namespace Runtime

open LegalKernel.Runtime.HexFormat

/-- A question about a log. -/
inductive LogQuery where
  /-- The state root after the first `idx` entries. -/
  | stateRoot (idx : Nat)
  deriving Repr, DecidableEq

/-- Why a question has no answer. -/
inductive QueryError where
  /-- The question names an index the log does not hold. -/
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

/-- Answer `q` as one line of text, with the history that keeps the
    states reached on the way. -/
def LogQuery.answer (cfg : RuntimeConfig) (h : History) :
    LogQuery → Except QueryError (String × History)
  | .stateRoot idx => do
    let (cs, h) ← h.stateWithin cfg idx
    return (bytesHex cs.root, h)

end Runtime
end LegalKernel
