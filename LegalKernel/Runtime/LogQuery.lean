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
  /-- The state root after every entry before `position`. -/
  | stateRoot (position : Nat)
  deriving Repr, DecidableEq

/-- Answer `q` as one line of text, with the history that keeps the
    states reached on the way.  Whether the log has come as far as the
    question's position is for the asker to know. -/
def LogQuery.answer (cfg : RuntimeConfig) (h : History) :
    LogQuery → Except ReplayError (String × History)
  | .stateRoot position => do
    let (cs, h) ← h.stateAt cfg (h.countBefore position)
    return (bytesHex cs.root, h)

end Runtime
end LegalKernel
