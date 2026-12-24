-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.Disputed: what a watcher asks of a log to judge a claim
and to refute a false one (remediation plan DG.4a; Genesis Plan §12.4;
docs/abi.md §8.2).

`History.turnRoots` are the roots a true claim has for a turn.  They are in
the log.  `History.segmentSteps` are the cells of each action of a segment,
as `KnomosisRefuter` asks for them.  The log does not hold the actions that
the ledger refused, which L1 runs all the same, so the segment's entries
come with the question.

This module is non-TCB.
-/

import LegalKernel.FaultProof.Refutation
import LegalKernel.FaultProof.TreeProof
import LegalKernel.FaultProof.WitnessAbi
import LegalKernel.Runtime.Follow

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.FaultProof

/-- The slots of a segment (`ClaimClock.SEGMENT_SLOTS`). -/
def segmentSlots : Nat := 8

/-- The bundle an honest party shows for an action in this state. -/
def CommittedState.bundle (cs : CommittedState) (st : LedgerAction) : MultiBundle :=
  stepBundle hashBytes cs.state cs.tree st

/-- It is the one that the refuter's completeness is about. -/
@[api] theorem CommittedState.bundle_of (es : ExtendedState) (st : LedgerAction)
    (h_keys : KeyInjectiveOn hashBytes (stateCellTags es)) :
    (CommittedState.of es).bundle st = stepMultiBundle es st :=
  stepBundle_stateTree hashBytes_size es st h_keys

/-- Run entries from a state, and give the bundle of each whose cells the
    refuter asks for, with the entry's position. -/
def bundlesFrom (cfg : RuntimeConfig) :
    CommittedState → List (Nat × ListEntry) → List (Nat × MultiBundle)
  | _, [] => []
  | cs, (position, e) :: rest =>
    match e.action? [] cs.state with
    | none => bundlesFrom cfg cs rest
    | some st =>
      let next := match runtimeStep cfg cs.state position st with
        | .ok es' => cs.advance es' st
        | .error _ => cs
      let shown := bundlesFrom cfg next rest
      if isAsked st.action then (position, cs.bundle st) :: shown else shown

namespace History

/-- The root before a turn and those after each of its segments, as L1 holds
    them. -/
def turnRoots (h : History) (turn : Nat) : List ContentHash :=
  let start := turn * Governance.slotsPerTurn
  let count := h.countBefore start
  let before := if count = 0 then h.origin.root
    else (h.entries[count - 1]?.map (·.postStateHash)).getD zeroHash
  let entries := h.entries.extract count (h.countBefore (start + Governance.slotsPerTurn))
  (List.range (Governance.slotsPerTurn / segmentSlots + 1)).map fun n =>
    l1Root <| ((entries.findRev? (·.position < start + segmentSlots * n)).map
      (·.postStateHash)).getD before

/-- The bundles that a refutation of a segment shows, each with its action's
    position.  `list` is the turn's.  Also the history with the states kept on
    the way. -/
def segmentSteps (cfg : RuntimeConfig) (h : History) (turn segment : Nat)
    (list : List (Nat × ListEntry)) :
    Except ReplayError (List (Nat × MultiBundle) × History) := do
  let first := turn * Governance.slotsPerTurn + segmentSlots * segment
  let (cs, h) ← h.stateAt cfg (h.countBefore first)
  let entries := list.filter fun e => first ≤ e.1 ∧ e.1 < first + segmentSlots
  return (bundlesFrom cfg cs entries, h)

end History
end Runtime
end LegalKernel
