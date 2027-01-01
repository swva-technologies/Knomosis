-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.EventStream: the events of a log's entries, for the
readers of `knomosis serve` (docs/abi.md §8.2; remediation plan OP.1b).

An entry records an action and not what came of it, so its events are read
off the states before and after it (`Events.extractEvents`), as the runtime
does when it logs the action.  With them come the cells that the action
changed (`changedCells`), and `changedCells_complete` says that it changed no
other: a reader that stores them has the ledger's state and needs no rule of
its.  A reader takes the entries in order.  The
state behind the last one it took is kept for it, so that going on costs one
step an entry, and the tree of the state's cells is not needed for that.

A reader says which log it has read by the hash of its last entry, which
stands for all of them.  If the log has another entry there, because it now
follows another list of L1's, the reader goes back to what is final and
reads on from there.

This module is non-TCB.
-/

import LegalKernel.Encoding.Event
import LegalKernel.Events.Extract
import LegalKernel.FaultProof.StepWriteSets
import LegalKernel.Runtime.HexFormat
import LegalKernel.Runtime.History
import LegalKernel.Runtime.WidthGate

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Runtime.HexFormat

/-- Where a reader wants to go on. -/
inductive EventCursor where
  /-- At the first entry from `position` on, or at the first that is not
      final if that comes before. -/
  | start (position : Nat)
  /-- Behind the first `count` entries, the last of which hashes to
      `hash`. -/
  | behind (count : Nat) (hash : ContentHash)
  deriving DecidableEq

/-- The state a reader has come to. -/
structure EventReader where
  /-- How many entries it has read. -/
  count : Nat
  /-- The hash of the last of them. -/
  hash  : ContentHash
  /-- The state after them. -/
  state : ExtendedState

/-- How many entries one answer has at most. -/
def eventEntries : Nat := 64

/-- How many readers keep their state: more than ever read at once. -/
def eventReaders : Nat := 4

/-- **What the cells of a step say is the state after it.**  Each that is
    sent has its value there, and every other has the one it had. -/
@[api] theorem changedCells_complete {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') :
    (∀ w ∈ changedCells es es' st, getCellValue es' w.1 = w.2) ∧
      ∀ t, t ∉ (changedCells es es' st).map (·.1) → getCellValue es' t = getCellValue es t := by
  constructor
  · intro w hw
    simp only [changedCells, List.mem_filter, List.mem_eraseDups, stepCellWrites, List.mem_map] at hw
    obtain ⟨⟨t, _, rfl⟩, _⟩ := hw
    rfl
  · intro t ht
    obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).mp hok
    have hstep : es' = stepFunction es st idx := by
      rw [stepFunction_of_width (widthGate_of_runtimeStep_ok cfg es es' idx st hok)]
      rw [apply_bridge_admissible_with_budget_eq] at happ
      split at happ <;> cases happ
      rfl
    by_cases hmem : t ∈ st.writeCellsAt es
    · apply Classical.byContradiction
      intro hne
      refine ht (List.mem_map.2 ⟨(t, getCellValue es' t), ?_, rfl⟩)
      simp only [changedCells, List.mem_filter, List.mem_eraseDups, stepCellWrites, List.mem_map]
      exact ⟨⟨t, hmem, rfl⟩, by simpa using fun h => hne h.symm⟩
    · subst hstep
      exact writeSetComplete_stepFunction es st idx t hmem

/-- The events of `entries`, one line for each entry: its position, its hash,
    its events, in hex with commas between, and the cells it changed, each as
    its key (`cellKeyPreimage`), `=` and its value.  Also the state after them. -/
def eventLines (cfg : RuntimeConfig) (es : ExtendedState) :
    List LogEntry → Except ReplayError (String × ExtendedState)
  | [] => .ok ("", es)
  | e :: rest => do
    let .ok next := runtimeStep cfg es e.position e.action | throw (.notAdmissible e.position)
    let events := (Events.extractEvents es next e.action).map fun event =>
      bytesHex ⟨(Encodable.encode event).toArray⟩
    let cells := (changedCells es next e.action).map fun (tag, value) =>
      s!"{bytesHex (cellKeyPreimage tag)}={bytesHex value}"
    let line :=
      s!"\n{e.position} {bytesHex e.hash} {",".intercalate events} {",".intercalate cells}"
    let (lines, last) ← eventLines cfg next rest
    return (line ++ lines, last)

/-- What a reader at `cursor` gets, if every entry before position `final` is
    final: how many entries come before the answer's, `final` and the hash of
    the entry before the answer's, then `eventLines`.  The first number is
    another than the reader's when it has to go back.

    A state far from any that is kept is not reached at once, or an action
    would wait for it: then there is no answer yet, and asking again goes on
    from what this kept.  -/
def History.events (cfg : RuntimeConfig) (h : History) (readers : List EventReader)
    (final : Nat) (cursor : EventCursor) :
    Except ReplayError (Option String × List EventReader × History) := do
  let count := match cursor with
    | .start position => h.countBefore (min position final)
    | .behind count hash =>
      if count ≤ h.entries.size ∧ h.prevHashAt count = hash then count else h.countBefore final
  let hash := h.prevHashAt count
  let mine (r : EventReader) : Bool := r.count = count ∧ r.hash = hash
  let reach := ((h.nearest (count / h.interval)).1 + 1) * h.interval
  let (state?, h) ← match readers.find? mine with
    | some r => pure (some r.state, h)
    | none => do
      let (cs, h) ← h.stateAt cfg (min count reach)
      pure (if count ≤ reach then some cs.state else none, h)
  let some state := state? | return (none, readers, h)
  let entries := h.entries.extract count (count + eventEntries)
  let (lines, last) ← eventLines cfg state entries.toList
  let count' := count + entries.size
  let reader : EventReader := ⟨count', h.prevHashAt count', last⟩
  return (some (s!"{count} {final} {bytesHex hash}" ++ lines),
    (reader :: readers.filter (! mine ·)).take eventReaders, h)

end Runtime
end LegalKernel
