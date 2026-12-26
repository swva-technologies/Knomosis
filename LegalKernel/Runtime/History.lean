-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.History: a log with the states it passed through
(Genesis Plan §8.7, §13.2; remediation plan CK.1).

A query about a past log index (its state root)
needs the state at that index.  A `History` keeps the state at every
multiple of `interval`, so reaching any index replays fewer than
`interval` entries.  Consecutive states share all but the cells written
between them.

`History.stateAt_eq_replayWith`: the state a history hands out is the
one a replay from genesis reaches.

This module is non-TCB.
-/

import LegalKernel.Runtime.Replay
import Std.Data.TreeMap

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority

/-- The state after the first `idx` entries, by replay from genesis: what
    a `History` answers from nearer states. -/
def replayPrefix (cfg : RuntimeConfig) (genesis : ExtendedState) (entries : Array LogEntry)
    (idx : Nat) : Except ReplayError CommittedState :=
  replayWith cfg.verify cfg.deploymentId cfg.policy genesis (entries.toList.take idx)

/-- A log and some of the states it passed through. -/
structure History where
  /-- The state before the first entry. -/
  genesis  : ExtendedState
  /-- The genesis state's tree. -/
  origin   : CommittedState := .of genesis
  /-- How many entries lie between two kept states; `0` keeps none. -/
  interval : Nat
  /-- The log. -/
  entries  : Array LogEntry
  /-- `kept[j]` is the state after `j * interval` entries. -/
  kept     : Std.TreeMap Nat CommittedState := {}

namespace History

/-- The hash entry `idx` must name as its predecessor's. -/
def prevHashAt (h : History) : Nat → ContentHash
  | 0 => zeroHash
  | k + 1 => (h.entries[k]?.map LogEntry.hash).getD zeroHash

/-- The first position entry `idx` may have. -/
def nextAt (h : History) : Nat → Nat
  | 0 => 0
  | k + 1 => (h.entries[k]?.map (·.position + 1)).getD 0

/-- How many entries stand before `position`. -/
def countBefore (h : History) (position : Nat) : Nat :=
  h.entries.findIdx (position ≤ ·.position)

/-- The last kept state at or before `j * interval`, as its multiple. -/
def nearest (h : History) : Nat → Nat × CommittedState
  | 0 => (0, h.origin)
  | j + 1 => match h.kept[j + 1]? with
    | some cs => (j + 1, cs)
    | none => h.nearest j

/-- Replay entries `[start, stop)` from the state `cs` before them. -/
def replaySegment (cfg : RuntimeConfig) (h : History) (start stop : Nat)
    (cs : CommittedState) : Except ReplayError CommittedState :=
  replayLoopWith cfg.verify cfg.deploymentId cfg.policy (h.nextAt start) (h.prevHashAt start) cs
    (h.entries.extract start stop).toList

/-- Replay `n` intervals from the state at `j * interval`, keeping the
    state at the end of each. -/
def fill (cfg : RuntimeConfig) (h : History) (j : Nat) (cs : CommittedState) :
    Nat → Except ReplayError (CommittedState × History)
  | 0 => .ok (cs, h)
  | n + 1 => do
    let next ← h.replaySegment cfg (j * h.interval) ((j + 1) * h.interval) cs
    fill cfg { h with kept := h.kept.insert (j + 1) next } (j + 1) next n

/-- The state after the first `idx` entries (all of them, if the log is
    shorter), and the history with the states kept on the way. -/
def stateAt (cfg : RuntimeConfig) (h : History) (idx : Nat) :
    Except ReplayError (CommittedState × History) := do
  let (j, seed) := h.nearest (idx / h.interval)
  let (cs, h) ← h.fill cfg j seed (idx / h.interval - j)
  return (← h.replaySegment cfg (idx / h.interval * h.interval) idx cs, h)

/-- Append the entry that led to `cs`, keeping `cs` when it ends an
    interval. -/
def push (h : History) (entry : LogEntry) (cs : CommittedState) : History :=
  let entries := h.entries.push entry
  { h with
    entries
    kept := if entries.size % h.interval = 0 then
        h.kept.insert (entries.size / h.interval) cs
      else h.kept }

/-- Log `st` at `position`, if the runtime accepts it there: the history
    with it, and the state after it. -/
def place (cfg : RuntimeConfig) (h : History) (cs : CommittedState) (position : Nat)
    (st : LedgerAction) : Option (History × CommittedState) :=
  if h.nextAt h.entries.size ≤ position then
    match runtimeStep cfg cs.state position st with
    | .ok es' =>
      let next := cs.advance es' st
      some (h.push (acceptedEntry (h.prevHashAt h.entries.size) position st next) next, next)
    | .error _ => none
  else none

/-- The history of the log's first `count` entries. -/
def cut (h : History) (count : Nat) : History :=
  { h with
    entries := h.entries.extract 0 count
    kept := h.kept.filter fun j _ => j * h.interval ≤ count }

/-- Drop the kept states that no index from `count` on is reached from.  They
    are most of what a history takes in memory. -/
def forget (h : History) (count : Nat) : History :=
  { h with kept := h.kept.filter fun j _ => count / h.interval ≤ j }

/-! ## A history hands out replayed states -/

/-- Every kept state is the one the replay from genesis reaches there. -/
structure Sound (cfg : RuntimeConfig) (h : History) : Prop where
  /-- The kept genesis tree is the genesis state's. -/
  origin_eq : h.origin = .of h.genesis
  /-- Each kept state is a replayed one, inside the log. -/
  kept_eq : ∀ j cs, h.kept[j]? = some cs →
    j * h.interval ≤ h.entries.size ∧
      replayPrefix cfg h.genesis h.entries (j * h.interval) = .ok cs

/-- A sound history whose log replays to `cs`: a runtime's log and the
    state it is in. -/
def Live (cfg : RuntimeConfig) (h : History) (cs : CommittedState) : Prop :=
  h.Sound cfg ∧ replayPrefix cfg h.genesis h.entries h.entries.size = .ok cs

/-- A log just read, with nothing kept, is sound. -/
@[api] theorem sound_ofEntries (cfg : RuntimeConfig) (genesis : ExtendedState) (interval : Nat)
    (entries : Array LogEntry) : Sound cfg { genesis, interval, entries } where
  origin_eq := rfl
  kept_eq j cs h := by simp at h

/-- A replay of `a ++ b` is the replay of `b` from where `a` ended. -/
theorem replayLoopWith_append (cfg : RuntimeConfig) (next : Nat) (prevHash : ContentHash)
    (cs mid : CommittedState) (a b : List LogEntry)
    (ha : replayLoopWith cfg.verify cfg.deploymentId cfg.policy next prevHash cs a =
            .ok mid) :
    replayLoopWith cfg.verify cfg.deploymentId cfg.policy next prevHash cs (a ++ b) =
      replayLoopWith cfg.verify cfg.deploymentId cfg.policy
        ((a.getLast?.map (·.position + 1)).getD next)
        ((a.getLast?.map LogEntry.hash).getD prevHash) mid b := by
  induction a generalizing next prevHash cs with
  | nil => cases ha; rfl
  | cons e rest ih =>
    simp only [replayLoopWith, List.cons_append] at ha ⊢
    split at ha
    · next cs' hstep =>
      rw [ih _ _ _ ha]
      cases rest <;> simp [List.getLast?_cons]
    · cases ha

/-- From the replayed state at `start`, a segment reaches the replayed
    state at `stop`. -/
theorem replaySegment_eq (cfg : RuntimeConfig) (h : History) (start stop : Nat)
    (cs : CommittedState) (h_le : start ≤ stop) (h_in : start ≤ h.entries.size)
    (h_seed : replayPrefix cfg h.genesis h.entries start = .ok cs) :
    h.replaySegment cfg start stop cs = replayPrefix cfg h.genesis h.entries stop := by
  have h_split : h.entries.toList.take stop =
      h.entries.toList.take start ++ (h.entries.extract start stop).toList := by
    simp only [Array.toList_extract, List.extract_eq_take_drop]
    rw [← List.take_add, Nat.add_sub_cancel' h_le]
  have h_prev : ((h.entries.toList.take start).getLast?.map LogEntry.hash).getD zeroHash =
      h.prevHashAt start := by
    cases start with
    | zero => rfl
    | succ k =>
      have : k < h.entries.size := h_in
      simp [prevHashAt, List.getLast?_eq_getElem?, Nat.min_eq_left h_in, this]
  have h_next : ((h.entries.toList.take start).getLast?.map (·.position + 1)).getD 0 =
      h.nextAt start := by
    cases start with
    | zero => rfl
    | succ k =>
      have : k < h.entries.size := h_in
      simp [nextAt, List.getLast?_eq_getElem?, Nat.min_eq_left h_in, this]
  unfold replayPrefix replayWith at h_seed ⊢
  rw [h_split, replayLoopWith_append cfg _ _ _ _ _ _ h_seed, h_prev, h_next]
  rfl

/-- The nearest kept state is a replayed one, at or before the target. -/
theorem nearest_spec (cfg : RuntimeConfig) (h : History) (hs : h.Sound cfg) (j : Nat) :
    (h.nearest j).1 ≤ j ∧ (h.nearest j).1 * h.interval ≤ h.entries.size ∧
      replayPrefix cfg h.genesis h.entries ((h.nearest j).1 * h.interval) =
        .ok (h.nearest j).2 := by
  induction j with
  | zero => simp [nearest, replayPrefix, replayWith, replayLoopWith, hs.origin_eq]
  | succ j ih =>
    unfold nearest
    split
    · next cs hk => exact ⟨Nat.le_refl _, hs.kept_eq _ _ hk⟩
    · exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩

/-- Filling keeps the log and the genesis, stays sound, and ends on the
    replayed state.  Strategy: induction on the intervals; each kept
    state is the segment's end, which `replaySegment_eq` identifies. -/
theorem fill_spec (cfg : RuntimeConfig) (n : Nat) (h h' : History) (j : Nat)
    (cs cs' : CommittedState) (hs : h.Sound cfg)
    (h_in : (j + n) * h.interval ≤ h.entries.size)
    (h_seed : replayPrefix cfg h.genesis h.entries (j * h.interval) = .ok cs)
    (hok : h.fill cfg j cs n = .ok (cs', h')) :
    h'.genesis = h.genesis ∧ h'.interval = h.interval ∧ h'.entries = h.entries ∧
      h'.Sound cfg ∧
      replayPrefix cfg h.genesis h.entries ((j + n) * h.interval) = .ok cs' := by
  induction n generalizing h j cs with
  | zero => cases hok; exact ⟨rfl, rfl, rfl, hs, h_seed⟩
  | succ n ih =>
    have h_step : j * h.interval ≤ (j + 1) * h.interval := Nat.mul_le_mul_right _ (Nat.le_succ j)
    have h_next : (j + 1) * h.interval ≤ h.entries.size :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h_in
    simp only [fill, bind, Except.bind] at hok
    split at hok
    · cases hok
    · next next hseg =>
      rw [replaySegment_eq cfg h _ _ cs h_step (Nat.le_trans h_step h_next) h_seed] at hseg
      have hs' : Sound cfg { h with kept := h.kept.insert (j + 1) next } := by
        refine ⟨hs.origin_eq, fun k c hk => ?_⟩
        simp only [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq] at hk
        split at hk
        · next hkj => subst hkj; cases hk; exact ⟨h_next, hseg⟩
        · exact hs.kept_eq k c hk
      have := ih { h with kept := h.kept.insert (j + 1) next } (j + 1) next hs'
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using h_in) hseg hok
      simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-- **A history hands out the state a replay from genesis reaches**, and
    stays sound, so an answer computed from it is the answer computed
    from the whole log. -/
@[api] theorem stateAt_eq_replayWith (cfg : RuntimeConfig) (h h' : History) (idx : Nat)
    (cs : CommittedState) (hs : h.Sound cfg) (h_in : idx ≤ h.entries.size)
    (hok : h.stateAt cfg idx = .ok (cs, h')) :
    replayPrefix cfg h.genesis h.entries idx = .ok cs ∧ h'.Sound cfg ∧
      h'.entries = h.entries ∧ h'.genesis = h.genesis := by
  have h_floor : idx / h.interval * h.interval ≤ idx := Nat.div_mul_le_self _ _
  obtain ⟨h_le, _, h_near⟩ := nearest_spec cfg h hs (idx / h.interval)
  simp only [stateAt, bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · cases hok
  · next r hfill =>
    obtain ⟨mid, h₁⟩ := r
    have h_sum : (h.nearest (idx / h.interval)).1 +
        (idx / h.interval - (h.nearest (idx / h.interval)).1) = idx / h.interval :=
      Nat.add_sub_cancel' h_le
    obtain ⟨hg, hi, he, hs₁, h_mid⟩ := fill_spec cfg _ h h₁ _ _ mid hs
      (by rw [h_sum]; exact Nat.le_trans h_floor h_in) h_near hfill
    rw [h_sum] at h_mid
    split at hok
    · cases hok
    · next last hlast =>
      cases hok
      rw [replaySegment_eq cfg h₁ _ _ mid (by rw [hi]; exact h_floor)
        (by rw [hi, he]; exact Nat.le_trans h_floor h_in) (by rw [hg, hi, he]; exact h_mid),
        hg, he] at hlast
      exact ⟨hlast, hs₁, he, hg⟩

/-- Pushing an entry with the state it replays to keeps a history sound. -/
theorem sound_push (cfg : RuntimeConfig) (h : History) (entry : LogEntry)
    (cs : CommittedState) (hs : h.Sound cfg)
    (h_cs : replayPrefix cfg h.genesis (h.entries.push entry) (h.entries.size + 1) = .ok cs) :
    (h.push entry cs).Sound cfg := by
  have h_old : ∀ j c, h.kept[j]? = some c →
      j * h.interval ≤ (h.entries.push entry).size ∧
        replayPrefix cfg h.genesis (h.entries.push entry) (j * h.interval) = .ok c := by
    intro j c hj
    obtain ⟨h_in, h_eq⟩ := hs.kept_eq j c hj
    refine ⟨by simp; omega, ?_⟩
    rw [← h_eq]
    unfold replayPrefix
    rw [Array.toList_push, List.take_append_of_le_length (by simpa using h_in)]
  refine ⟨hs.origin_eq, fun j c hj => ?_⟩
  simp only [push] at hj ⊢
  split at hj
  · next h_mul =>
    simp only [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq] at hj
    split at hj
    · next hjj =>
      cases hj
      rw [← hjj, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h_mul)]
      exact ⟨Nat.le_refl _, by simpa using h_cs⟩
    · exact h_old j c hj
  · exact h_old j c hj

/-- **Logging an accepted action keeps a history sound**, and the state
    the runtime moved to is the replayed one, so the runtime and its
    history describe the same log after every action. -/
@[api] theorem Live.push {cfg : RuntimeConfig} {h : History} {cs : CommittedState}
    (h_live : h.Live cfg cs) {position : Nat} {st : LedgerAction} {es' : ExtendedState}
    (h_pos : h.nextAt h.entries.size ≤ position)
    (hrun : runtimeStep cfg cs.state position st = .ok es') :
    let next := cs.advance es' st
    (h.push (acceptedEntry (h.prevHashAt h.entries.size) position st next) next).Live cfg
      next := by
  obtain ⟨hs, h_live⟩ := h_live
  intro next
  let entry := acceptedEntry (h.prevHashAt h.entries.size) position st next
  have h_next : replayPrefix cfg h.genesis (h.entries.push entry) (h.entries.size + 1) =
      .ok next := by
    let h₁ : History := { h with entries := h.entries.push entry }
    have h_old (k : Nat) (hk : h.entries.size = k + 1) : h₁.entries[k]? = h.entries[k]? := by
      simp [h₁, Array.getElem?_push, show k ≠ h.entries.size by omega]
    have h_prev : h₁.prevHashAt h.entries.size = h.prevHashAt h.entries.size := by
      cases hk : h.entries.size with
      | zero => rfl
      | succ k => simp only [prevHashAt, h_old k hk]
    have h_first : h₁.nextAt h.entries.size = h.nextAt h.entries.size := by
      cases hk : h.entries.size with
      | zero => rfl
      | succ k => simp only [nextAt, h_old k hk]
    have h_seed : replayPrefix cfg h₁.genesis h₁.entries h.entries.size = .ok cs := by
      rw [← h_live]
      simp only [replayPrefix, h₁, Array.toList_push]
      rw [List.take_append_of_le_length (by simp)]
    have h_seg := replaySegment_eq cfg h₁ h.entries.size (h.entries.size + 1) cs
      (Nat.le_succ _) (by simp [h₁]) h_seed
    rw [← show h₁.replaySegment cfg h.entries.size (h.entries.size + 1) cs = _ from h_seg]
    have h_last : (h₁.entries.extract h.entries.size (h.entries.size + 1)).toList = [entry] := by
      simp [h₁, List.extract_eq_take_drop]
    unfold replaySegment
    rw [h_last, h_prev, h_first]
    simp only [replayLoopWith, replayStepWith, entry, acceptedEntry, ne_eq, not_true_eq_false,
      ite_false, Nat.not_lt.mpr h_pos, hrun]
    rw [ite_eq_right (Decidable.not_not.mpr rfl)]
  exact ⟨sound_push cfg h _ next hs h_next, by simpa [History.push] using h_next⟩

/-- An action placed in a live history leaves a live one, one entry longer,
    and the state the runtime's step gives. -/
theorem Live.place {cfg : RuntimeConfig} {h h' : History} {cs cs' : CommittedState}
    (h_live : h.Live cfg cs) {position : Nat} {st : LedgerAction}
    (hok : h.place cfg cs position st = some (h', cs')) :
    h'.Live cfg cs' ∧ h'.nextAt h'.entries.size = position + 1 ∧
      runtimeStep cfg cs.state position st = .ok cs'.state := by
  unfold History.place at hok
  split at hok
  · next h_pos =>
    split at hok
    · next es' hrun =>
      cases hok
      refine ⟨h_live.push h_pos hrun, ?_, hrun⟩
      simp [History.push, nextAt, acceptedEntry]
    · cases hok
  · cases hok

/-- Cutting a sound history leaves a sound one. -/
theorem sound_cut (cfg : RuntimeConfig) (h : History) (count : Nat) (hs : h.Sound cfg)
    (h_in : count ≤ h.entries.size) : (h.cut count).Sound cfg := by
  refine ⟨hs.origin_eq, fun j cs hj => ?_⟩
  simp only [cut, Std.TreeMap.getElem?_filter', Option.filter_eq_some_iff, decide_eq_true_eq]
    at hj
  obtain ⟨hj, h_le⟩ := hj
  refine ⟨by simp [cut]; omega, ?_⟩
  rw [← (hs.kept_eq j cs hj).2]
  simp only [replayPrefix, cut, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero,
    Nat.sub_zero, List.take_take, Nat.min_eq_left h_le]

/-- Forgetting states of a sound history leaves a sound one, which
    `stateAt_eq_replayWith` is about. -/
@[api] theorem sound_forget (cfg : RuntimeConfig) (h : History) (count : Nat)
    (hs : h.Sound cfg) : (h.forget count).Sound cfg := by
  refine ⟨hs.origin_eq, fun j cs hj => hs.kept_eq j cs ?_⟩
  simp only [forget, Std.TreeMap.getElem?_filter', Option.filter_eq_some_iff] at hj
  exact hj.1

end History
end Runtime
end LegalKernel
