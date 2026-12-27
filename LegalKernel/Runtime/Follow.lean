-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.Follow: keeping a node's log to L1's list
(`docs/planning/node_design.md`; remediation plan OP.0).

L1 has the list of what the ledger runs, and a node may run ahead of it.
When a turn closes, `History.follow` compares the turn's list with the
log.  Where they part, the log is cut and the rest of the list is run;
what the log held after the turn is run again behind it.

* `History.followTurn_runs_list`: the log then ends the turn in the state
  that the list gives, whatever it held before.
* `runList_is_run`: what a list does is a run of the runtime, so every
  theorem about runs holds of the ledger that L1 decides.

This module is not part of the trusted computing base.
-/

import LegalKernel.Runtime.History
import LegalKernel.Runtime.L1Deposits

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Bridge LegalKernel.Encoding LegalKernel.FaultProof

/-! ## A list is a run -/

/-- **What a list does is a run of the runtime.** -/
@[api] theorem runList_is_run (cfg : RuntimeConfig) (record : List L1Deposit)
    (es : ExtendedState) (list : List (Nat × ListEntry)) (first : Nat)
    (h_first : ∀ e ∈ list, first ≤ e.1) (h_ordered : list.Pairwise (·.1 < ·.1)) :
    ∃ log, (runtimeFold cfg ⟨first, es⟩ log).state = runList cfg record es list := by
  induction list generalizing es first with
  | nil => exact ⟨[], rfl⟩
  | cons e list ih =>
    obtain ⟨h_head, h_tail⟩ := List.pairwise_cons.mp h_ordered
    have h_le := h_first e List.mem_cons_self
    show ∃ log, _ = runList cfg record (e.2.run cfg record es e.1) list
    rw [ListEntry.run_eq_action]
    cases h_action : e.2.action? record es with
    | none => exact ih es first (fun e' he => h_first e' (List.mem_cons_of_mem _ he)) h_tail
    | some st =>
      show ∃ log, _ = runList cfg record (runOrSkip cfg es e.1 st) list
      unfold runOrSkip
      split
      · next es' hok =>
        obtain ⟨log, h_log⟩ := ih es' (e.1 + 1) h_head h_tail
        exact ⟨(e.1, st) :: log, by simp only [runtimeFold, ite_eq_left h_le, hok, h_log]⟩
      · exact ih es first (fun e' he => h_first e' (List.mem_cons_of_mem _ he)) h_tail

/-! ## A list as a node has it

A node keeps no record of all the deposits L1 ever took: it reads each with
the entry that names it. -/

/-- An entry of L1's list, with its deposit read from the record. -/
inductive ReadEntry where
  /-- Slots of a posting or of a relayed batch, and its rates. -/
  | posted (rates : SlotRates) (slots : List Stream)
  /-- An action from the queue, under its caller's account. -/
  | queued (account : ActorId) (action : Action)
  /-- The credit of a deposit. -/
  | deposit (action : Action)
  deriving DecidableEq

/-- Is it a slot of the turn's holder? -/
def ReadEntry.byHolder : ReadEntry → Bool
  | .posted rates _ => !rates.relayed
  | _ => false

/-- The action it holds, if any. -/
def ReadEntry.action? (es : ExtendedState) : ReadEntry → Option LedgerAction
  | .posted rates slots => (headResult postedCodec slots).map (·.toLedger es rates)
  | .queued account action => some ⟨action, account, .queued⟩
  | .deposit action => some ⟨action, bridgeActor, .deposited⟩

/-- What a read list makes of a state. -/
def runRead (cfg : RuntimeConfig) (es : ExtendedState) (list : List (Nat × ReadEntry)) :
    ExtendedState :=
  list.foldl (fun es e => ((e.2.action? es).map (runOrSkip cfg es e.1)).getD es) es

/-- The entries of a list, read with L1's record.  A deposit that is not in it
    does nothing. -/
def readEntries (record : List L1Deposit) (list : List (Nat × ListEntry)) :
    List (Nat × ReadEntry) :=
  list.filterMap fun (position, e) => match e with
    | .posted rates slots => some (position, .posted rates slots)
    | .queued account action => some (position, .queued account action)
    | .deposit id => record[id]?.map fun d => (position, .deposit (d.action id))

/-- **Reading a list does not change what it does.** -/
@[api] theorem runRead_readEntries (cfg : RuntimeConfig) (record : List L1Deposit)
    (es : ExtendedState) (list : List (Nat × ListEntry)) :
    runRead cfg es (readEntries record list) = runList cfg record es list := by
  induction list generalizing es with
  | nil => rfl
  | cons e list ih =>
    obtain ⟨position, e⟩ := e
    show _ = runList cfg record (e.run cfg record es position) list
    rw [ListEntry.run_eq_action, ← ih]
    cases e with
    | posted => rfl
    | queued => rfl
    | deposit id =>
      unfold readEntries
      rw [List.filterMap_cons]
      cases h : record[id]? <;> simp [ListEntry.action?, runRead, ReadEntry.action?, L1Deposit.ledgerAction, h]

/-- The entry, or one that holds nothing where it names a false draw. -/
def ReadEntry.drawn (draws : Nat → Option UInt64) (turn : Nat) (e : ReadEntry) : ReadEntry :=
  if (e.action? .empty).all (trueDraw draws turn ·.action) then e else .posted {} []

/-- **A node leaves out what L1 leaves out**: the entries it reads, without
    those that name a false draw, do what the ledger runs of the turn
    (`L1Inbox.runsIn`). -/
@[api] theorem runRead_drawn (cfg : RuntimeConfig) (record : List L1Deposit) (es : ExtendedState)
    (draws : Nat → Option UInt64) (turn : Nat) (list : List (Nat × ListEntry)) :
    runRead cfg es ((readEntries record list).map fun e => (e.1, e.2.drawn draws turn)) =
      runList cfg record es (list.map fun e => (e.1, e.2.drawn draws turn)) := by
  rw [← runRead_readEntries]
  refine congrArg (runRead cfg es) ?_
  simp only [readEntries, List.map_filterMap, List.filterMap_map]
  refine congrArg (List.filterMap · list) (funext fun ⟨position, e⟩ => ?_)
  cases e with
  | posted rates slots =>
    simp only [Option.map_some, Function.comp, ListEntry.drawn, ReadEntry.drawn,
      ListEntry.action?, ReadEntry.action?]
    by_cases h : ((headResult postedCodec slots).map fun x => x.toLedger .empty rates).all
      (trueDraw draws turn ·.action)
    · simp only [h, ite_true]
    · simp only [h, ite_false, Bool.false_eq_true]
  | queued account action =>
    simp only [Option.map_some, Function.comp, ListEntry.drawn, ReadEntry.drawn,
      ListEntry.action?, ReadEntry.action?]
    by_cases h : (some (⟨action, account, .queued⟩ : LedgerAction)).all
      (trueDraw draws turn ·.action)
    · simp only [h, ite_true]
    · simp only [h, ite_false, Bool.false_eq_true]
  | deposit id =>
    cases h : record[id]? with
    | none => simp [ListEntry.drawn, ListEntry.action?, h]
    | some d =>
      have h_true : trueDraw draws turn (d.action id) := by
        unfold trueDraw L1Deposit.action; split <;> rfl
      simp [ListEntry.drawn, ListEntry.action?, ReadEntry.drawn, ReadEntry.action?, h, h_true]

/-! ## What the log has of a list -/

/-- What L1 says of an action: everything but the nonce, which the ledger
    has and which reads 0 here.  Its posting fixes what it costs, so an
    action that ran before that was known runs again. -/
def _root_.LegalKernel.Authority.LedgerAction.onL1 (st : LedgerAction) : LedgerAction :=
  match st.origin with
  | .signed _ sig terms limits => { st with origin := .signed 0 sig terms limits }
  | .queued | .deposited => st

/-- What L1 says of the action an entry holds, if any. -/
def ReadEntry.onL1? (e : ReadEntry) : Option LedgerAction :=
  (e.action? .empty).map LedgerAction.onL1

/-- It is the same in every state. -/
private theorem onL1?_eq (es : ExtendedState) (e : ReadEntry) :
    e.onL1? = (e.action? es).map LedgerAction.onL1 := by
  unfold ReadEntry.onL1?
  cases e with
  | posted rates slots => simp only [ReadEntry.action?, Option.map_map]; rfl
  | queued => rfl
  | deposit => rfl

/-- An action the runtime accepts is the one the entry holds, if L1 says the
    same of both: the ledger expects one nonce. -/
private theorem action?_of_accepted {cfg : RuntimeConfig}
    {es es' : ExtendedState} {position : Nat} {e : ReadEntry} {st : LedgerAction}
    (h_same : e.onL1? = some st.onL1)
    (hok : runtimeStep cfg es position st = .ok es') : e.action? es = some st := by
  rw [onL1?_eq es] at h_same
  obtain ⟨st', h_action, h_onL1⟩ := Option.map_eq_some_iff.mp h_same
  rw [h_action]
  obtain ⟨h_adm, _⟩ := (runtimeStep_ok_iff ..).mp hok
  have h_auth := h_adm.1.2.1
  obtain ⟨action, signer, origin⟩ := st
  obtain ⟨action', signer', origin'⟩ := st'
  cases origin with
  | signed nonce sig terms limits =>
    cases origin' with
    | signed nonce' sig' terms' limits' =>
      cases (h_onL1 : (⟨action', signer', .signed 0 sig' terms' limits'⟩ : LedgerAction) =
        ⟨action, signer, .signed 0 sig terms limits⟩)
      have h_nonce : nonce = expectsNonce es signer := h_auth.1
      have h_nonce' : nonce' = expectsNonce es signer := by
        cases e with
        | posted rates slots =>
          obtain ⟨p, _, h_p⟩ := Option.map_eq_some_iff.mp h_action
          cases h_p; rfl
        | queued => cases h_action
        | deposit => cases h_action
      rw [h_nonce, h_nonce']
    | _ => simp [LedgerAction.onL1] at h_onL1
  | _ =>
    cases origin' with
    | signed => simp [LedgerAction.onL1] at h_onL1
    | _ => exact congrArg some h_onL1

/-- The entries at the start of `log` that are the list's actions, and what
    is left of the list after them. -/
def inCommon :
    List (Nat × ReadEntry) → List LogEntry → List LogEntry × List (Nat × ReadEntry)
  | [], _ => ([], [])
  | (position, e) :: list, log =>
    match e.onL1? with
    | none => inCommon list log
    | some said => match log with
      | entry :: log =>
        if entry.position = position ∧ entry.action.onL1 = said then
          let (kept, rest) := inCommon list log
          (entry :: kept, rest)
        else ([], (position, e) :: list)
      | [] => ([], (position, e) :: list)

/-- The common entries start the log, and what is left of the list comes
    after them and is part of it. -/
private theorem inCommon_spec (list : List (Nat × ReadEntry))
    (log : List LogEntry) (h_ordered : list.Pairwise (·.1 < ·.1)) :
    (inCommon list log).1 <+: log ∧ (inCommon list log).2.Sublist list ∧
      (∀ k ∈ (inCommon list log).1, (∃ e ∈ list, k.position = e.1) ∧
        ∀ e ∈ (inCommon list log).2, k.position < e.1) := by
  induction list generalizing log with
  | nil => exact ⟨List.nil_prefix, .slnil, fun _ h => nomatch h⟩
  | cons e list ih =>
    obtain ⟨h_head, h_tail⟩ := List.pairwise_cons.mp h_ordered
    obtain ⟨position, e⟩ := e
    unfold inCommon
    split
    · obtain ⟨h₁, h₂, h₃⟩ := ih log h_tail
      exact ⟨h₁, h₂.cons _, fun k hk =>
        ⟨(h₃ k hk).1.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩, (h₃ k hk).2⟩⟩
    · cases log with
      | nil => exact ⟨List.nil_prefix, List.Sublist.refl _, fun _ h => nomatch h⟩
      | cons entry log =>
        dsimp only
        split
        · next h_same =>
          obtain ⟨h₁, h₂, h₃⟩ := ih log h_tail
          refine ⟨List.cons_prefix_cons.mpr ⟨rfl, h₁⟩, h₂.cons _, fun k hk => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact ⟨⟨_, List.mem_cons_self, h_same.1⟩, fun e he =>
              h_same.1 ▸ h_head e (h₂.subset he)⟩
          · exact ⟨(h₃ k hk).1.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩, (h₃ k hk).2⟩
        · exact ⟨List.nil_prefix, List.Sublist.refl _, fun _ h => nomatch h⟩

/-- **What the log and the list have in common has been run**: from the
    state after it, the rest of the list leads where the list leads. -/
private theorem runList_inCommon (cfg : RuntimeConfig)
    (list : List (Nat × ReadEntry)) (log : List LogEntry) (next : Nat) (prevHash : ContentHash)
    (cs mid : CommittedState)
    (h_kept : replayLoopWith cfg.verify cfg.deploymentId cfg.policy next prevHash cs
      (inCommon list log).1 = .ok mid) :
    runRead cfg mid.state (inCommon list log).2 =
      runRead cfg cs.state list := by
  induction list generalizing log next prevHash cs with
  | nil => cases h_kept; rfl
  | cons e list ih =>
    obtain ⟨position, e⟩ := e
    show _ = runRead cfg (((e.action? cs.state).map (runOrSkip cfg cs.state position)).getD cs.state) list
    unfold inCommon at h_kept ⊢
    cases h_said : e.onL1? with
    | none =>
      rw [h_said] at h_kept
      rw [onL1?_eq cs.state, Option.map_eq_none_iff] at h_said
      rw [h_said]
      exact ih log next prevHash cs h_kept
    | some said =>
      rw [h_said] at h_kept
      cases log with
      | nil =>
        cases h_kept
        rfl
      | cons entry log =>
        dsimp only at h_kept ⊢
        split at h_kept
        · next h_same =>
          rw [ite_eq_left h_same]
          simp only [replayLoopWith] at h_kept
          split at h_kept
          · next cs₁ hstep =>
            obtain ⟨es₁, _, hrun, rfl, _⟩ := replayStepWith_ok cfg cs cs₁ prevHash entry next hstep
            rw [action?_of_accepted (h_said.trans (congrArg some h_same.2.symm)) hrun]
            rw [h_same.1] at hrun
            simp only [Option.map_some, Option.getD_some, runOrSkip, hrun]
            exact ih log _ _ _ h_kept
          · cases h_kept
        · next h_other =>
          cases h_kept
          rw [ite_eq_right h_other]; rfl

/-! ## Following a turn -/

namespace History

/-- Run actions at their positions, logging those the runtime accepts.  An
    action may depend on the state it runs in, as a posted one's nonce
    does. -/
def run (cfg : RuntimeConfig) (h : History) (cs : CommittedState) :
    List (Nat × (ExtendedState → Option LedgerAction)) → History × CommittedState
  | [] => (h, cs)
  | (position, action?) :: rest =>
    match (action? cs.state).bind (h.place cfg cs position) with
    | some (h, cs) => run cfg h cs rest
    | none => run cfg h cs rest

/-- Running keeps a history live. -/
theorem Live.run {cfg : RuntimeConfig} {h : History} {cs : CommittedState}
    (h_live : h.Live cfg cs) (actions : List (Nat × (ExtendedState → Option LedgerAction))) :
    (h.run cfg cs actions).1.Live cfg (h.run cfg cs actions).2 := by
  induction actions generalizing h cs with
  | nil => exact h_live
  | cons e rest ih =>
    unfold History.run
    split
    · next h' cs' h_some =>
      obtain ⟨st, _, h_place⟩ := Option.bind_eq_some_iff.mp h_some
      exact ih (h_live.place h_place).1
    · exact ih h_live

/-- The entries of a list, as `run` takes them. -/
def listed (list : List (Nat × ReadEntry)) :
    List (Nat × (ExtendedState → Option LedgerAction)) :=
  list.map fun e => (e.1, fun es => e.2.action? es)

/-- Running a list at the end of a log does what the list does. -/
private theorem run_listed {cfg : RuntimeConfig} {h : History}
    {cs : CommittedState} (h_live : h.Live cfg cs) (list : List (Nat × ReadEntry))
    (h_ordered : list.Pairwise (·.1 < ·.1))
    (h_after : ∀ e ∈ list, h.nextAt h.entries.size ≤ e.1) :
    (h.run cfg cs (listed list)).2.state = runRead cfg cs.state list := by
  induction list generalizing h cs with
  | nil => rfl
  | cons e list ih =>
    obtain ⟨h_head, h_tail⟩ := List.pairwise_cons.mp h_ordered
    show _ = runRead cfg (((e.2.action? cs.state).map (runOrSkip cfg cs.state e.1)).getD cs.state) list
    simp only [listed, List.map_cons, History.run]
    split
    · next h' cs' h_some =>
      obtain ⟨st, h_action, h_place⟩ := Option.bind_eq_some_iff.mp h_some
      obtain ⟨h_live', h_next, hrun⟩ := h_live.place h_place
      rw [h_action]
      simp only [Option.map_some, Option.getD_some, runOrSkip, hrun]
      exact ih h_live' h_tail fun e' he => h_next ▸ h_head e' he
    · next h_none =>
      have h_rest := ih h_live h_tail fun e' he => h_after e' (List.mem_cons_of_mem _ he)
      refine h_rest.trans (congrArg (runRead cfg · list) ?_)
      cases h_action : e.2.action? cs.state with
      | none => rfl
      | some st =>
        rw [h_action, Option.bind_some, History.place,
          ite_eq_left (h_after e List.mem_cons_self)] at h_none
        simp only [Option.map_some, Option.getD_some, runOrSkip]
        split at h_none
        · cases h_none
        · next h_err => rw [h_err]

/-- The log up to the end of the turn at positions `[first, stop)`, made to
    follow the turn's `list`: how many of its entries stayed, the history
    and the state after the turn. -/
def followTurn (cfg : RuntimeConfig) (h : History) (first stop : Nat)
    (list : List (Nat × ReadEntry)) : Except ReplayError (Nat × History × CommittedState) := do
  let before := h.countBefore first
  let (common, rest) := inCommon list (h.entries.extract before (h.countBefore stop)).toList
  let stays := before + common.length
  let (cs, h) ← h.stateAt cfg stays
  return (stays, (h.cut stays).run cfg cs (listed rest))

/-- The log, in state `now`, made to follow what a turn's `list` has at the
    positions `[first, stop)`.  What it held after them is run again behind
    the list, and stays as far as the runtime still accepts it.  A log that
    agrees with the list stays as it is. -/
def follow (cfg : RuntimeConfig) (h : History) (now : CommittedState)
    (first stop : Nat) (list : List (Nat × ReadEntry)) :
    Except ReplayError (Nat × History × CommittedState) := do
  let before := h.countBefore first
  let turn := (h.entries.extract before (h.countBefore stop)).toList
  let (common, rest) := inCommon list turn
  if rest.isEmpty ∧ common.length = turn.length then
    return (h.entries.size, h, now)
  let later := (h.entries.extract (h.countBefore stop) h.entries.size).toList
  let (stays, h, cs) ← h.followTurn cfg first stop list
  return (stays, h.run cfg cs (later.map fun e => (e.position, fun _ => some e.action)))

/-- Entries counted before a position stand before it. -/
private theorem position_lt_of_lt_countBefore {h : History} {position k : Nat} {e : LogEntry}
    (h_k : k < h.countBefore position) (h_e : h.entries[k]? = some e) : e.position < position := by
  obtain ⟨h_size, rfl⟩ := Array.getElem?_eq_some_iff.mp h_e
  have := Array.not_of_lt_findIdx h_k
  simpa using this

/-- **A log that followed a turn ends it where L1's list ends it**, whatever
    it held before, and stays a log that replays: `before` is the state the
    log has at the start of the turn. -/
@[api] theorem followTurn_runs_list {cfg : RuntimeConfig}
    {h h' : History} {first stop stays : Nat} {list : List (Nat × ReadEntry)}
    {before cs' : CommittedState} (h_sound : h.Sound cfg)
    (h_before : replayPrefix cfg h.genesis h.entries (h.countBefore first) = .ok before)
    (h_ordered : list.Pairwise (·.1 < ·.1))
    (h_first : ∀ e ∈ list, first ≤ e.1)
    (hok : h.followTurn cfg first stop list = .ok (stays, h', cs')) :
    h'.Live cfg cs' ∧ cs'.state = runRead cfg before.state list := by
  simp only [followTurn, bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · cases hok
  · next r h_mid =>
    obtain ⟨mid, h₁⟩ := r
    obtain ⟨rfl, h_run⟩ := Prod.mk.inj (Except.ok.inj hok)
    let turn := (h.entries.extract (h.countBefore first) (h.countBefore stop)).toList
    obtain ⟨h_prefix, h_sublist, h_after⟩ := inCommon_spec list turn h_ordered
    let kept := (inCommon list turn).1
    -- What is kept lies in the log, right after what stands before the turn.
    have h_size : h.countBefore first ≤ h.entries.size := Array.findIdx_le_size
    have h_turn : turn <+: h.entries.toList.drop (h.countBefore first) := by
      simp only [turn, Array.toList_extract, List.extract_eq_take_drop]
      exact List.take_prefix _ _
    have h_kept : kept = (h.entries.toList.drop (h.countBefore first)).take kept.length :=
      List.prefix_iff_eq_take.mp (h_prefix.trans h_turn)
    have h_stays : h.countBefore first + kept.length ≤ h.entries.size := by
      have := (h_prefix.trans h_turn).length_le
      simp only [List.length_drop, Array.length_toList] at this
      show _ + (inCommon list turn).1.length ≤ _
      omega
    obtain ⟨h_replay, h_sound₁, h_entries, h_genesis⟩ :=
      stateAt_eq_replayWith cfg h h₁ _ mid h_sound h_stays h_mid
    let stays := h.countBefore first + kept.length
    have h_cut : ((h₁.cut stays).entries).size = stays := by simp [cut, h_entries, stays, h_stays]
    have h_live : (h₁.cut stays).Live cfg mid := by
      refine ⟨sound_cut cfg h₁ stays h_sound₁ (h_entries ▸ h_stays), ?_⟩
      rw [h_cut, ← h_replay]
      simp only [replayPrefix, cut, h_entries, h_genesis, Array.toList_extract,
        List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.take_take, Nat.min_self]
      rfl
    -- The rest of the list comes after what stays.
    have h_rest : ∀ e ∈ (inCommon list turn).2,
        (h₁.cut stays).nextAt (h₁.cut stays).entries.size ≤ e.1 := by
      intro e he
      rw [h_cut]
      cases h_n : stays with
      | zero => exact Nat.zero_le _
      | succ k =>
        have h_k : k < h.entries.size := by omega
        have h_at : (h₁.cut (k + 1)).entries[k]? = some h.entries[k] := by
          simp only [cut, h_entries]
          rw [Array.getElem?_extract, ite_eq_left (by omega), Nat.zero_add,
            Array.getElem?_eq_getElem h_k]
        simp only [nextAt, h_at, Option.map_some, Option.getD_some]
        by_cases h_empty : kept = []
        · have h_lt : k < h.countBefore first := by simp [stays, h_empty] at h_n; omega
          exact Nat.lt_of_lt_of_le
            (position_lt_of_lt_countBefore h_lt (Array.getElem?_eq_getElem h_k))
            (h_first e (h_sublist.subset he))
        · refine (h_after h.entries[k] ?_).2 e he
          show _ ∈ kept
          have h_len := List.length_pos_iff.mpr h_empty
          have h_last : kept[kept.length - 1]? = some h.entries[k] := by
            have h_sum : h.countBefore first + kept.length = k + 1 := h_n
            generalize kept.length = n at h_kept h_len h_sum ⊢
            rw [h_kept, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
              Array.getElem?_toList, show h.countBefore first + (n - 1) = k by omega,
              Array.getElem?_eq_getElem h_k]
          exact List.mem_of_getElem? h_last
    have h_segment : replayLoopWith cfg.verify cfg.deploymentId cfg.policy
        (h.nextAt (h.countBefore first)) (h.prevHashAt (h.countBefore first)) before kept =
          .ok mid := by
      have h_seg := replaySegment_eq cfg h (h.countBefore first) stays before
        (Nat.le_add_right _ _) h_size h_before
      rw [h_replay, replaySegment] at h_seg
      rw [← h_seg]
      congr 1
      rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
      exact h_kept
    have h_state := run_listed h_live _ (h_ordered.sublist h_sublist) h_rest
    rw [runList_inCommon cfg list turn _ _ before mid h_segment] at h_state
    have h_ran := h_live.run (listed (inCommon list turn).2)
    rw [show (h₁.cut stays).run cfg mid (listed (inCommon list turn).2) = (h', cs')
      from h_run] at h_ran h_state
    exact ⟨h_ran, h_state⟩

end History

end LegalKernel.Runtime
