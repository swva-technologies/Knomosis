-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.Posting: a turn's actions as the slots its holder posts
(`docs/planning/node_design.md` §4; remediation plan OP.1, Genesis Plan
§15B).

* `postedSlots`: the slots that hold what a log has of a turn, or none if
  they cannot hold it.
* `postedSlots_run`: run from L1, those slots lead where the log leads.  So
  a holder's own claims are true of what it posted.

This module is not part of the trusted computing base.
-/

import LegalKernel.Runtime.Follow
import LegalKernel.Runtime.WidthGate

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Bridge LegalKernel.Encoding LegalKernel.FaultProof

/-- What a posting has from its slot `s` on, as entries of the ledger's list.
    Its slot 0 is at the position `first`. -/
def postedFrom (rates : SlotRates) (first s : Nat) : List Stream → List (Nat × ListEntry)
  | [] => []
  | slot :: rest =>
    (first + s, .posted rates ((slot :: rest).take (slotsPerBlob - s % slotsPerBlob))) ::
      postedFrom rates first (s + 1) rest

/-- The slots that hold the actions of `log` at their positions, from the
    slot `used` of a posting on.  There are none if an entry is not signed,
    starts before the end of the one before it, or runs on into the next
    blob. -/
def postedSlots (first : Nat) : Nat → List LogEntry → Option (List Stream)
  | _, [] => some []
  | used, e :: log =>
    match e.action.origin with
    | .queued | .deposited => none
    | .signed _ sig _ limits =>
      let content := PostedAction.encode ⟨e.action.action, e.action.signer, sig, limits⟩
      let s := e.position - first
      if first + used ≤ e.position ∧ s % slotsPerBlob + slotCount content ≤ slotsPerBlob ∧
          sig.size = wireSignatureSize then
        (postedSlots first (s + slotCount content) log).map fun rest =>
          List.replicate (s - used) emptySlot ++ (toSlots content ++ rest)
      else none

/-- What the holder of `turn` posts from the slot `used` of its posting on, if
    its first slot is `first`. -/
def History.posting (h : History) (turn first used : Nat) : Option (List Stream) :=
  let start := turn * Governance.slotsPerTurn
  postedSlots (start + first) used (h.entries.extract (h.countBefore (start + first + used))
    (h.countBefore (start + Governance.slotsPerTurn))).toList

/-- Slots that start nothing do nothing. -/
private theorem runList_zeros (cfg : RuntimeConfig) (record : List L1Deposit) (es : ExtendedState)
    (rates : SlotRates) (first s : Nat) (zeros rest : List Stream)
    (h : ∀ slot ∈ zeros, ∃ content, slot = 0 :: content) :
    runList cfg record es (postedFrom rates first s (zeros ++ rest)) =
      runList cfg record es (postedFrom rates first (s + zeros.length) rest) := by
  induction zeros generalizing s with
  | nil => rfl
  | cons slot zeros ih =>
    obtain ⟨content, rfl⟩ := h slot List.mem_cons_self
    have h_rest := ih (s + 1) fun slot' h' => h slot' (List.mem_cons_of_mem _ h')
    rw [List.length_cons, Nat.add_comm zeros.length, ← Nat.add_assoc, ← h_rest]
    exact congrArg (runList cfg record · _)
      (slotStep_of_none (headResult_zero postedCodec content (zeros ++ rest) _))

/-- An empty slot starts nothing. -/
private theorem emptySlots_zero (n : Nat) :
    ∀ slot ∈ List.replicate n emptySlot, ∃ content, slot = 0 :: content :=
  fun _ h => ⟨_, (List.eq_of_mem_replicate h).trans rfl⟩

/-- An action written inside one blob does what the action does. -/
private theorem runList_action (cfg : RuntimeConfig) (record : List L1Deposit)
    (es : ExtendedState) (rates : SlotRates) (first s : Nat) (p : PostedAction)
    (rest : List Stream) (h_fits : p.fits)
    (h_blob : s % slotsPerBlob + slotCount p.encode ≤ slotsPerBlob) :
    runList cfg record es (postedFrom rates first s (toSlots p.encode ++ rest)) =
      runList cfg record (runOrSkip cfg es (first + s) (p.toLedger es rates))
        (postedFrom rates first (s + slotCount p.encode) rest) := by
  have h_writes := posted_fits_slots p h_fits
  have h_length := toSlots_length p.encode h_writes.1
  have h_head : headResult postedCodec
      ((toSlots p.encode ++ rest).take (slotsPerBlob - s % slotsPerBlob)) = some p := by
    rw [List.take_append, List.take_of_length_le (by omega)]
    exact headResult_toSlots postedCodec p h_writes _
  rw [← h_length]
  simp only [toSlots, List.cons_append, List.length_cons] at h_head ⊢
  show runList cfg record (slotStep cfg es (first + s) rates _) _ = _
  rw [slotStep, h_head, runList_zeros cfg record _ rates first (s + 1) _ rest
    (continuationSlots_zero _ _)]
  congr 2
  omega

/-- **Read from L1, a posting does what its poster's log did**, if the log
    charged what L1's record of the posting says.  Both start in the same
    state, and end in the same one. -/
@[api] theorem postedSlots_run (cfg : RuntimeConfig) (record : List L1Deposit)
    (rates : SlotRates) (first used : Nat) (log : List LogEntry) (slots : List Stream) (next : Nat)
    (prevHash : ContentHash) (cs mid : CommittedState)
    (h_slots : postedSlots first used log = some slots)
    (h_rates : ∀ e ∈ log, e.action.terms = rates.terms e.action.slots)
    (h_log : replayLoopWith cfg.verify cfg.deploymentId cfg.policy next prevHash cs log = .ok mid) :
    runList cfg record cs.state (postedFrom rates first used slots) = mid.state := by
  induction log generalizing used slots next prevHash cs with
  | nil =>
    cases h_slots
    cases h_log
    rfl
  | cons e log ih =>
    simp only [replayLoopWith] at h_log
    split at h_log
    · next cs₁ hstep =>
      obtain ⟨es₁, _, hrun, rfl, _⟩ := replayStepWith_ok cfg cs cs₁ prevHash e next hstep
      obtain ⟨prev, position, ⟨action, signer, origin⟩, post⟩ := e
      cases origin with
      | queued => cases h_slots
      | deposited => cases h_slots
      | signed nonce sig terms limits =>
        simp only [postedSlots] at h_slots
        split at h_slots
        · next h_place =>
          obtain ⟨rest, h_rest, rfl⟩ := Option.map_eq_some_iff.mp h_slots
          have h_gate := widthGate_of_runtimeStep_ok cfg _ _ _ _ hrun
          have h_fits : PostedAction.fits ⟨action, signer, sig, limits⟩ :=
            projectSigned_fits ⟨action, signer, nonce, sig, limits⟩ terms cs.state h_gate h_place.2.2
          have h_nonce : nonce = expectsNonce cs.state signer :=
            ((runtimeStep_ok_iff ..).mp hrun).1.1.2.1.1
          rw [runList_zeros cfg record _ rates first used _ _ (emptySlots_zero _),
            List.length_replicate, Nat.add_sub_cancel' (by omega),
            runList_action cfg record _ rates first _ _ _ h_fits h_place.2.1,
            Nat.add_sub_cancel' (by omega)]
          have h_terms : terms = _ := h_rates _ List.mem_cons_self
          have h_same : PostedAction.toLedger cs.state rates ⟨action, signer, sig, limits⟩ =
              ⟨action, signer, .signed nonce sig terms limits⟩ := by
            rw [h_nonce, h_terms]; rfl
          rw [h_same, runOrSkip, hrun]
          exact ih _ _ _ _ _ h_rest (fun e h => h_rates e (List.mem_cons_of_mem _ h)) h_log
        · cases h_slots
    · cases h_log

end LegalKernel.Runtime
