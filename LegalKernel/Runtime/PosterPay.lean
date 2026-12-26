-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Runtime.ActionList

/-!
LegalKernel.Runtime.PosterPay: what a turn pays whoever posted its batches
(Genesis Plan §15B.5; `docs/planning/slot_price_design.md`).

`Runtime.SlotPrice` prices one slot.  Here is what follows for the list of a
turn, whatever its holder put into the slots:

* `poster_pay_le_charges`: no entry pays more than it charges;
* `poster_pay_le_cost_plus_margin`: all entries of a batch together, posted
  or relayed, pay at most 1.1 times what the batch cost on L1.

The second one needs that no two actions of a posting share a slot
(`slots_claimed_le`), or a holder could have the same slots paid twice.

This module is **not** part of the trusted computing base.
-/

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Bridge LegalKernel.Encoding LegalKernel.FaultProof

/-! ## The terms of an entry -/

/-- How many slots the action takes that the first of `slots` starts, or 0. -/
def claimedSlots (slots : List Stream) : Nat :=
  ((headResult postedCodec slots).map PostedAction.slots).getD 0

/-- What an entry costs its signer and pays the poster if it runs.  Only what
    is posted costs budget. -/
def ListEntry.terms : ListEntry → Terms
  | .posted rates slots => rates.terms (claimedSlots slots)
  | .queued .. | .deposit _ => {}

/-- The action of an entry runs under the entry's terms, up to who is paid
    nothing. -/
@[api] theorem ListEntry.action_terms (record : List L1Deposit) (es : ExtendedState)
    (e : ListEntry) (st : LedgerAction) (h : e.action? record es = some st) :
    st.terms = e.terms := by
  cases e with
  | posted rates slots =>
    simp only [ListEntry.action?, Option.map_eq_some_iff] at h
    obtain ⟨p, h_p, rfl⟩ := h
    simp [ListEntry.terms, claimedSlots, h_p, PostedAction.toLedger, SignedAction.toLedger,
      LedgerAction.terms]
  | queued => cases h; rfl
  | deposit id =>
    simp only [ListEntry.action?, Option.map_eq_some_iff] at h
    obtain ⟨d, _, rfl⟩ := h
    rfl

/-! ## No slot is claimed twice -/

/-- From slot `s` on, the actions of a posting claim at most the slots there
    are.  Strategy: by the number of slots left.  A slot that starts an action
    is followed by the slots of that action, and those start nothing. -/
private theorem claimed_from (slots : List Stream) (left s : Nat) (h : s + left = slots.length) :
    ((List.range' s left).map fun i => claimedSlots (blobRest slots i)).sum ≤ left := by
  induction left using Nat.strongRecOn generalizing s with
  | _ left ih =>
  match left with
  | 0 => simp
  | left + 1 =>
    cases h_head : headResult postedCodec (blobRest slots s) with
    | none =>
      have := ih left (Nat.lt_succ_self _) (s + 1) (by omega)
      simp only [List.range'_succ, List.map_cons, List.sum_cons, claimedSlots, h_head,
        Option.map_none, Option.getD_none, Nat.zero_add]
      exact Nat.le_succ_of_le this
    | some p =>
      obtain ⟨rest, h_eq⟩ := headResult_eq_some postedCodec _ p h_head
      replace h_eq : blobRest slots s = toSlots p.encode ++ rest := h_eq
      let more := slotCount p.encode - 1
      have h_len : (blobRest slots s).length = 1 + more + rest.length := by
        rw [h_eq]; simp [toSlots, continuationSlots_length, more]; omega
      have h_room : (blobRest slots s).length ≤ left + 1 := by
        simp only [blobRest, List.length_take, List.length_drop]; omega
      have h_none : ∀ i ∈ List.range' (s + 1) more, claimedSlots (blobRest slots i) = 0 := by
        intro i h_i
        obtain ⟨h_lo, h_hi⟩ := List.mem_range'_1.mp h_i
        have h_get : slots[i]? =
            (continuationSlots more (p.encode.drop slotContentBytes))[i - (s + 1)]? := by
          have h_at : (blobRest slots s)[i - s]? = slots[i]? := by
            have h_bound : i - s < (blobRest slots s).length := by omega
            rw [blobRest, List.length_take] at h_bound
            rw [blobRest, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
            congr 1; omega
          rw [← h_at, h_eq, show i - s = i - (s + 1) + 1 by omega, toSlots, List.cons_append,
            List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [continuationSlots_length]; omega)]
        have h_some : i - (s + 1) < (continuationSlots more
            (p.encode.drop slotContentBytes)).length := by
          rw [continuationSlots_length]; omega
        obtain ⟨content, h_zero⟩ := continuationSlots_zero _ _ _ (List.getElem_mem h_some)
        rw [List.getElem?_eq_getElem h_some, h_zero] at h_get
        obtain ⟨h_i, h_slot⟩ := List.getElem?_eq_some_iff.mp h_get
        rw [claimedSlots, blobRest, List.drop_eq_getElem_cons h_i, h_slot, headResult_zero]
        rfl
      have h_split : List.range' s (left + 1) =
          s :: (List.range' (s + 1) more ++ List.range' (s + 1 + more) (left - more)) := by
        rw [List.range'_succ, List.range'_append_1, Nat.add_sub_of_le (by omega)]
      have h_rest := ih (left - more) (by omega) (s + 1 + more) (by omega)
      have h_first : claimedSlots (blobRest slots s) ≤ 1 + more := by
        simp only [claimedSlots, h_head, Option.map_some, Option.getD_some, PostedAction.slots,
          more]
        omega
      rw [h_split, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        List.map_congr_left h_none]
      simp only [List.map_const', List.sum_replicate_nat, Nat.mul_zero]
      omega

/-- **The actions of a posting claim at most the slots it has.** -/
theorem slots_claimed_le (slots : List Stream) :
    ((List.range slots.length).map fun i => claimedSlots (blobRest slots i)).sum ≤
      slots.length := by
  rw [List.range_eq_range']
  exact claimed_from slots _ 0 (Nat.zero_add _)

/-! ## A turn -/

/-- A common factor leaves a sum. -/
private theorem sum_map_mul (f : Nat → Nat) (k : Nat) (list : List Nat) :
    (list.map fun i => f i * k).sum = (list.map f).sum * k := by
  induction list with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_mul]

/-- What the slots of a batch pay whoever posted it is at most 1.1 times what
    the batch cost.  Strategy: the slots that the actions claim are at most
    the batch's (`slots_claimed_le`), and each pays the same. -/
private theorem batch_pay_le (fees : PostingFees) (slots : List Stream) :
    10 * (10 ^ 9 * ((List.range slots.length).map fun i =>
        (ListEntry.posted (fees.rates slots.length) (blobRest slots i)).terms.pay).sum) ≤
      11 * (fees.cost slots.length).wei := by
  have h_sum : ((List.range slots.length).map fun i =>
      (ListEntry.posted (fees.rates slots.length) (blobRest slots i)).terms.pay).sum ≤
        slots.length * (fees.cost slots.length).pay := by
    simp only [ListEntry.terms, SlotRates.terms, sum_map_mul]
    exact Nat.mul_le_mul_right _ (slots_claimed_le slots)
  rw [Nat.mul_comm (10 ^ 9)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h_sum))
    (PostingCost.pay_le_cost_plus_margin (fees.cost slots.length))

namespace L1Inbox

/-- What the `count` entries of a turn from slot `first` on pay whoever posted
    them. -/
def paidIn (s : L1Inbox) (turn first count : Nat) : Nat :=
  ((((s.turnList turn).drop first).take count).map (·.2.terms.pay)).sum

/-- If those entries are a batch's, they pay what its slots pay. -/
private theorem paidIn_eq {s : L1Inbox} {turn first : Nat} {rates : SlotRates}
    {slots : List Stream} (h_room : first + slots.length ≤ s.slotsOf turn)
    (h : ∀ i < slots.length, s.entryAt turn (first + i) = .posted rates (blobRest slots i)) :
    s.paidIn turn first slots.length = ((List.range slots.length).map fun i =>
      (ListEntry.posted rates (blobRest slots i)).terms.pay).sum := by
  have h_list : ((s.turnList turn).drop first).take slots.length =
      (List.range slots.length).map fun i =>
        (turn * Governance.slotsPerTurn + (first + i), s.entryAt turn (first + i)) := by
    refine List.ext_getElem (by simp [turnList]; omega) fun i h₁ h₂ => ?_
    simp [turnList]
  rw [paidIn, h_list, List.map_map]
  congr 1
  refine List.map_congr_left fun i h_i => ?_
  show (s.entryAt turn (first + i)).terms.pay = _
  rw [h i (List.mem_range.mp h_i)]

/-- No batch pays more than it charges. -/
private theorem rates_pay_le (R : InboxRules) (calls : List L1Call) :
    (∀ turn, ((ofCalls R calls).postedIn turn).rates.pay ≤
        ((ofCalls R calls).postedIn turn).rates.price) ∧
      ∀ r ∈ (ofCalls R calls).relays, r.rates.pay ≤ r.rates.price := by
  constructor
  · intro turn
    unfold postedIn
    cases h : (ofCalls R calls).postings.find? (·.turn = turn) with
    | none => exact Nat.le_refl 0
    | some p =>
      obtain ⟨before, c, _, _, _, h_p, _⟩ := (posted_by_holder R calls).1 p
        (List.mem_of_find?_eq_some h)
      rw [Option.getD_some, h_p]
      exact PostingCost.pay_le_price _
  · intro r h_r
    obtain ⟨before, c, _, latest, _, _, _, h_eq⟩ := relayed_by_call R calls r h_r
    rw [h_eq]
    exact PostingCost.pay_le_price _

/-- **A turn pays its posters at most what it charges**, entry by entry. -/
@[headline "SQ" "A poster gets no more than was charged"]
theorem poster_pay_le_charges (R : InboxRules) (calls : List L1Call) (turn : Nat) :
    ∀ e ∈ (ofCalls R calls).turnList turn, e.2.terms.pay ≤ e.2.terms.charge := by
  intro e h_e
  obtain ⟨slot, _, rfl⟩ := List.mem_map.mp h_e
  obtain ⟨h_posted, h_relayed⟩ := rates_pay_le R calls
  show ((ofCalls R calls).entryAt turn slot).terms.pay ≤ _
  have h_none : (ListEntry.posted {} []).terms.pay ≤ (ListEntry.posted {} []).terms.charge :=
    Nat.le_refl _
  unfold entryAt
  split
  · split
    · exact Nat.le_refl 0
    · exact h_none
  · split
    · split
      · exact Nat.le_refl 0
      · exact h_none
    · split
      · unfold relayedAt
        split
        · next h => exact Nat.mul_le_mul_left _ (h_relayed _ (List.mem_of_find?_eq_some h))
        · exact h_none
      · exact Nat.mul_le_mul_left _ (h_posted turn)

/-- **A batch pays whoever posted it at most 1.1 times what it cost on L1**,
    at the fees of the block it is in and with what the inbox took for the
    place of a relayed one.  One unit of budget is `10 ^ 9` wei. -/
@[headline "SQ" "A poster gets its cost and a tenth, no more"]
theorem poster_pay_le_cost_plus_margin (R : InboxRules) (calls : List L1Call) :
    let s := ofCalls R calls
    (∀ p ∈ s.postings, ∃ before c after, calls = before ++ c :: after ∧
      c.msg = .post p.turn p.slots ∧
      10 * (10 ^ 9 * s.paidIn p.turn (s.entriesEnd p.turn) p.slots.length) ≤
        11 * (((ofCalls R before).feesOf c).cost p.slots.length).wei) ∧
    ∀ r ∈ s.relays, ∃ before c after latest, calls = before ++ c :: after ∧
      c.msg = .relay r.slots latest ∧
      10 * (10 ^ 9 * s.paidIn r.place.turn (s.depositsEnd r.place.turn + r.place.first)
          r.slots.length) ≤
        11 * (((ofCalls R before).relayFees c r.slots latest).cost r.slots.length).wei := by
  intro s
  constructor
  · intro p h_mem
    obtain ⟨h_calls, h_once⟩ := posted_by_holder R calls
    obtain ⟨before, c, after, h_eq, h_msg, h_p, _⟩ := h_calls p h_mem
    refine ⟨before, c, after, h_eq, h_msg, ?_⟩
    have h_in : s.postedIn p.turn = p := postedIn_of_mem h_once h_mem
    have h_rates : p.rates = ((ofCalls R before).feesOf c).rates p.slots.length :=
      congrArg Posting.rates h_p
    rw [paidIn_eq (rates := p.rates) (by rw [slotsOf, h_in]; exact Nat.le_refl _) fun i _ => ?_,
      h_rates]
    · exact batch_pay_le _ _
    · have : s.queueEnd p.turn ≤ s.depositsEnd p.turn := Nat.le_add_right _ _
      have : s.depositsEnd p.turn ≤ s.entriesEnd p.turn := Nat.le_add_right _ _
      rw [entryAt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), h_in,
        Nat.add_sub_cancel_left]
  · intro r h_r
    obtain ⟨before, c, after, latest, h_eq, h_msg, _, h_batch⟩ := relayed_by_call R calls r h_r
    refine ⟨before, c, after, latest, h_eq, h_msg, ?_⟩
    obtain ⟨h_end, h_at⟩ := relayed_entries R calls r h_r
    have h_rates : r.rates = ((ofCalls R before).relayFees c r.slots latest).rates
        r.slots.length := congrArg RelayEntry.rates h_batch
    rw [paidIn_eq (rates := r.rates) (Nat.le_trans h_end (Nat.le_add_right _ _)) h_at, h_rates]
    exact batch_pay_le _ _

end L1Inbox

end LegalKernel.Runtime
