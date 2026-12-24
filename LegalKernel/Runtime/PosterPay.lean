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
LegalKernel.Runtime.PosterPay: what a turn pays whoever posted it (Genesis
Plan §15B.5; `docs/planning/slot_price_design.md`).

`Runtime.SlotPrice` prices one slot.  Here is what follows for the list of a
turn, whatever its holder put into the slots:

* `poster_pay_le_charges`: no entry pays more than it charges;
* `poster_pay_le_cost_plus_margin`: all entries together pay at most 1.1
  times what the posting cost on L1.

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

namespace L1Inbox

/-- The rates of a turn come from a call that posted in it, or nothing was
    posted. -/
private theorem postedIn_cases (R : InboxRules) (calls : List L1Call) (turn : Nat) :
    (ofCalls R calls).postedIn turn = { turn } ∨
      ∃ s c slots, (ofCalls R calls).postedIn turn = postingOf s c turn slots := by
  unfold postedIn
  cases h : (ofCalls R calls).postings.find? (·.turn = turn) with
  | none => exact .inl rfl
  | some p =>
    obtain ⟨before, c, _, _, _, h_p, _⟩ := (posted_by_holder R calls).1 p
      (List.mem_of_find?_eq_some h)
    have h_turn : p.turn = turn := by simpa using List.find?_some h
    exact .inr ⟨_, c, p.slots, h_turn ▸ h_p⟩

/-- What an entry of a turn costs and pays is what its claimed slots do at the
    posting's rates. -/
private theorem entryAt_terms (s : L1Inbox) (turn slot : Nat) :
    (s.entryAt turn slot).terms.charge =
        (if slot < s.entriesEnd turn then 0 else
          claimedSlots (blobRest (s.postedIn turn).slots (slot - s.entriesEnd turn))) *
          (s.postedIn turn).rates.price ∧
      (s.entryAt turn slot).terms.pay =
        (if slot < s.entriesEnd turn then 0 else
          claimedSlots (blobRest (s.postedIn turn).slots (slot - s.entriesEnd turn))) *
          (s.postedIn turn).rates.pay := by
  have h_nothing : claimedSlots [] = 0 := rfl
  have h_le : s.queueEnd turn ≤ s.entriesEnd turn := Nat.le_add_right _ _
  unfold entryAt
  split
  · next h =>
    rw [if_pos (Nat.lt_of_lt_of_le h h_le)]
    split <;> simp [ListEntry.terms, SlotRates.terms, h_nothing]
  · split
    · split <;> simp [ListEntry.terms, SlotRates.terms, h_nothing]
    · exact ⟨rfl, rfl⟩

/-- **A turn pays its poster at most what it charges**, entry by entry. -/
@[headline "SQ" "A poster gets no more than was charged"]
theorem poster_pay_le_charges (R : InboxRules) (calls : List L1Call) (turn : Nat) :
    ∀ e ∈ (ofCalls R calls).turnList turn, e.2.terms.pay ≤ e.2.terms.charge := by
  intro e h_e
  obtain ⟨slot, _, rfl⟩ := List.mem_map.mp h_e
  obtain ⟨h_charge, h_pay⟩ := entryAt_terms (ofCalls R calls) turn slot
  rw [h_charge, h_pay]
  refine Nat.mul_le_mul_left _ ?_
  rcases postedIn_cases R calls turn with h | ⟨s, c, slots, h⟩ <;> rw [h]
  · exact Nat.le_refl 0
  · exact PostingCost.pay_le_price _

/-- **A turn pays its poster at most 1.1 times what posting it cost on L1**, at
    the fees of the block that the posting is in.  One unit of budget is
    `10 ^ 9` wei.  Strategy: the slots that the actions claim are at most the
    posting's (`slots_claimed_le`), and each pays the same. -/
@[headline "SQ" "A poster gets its cost and a tenth, no more"]
theorem poster_pay_le_cost_plus_margin (R : InboxRules) (calls : List L1Call) :
    ∀ p ∈ (ofCalls R calls).postings, ∃ c ∈ calls, c.msg = .post p.turn p.slots ∧
      10 * (10 ^ 9 * (((ofCalls R calls).turnList p.turn).map (·.2.terms.pay)).sum) ≤
        11 * (postingCost p.slots.length c.baseFee c.blobBaseFee).wei := by
  intro p h_mem
  obtain ⟨h_calls, h_once⟩ := posted_by_holder R calls
  obtain ⟨before, c, after, h_eq, h_msg, h_p, _⟩ := h_calls p h_mem
  refine ⟨c, by rw [h_eq]; exact List.mem_append_right _ List.mem_cons_self, h_msg, ?_⟩
  have h_in : (ofCalls R calls).postedIn p.turn = p := postedIn_of_mem h_once h_mem
  have h_rates : p.rates.pay = (postingCost p.slots.length c.baseFee c.blobBaseFee).pay := by
    have h : p.rates = PostingFees.rates
        ⟨_, c.baseFee, c.blobBaseFee⟩ p.slots.length := congrArg Posting.rates h_p
    rw [h]
    simp only [PostingFees.rates]
  let s := ofCalls R calls
  have h_sum : ((s.turnList p.turn).map (·.2.terms.pay)).sum ≤ p.slots.length * p.rates.pay := by
    have h_terms : (s.turnList p.turn).map (·.2.terms.pay) =
        (List.range (s.entriesEnd p.turn + p.slots.length)).map fun slot =>
          (if slot < s.entriesEnd p.turn then 0 else
            claimedSlots (blobRest p.slots (slot - s.entriesEnd p.turn))) * p.rates.pay := by
      rw [turnList, List.map_map, slotsOf, h_in]
      refine List.map_congr_left fun slot _ => ?_
      have := (entryAt_terms s p.turn slot).2
      rwa [h_in] at this
    rw [h_terms, sum_map_mul, List.range_add, List.map_append, List.sum_append,
      List.map_map]
    refine Nat.mul_le_mul_right _ ?_
    have h_low : ((List.range (s.entriesEnd p.turn)).map fun slot =>
        if slot < s.entriesEnd p.turn then 0 else
          claimedSlots (blobRest p.slots (slot - s.entriesEnd p.turn))) =
        (List.range (s.entriesEnd p.turn)).map fun _ => 0 :=
      List.map_congr_left fun slot h => if_pos (List.mem_range.mp h)
    rw [h_low]
    simp only [List.map_const', List.sum_replicate_nat, Nat.mul_zero, Nat.zero_add,
      Function.comp_def, Nat.not_lt.mpr (Nat.le_add_right _ _), if_false, Nat.add_sub_cancel_left]
    exact slots_claimed_le p.slots
  have h_cost :=
    PostingCost.pay_le_cost_plus_margin (postingCost p.slots.length c.baseFee c.blobBaseFee)
  rw [← h_rates, show (postingCost p.slots.length c.baseFee c.blobBaseFee).slots =
    p.slots.length from rfl] at h_cost
  rw [Nat.mul_comm (10 ^ 9)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h_sum)) h_cost

end L1Inbox

end LegalKernel.Runtime
