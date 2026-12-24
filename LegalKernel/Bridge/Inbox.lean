-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Bridge.AddressBook
import LegalKernel.Bridge.InboxSchedule
import LegalKernel.Authority.SignedAction
import LegalKernel.Encoding.PostedAction

/-!
LegalKernel.Bridge.Inbox — the queue of the L1 inbox, and whose account an
entry acts for (remediation plan DA.6a, Genesis Plan §15B).

Anybody may put an action in the queue.  Ethereum authenticates the caller,
the inbox gives the caller's address an account number the first time it
sees it, and the action is recorded under that number.  The caller does not
name an account, so nobody can queue an action for another one's.

What the queue holds is a function of the calls L1 accepted, in L1's order.
-/

namespace LegalKernel.Bridge

open LegalKernel.Authority LegalKernel.Encoding

/-- The queue's range: the first 104 slots of every turn. -/
def queueLane : Lane := ⟨104, maxActionSlots, by decide⟩

/-- A call to the queue, as L1 sees it. -/
structure InboxCall where
  /-- Who called: an ordinary address or a contract. -/
  caller : EthAddress
  /-- What the caller wants done. -/
  action : Action
  /-- The block of the call, counted from the opening of turn 0. -/
  block : Nat
  /-- The last turn the caller accepts. -/
  latest : Nat

/-- What the schedule looks at: the action's size is that of its short form,
    which needs neither a signer nor a signature. -/
def InboxCall.entry (c : InboxCall) : InboxEntry :=
  ⟨c.block, slotCount (encodeShortAction c.action), c.latest⟩

/-- An entry of the queue: when it runs and what runs. -/
structure QueuedEntry where
  /-- Its turn and slots. -/
  place : Placement
  /-- The action, under its caller's account number. -/
  action : LedgerAction

/-- The queue and the account numbers it has given out. -/
structure Inbox where
  /-- Which address has which account. -/
  book : AddressBook
  /-- The entries, the newest first. -/
  queue : List QueuedEntry

namespace Inbox

/-- The places that are taken. -/
def places (inbox : Inbox) : List Placement := inbox.queue.map QueuedEntry.place

/-- The queue after a call.  A call the lane refuses changes nothing. -/
def record (lane : Lane) (inbox : Inbox) (c : InboxCall) : Inbox :=
  if lane.accepts inbox.places c.entry then
    let (book, account) := inbox.book.assign c.caller
    ⟨book, ⟨lane.place inbox.places c.entry, ⟨c.action, account, .queued⟩⟩ :: inbox.queue⟩
  else inbox

/-- The queue after `calls`, the oldest first. -/
def ofCalls (lane : Lane) (calls : List InboxCall) : Inbox :=
  calls.foldl (record lane) ⟨AddressBook.empty, []⟩

/-- The action that starts at `slot` of the queue's range in `turn`. -/
def actionAt (inbox : Inbox) (turn slot : Nat) : Option LedgerAction :=
  (inbox.queue.find? fun e => e.place.turn = turn ∧ e.place.first = slot).map QueuedEntry.action

/-- The entries stand where the lane's schedule puts them, so what
    `Lane.batch_slots_disjoint` and `Lane.forced_included` say of the
    schedule holds of the queue. -/
@[api] theorem places_ofCalls (lane : Lane) (calls : List InboxCall) :
    (ofCalls lane calls).places = lane.schedule (calls.map InboxCall.entry) := by
  suffices ∀ (calls : List InboxCall) (inbox : Inbox),
      (calls.foldl (record lane) inbox).places =
        (calls.map InboxCall.entry).foldl lane.record inbox.places from this calls _
  intro calls
  induction calls with
  | nil => exact fun _ => rfl
  | cons c calls ih =>
    intro inbox
    rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons]
    congr 1
    unfold record Lane.record
    split <;> rfl

/-- In a queue whose entries stand one behind the other, the slot an entry
    was given holds it and no other. -/
theorem actionAt_of_packed {lane : Lane} {inbox : Inbox} (h : lane.Packed inbox.places)
    (h_pos : ∀ p ∈ inbox.places, 0 < p.slots) :
    ∀ e ∈ inbox.queue, inbox.actionAt e.place.turn e.place.first = some e.action := by
  have h_pairs := lane.pairwise_of_packed h
  unfold actionAt places at *
  generalize inbox.queue = queue at *
  intro e he
  induction queue with
  | nil => cases he
  | cons q queue ih =>
    rw [List.map_cons, List.pairwise_cons] at h_pairs
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · have h_mem := List.mem_map_of_mem (f := QueuedEntry.place) he
      have h_before := h_pairs.1 _ h_mem
      have h_some := h_pos _ (List.mem_cons_of_mem _ h_mem)
      rw [List.find?_cons_of_neg]
      · exact ih h.2.2.2 (fun p hp => h_pos p (List.mem_cons_of_mem _ hp)) h_pairs.2 he
      · simp only [decide_eq_true_eq, not_and]
        intro h_turn h_first
        have := h_before h_turn.symm
        omega

/-! ## Whose account an entry acts for -/

/-- What holds of the book after it was asked for an account at most `n`
    times: its two maps are each other's inverse, and the numbers given out
    are the first after the reserved ones. -/
structure BookSound (n : Nat) (book : AddressBook) : Prop where
  /-- Address and account determine each other. -/
  consistent : book.Consistent
  /-- No more numbers were given than asked for. -/
  next : book.nextActorId.toNat ≤ 4 + n
  /-- Every number given is one of them. -/
  given : ∀ addr id, book.lookup addr = some id →
    4 ≤ id.toNat ∧ id.toNat < book.nextActorId.toNat
  /-- The reserved numbers are not given. -/
  reserved : 4 ≤ book.nextActorId.toNat

/-- The empty book. -/
theorem bookSound_empty : BookSound 0 AddressBook.empty where
  consistent := AddressBook.empty_consistent
  next := Nat.le_refl _
  given := fun addr id h => by
    rw [show AddressBook.empty.lookup addr = none from Std.TreeMap.getElem?_emptyc] at h
    cases h
  reserved := Nat.le_refl _

/-- Asking for an account keeps it while there are numbers left, gives the
    address its account, and takes nobody's away. -/
theorem BookSound.assign {n : Nat} {book : AddressBook} (h : BookSound n book)
    (h_room : 4 + n + 1 < 2 ^ 64) (addr : EthAddress) :
    BookSound (n + 1) (book.assign addr).1 ∧
      (book.assign addr).1.lookup addr = some (book.assign addr).2 ∧
      ∀ other id, book.lookup other = some id → (book.assign addr).1.lookup other = some id := by
  have h_next := h.next
  cases h_look : book.lookup addr with
  | some id =>
    rw [AddressBook.assign_eq_of_lookup_some _ _ id h_look]
    exact ⟨⟨h.consistent, by simp only; omega, h.given, h.reserved⟩, h_look, fun _ _ h => h⟩
  | none =>
    -- The next number is new, because every number given out is below it.
    have h_fresh : book.reverse[book.nextActorId]? = none := by
      cases h_rev : book.reverse[book.nextActorId]? with
      | none => rfl
      | some addr =>
        exact absurd (h.given addr _ ((h.consistent addr _).mpr h_rev)).2 (Nat.lt_irrefl _)
    have h_cons := AddressBook.assign_preserves_consistent _ h.consistent addr h_fresh
    have h_other := fun addr' (hne : addr ≠ addr') =>
      AddressBook.assign_other_address_untouched _ _ addr' hne h_look
    have h_self := (AddressBook.assign_fresh_actorId _ _ h_look).1
    have h_bump : (book.nextActorId + 1).toNat = book.nextActorId.toNat + 1 := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by show book.nextActorId.toNat + 1 < 2 ^ 64; omega)
    rw [AddressBook.assign_eq_of_lookup_none _ _ h_look] at h_cons h_other h_self ⊢
    have h_reserved := h.reserved
    refine ⟨⟨h_cons, by show (book.nextActorId + 1).toNat ≤ _; omega, fun other id h_id => ?_,
      by show 4 ≤ (book.nextActorId + 1).toNat; omega⟩, h_self, fun other id h_id => ?_⟩
    · show _ ∧ id.toNat < (book.nextActorId + 1).toNat
      by_cases h_addr : addr = other
      · subst h_addr
        obtain rfl : book.nextActorId = id := Option.some.inj (h_self.symm.trans h_id)
        omega
      · rw [h_other other h_addr] at h_id
        have := h.given other id h_id
        omega
    · rw [h_other other fun h_same => by rw [← h_same, h_look] at h_id; cases h_id]
      exact h_id

/-- What holds of the queue after some calls: its book is sound, and each
    entry acts for its caller. -/
private structure Sound (calls : List InboxCall) (inbox : Inbox) : Prop where
  book : BookSound calls.length inbox.book
  entries : ∀ e ∈ inbox.queue, ∃ c ∈ calls,
    e.action = ⟨c.action, e.action.signer, .queued⟩ ∧
      inbox.book.lookup c.caller = some e.action.signer

/-- A call keeps it, while there are numbers left. -/
private theorem sound_record {lane : Lane} {calls : List InboxCall} {inbox : Inbox}
    (h : Sound calls inbox) (c : InboxCall) (h_room : 4 + calls.length + 1 < 2 ^ 64) :
    Sound (calls ++ [c]) (record lane inbox c) := by
  have h_len : (calls ++ [c]).length = calls.length + 1 := by simp
  obtain ⟨h_book, h_self, h_kept⟩ := h.book.assign h_room c.caller
  unfold record
  split
  · refine ⟨h_len ▸ h_book, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨c, by simp, rfl, h_self⟩
    · obtain ⟨c', hc', h_eq, h_who⟩ := h.entries e he
      exact ⟨c', List.mem_append_left _ hc', h_eq, h_kept _ _ h_who⟩
  · have h_next := h.book.next
    refine ⟨⟨h.book.consistent, by omega, h.book.given, h.book.reserved⟩, fun e he => ?_⟩
    obtain ⟨c', hc', h'⟩ := h.entries e he
    exact ⟨c', List.mem_append_left _ hc', h'⟩

/-- **A queued action acts for its caller and nobody else.**  Every entry of
    the queue came from a call with that very action; it acts for the
    account the caller's address has, which is nobody else's; and that
    account is neither one of the four reserved nor a room's treasury, whose
    numbers begin at 2^63.

    `calls` is any history, so the account stays the caller's whatever is
    called later. -/
@[headline "DA" "A queued action acts for its caller alone"]
theorem queued_acts_only_as_caller (lane : Lane) (calls : List InboxCall)
    (h_room : 4 + calls.length < 2 ^ 63) :
    ∀ e ∈ (ofCalls lane calls).queue, ∃ c ∈ calls,
      e.action = ⟨c.action, e.action.signer, .queued⟩ ∧
      (∀ addr, (ofCalls lane calls).book.lookup addr = some e.action.signer ↔ addr = c.caller) ∧
      4 ≤ e.action.signer.toNat ∧ e.action.signer.toNat < 2 ^ 63 := by
  have h_sound : Sound calls (ofCalls lane calls) := by
    suffices ∀ (later earlier : List InboxCall) (inbox : Inbox), Sound earlier inbox →
        4 + (earlier ++ later).length < 2 ^ 63 →
        Sound (earlier ++ later) (later.foldl (record lane) inbox) from
      this calls [] ⟨AddressBook.empty, []⟩
        ⟨bookSound_empty, fun _ h => nomatch h⟩ h_room
    clear h_room
    intro later
    induction later with
    | nil => intro earlier inbox h _; simpa using h
    | cons c later ih =>
      intro earlier inbox h h_len
      have h_split : earlier ++ c :: later = (earlier ++ [c]) ++ later := by simp
      rw [h_split] at h_len ⊢
      refine ih _ _ (sound_record h c ?_) h_len
      simp only [List.length_append, List.length_cons, List.length_nil] at h_len
      omega
  intro e he
  obtain ⟨c, hc, h_eq, h_who⟩ := h_sound.entries e he
  have h_given := h_sound.book.given _ _ h_who
  have h_next := h_sound.book.next
  refine ⟨c, hc, h_eq, fun addr => ⟨fun h_addr => ?_, fun h_addr => h_addr ▸ h_who⟩,
    h_given.1, by omega⟩
  have h1 := (h_sound.book.consistent addr _).mp h_addr
  have h2 := (h_sound.book.consistent c.caller _).mp h_who
  exact Option.some.inj (h1.symm.trans h2)

end Inbox

end LegalKernel.Bridge
