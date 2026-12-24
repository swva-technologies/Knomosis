-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.Inbox
import LegalKernel.Bridge.Seats
import LegalKernel.Runtime.L1Deposits
import LegalKernel.Runtime.SlotPrice

/-!
LegalKernel.Runtime.ActionList — the list of actions the ledger runs, from
the calls L1 took (remediation plan SQ.1,
`docs/planning/open_sequencing_design.md` §4, Genesis Plan §15B).

A turn has 3,272 slots.  First come the queue's entries, then the bridge's
deposits, each range filled up to a whole segment, then what the turn's
holder posted.

* `order_from_l1`: once a turn has closed, no call changes its list.
* `entries_ignore_sequencers`: what the queue and the deposits hold does
  not depend on any posting, draw or seat.
* `queued_runs`, `deposit_runs`: every entry the inbox took is in the list,
  at its place.
* `posted_by_holder`: a turn's posted slots are its holder's, posted once
  and in time, and its call to L1 fixes what a slot costs and pays.

A call the contract refuses because nobody settled for a month is not
among the calls of this model.
-/

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Bridge LegalKernel.Encoding

/-- The deposits' range: 96 slots, one for each. -/
def depositLane : Lane := ⟨96, 1, by decide⟩

/-- What a caller asks the inbox for. -/
inductive L1Msg where
  /-- Queue an action, to run in turn `latest` or before. -/
  | queue (action : Action) (latest : Nat)
  /-- Record a deposit by `owner`. -/
  | deposit (owner : EthAddress) (resource : ResourceId)
      (userAmount poolAmount seedAmount : Amount)
  /-- Post the slots of a turn. -/
  | post (turn : Nat) (slots : List Stream)
  /-- Record the randomness of the next period. -/
  | draw
  /-- Change the list of seats. -/
  | seat (change : SeatCall)

/-- A call as L1 ran it. -/
structure L1Call where
  /-- Who called. -/
  caller : EthAddress
  /-- The block, counted from the opening of turn 0. -/
  block : Nat
  /-- L1's randomness in that block. -/
  random : Nat
  /-- The base fee of that block, in wei. -/
  baseFee : Nat
  /-- Its blob base fee, in wei. -/
  blobBaseFee : Nat
  /-- What the caller asked for. -/
  msg : L1Msg

/-- A deposit and its place. -/
structure DepositEntry where
  /-- Its turn and slot. -/
  place : Placement
  /-- What the bridge took. -/
  deposit : L1Deposit

/-- What a holder posted. -/
structure Posting where
  /-- The turn. -/
  turn : Nat
  /-- The slots, up to the last that an action fills. -/
  slots : List Stream := []
  /-- What a slot costs its signer and pays the poster. -/
  rates : SlotRates := {}

/-- What a deployment fixes. -/
structure InboxRules where
  /-- The bridge contract. -/
  bridge : EthAddress
  /-- The hash that draws: of the randomness, the turn and the try. -/
  pick : Nat → Nat → Nat → Nat
  /-- The turns that take no posting, because the ledger's oldest open
      period is too old. -/
  paused : Nat → Bool

/-- The inbox: all lists have the newest first. -/
structure L1Inbox where
  /-- The queue and the account numbers. -/
  queue : Inbox := ⟨AddressBook.empty, []⟩
  /-- The deposits. -/
  deposits : List DepositEntry := []
  /-- The postings. -/
  postings : List Posting := []
  /-- The randomness of the periods drawn for. -/
  draws : List (Nat × Nat) := []
  /-- The seats. -/
  seats : List Seat := []

namespace L1Inbox

/-! ## What a call does -/

/-- The places the deposits have. -/
def depositPlaces (s : L1Inbox) : List Placement := s.deposits.map DepositEntry.place

/-- The deposits in the order of their ids. -/
def record (s : L1Inbox) : List L1Deposit := (s.deposits.map DepositEntry.deposit).reverse

/-- `used` slots, filled up to whole segments of eight. -/
def wholeSegments (used : Nat) : Nat := (used + 7) / 8 * 8

/-- The slot after the queue's range. -/
def queueEnd (s : L1Inbox) (turn : Nat) : Nat := wholeSegments (usedIn turn s.queue.places)

/-- The slot after the deposits' range: the first a holder may fill. -/
def entriesEnd (s : L1Inbox) (turn : Nat) : Nat :=
  s.queueEnd turn + wholeSegments (usedIn turn s.depositPlaces)

/-- What was posted in a turn. -/
def postedIn (s : L1Inbox) (turn : Nat) : Posting :=
  (s.postings.find? (·.turn = turn)).getD { turn }

/-- The posting a call makes: its cost at the fees of its block, and its
    caller's account, which is paid.  A caller without one gives its pay to
    account 0, the bridge's, which spends nothing. -/
def postingOf (s : L1Inbox) (c : L1Call) (turn : Nat) (slots : List Stream) : Posting :=
  let poster := (s.queue.book.lookup c.caller).getD bridgeActor
  { turn, slots, rates := PostingFees.rates ⟨poster, c.baseFee, c.blobBaseFee⟩ slots.length }

/-- Who may post in a turn: nobody, if its period was not drawn for. -/
def holderOf (R : InboxRules) (s : L1Inbox) (turn : Nat) : Option EthAddress :=
  (s.draws.lookup (turn / periodTurns)).bind fun random => holder R.pick s.seats random turn

/-- Does the inbox take a posting? -/
def takesPosting (R : InboxRules) (s : L1Inbox) (c : L1Call) (turn : Nat)
    (slots : List Stream) : Prop :=
  turnOpens turn < c.block ∧ c.block < turnCloses turn ∧ R.paused turn = false ∧
    s.holderOf R turn = some c.caller ∧ (∀ p ∈ s.postings, p.turn ≠ turn) ∧
    slots ≠ [] ∧
    s.entriesEnd turn + slots.length ≤ Governance.slotsPerTurn

instance (R : InboxRules) (s : L1Inbox) (c : L1Call) (turn : Nat) (slots : List Stream) :
    Decidable (s.takesPosting R c turn slots) := by unfold takesPosting; infer_instance

/-- Record the randomness of the period after the call's, if nobody has. -/
def drawn (s : L1Inbox) (c : L1Call) : L1Inbox :=
  if (s.draws.lookup (periodAt c.block + 1)).isSome then s
  else { s with draws := (periodAt c.block + 1, c.random) :: s.draws }

/-- The call to the queue that an address makes. -/
def queueCall (c : L1Call) (action : Action) (latest : Nat) : InboxCall :=
  ⟨c.caller, action, c.block, latest⟩

/-- What the deposits' schedule looks at.  The bridge accepts any turn. -/
def depositEntry (c : L1Call) : InboxEntry := ⟨c.block, 1, c.block / turnBlocks + horizonTurns⟩

/-- The inbox after a call.  One that it refuses changes nothing. -/
def step (R : InboxRules) (s : L1Inbox) (c : L1Call) : L1Inbox :=
  match c.msg with
  | .queue action latest =>
    if queueLane.accepts s.queue.places (queueCall c action latest).entry then
      { s with queue := s.queue.record queueLane (queueCall c action latest) }.drawn c
    else s
  | .deposit owner resource userAmount poolAmount seedAmount =>
    if c.caller = R.bridge ∧ depositLane.accepts s.depositPlaces (depositEntry c) then
      let (book, account) := s.queue.book.assign owner
      { s with
        queue := { s.queue with book }
        deposits := ⟨depositLane.place s.depositPlaces (depositEntry c),
          ⟨account, resource, userAmount, poolAmount, seedAmount⟩⟩ :: s.deposits }.drawn c
    else s
  | .post turn slots =>
    if s.takesPosting R c turn slots then
      { s with postings := s.postingOf c turn slots :: s.postings }.drawn c
    else s
  | .draw => s.drawn c
  | .seat change => { s with seats := changeSeats s.seats c.caller (periodAt c.block) change }

/-- The inbox after `calls`, the oldest first. -/
def ofCalls (R : InboxRules) (calls : List L1Call) : L1Inbox := calls.foldl (step R) {}

/-! ## The list -/

/-- The deposit in a slot of the deposits' range, by its id. -/
def depositAt (turn slot : Nat) : List DepositEntry → Option DepositId
  | [] => none
  | d :: ds => if d.place.turn = turn ∧ d.place.first = slot then some ds.length
      else depositAt turn slot ds

/-- What a slot of a turn does.  A slot in which nothing starts does
    nothing. -/
def entryAt (s : L1Inbox) (turn slot : Nat) : ListEntry :=
  if slot < s.queueEnd turn then
    match s.queue.actionAt turn slot with
    | some st => .queued st.signer st.action
    | none => .posted {} []
  else if slot < s.entriesEnd turn then
    match depositAt turn (slot - s.queueEnd turn) s.deposits with
    | some id => .deposit id
    | none => .posted {} []
  else
    let posting := s.postedIn turn
    .posted posting.rates (blobRest posting.slots (slot - s.entriesEnd turn))

/-- How many slots a turn has. -/
def slotsOf (s : L1Inbox) (turn : Nat) : Nat := s.entriesEnd turn + (s.postedIn turn).slots.length

/-- **What a turn runs**, each entry with its place in the ledger's list. -/
def turnList (s : L1Inbox) (turn : Nat) : List (Nat × ListEntry) :=
  (List.range (s.slotsOf turn)).map fun slot =>
    (turn * Governance.slotsPerTurn + slot, s.entryAt turn slot)

/-! ## Induction over the calls -/

/-- What every step keeps holds of the inbox after any calls. -/
theorem ofCalls_induction {R : InboxRules} {P : L1Inbox → Prop} (h_empty : P {})
    (h_step : ∀ s c, P s → P (step R s c)) (calls : List L1Call) : P (ofCalls R calls) := by
  unfold ofCalls
  generalize ({} : L1Inbox) = s at *
  induction calls generalizing s with
  | nil => exact h_empty
  | cons c calls ih => exact ih _ (h_step s c h_empty)

/-- A draw touches nothing but the draws. -/
theorem drawn_fields (s : L1Inbox) (c : L1Call) :
    (s.drawn c).queue = s.queue ∧ (s.drawn c).deposits = s.deposits ∧
      (s.drawn c).postings = s.postings ∧ (s.drawn c).seats = s.seats := by
  unfold drawn; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The deposits' lane after a call. -/
theorem depositPlaces_step (R : InboxRules) (s : L1Inbox) (c : L1Call) :
    (step R s c).depositPlaces = s.depositPlaces ∨
      (step R s c).depositPlaces = depositLane.record s.depositPlaces (depositEntry c) := by
  unfold step
  split
  · split
    · exact .inl (by simp only [depositPlaces, drawn_fields])
    · exact .inl rfl
  · split
    · next h =>
      refine .inr ?_
      simp only [depositPlaces, drawn_fields, List.map_cons] at h ⊢
      rw [Lane.record, if_pos h.2]
    · exact .inl rfl
  · split
    · exact .inl (by simp only [depositPlaces, drawn_fields])
    · exact .inl rfl
  · exact .inl (by simp only [depositPlaces, drawn_fields])
  · exact .inl rfl

/-- The queue's lane after a call. -/
theorem queuePlaces_step (R : InboxRules) (s : L1Inbox) (c : L1Call) :
    (step R s c).queue.places = s.queue.places ∨ ∃ action latest,
      c.msg = .queue action latest ∧ (step R s c).queue.places =
        queueLane.record s.queue.places (queueCall c action latest).entry := by
  unfold step
  split
  · next action latest h_msg =>
    split
    · next h =>
      refine .inr ⟨action, latest, h_msg, ?_⟩
      simp only [drawn_fields, Inbox.record, if_pos h, Lane.record]; rfl
    · exact .inl rfl
  · split
    · exact .inl (by simp only [drawn_fields]; rfl)
    · exact .inl rfl
  · split
    · exact .inl (by simp only [drawn_fields])
    · exact .inl rfl
  · exact .inl (by simp only [drawn_fields])
  · exact .inl rfl

/-! ## A closed turn is fixed -/

/-- Two inboxes in which a turn is the same. -/
private structure SameTurn (turn : Nat) (s s' : L1Inbox) : Prop where
  queued : usedIn turn s'.queue.places = usedIn turn s.queue.places
  actions : ∀ slot, s'.queue.actionAt turn slot = s.queue.actionAt turn slot
  deposited : usedIn turn s'.depositPlaces = usedIn turn s.depositPlaces
  ids : ∀ slot, depositAt turn slot s'.deposits = depositAt turn slot s.deposits
  posted : s'.postedIn turn = s.postedIn turn

private theorem SameTurn.turnList {turn : Nat} {s s' : L1Inbox} (h : SameTurn turn s s') :
    s'.turnList turn = s.turnList turn := by
  have h_queue : s'.queueEnd turn = s.queueEnd turn := by simp only [queueEnd, h.queued]
  have h_end : s'.entriesEnd turn = s.entriesEnd turn := by
    simp only [entriesEnd, h_queue, h.deposited]
  simp only [L1Inbox.turnList, slotsOf, entryAt, h_queue, h_end, h.posted, h.actions, h.ids]

/-- An entry recorded after a turn has closed runs in a later one. -/
private theorem late_place (lane : Lane) (placed : List Placement) (e : InboxEntry) {turn : Nat}
    (h : turnCloses turn ≤ e.block) : (lane.place placed e).turn ≠ turn := by
  have h_due := lane.due_le_place placed e
  have : turn < e.due := by
    unfold turnCloses turnOpens closingBlocks turnBlocks at h
    unfold InboxEntry.due delayBlocks turnBlocks
    omega
  omega

/-- A call after a turn has closed leaves it as it is. -/
private theorem sameTurn_step (R : InboxRules) (s : L1Inbox) (c : L1Call) {turn : Nat}
    (h : turnCloses turn ≤ c.block) : SameTurn turn s (step R s c) := by
  have same : SameTurn turn s s := ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
  have draws (t : L1Inbox) (h : SameTurn turn s t) : SameTurn turn s (t.drawn c) := by
    unfold drawn; split
    · exact h
    · exact ⟨h.queued, h.actions, h.deposited, h.ids, h.posted⟩
  unfold step
  split
  · next action latest _ =>
    split
    · next h_takes =>
      refine draws _ ?_
      have h_late := late_place queueLane s.queue.places (queueCall c action latest).entry h
      have h_queue : (s.queue.record queueLane (queueCall c action latest)).queue =
          ⟨queueLane.place s.queue.places (queueCall c action latest).entry,
            ⟨action, (s.queue.book.assign c.caller).2, .queued⟩⟩ :: s.queue.queue := by
        unfold Inbox.record; rw [if_pos h_takes]; rfl
      refine ⟨?_, fun slot => ?_, rfl, fun _ => rfl, rfl⟩
      · show usedIn turn (List.map _ (s.queue.record queueLane _).queue) = _
        rw [h_queue]
        show (if _ then _ else 0) + _ = _
        rw [if_neg h_late, Nat.zero_add]; rfl
      · show Option.map _ ((s.queue.record queueLane _).queue.find? _) = _
        rw [h_queue, List.find?_cons_of_neg]
        · rfl
        · simpa using fun h => absurd h h_late
    · exact same
  · split
    · refine draws _ ?_
      have h_late := late_place depositLane s.depositPlaces (depositEntry c) h
      refine ⟨rfl, fun _ => rfl, ?_, fun slot => ?_, rfl⟩
      · show (if _ then _ else 0) + _ = _
        rw [if_neg h_late, Nat.zero_add]; rfl
      · simp only [depositAt]
        rw [if_neg fun h => h_late h.1]
    · exact same
  · next t slots _ =>
    split
    · next h_takes =>
      refine draws _ ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, ?_⟩
      have h_other : t ≠ turn := fun h_eq => by
        have := h_takes.2.1
        rw [h_eq] at this
        omega
      simp only [postedIn]
      rw [List.find?_cons_of_neg (by simpa using h_other)]
    · exact same
  · exact draws _ same
  · exact ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, rfl⟩

/-- **Once a turn has closed, nothing changes its list.**  What the turn
    runs follows from the calls L1 took before, whoever makes whatever call
    later. -/
@[headline "SQ" "A closed turn is fixed"]
theorem order_from_l1 (R : InboxRules) (calls later : List L1Call) (turn : Nat)
    (h : ∀ c ∈ later, turnCloses turn ≤ c.block) :
    (ofCalls R (calls ++ later)).turnList turn = (ofCalls R calls).turnList turn := by
  rw [ofCalls, List.foldl_append, ← ofCalls]
  generalize ofCalls R calls = s
  induction later generalizing s with
  | nil => rfl
  | cons c later ih =>
    rw [List.foldl_cons, ih (fun c' h' => h c' (List.mem_cons_of_mem _ h'))]
    exact (sameTurn_step R s c (h c List.mem_cons_self)).turnList

/-! ## The entries do not depend on sequencers -/

/-- Is a call one of a sequencer's: a posting, a draw or a change of the
    seats? -/
def L1Call.ofSequencer (c : L1Call) : Bool :=
  match c.msg with
  | .post .. | .draw | .seat _ => true
  | .queue .. | .deposit .. => false

/-- **No sequencer has a say in the queue or the deposits.**  Without any
    of their calls the inbox would hold the same entries, at the same
    places and under the same accounts. -/
@[headline "SQ" "No sequencer has a say in the queue or the deposits"]
theorem entries_ignore_sequencers (R : InboxRules) (calls : List L1Call) :
    let quiet := calls.filter (!L1Call.ofSequencer ·)
    (ofCalls R calls).queue = (ofCalls R quiet).queue ∧
      (ofCalls R calls).deposits = (ofCalls R quiet).deposits := by
  suffices ∀ (calls : List L1Call) (s t : L1Inbox),
      s.queue = t.queue ∧ s.deposits = t.deposits →
      (calls.foldl (step R) s).queue =
        ((calls.filter (!L1Call.ofSequencer ·)).foldl (step R) t).queue ∧
      (calls.foldl (step R) s).deposits =
        ((calls.filter (!L1Call.ofSequencer ·)).foldl (step R) t).deposits from
    this calls {} {} ⟨rfl, rfl⟩
  intro calls
  induction calls with
  | nil => exact fun _ _ h => h
  | cons c calls ih =>
    intro s t ⟨h_queue, h_deposits⟩
    rw [List.filter_cons]
    obtain ⟨caller, block, random, baseFee, blobBaseFee, msg⟩ := c
    cases msg with
    | queue action latest =>
      refine ih _ _ ?_
      simp only [step, h_queue]
      split
      · simp only [drawn_fields, h_deposits, and_self]
      · exact ⟨h_queue, h_deposits⟩
    | deposit owner resource userAmount poolAmount seedAmount =>
      refine ih _ _ ?_
      have h_places : s.depositPlaces = t.depositPlaces := by simp only [depositPlaces, h_deposits]
      simp only [step, h_queue, h_places, h_deposits]
      split
      · simp only [drawn_fields, and_self]
      · exact ⟨h_queue, h_deposits⟩
    | post turn slots =>
      refine ih _ _ ?_
      simp only [step]
      split
      · simp only [drawn_fields, h_queue, h_deposits, and_self]
      · exact ⟨h_queue, h_deposits⟩
    | draw => exact ih _ _ (by simp only [step, drawn_fields, h_queue, h_deposits, and_self])
    | seat change => exact ih _ _ ⟨h_queue, h_deposits⟩

/-! ## Every entry runs -/

/-- Both ranges are filled from the front, by entries of a slot or more,
    and a number is given to each account that somebody asked for. -/
private structure Laid (s : L1Inbox) : Prop where
  queue : queueLane.Packed s.queue.places
  queueSlots : ∀ p ∈ s.queue.places, 0 < p.slots
  deposits : depositLane.Packed s.depositPlaces
  depositSlots : ∀ p ∈ s.depositPlaces, 0 < p.slots

/-- Recording keeps every entry at a slot or more. -/
private theorem slots_pos_record {lane : Lane} {placed : List Placement}
    (h : ∀ p ∈ placed, 0 < p.slots) (e : InboxEntry) : ∀ p ∈ lane.record placed e, 0 < p.slots := by
  unfold Lane.record
  split
  · next h_takes =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [Lane.place_slots]; exact h_takes.1
    · exact h p hp
  · exact h

private theorem laid_ofCalls (R : InboxRules) (calls : List L1Call) : Laid (ofCalls R calls) := by
  refine ofCalls_induction ⟨trivial, by simp [Inbox.places], trivial, by simp [depositPlaces]⟩
    (fun s c h => ?_) calls
  have h_queue : queueLane.Packed (step R s c).queue.places ∧
      ∀ p ∈ (step R s c).queue.places, 0 < p.slots := by
    rcases queuePlaces_step R s c with h_eq | ⟨_, _, _, h_eq⟩ <;> rw [h_eq]
    · exact ⟨h.queue, h.queueSlots⟩
    · exact ⟨queueLane.packed_record h.queue _, slots_pos_record h.queueSlots _⟩
  have h_deposits : depositLane.Packed (step R s c).depositPlaces ∧
      ∀ p ∈ (step R s c).depositPlaces, 0 < p.slots := by
    rcases depositPlaces_step R s c with h_eq | h_eq <;> rw [h_eq]
    · exact ⟨h.deposits, h.depositSlots⟩
    · exact ⟨depositLane.packed_record h.deposits _, slots_pos_record h.depositSlots _⟩
  exact ⟨h_queue.1, h_queue.2, h_deposits.1, h_deposits.2⟩

private theorem le_wholeSegments (used : Nat) : used ≤ wholeSegments used := by
  unfold wholeSegments; omega

/-- A slot of a turn is in its list. -/
private theorem mem_turnList {s : L1Inbox} {turn slot : Nat} (h : slot < s.slotsOf turn) :
    (turn * Governance.slotsPerTurn + slot, s.entryAt turn slot) ∈ s.turnList turn :=
  List.mem_map.mpr ⟨slot, List.mem_range.mpr h, rfl⟩

/-- **Every action the queue took runs**, in its turn and at its slots,
    under its caller's account, whoever has the turn and whether or not
    anything is posted in it. -/
@[headline "SQ" "Every queued action runs, whoever has the turn"]
theorem queued_runs (R : InboxRules) (calls : List L1Call) :
    ∀ e ∈ (ofCalls R calls).queue.queue,
      (e.place.turn * Governance.slotsPerTurn + e.place.first,
        .queued e.action.signer e.action.action) ∈
        (ofCalls R calls).turnList e.place.turn := by
  intro e he
  have h := laid_ofCalls R calls
  generalize ofCalls R calls = s at *
  have h_mem : e.place ∈ s.queue.places := List.mem_map_of_mem he
  have h_first : e.place.first < s.queueEnd e.place.turn := by
    have := queueLane.end_le_usedIn h.queue _ h_mem
    have := h.queueSlots _ h_mem
    have := le_wholeSegments (usedIn e.place.turn s.queue.places)
    unfold queueEnd
    omega
  have h_entry : s.entryAt e.place.turn e.place.first =
      .queued e.action.signer e.action.action := by
    rw [entryAt, if_pos h_first, Inbox.actionAt_of_packed h.queue h.queueSlots e he]
  rw [← h_entry]
  exact mem_turnList (by unfold slotsOf entriesEnd; omega)

/-- The deposit at an entry's place is that entry. -/
private theorem depositAt_place {ds : List DepositEntry}
    (h : depositLane.Packed (ds.map DepositEntry.place))
    (h_pos : ∀ p ∈ ds.map DepositEntry.place, 0 < p.slots) {id : Nat} (h_id : id < ds.length) :
    let d := ds[ds.length - 1 - id]
    depositAt d.place.turn d.place.first ds = some id := by
  induction ds with
  | nil => cases h_id
  | cons d ds ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h_id) with h_lt | rfl
    · have h_index : (d :: ds).length - 1 - id = (ds.length - 1 - id) + 1 := by
        simp only [List.length_cons]; omega
      simp only [h_index, List.getElem_cons_succ]
      have h_mem : ds[ds.length - 1 - id].place ∈ ds.map DepositEntry.place :=
        List.mem_map_of_mem (List.getElem_mem _)
      have h_before := (List.pairwise_cons.mp (depositLane.pairwise_of_packed h)).1 _ h_mem
      have h_some := h_pos _ (List.mem_cons_of_mem _ h_mem)
      rw [depositAt, if_neg fun h_eq => ?_]
      · exact ih h.2.2.2 (fun p hp => h_pos p (List.mem_cons_of_mem _ hp)) h_lt
      · have := h_before h_eq.1.symm
        omega
    · simp [depositAt]

/-- **Every deposit the bridge recorded runs**, in the turn and at the slot
    it was given, whoever has the turn. -/
@[headline "SQ" "Every deposit runs, whoever has the turn"]
theorem deposit_runs (R : InboxRules) (calls : List L1Call) (id : DepositId)
    (h_id : id < (ofCalls R calls).record.length) :
    ∃ place ∈ (ofCalls R calls).depositPlaces,
      (place.turn * Governance.slotsPerTurn + (ofCalls R calls).queueEnd place.turn + place.first,
        .deposit id) ∈ (ofCalls R calls).turnList place.turn := by
  have h := laid_ofCalls R calls
  generalize ofCalls R calls = s at *
  have h_lt : id < s.deposits.length := by simpa [record] using h_id
  have h_at := depositAt_place h.deposits h.depositSlots h_lt
  have h_index : s.deposits.length - 1 - id < s.deposits.length := by
    have : 0 < s.deposits.length := Nat.zero_lt_of_lt h_lt
    omega
  generalize h_d : s.deposits[s.deposits.length - 1 - id]'h_index = d at h_at
  have h_mem : d.place ∈ s.depositPlaces :=
    List.mem_map_of_mem (h_d ▸ List.getElem_mem _)
  refine ⟨d.place, h_mem, ?_⟩
  have h_first : d.place.first < wholeSegments (usedIn d.place.turn s.depositPlaces) := by
    have := depositLane.end_le_usedIn h.deposits _ h_mem
    have := h.depositSlots _ h_mem
    have := le_wholeSegments (usedIn d.place.turn s.depositPlaces)
    omega
  have h_entry : s.entryAt d.place.turn (s.queueEnd d.place.turn + d.place.first) =
      .deposit id := by
    rw [entryAt, if_neg (by omega), if_pos (by unfold entriesEnd; omega),
      Nat.add_sub_cancel_left, h_at]
  rw [← h_entry, Nat.add_assoc]
  exact mem_turnList (by unfold slotsOf entriesEnd; omega)

/-! ## Who posted -/

/-- **A turn holds what its holder posted, once and in time.**  Every
    posting came with a call of the turn's holder, after the turn opened and
    before it closed, and no turn has two.  That call fixes what a slot
    costs, and who is paid. -/
@[headline "SQ" "Only a turn's holder posts in it, once and in time"]
theorem posted_by_holder (R : InboxRules) (calls : List L1Call) :
    (∀ p ∈ (ofCalls R calls).postings, ∃ before c after, calls = before ++ c :: after ∧
      c.msg = .post p.turn p.slots ∧ p = (ofCalls R before).postingOf c p.turn p.slots ∧
      (ofCalls R before).holderOf R p.turn = some c.caller ∧
      turnOpens p.turn < c.block ∧ c.block < turnCloses p.turn) ∧
    ((ofCalls R calls).postings.map Posting.turn).Nodup := by
  suffices ∀ (later before : List L1Call),
      (∀ p ∈ (ofCalls R before).postings, ∃ pre c post, before = pre ++ c :: post ∧
        c.msg = .post p.turn p.slots ∧ p = (ofCalls R pre).postingOf c p.turn p.slots ∧
        (ofCalls R pre).holderOf R p.turn = some c.caller ∧
        turnOpens p.turn < c.block ∧ c.block < turnCloses p.turn) ∧
      ((ofCalls R before).postings.map Posting.turn).Nodup →
      (∀ p ∈ (ofCalls R (before ++ later)).postings, ∃ pre c post,
        before ++ later = pre ++ c :: post ∧ c.msg = .post p.turn p.slots ∧
        p = (ofCalls R pre).postingOf c p.turn p.slots ∧
        (ofCalls R pre).holderOf R p.turn = some c.caller ∧
        turnOpens p.turn < c.block ∧ c.block < turnCloses p.turn) ∧
      ((ofCalls R (before ++ later)).postings.map Posting.turn).Nodup from
    this calls [] ⟨fun _ h => (nomatch h), List.nodup_nil⟩
  intro later
  induction later with
  | nil => intro before h; simpa using h
  | cons c later ih =>
    intro before ⟨h_calls, h_once⟩
    rw [← List.singleton_append, ← List.append_assoc]
    refine ih _ ?_
    have h_step : ofCalls R (before ++ [c]) = step R (ofCalls R before) c := by
      simp [ofCalls, List.foldl_append]
    have h_old : ∀ p ∈ (ofCalls R before).postings, ∃ pre c' post,
        before ++ [c] = pre ++ c' :: post ∧ c'.msg = .post p.turn p.slots ∧
        p = (ofCalls R pre).postingOf c' p.turn p.slots ∧
        (ofCalls R pre).holderOf R p.turn = some c'.caller ∧
        turnOpens p.turn < c'.block ∧ c'.block < turnCloses p.turn := fun p hp =>
      let ⟨pre, c', post, h_eq, h'⟩ := h_calls p hp
      ⟨pre, c', post ++ [c], by simp [h_eq], h'⟩
    rw [h_step]
    unfold step
    split
    · split
      · simp only [drawn_fields]; exact ⟨h_old, h_once⟩
      · exact ⟨h_old, h_once⟩
    · split
      · simp only [drawn_fields]; exact ⟨h_old, h_once⟩
      · exact ⟨h_old, h_once⟩
    · next turn slots h_msg =>
      split
      · next h_takes =>
        simp only [drawn_fields]
        obtain ⟨h_opens, h_closes, _, h_holder, h_new, _⟩ := h_takes
        refine ⟨fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨before, c, [], rfl, h_msg, rfl, h_holder, h_opens, h_closes⟩
          · exact h_old p hp
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun h_mem => ?_, h_once⟩
          obtain ⟨p, hp, h_eq⟩ := List.mem_map.mp h_mem
          exact h_new p hp h_eq
      · exact ⟨h_old, h_once⟩
    · simp only [drawn_fields]; exact ⟨h_old, h_once⟩
    · exact ⟨h_old, h_once⟩

/-- The posting of a turn is the one made in it. -/
theorem postedIn_of_mem {s : L1Inbox} {p : Posting}
    (h_once : (s.postings.map Posting.turn).Nodup) (h : p ∈ s.postings) :
    s.postedIn p.turn = p := by
  unfold postedIn
  generalize s.postings = postings at h_once h
  induction postings with
  | nil => cases h
  | cons q postings ih =>
    rw [List.map_cons, List.nodup_cons] at h_once
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have h_ne : q.turn ≠ p.turn := fun h_eq =>
        h_once.1 (h_eq ▸ List.mem_map_of_mem h)
      rw [List.find?_cons_of_neg (by simpa using h_ne)]
      exact ih h_once.2 h

/-! ## The whole list -/

/-- What the ledger runs in its first `turns` turns. -/
def actionList (s : L1Inbox) (turns : Nat) : List (Nat × ListEntry) :=
  (List.range turns).flatMap s.turnList

/-- An entry of the list is what its slot does. -/
private theorem mem_actionList {s : L1Inbox} {turns idx : Nat} {e : ListEntry}
    (h : (idx, e) ∈ s.actionList turns) : ∃ turn slot, s.entryAt turn slot = e := by
  obtain ⟨turn, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨slot, _, h⟩ := List.mem_map.mp h
  exact ⟨turn, slot, congrArg Prod.snd h⟩

/-- Every entry of the queue acts for an account the inbox gave out. -/
private theorem queue_given (R : InboxRules) (calls : List L1Call)
    (h_room : 4 + calls.length < 2 ^ 64) :
    ∀ e ∈ (ofCalls R calls).queue.queue, 4 ≤ e.action.signer.toNat := by
  suffices ∀ (calls : List L1Call) (n : Nat) (s : L1Inbox), 4 + n + calls.length < 2 ^ 64 →
      Inbox.BookSound n s.queue.book → (∀ e ∈ s.queue.queue, 4 ≤ e.action.signer.toNat) →
      ∀ e ∈ (calls.foldl (step R) s).queue.queue, 4 ≤ e.action.signer.toNat from
    this calls 0 {} h_room Inbox.bookSound_empty (fun _ h => nomatch h)
  intro calls
  induction calls with
  | nil => exact fun _ _ _ _ h => h
  | cons c calls ih =>
    intro n s h_len h_book h_given
    rw [List.length_cons] at h_len
    have h_more : Inbox.BookSound (n + 1) s.queue.book :=
      ⟨h_book.consistent, by have := h_book.next; omega, h_book.given, h_book.reserved⟩
    have h_assign (addr : EthAddress) := h_book.assign (by omega) addr
    refine ih (n + 1) _ (by omega) ?_ ?_ <;> unfold step <;> split <;> try split
    all_goals try simp only [drawn_fields]
    all_goals first
      | exact h_more
      | exact h_given
      | exact (h_assign _).1
      | skip
    all_goals
      next h_takes =>
      unfold Inbox.record
      rw [if_pos h_takes]
      first
      | exact (h_assign _).1
      | intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ((h_assign c.caller).1.given _ _ (h_assign c.caller).2.1).1
        · exact h_given e he

/-- A deposit is found at its own place only. -/
private theorem depositAt_sound {turn slot : Nat} {ds : List DepositEntry} {id : DepositId}
    (h : depositAt turn slot ds = some id) :
    ∃ d, ds.reverse[id]? = some d ∧ d.place.turn = turn ∧ d.place.first = slot := by
  induction ds with
  | nil => cases h
  | cons d ds ih =>
    rw [List.reverse_cons]
    unfold depositAt at h
    split at h
    · next h_at =>
      cases h
      exact ⟨d, by rw [List.getElem?_append_right (by simp)]; simp, h_at⟩
    · obtain ⟨d', h_get, h_at⟩ := ih h
      obtain ⟨h_lt, _⟩ := List.getElem?_eq_some_iff.mp h_get
      exact ⟨d', by rw [List.getElem?_append_left h_lt, h_get], h_at⟩

/-- The slot that holds a deposit. -/
private theorem entryAt_deposit {s : L1Inbox} {turn slot : Nat} {id : DepositId}
    (h : s.entryAt turn slot = .deposit id) :
    ∃ d, s.deposits.reverse[id]? = some d ∧ d.place.turn = turn ∧
      s.queueEnd turn + d.place.first = slot := by
  unfold entryAt at h
  split at h
  · split at h <;> cases h
  · split at h
    · split at h
      · next h_slot _ _ h_at =>
        cases h
        obtain ⟨d, h_get, h_turn, h_first⟩ := depositAt_sound h_at
        exact ⟨d, h_get, h_turn, by omega⟩
      · cases h
    · cases h

/-- **What `deposit_always_applies` asks of the list holds of the inbox's**:
    a queued entry never acts for the bridge, and no deposit is in the list
    twice. -/
@[api] theorem actionList_from_inbox (R : InboxRules) (calls : List L1Call) (turns : Nat)
    (h_room : 4 + calls.length < 2 ^ 64) :
    QueuedByCallers ((ofCalls R calls).actionList turns) ∧
      (depositIds ((ofCalls R calls).actionList turns)).Nodup := by
  constructor
  · intro idx account action h h_bridge
    obtain ⟨turn, slot, h_at⟩ := mem_actionList h
    unfold entryAt at h_at
    split at h_at
    · split at h_at
      · next h_some =>
        cases h_at
        obtain ⟨e, h_e, rfl⟩ := Option.map_eq_some_iff.mp h_some
        have := queue_given R calls h_room e (List.mem_of_find?_eq_some h_e)
        rw [h_bridge] at this
        exact absurd this (by decide)
      · cases h_at
    · split at h_at
      · split at h_at <;> cases h_at
      · cases h_at
  · generalize ofCalls R calls = s
    -- Two entries of the list that name one deposit are in one slot.
    have h_same {t t' slot slot' : Nat} {id : DepositId}
        (h : (s.entryAt t slot).depositId? = some id)
        (h' : (s.entryAt t' slot').depositId? = some id) : t = t' ∧ slot = slot' := by
      have named {e : ListEntry} (h : e.depositId? = some id) : e = .deposit id := by
        cases e <;> cases h; rfl
      obtain ⟨d, h_get, h_turn, h_slot⟩ := entryAt_deposit (named h)
      obtain ⟨d', h_get', h_turn', h_slot'⟩ := entryAt_deposit (named h')
      cases h_get.symm.trans h_get'
      subst h_turn
      subst h_turn'
      exact ⟨rfl, h_slot.symm.trans h_slot'⟩
    unfold depositIds
    refine List.Pairwise.filterMap (R := fun a b : Nat × ListEntry =>
      ∀ id, a.2.depositId? = some id → b.2.depositId? ≠ some id) _
      (fun a b h id h_a id' h_b => by rintro rfl; exact h id h_a h_b) ?_
    refine List.pairwise_flatMap.mpr ⟨fun turn _ => ?_, ?_⟩
    · refine List.pairwise_map.mpr (List.nodup_range.imp fun h_ne id h h' => ?_)
      exact h_ne (h_same h h').2
    · refine List.nodup_range.imp fun h_ne a h_a b h_b id h h' => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h_a
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h_b
      exact h_ne (h_same h h').1

end L1Inbox

end LegalKernel.Runtime
