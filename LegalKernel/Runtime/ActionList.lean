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
deposits, then the batches of signed actions that anybody relayed, each
filled up to a whole segment, then what the turn's holder posted.

* `order_from_l1`: once a turn has closed, no call changes its list.
* `entries_ignore_sequencers`: what the queue, the deposits and the relayed
  batches hold does not depend on any posting, draw or seat.
* `queued_runs`, `deposit_runs`, `relayed_included`: every entry the inbox
  took is in the list, at its place.
* `posted_by_holder`: a turn's posted slots are its holder's, posted once
  and in time, and its call to L1 fixes what a slot costs and pays.

A call the contract refuses because nobody settled for a month is not
among the calls of this model.
-/

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Bridge LegalKernel.Encoding

/-- The deposits' range: 96 slots, one for each. -/
def depositLane : Lane := ⟨96, 1, by decide⟩

/-- The relayed batches' range: the slots of one blob, which one batch may
    fill. -/
def relayLane : Lane := ⟨slotsPerBlob, slotsPerBlob, by decide⟩

/-- The L1 gas a relayed slot costs with nobody waiting.  To fill the range
    costs as much as to fill the queue's. -/
def relaySlotGas : Nat := 2000

/-- What the inbox takes for `slots` slots, in wei: an eighth more for every
    turn that a batch has to wait because of those before it. -/
def relayFee (slots baseFee waits : Nat) : Nat :=
  slots * relaySlotGas * baseFee * 9 ^ waits / 8 ^ waits

/-- What a caller asks the inbox for. -/
inductive L1Msg where
  /-- Queue an action, to run in turn `latest` or before. -/
  | queue (action : Action) (latest : Nat)
  /-- Record a deposit by `owner`. -/
  | deposit (owner : EthAddress) (resource : ResourceId)
      (userAmount poolAmount seedAmount : Amount)
  /-- Put users' signed actions in line, to run in turn `latest` or before. -/
  | relay (slots : List Stream) (latest : Nat)
  /-- Post the slots of a turn. -/
  | post (turn : Nat) (slots : List Stream)
  /-- Record the randomness of the next period, by showing the header of the
      block that has it. -/
  | draw
  /-- Change the list of seats. -/
  | seat (change : SeatCall)

/-- A call as L1 ran it. -/
structure L1Call where
  /-- Who called. -/
  caller : EthAddress
  /-- The block, counted from the opening of turn 0. -/
  block : Nat
  /-- The gas that the contract counts for it, if it records a batch. -/
  gas : Nat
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

/-- A relayed batch and its place. -/
structure RelayEntry where
  /-- Its turn, its first slot and the whole segments it takes. -/
  place : Placement
  /-- The slots, up to the last that an action fills. -/
  slots : List Stream
  /-- What a slot costs its signer and pays the relayer. -/
  rates : SlotRates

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
  /-- The hash that draws: of the randomness and the turn. -/
  pick : Nat → Nat → Nat
  /-- L1's randomness in each of its blocks, which the block's header shows. -/
  random : Nat → Nat
  /-- The turns that take no posting, because the ledger's oldest open
      period is too old. -/
  paused : Nat → Bool

/-- The inbox: all lists have the newest first. -/
structure L1Inbox where
  /-- The queue and the account numbers. -/
  queue : Inbox := ⟨AddressBook.empty, []⟩
  /-- The deposits. -/
  deposits : List DepositEntry := []
  /-- The relayed batches. -/
  relays : List RelayEntry := []
  /-- The postings. -/
  postings : List Posting := []
  /-- The randomness of the periods drawn for. -/
  draws : List (Nat × Nat) := []
  /-- The seats. -/
  seats : SeatList := {}

namespace L1Inbox

/-! ## What a call does -/

/-- The places the deposits have. -/
def depositPlaces (s : L1Inbox) : List Placement := s.deposits.map DepositEntry.place

/-- The places the relayed batches have. -/
def relayPlaces (s : L1Inbox) : List Placement := s.relays.map RelayEntry.place

/-- The deposits in the order of their ids. -/
def record (s : L1Inbox) : List L1Deposit := (s.deposits.map DepositEntry.deposit).reverse

/-- `used` slots, filled up to whole segments. -/
def wholeSegments (used : Nat) : Nat := (used + (Governance.segmentSlots - 1)) / Governance.segmentSlots * Governance.segmentSlots

/-- The slot after the queue's range. -/
def queueEnd (s : L1Inbox) (turn : Nat) : Nat := wholeSegments (usedIn turn s.queue.places)

/-- The slot after the deposits' range. -/
def depositsEnd (s : L1Inbox) (turn : Nat) : Nat :=
  s.queueEnd turn + wholeSegments (usedIn turn s.depositPlaces)

/-- The slot after the relayed batches, which take whole segments: the first
    a holder may fill. -/
def entriesEnd (s : L1Inbox) (turn : Nat) : Nat :=
  s.depositsEnd turn + usedIn turn s.relayPlaces

/-- What was posted in a turn. -/
def postedIn (s : L1Inbox) (turn : Nat) : Posting :=
  (s.postings.find? (·.turn = turn)).getD { turn }

/-- What a call's batch costs, by its gas and the fees of its block, and its caller's
    account, which is paid.  A caller without one gives its pay to account 0,
    the bridge's, which spends nothing. -/
def feesOf (s : L1Inbox) (c : L1Call) (relay? : Option Nat := none) : PostingFees :=
  ⟨(s.queue.book.lookup c.caller).getD bridgeActor, c.gas, c.baseFee, c.blobBaseFee, relay?⟩

/-- The posting a call makes. -/
def postingOf (s : L1Inbox) (c : L1Call) (turn : Nat) (slots : List Stream) : Posting :=
  { turn, slots, rates := (s.feesOf c).rates slots.length }

/-- What the schedule of relayed batches looks at. -/
def relayEntry (c : L1Call) (slots : List Stream) (latest : Nat) : InboxEntry :=
  ⟨c.block, wholeSegments slots.length, latest⟩

/-- The fees of the batch a call relays, with the one for its place. -/
def relayFees (s : L1Inbox) (c : L1Call) (slots : List Stream) (latest : Nat) : PostingFees :=
  let e := relayEntry c slots latest
  s.feesOf c (some (relayFee e.slots c.baseFee ((relayLane.place s.relayPlaces e).turn - e.due)))

/-- The batch a call relays. -/
def relayOf (s : L1Inbox) (c : L1Call) (slots : List Stream) (latest : Nat) : RelayEntry :=
  ⟨relayLane.place s.relayPlaces (relayEntry c slots latest), slots,
    (s.relayFees c slots latest).rates slots.length⟩

/-- Does the inbox take a relayed batch?  Its blob has to outlive a claim, so
    it takes none for a paused turn. -/
def takesRelay (R : InboxRules) (s : L1Inbox) (c : L1Call) (slots : List Stream)
    (latest : Nat) : Prop :=
  relayLane.accepts s.relayPlaces (relayEntry c slots latest) ∧
    R.paused (s.relayOf c slots latest).place.turn = false

instance (R : InboxRules) (s : L1Inbox) (c : L1Call) (slots : List Stream) (latest : Nat) :
    Decidable (s.takesRelay R c slots latest) := by unfold takesRelay; infer_instance

/-- Who may post in a turn: nobody, if its period was not drawn for. -/
def holderOf (R : InboxRules) (s : L1Inbox) (turn : Nat) : Option EthAddress :=
  (s.draws.lookup (turn / periodTurns)).bind fun random => s.seats.holder R.pick random turn

/-- Does the inbox take a posting? -/
def takesPosting (R : InboxRules) (s : L1Inbox) (c : L1Call) (turn : Nat)
    (slots : List Stream) : Prop :=
  turnOpens turn < c.block ∧ c.block < turnCloses turn ∧ R.paused turn = false ∧
    s.holderOf R turn = some c.caller ∧ (∀ p ∈ s.postings, p.turn ≠ turn) ∧
    slots ≠ [] ∧
    s.entriesEnd turn + slots.length ≤ Governance.slotsPerTurn

instance (R : InboxRules) (s : L1Inbox) (c : L1Call) (turn : Nat) (slots : List Stream) :
    Decidable (s.takesPosting R c turn slots) := by unfold takesPosting; infer_instance

/-- The block of a period whose randomness draws for the next one: an hour
    after the last turn before the period closed. -/
def drawBlock (period : Nat) : Nat := turnOpens (period * periodTurns) + 300

/-- Record the randomness of the period after the call's, once its block is
    there, if nobody has. -/
def drawn (R : InboxRules) (s : L1Inbox) (c : L1Call) : L1Inbox :=
  if drawBlock (periodAt c.block) < c.block ∧ s.draws.lookup (periodAt c.block + 1) = none then
    { s with draws := (periodAt c.block + 1, R.random (drawBlock (periodAt c.block))) :: s.draws }
  else s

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
      { s with queue := s.queue.record queueLane (queueCall c action latest) }
    else s
  | .deposit owner resource userAmount poolAmount seedAmount =>
    if c.caller = R.bridge ∧ depositLane.accepts s.depositPlaces (depositEntry c) then
      let (book, account) := s.queue.book.assign owner
      { s with
        queue := { s.queue with book }
        deposits := ⟨depositLane.place s.depositPlaces (depositEntry c),
          ⟨account, resource, userAmount, poolAmount, seedAmount⟩⟩ :: s.deposits }
    else s
  | .relay slots latest =>
    if s.takesRelay R c slots latest then
      { s with relays := s.relayOf c slots latest :: s.relays }
    else s
  | .post turn slots =>
    if s.takesPosting R c turn slots then
      { s with postings := s.postingOf c turn slots :: s.postings }
    else s
  | .draw => s.drawn R c
  | .seat change => { s with seats := s.seats.call c.caller (periodAt c.block) change }

/-- The inbox after `calls`, the oldest first. -/
def ofCalls (R : InboxRules) (calls : List L1Call) : L1Inbox := calls.foldl (step R) {}

/-! ## The list -/

/-- The deposit in a slot of the deposits' range, by its id. -/
def depositAt (turn slot : Nat) : List DepositEntry → Option DepositId
  | [] => none
  | d :: ds => if d.place.turn = turn ∧ d.place.first = slot then some ds.length
      else depositAt turn slot ds

/-- What a slot of the relayed batches' range does. -/
def relayedAt (turn slot : Nat) (relays : List RelayEntry) : ListEntry :=
  match relays.find? fun r =>
    r.place.turn = turn ∧ r.place.first ≤ slot ∧ slot < r.place.first + r.place.slots with
  | some r => .posted r.rates (blobRest r.slots (slot - r.place.first))
  | none => .posted {} []

/-- What a slot of a turn does.  A slot in which nothing starts does
    nothing. -/
def entryAt (s : L1Inbox) (turn slot : Nat) : ListEntry :=
  if slot < s.queueEnd turn then
    match s.queue.actionAt turn slot with
    | some st => .queued st.signer st.action
    | none => .posted {} []
  else if slot < s.depositsEnd turn then
    match depositAt turn (slot - s.queueEnd turn) s.deposits with
    | some id => .deposit id
    | none => .posted {} []
  else if slot < s.entriesEnd turn then
    relayedAt turn (slot - s.depositsEnd turn) s.relays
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
theorem drawn_fields (R : InboxRules) (s : L1Inbox) (c : L1Call) :
    (s.drawn R c).queue = s.queue ∧ (s.drawn R c).deposits = s.deposits ∧
      (s.drawn R c).relays = s.relays ∧ (s.drawn R c).postings = s.postings ∧
      (s.drawn R c).seats = s.seats := by
  unfold drawn; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The deposits' lane after a call. -/
theorem depositPlaces_step (R : InboxRules) (s : L1Inbox) (c : L1Call) :
    (step R s c).depositPlaces = s.depositPlaces ∨
      (step R s c).depositPlaces = depositLane.record s.depositPlaces (depositEntry c) := by
  unfold step
  split
  · split
    · exact .inl (by simp only [depositPlaces])
    · exact .inl rfl
  · split
    · next h =>
      refine .inr ?_
      simp only [depositPlaces, List.map_cons] at h ⊢
      rw [Lane.record, ite_eq_left h.2]
    · exact .inl rfl
  iterate 2
    · split
      · exact .inl (by simp only [depositPlaces])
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
      simp only [Inbox.record, ite_eq_left h, Lane.record]; rfl
    · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inl rfl
  iterate 2
    · split
      · exact .inl rfl
      · exact .inl rfl
  · exact .inl (by simp only [drawn_fields])
  · exact .inl rfl

/-- The relayed batches after a call. -/
theorem relays_step (R : InboxRules) (s : L1Inbox) (c : L1Call) :
    (step R s c).relays = s.relays ∨ ∃ slots latest, c.msg = .relay slots latest ∧
      s.takesRelay R c slots latest ∧
      (step R s c).relays = s.relayOf c slots latest :: s.relays := by
  unfold step
  split
  iterate 2
    · split
      · exact .inl rfl
      · exact .inl rfl
  · next slots latest h_msg =>
    split
    · next h => exact .inr ⟨slots, latest, h_msg, h, rfl⟩
    · exact .inl rfl
  · split
    · exact .inl rfl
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
  relayed : usedIn turn s'.relayPlaces = usedIn turn s.relayPlaces
  batches : ∀ slot, relayedAt turn slot s'.relays = relayedAt turn slot s.relays
  posted : s'.postedIn turn = s.postedIn turn

private theorem SameTurn.turnList {turn : Nat} {s s' : L1Inbox} (h : SameTurn turn s s') :
    s'.turnList turn = s.turnList turn := by
  have h_queue : s'.queueEnd turn = s.queueEnd turn := by simp only [queueEnd, h.queued]
  have h_deposits : s'.depositsEnd turn = s.depositsEnd turn := by
    simp only [depositsEnd, h_queue, h.deposited]
  have h_end : s'.entriesEnd turn = s.entriesEnd turn := by
    simp only [entriesEnd, h_deposits, h.relayed]
  simp only [L1Inbox.turnList, slotsOf, entryAt, h_queue, h_deposits, h_end, h.posted, h.actions,
    h.ids, h.batches]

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
  have same : SameTurn turn s s := ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
  unfold step
  split
  · next action latest _ =>
    split
    · next h_takes =>
      have h_late := late_place queueLane s.queue.places (queueCall c action latest).entry h
      have h_queue : (s.queue.record queueLane (queueCall c action latest)).queue =
          ⟨queueLane.place s.queue.places (queueCall c action latest).entry,
            ⟨action, (s.queue.book.assign c.caller).2, .queued⟩⟩ :: s.queue.queue := by
        unfold Inbox.record; rw [ite_eq_left h_takes]; rfl
      refine ⟨?_, fun slot => ?_, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
      · show usedIn turn (List.map _ (s.queue.record queueLane _).queue) = _
        rw [h_queue]
        show (if _ then _ else 0) + _ = _
        rw [ite_eq_right h_late, Nat.zero_add]; rfl
      · show Option.map _ ((s.queue.record queueLane _).queue.find? _) = _
        rw [h_queue, List.find?_cons_of_neg]
        · rfl
        · simpa using fun h => absurd h h_late
    · exact same
  · split
    · have h_late := late_place depositLane s.depositPlaces (depositEntry c) h
      refine ⟨rfl, fun _ => rfl, ?_, fun slot => ?_, rfl, fun _ => rfl, rfl⟩
      · show (if _ then _ else 0) + _ = _
        rw [ite_eq_right h_late, Nat.zero_add]; rfl
      · simp only [depositAt]
        rw [ite_eq_right fun h => h_late h.1]
    · exact same
  · next slots latest _ =>
    split
    · have h_late : (s.relayOf c slots latest).place.turn ≠ turn :=
        late_place relayLane s.relayPlaces (relayEntry c slots latest) h
      refine ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, ?_, fun slot => ?_, rfl⟩
      · show (if _ then _ else 0) + _ = _
        rw [ite_eq_right h_late, Nat.zero_add]; rfl
      · simp only [relayedAt]
        rw [List.find?_cons_of_neg (by simpa using fun h => absurd h h_late)]
    · exact same
  · next t slots _ =>
    split
    · next h_takes =>
      refine ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, ?_⟩
      have h_other : t ≠ turn := fun h_eq => by
        have := h_takes.2.1
        rw [h_eq] at this
        omega
      simp only [postedIn]
      rw [List.find?_cons_of_neg (by simp [postingOf, h_other])]
    · exact same
  · unfold drawn; split <;> exact ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
  · exact ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl⟩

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
  | .queue .. | .deposit .. | .relay .. => false

/-- **No sequencer has a say in the queue, the deposits or the relayed
    batches.**  Without any of their calls the inbox would hold the same
    entries, at the same places, under the same accounts and at the same
    prices. -/
@[headline "SQ" "No sequencer has a say in what the inbox takes"]
theorem entries_ignore_sequencers (R : InboxRules) (calls : List L1Call) :
    let quiet := calls.filter (!L1Call.ofSequencer ·)
    (ofCalls R calls).queue = (ofCalls R quiet).queue ∧
      (ofCalls R calls).deposits = (ofCalls R quiet).deposits ∧
      (ofCalls R calls).relays = (ofCalls R quiet).relays := by
  suffices ∀ (calls : List L1Call) (s t : L1Inbox),
      s.queue = t.queue ∧ s.deposits = t.deposits ∧ s.relays = t.relays →
      (calls.foldl (step R) s).queue =
        ((calls.filter (!L1Call.ofSequencer ·)).foldl (step R) t).queue ∧
      (calls.foldl (step R) s).deposits =
        ((calls.filter (!L1Call.ofSequencer ·)).foldl (step R) t).deposits ∧
      (calls.foldl (step R) s).relays =
        ((calls.filter (!L1Call.ofSequencer ·)).foldl (step R) t).relays from
    this calls {} {} ⟨rfl, rfl, rfl⟩
  intro calls
  induction calls with
  | nil => exact fun _ _ h => h
  | cons c calls ih =>
    intro s t ⟨h_queue, h_deposits, h_relays⟩
    rw [List.filter_cons]
    obtain ⟨caller, block, gas, baseFee, blobBaseFee, msg⟩ := c
    cases msg with
    | queue action latest =>
      refine ih _ _ ?_
      simp only [step, h_queue]
      split
      · simp only [h_deposits, h_relays, and_self]
      · exact ⟨h_queue, h_deposits, h_relays⟩
    | deposit owner resource userAmount poolAmount seedAmount =>
      refine ih _ _ ?_
      have h_places : s.depositPlaces = t.depositPlaces := by simp only [depositPlaces, h_deposits]
      simp only [step, h_queue, h_places, h_deposits]
      split
      · simp only [h_relays, and_self]
      · exact ⟨h_queue, h_deposits, h_relays⟩
    | relay slots latest =>
      refine ih _ _ ?_
      have h_batch : relayOf s = relayOf t := by
        funext c slots latest
        simp only [relayOf, relayFees, feesOf, relayPlaces, h_queue, h_relays]
      have h_places : s.relayPlaces = t.relayPlaces := by simp only [relayPlaces, h_relays]
      simp only [step, takesRelay, h_batch, h_places]
      split
      · simp only [h_queue, h_deposits, h_relays, and_self]
      · exact ⟨h_queue, h_deposits, h_relays⟩
    | post turn slots =>
      refine ih _ _ ?_
      simp only [step]
      split
      · simp only [h_queue, h_deposits, h_relays, and_self]
      · exact ⟨h_queue, h_deposits, h_relays⟩
    | draw => exact ih _ _ (by simp only [step, drawn_fields, h_queue, h_deposits, h_relays, and_self])
    | seat change => exact ih _ _ ⟨h_queue, h_deposits, h_relays⟩

/-! ## Every entry runs -/

/-- All three ranges are filled from the front, by entries of a slot or
    more, and a relayed batch has room for its slots. -/
private structure Laid (s : L1Inbox) : Prop where
  queue : queueLane.Packed s.queue.places
  queueSlots : ∀ p ∈ s.queue.places, 0 < p.slots
  deposits : depositLane.Packed s.depositPlaces
  depositSlots : ∀ p ∈ s.depositPlaces, 0 < p.slots
  relays : relayLane.Packed s.relayPlaces
  relaySlots : ∀ r ∈ s.relays, r.slots.length ≤ r.place.slots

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

private theorem le_wholeSegments (used : Nat) : used ≤ wholeSegments used := by
  unfold wholeSegments Governance.segmentSlots; omega

private theorem laid_ofCalls (R : InboxRules) (calls : List L1Call) : Laid (ofCalls R calls) := by
  refine ofCalls_induction ⟨trivial, by simp [Inbox.places], trivial, by simp [depositPlaces],
    trivial, by simp⟩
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
  have h_relays : relayLane.Packed (step R s c).relayPlaces ∧
      ∀ r ∈ (step R s c).relays, r.slots.length ≤ r.place.slots := by
    rcases relays_step R s c with h_eq | ⟨slots, latest, _, h_takes, h_eq⟩ <;>
      unfold relayPlaces <;> rw [h_eq]
    · exact ⟨h.relays, h.relaySlots⟩
    · constructor
      · have := relayLane.packed_record h.relays (relayEntry c slots latest)
        rwa [Lane.record, ite_eq_left h_takes.1] at this
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · show slots.length ≤ (relayLane.place _ _).slots
          rw [Lane.place_slots]
          exact le_wholeSegments _
        · exact h.relaySlots r hr
  exact ⟨h_queue.1, h_queue.2, h_deposits.1, h_deposits.2, h_relays.1, h_relays.2⟩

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
    rw [entryAt, ite_eq_left h_first, Inbox.actionAt_of_packed h.queue h.queueSlots e he]
  rw [← h_entry]
  exact mem_turnList (by unfold slotsOf entriesEnd depositsEnd; omega)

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
      rw [depositAt, ite_eq_right fun h_eq => ?_]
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
    rw [entryAt, ite_eq_right (by omega), ite_eq_left (by unfold depositsEnd; omega),
      Nat.add_sub_cancel_left, h_at]
  rw [← h_entry, Nat.add_assoc]
  exact mem_turnList (by unfold slotsOf entriesEnd depositsEnd; omega)

/-- The batch in a slot of its place is that batch. -/
private theorem relayedAt_place {rs : List RelayEntry}
    (h : relayLane.Packed (rs.map RelayEntry.place)) (r : RelayEntry) (h_r : r ∈ rs) (i : Nat)
    (h_i : i < r.place.slots) :
    relayedAt r.place.turn (r.place.first + i) rs = .posted r.rates (blobRest r.slots i) := by
  suffices rs.find? (fun q => decide (q.place.turn = r.place.turn ∧
      q.place.first ≤ r.place.first + i ∧ r.place.first + i < q.place.first + q.place.slots)) =
        some r by
    rw [relayedAt, this]
    simp only [Nat.add_sub_cancel_left]
  induction rs with
  | nil => cases h_r
  | cons q rs ih =>
    rcases List.mem_cons.mp h_r with rfl | h_r
    · rw [List.find?_cons_of_pos (by simpa using h_i)]
    · have h_before := (List.pairwise_cons.mp (relayLane.pairwise_of_packed h)).1 r.place
        (List.mem_map_of_mem h_r)
      rw [List.find?_cons_of_neg]
      · exact ih h.2.2.2 h_r
      · simp only [decide_eq_true_eq]
        rintro ⟨h_turn, h_le, _⟩
        have := h_before h_turn.symm
        omega

/-- The entries of a relayed batch, and where they end. -/
theorem relayed_entries (R : InboxRules) (calls : List L1Call) :
    let s := ofCalls R calls
    ∀ r ∈ s.relays,
      s.depositsEnd r.place.turn + r.place.first + r.slots.length ≤ s.entriesEnd r.place.turn ∧
      ∀ i < r.slots.length, s.entryAt r.place.turn
          (s.depositsEnd r.place.turn + r.place.first + i) =
        .posted r.rates (blobRest r.slots i) := by
  intro s r h_r
  have h : Laid s := laid_ofCalls R calls
  have h_room := h.relaySlots r h_r
  have h_end := relayLane.end_le_usedIn h.relays _ (List.mem_map_of_mem h_r)
  have h_all : s.depositsEnd r.place.turn + r.place.first + r.place.slots ≤
      s.entriesEnd r.place.turn := by unfold entriesEnd; omega
  refine ⟨by omega, fun i h_i => ?_⟩
  have : s.queueEnd r.place.turn ≤ s.depositsEnd r.place.turn := Nat.le_add_right _ _
  rw [entryAt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_assoc,
    Nat.add_sub_cancel_left, relayedAt_place h.relays r h_r i (by omega)]

/-- A relayed batch is the one a call put there. -/
theorem relayed_by_call (R : InboxRules) (calls : List L1Call) :
    ∀ r ∈ (ofCalls R calls).relays, ∃ before c after latest, calls = before ++ c :: after ∧
      c.msg = .relay r.slots latest ∧ (ofCalls R before).takesRelay R c r.slots latest ∧
      r = (ofCalls R before).relayOf c r.slots latest := by
  suffices ∀ (later before : List L1Call),
      (∀ r ∈ (ofCalls R before).relays, ∃ pre c post latest, before = pre ++ c :: post ∧
        c.msg = .relay r.slots latest ∧ (ofCalls R pre).takesRelay R c r.slots latest ∧
        r = (ofCalls R pre).relayOf c r.slots latest) →
      ∀ r ∈ (ofCalls R (before ++ later)).relays, ∃ pre c post latest,
        before ++ later = pre ++ c :: post ∧ c.msg = .relay r.slots latest ∧
        (ofCalls R pre).takesRelay R c r.slots latest ∧
        r = (ofCalls R pre).relayOf c r.slots latest from
    this calls [] fun _ h => nomatch h
  intro later
  induction later with
  | nil => intro before h; simpa using h
  | cons c later ih =>
    intro before h_calls
    rw [← List.singleton_append, ← List.append_assoc]
    refine ih _ ?_
    have h_step : ofCalls R (before ++ [c]) = step R (ofCalls R before) c := by
      simp [ofCalls, List.foldl_append]
    have h_old : ∀ r ∈ (ofCalls R before).relays, ∃ pre c' post latest,
        before ++ [c] = pre ++ c' :: post ∧ c'.msg = .relay r.slots latest ∧
        (ofCalls R pre).takesRelay R c' r.slots latest ∧
        r = (ofCalls R pre).relayOf c' r.slots latest := fun r hr =>
      let ⟨pre, c', post, latest, h_eq, h'⟩ := h_calls r hr
      ⟨pre, c', post ++ [c], latest, by simp [h_eq], h'⟩
    rw [h_step]
    rcases relays_step R (ofCalls R before) c with h_eq | ⟨slots, latest, h_msg, h_takes, h_eq⟩ <;>
      rw [h_eq]
    · exact h_old
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨before, c, [], latest, rfl, h_msg, h_takes, rfl⟩
      · exact h_old r hr

/-- **Every batch the inbox took is in the list of its turn**, slot by slot
    and at its own price, whoever has the turn and whether or not anything is
    posted in it.  So whoever has a signed action can have it run while every
    sequencer keeps it out. -/
@[headline "DA" "Every relayed batch runs, whoever has the turn"]
theorem relayed_included (R : InboxRules) (calls : List L1Call) :
    ∀ r ∈ (ofCalls R calls).relays, ∀ i < r.slots.length,
      (r.place.turn * Governance.slotsPerTurn + (ofCalls R calls).depositsEnd r.place.turn +
          r.place.first + i,
        .posted r.rates (blobRest r.slots i)) ∈ (ofCalls R calls).turnList r.place.turn := by
  intro r h_r i h_i
  obtain ⟨h_end, h_at⟩ := relayed_entries R calls r h_r
  rw [← h_at i h_i, Nat.add_assoc _ _ i, Nat.add_assoc, ← Nat.add_assoc (depositsEnd ..)]
  exact mem_turnList (by unfold slotsOf; omega)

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
    iterate 3
      · split
        · exact ⟨h_old, h_once⟩
        · exact ⟨h_old, h_once⟩
    · next turn slots h_msg =>
      split
      · next h_takes =>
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

/-- The lowest 8 bytes of what L1 drew for a period. -/
def drawOf (s : L1Inbox) (period : Nat) : Option UInt64 := (s.draws.lookup period).map UInt64.ofNat

/-- What the ledger runs of a turn: its list, without the ballots that name a
    false draw. -/
def runsIn (s : L1Inbox) (turn : Nat) : List (Nat × ListEntry) :=
  (s.turnList turn).map fun e => (e.1, e.2.drawn s.drawOf turn)

/-- What the ledger runs in its first `turns` turns. -/
def actionList (s : L1Inbox) (turns : Nat) : List (Nat × ListEntry) :=
  (List.range turns).flatMap s.runsIn

/-- **Nobody chooses a draw.**  What draws for a period is the randomness of
    one block of the period before, whoever shows that block, and whatever
    else is called when.  It is there an hour after the last turn before had
    closed, and recorded before the period begins. -/
@[headline "JL" "Nobody chooses the random number"]
theorem draw_from_fixed_block (R : InboxRules) (calls : List L1Call) {period random : Nat}
    (h : (period, random) ∈ (ofCalls R calls).draws) :
    ∃ before, period = before + 1 ∧ random = R.random (drawBlock before) ∧
      ∃ c ∈ calls, drawBlock before < c.block ∧ c.block < turnOpens (period * periodTurns) := by
  suffices ∀ (calls : List L1Call) (s : L1Inbox), ∀ d ∈ (calls.foldl (step R) s).draws,
      d ∈ s.draws ∨ ∃ c ∈ calls, d = (periodAt c.block + 1, R.random (drawBlock (periodAt c.block))) ∧
        drawBlock (periodAt c.block) < c.block from by
    obtain ⟨c, h_c, h_eq, h_block⟩ := (this calls {} _ h).resolve_left nofun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
    refine ⟨_, rfl, rfl, c, h_c, h_block, ?_⟩
    unfold periodAt turnOpens periodTurns turnBlocks
    omega
  intro calls
  induction calls with
  | nil => exact fun _ _ h => .inl h
  | cons c calls ih =>
    intro s d hd
    rcases ih _ d hd with h | ⟨c', h_c, h⟩
    · unfold step at h
      split at h <;> (try split at h) <;> try exact .inl h
      unfold drawn at h
      split at h
      · next h_new =>
        rcases List.mem_cons.mp h with rfl | h
        · exact .inr ⟨c, List.mem_cons_self, rfl, h_new.1⟩
        · exact .inl h
      · exact .inl h
    · exact .inr ⟨c', List.mem_cons_of_mem _ h_c, h⟩

/-- **A ballot the ledger runs names the randomness of the block** that draws
    for the period the ballot names. -/
@[api] theorem ballot_names_l1_draw (R : InboxRules) (calls : List L1Call) (turns : Nat)
    {position : Nat} {e : ListEntry} (h : (position, e) ∈ (ofCalls R calls).actionList turns)
    {record : List L1Deposit} {es : ExtendedState} {st : LedgerAction}
    (h_st : e.action? record es = some st) {period : Nat} {random : UInt64}
    (h_named : namedDraw? st.action = some (period, random)) :
    ∃ before, period = before + 1 ∧ random = UInt64.ofNat (R.random (drawBlock before)) := by
  obtain ⟨turn, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨_, _, h⟩ := List.mem_map.mp h
  obtain ⟨_, rfl⟩ := Prod.mk.inj h
  have h_true := ListEntry.trueDraw_of_drawn h_st
  simp only [trueDraw, h_named, Option.all_some, Bool.and_eq_true, decide_eq_true_eq, drawOf,
    Option.map_eq_some_iff] at h_true
  obtain ⟨_, x, h_x, rfl⟩ := h_true
  obtain ⟨before, after, h_draws, _⟩ := List.lookup_eq_some_iff.mp h_x
  obtain ⟨before', h_period, h_random, _⟩ :=
    draw_from_fixed_block R calls (period := period) (random := x) (by simp [h_draws])
  exact ⟨before', h_period, congrArg UInt64.ofNat h_random⟩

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
      rw [ite_eq_left h_takes]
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

/-- What was relayed is posted, as far as the ledger can tell. -/
private theorem relayedAt_posted (turn slot : Nat) (relays : List RelayEntry) :
    ∃ rates slots, relayedAt turn slot relays = .posted rates slots := by
  unfold relayedAt; split <;> exact ⟨_, _, rfl⟩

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
    · split at h
      · obtain ⟨_, _, h_posted⟩ := relayedAt_posted turn (slot - s.depositsEnd turn) s.relays
        rw [h_posted] at h
        cases h
      · cases h

/-- Of two deposits the later has the later place. -/
private theorem deposits_in_order {s : L1Inbox} (h : Laid s) {id id' : DepositId}
    {d d' : DepositEntry} (h_d : s.deposits.reverse[id]? = some d)
    (h_d' : s.deposits.reverse[id']? = some d') (h_lt : id < id') :
    d.place.turn < d'.place.turn ∨
      d.place.turn = d'.place.turn ∧ d.place.first < d'.place.first := by
  have h_packed : ∀ placed : List Placement, depositLane.Packed placed → (∀ p ∈ placed, 0 < p.slots) →
      placed.Pairwise fun newer older => older.turn < newer.turn ∨
        older.turn = newer.turn ∧ older.first < newer.first := by
    intro placed
    induction placed with
    | nil => exact fun _ _ => .nil
    | cons p ps ih =>
      intro h h_pos
      refine .cons (fun q hq => ?_) (ih h.2.2.2 fun q hq => h_pos q (List.mem_cons_of_mem _ hq))
      have h_turn := Nat.le_trans (depositLane.turn_le_lastTurn h.2.2.2 q hq) h.2.2.1
      have h_first := (List.pairwise_cons.mp (depositLane.pairwise_of_packed h)).1 q hq
      have := h_pos q (List.mem_cons_of_mem _ hq)
      omega
  have h_rev := List.pairwise_reverse.mpr
    (List.pairwise_map.mp (h_packed s.depositPlaces h.deposits h.depositSlots))
  obtain ⟨h_len, rfl⟩ := List.getElem?_eq_some_iff.mp h_d
  obtain ⟨h_len', rfl⟩ := List.getElem?_eq_some_iff.mp h_d'
  exact List.pairwise_iff_getElem.mp h_rev _ _ h_len h_len' h_lt

/-- A list that rises and leaves nothing out counts from zero. -/
private theorem eq_range_of_rising : ∀ (l : List Nat) (n : Nat), l.Pairwise (· < ·) →
    (∀ x ∈ l, n ≤ x) → (∀ x ∈ l, ∀ y, n ≤ y → y < x → y ∈ l) → l = List.range' n l.length
  | [], _, _, _, _ => rfl
  | x :: l, n, h, h_ge, h_all => by
    obtain ⟨h_x, h_l⟩ := List.pairwise_cons.mp h
    obtain rfl : n = x := by
      refine Nat.le_antisymm (h_ge x List.mem_cons_self) (Nat.le_of_not_lt fun h_lt => ?_)
      rcases List.mem_cons.mp (h_all x List.mem_cons_self n (Nat.le_refl _) h_lt) with h | h
      · omega
      · have := h_x n h; omega
    refine congrArg (n :: ·) (eq_range_of_rising l (n + 1) h_l h_x fun y h_y z h_z h_lt => ?_)
    refine (List.mem_cons.mp (h_all y (List.mem_cons_of_mem _ h_y) z (by omega) h_lt)).resolve_left ?_
    omega

/-- **What `deposit_always_applies` asks of the list holds of the inbox's**:
    it names the deposits in order, and leaves none out. -/
@[api] theorem actionList_deposits_in_order (R : InboxRules) (calls : List L1Call) (turns : Nat) :
    ∃ n, depositIds ((ofCalls R calls).actionList turns) = List.range n := by
  have h_laid := laid_ofCalls R calls
  have h_runs := deposit_runs R calls
  generalize ofCalls R calls = s at *
  have named {e : ListEntry} {id : DepositId} (h : e.depositId? = some id) : e = .deposit id := by
    cases e <;> cases h; rfl
  have h_drawn : depositIds (s.actionList turns) =
      depositIds ((List.range turns).flatMap s.turnList) := by
    unfold depositIds actionList
    simp only [List.filterMap_flatMap, runsIn, List.filterMap_map]
    congr 1; funext turn; congr 1; funext e
    exact ListEntry.depositId?_drawn ..
  have h_mem {id : DepositId} : id ∈ depositIds ((List.range turns).flatMap s.turnList) ↔
      ∃ turn < turns, ∃ slot < s.slotsOf turn, s.entryAt turn slot = .deposit id := by
    simp only [depositIds, List.mem_filterMap, List.mem_flatMap, List.mem_range, turnList,
      List.mem_map]
    constructor
    · rintro ⟨_, ⟨turn, h_turn, slot, h_slot, rfl⟩, h_id⟩
      exact ⟨turn, h_turn, slot, h_slot, named h_id⟩
    · rintro ⟨turn, h_turn, slot, h_slot, h_id⟩
      exact ⟨_, ⟨turn, h_turn, slot, h_slot, rfl⟩, by rw [h_id]; rfl⟩
  -- Of two entries the later names the later deposit.
  have h_later {t t' slot slot' : Nat} {id id' : DepositId}
      (h : (s.entryAt t slot).depositId? = some id)
      (h' : (s.entryAt t' slot').depositId? = some id')
      (h_lt : t < t' ∨ t = t' ∧ slot < slot') : id < id' := by
    obtain ⟨d, h_get, h_turn, h_slot⟩ := entryAt_deposit (named h)
    obtain ⟨d', h_get', h_turn', h_slot'⟩ := entryAt_deposit (named h')
    subst h_turn h_turn' h_slot h_slot'
    refine Nat.lt_of_not_le fun h_le => ?_
    rcases Nat.lt_or_eq_of_le h_le with h_lt' | rfl
    · rcases deposits_in_order h_laid h_get' h_get h_lt' with h₁ | ⟨h₁, h₂⟩
      · omega
      · rw [h₁] at h_lt; omega
    · cases h_get.symm.trans h_get'; omega
  rw [h_drawn]
  refine ⟨_, (eq_range_of_rising _ 0 ?_ (fun _ _ => Nat.zero_le _) fun id h_id id' _ h_lt => ?_).trans
    List.range_eq_range'.symm⟩
  · refine List.Pairwise.filterMap (R := fun a b : Nat × ListEntry =>
      ∀ id id', a.2.depositId? = some id → b.2.depositId? = some id' → id < id') _
      (fun a b h id h_a id' h_b => h id id' h_a h_b) ?_
    refine List.pairwise_flatMap.mpr ⟨fun turn _ => ?_, ?_⟩
    · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h_lt _ _ h h' =>
        h_later h h' (.inr ⟨rfl, h_lt⟩))
    · refine List.pairwise_lt_range.imp fun h_lt a h_a b h_b _ _ h h' => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h_a
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h_b
      exact h_later h h' (.inl h_lt)
  · obtain ⟨turn, h_turn, slot, _, h_at⟩ := h_mem.mp h_id
    obtain ⟨d, h_get, rfl, _⟩ := entryAt_deposit h_at
    obtain ⟨h_len, _⟩ := List.getElem?_eq_some_iff.mp h_get
    have h_len : id' < s.deposits.length := by
      rw [List.length_reverse] at h_len; exact Nat.lt_trans h_lt h_len
    obtain ⟨place, _, h_in⟩ := h_runs id' (by simpa [record] using h_len)
    obtain ⟨slot', h_slot', h_eq⟩ := List.mem_map.mp h_in
    have h_at' : s.entryAt place.turn slot' = .deposit id' := (Prod.mk.inj h_eq).2
    obtain ⟨d', h_get', h_turn', _⟩ := entryAt_deposit h_at'
    refine h_mem.mpr ⟨place.turn, ?_, slot', List.mem_range.mp h_slot', h_at'⟩
    have := deposits_in_order h_laid h_get' h_get h_lt
    omega

end L1Inbox

end LegalKernel.Runtime
