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

/-!
LegalKernel.Bridge.Seats: who may post a turn (Genesis Plan §15B,
`docs/planning/open_sequencing_design.md` §4,
`docs/planning/contract_changes_design.md` §1).

Anybody may take a seat for a bond.  Every period has a list of the seats
that can be drawn in it, and L1's randomness picks one of them for each turn.
A change to the list counts from the second period after, and the randomness
of a period is drawn in the one before it.  So nobody who knows it can still
change who is drawn (`holder_fixed`).  When a seat leaves, the last one of the
list takes its place, so a list never has an empty place
(`draw_has_no_empty_place`).

Bonds, and what proves that one is to be burned, are the contract's.
-/

namespace LegalKernel.Bridge

/-- Periods after a seat's last one until its bond is given back: a week.
    Whoever has a promise it broke has a day to show it. -/
def exitPeriods : Nat := 28

/-- A seat.  Its number is its own for good. -/
structure Seat where
  /-- Who has it. -/
  owner : EthAddress
  /-- The first period in which it cannot be drawn any more. -/
  leaves : Option Nat
  /-- Its bond is burned or given back. -/
  gone : Bool
  deriving Repr, DecidableEq

/-- The seats, and who can be drawn when. -/
structure SeatList where
  /-- Every seat there ever was, by its number. -/
  seats : List Seat := []
  /-- The seats in the draw of each period, by their numbers. -/
  drawn : Nat → List Nat := fun _ => []

/-- A change to the list. -/
inductive SeatCall where
  /-- Take a seat. -/
  | enter
  /-- Give up the seat with this number. -/
  | leave (id : Nat)
  /-- Its bond is burned. -/
  | slash (id : Nat)
  /-- Its bond is given back. -/
  | release (id : Nat)

/-- A draw without a seat, whose place the last one takes. -/
def dropSeat (draw : List Nat) (id : Nat) : List Nat :=
  if id ∈ draw then (draw.map fun x => if x = id then draw.getLastD id else x).dropLast else draw

/-- The list once `id` leaves it in period `now`, unless it has before. -/
def SeatList.leave (s : SeatList) (now id : Nat) : SeatList :=
  if (s.seats[id]?).any (·.leaves = none) then
    { seats := s.seats.modify id ({ · with leaves := some (now + 2) })
      drawn := fun period => if now + 2 ≤ period then dropSeat (s.drawn period) id else s.drawn period }
  else s

/-- The list once the bond of `id` is gone. -/
def SeatList.spend (s : SeatList) (id : Nat) : SeatList :=
  { s with seats := s.seats.modify id ({ · with gone := true }) }

/-- The list after a call in period `now`.  One that does not fit changes
    nothing. -/
def SeatList.call (s : SeatList) (caller : EthAddress) (now : Nat) : SeatCall → SeatList
  | .enter =>
    { seats := s.seats ++ [⟨caller, none, false⟩]
      drawn := fun period =>
        if now + 2 ≤ period then s.drawn period ++ [s.seats.length] else s.drawn period }
  | .leave id => if (s.seats[id]?).any (·.owner = caller) then s.leave now id else s
  | .slash id => (s.leave now id).spend id
  | .release id =>
    if (s.seats[id]?).any (·.leaves.any (· + exitPeriods ≤ now)) then s.spend id else s

/-- The list after calls with their callers and periods, the oldest first. -/
def SeatList.ofCalls (calls : List (EthAddress × Nat × SeatCall)) : SeatList :=
  calls.foldl (fun s c => s.call c.1 c.2.1 c.2.2) {}

/-- The seat that is drawn for a turn.  `pick random turn` is a hash. -/
def SeatList.drawnSeat (pick : Nat → Nat → Nat) (s : SeatList) (random turn : Nat) : Option Seat :=
  let draw := s.drawn (turn / periodTurns)
  (draw[pick random turn % draw.length]?).bind (s.seats[·]?)

/-- Who may post in a turn: the owner of the seat drawn, unless its bond is
    gone. -/
def SeatList.holder (pick : Nat → Nat → Nat) (s : SeatList) (random turn : Nat) :
    Option EthAddress :=
  (s.drawnSeat pick random turn).bind fun seat => if seat.gone then none else some seat.owner

/-! ## A list has no empty place -/

/-- What `dropSeat` does to a list without repeats: the seat is out, all
    others stay, and still none comes twice. -/
private theorem dropSeat_spec {draw : List Nat} (h : draw.Nodup) (id : Nat) :
    (dropSeat draw id).Nodup ∧ ∀ x, x ∈ dropSeat draw id ↔ x ∈ draw ∧ x ≠ id := by
  by_cases h_id : id ∈ draw
  case neg =>
    rw [dropSeat, ite_eq_right h_id]
    exact ⟨h, fun x => ⟨fun h_x => ⟨h_x, fun h_eq => h_id (h_eq ▸ h_x)⟩, And.left⟩⟩
  obtain ⟨init, last, rfl⟩ : ∃ init last, draw = init ++ [last] :=
    ⟨_, _, (List.dropLast_concat_getLast (List.ne_nil_of_mem h_id)).symm⟩
  obtain ⟨h_init, -, h_last⟩ := List.nodup_append.mp h
  have h_last : ∀ x ∈ init, x ≠ last := fun x h_x => h_last x h_x last (List.mem_singleton_self _)
  have h_eq : dropSeat (init ++ [last]) id = init.map fun x => if x = id then last else x := by
    rw [dropSeat, ite_eq_left h_id]; simp
  rw [h_eq]
  constructor
  · refine List.pairwise_map.mpr (h_init.imp_of_mem fun {a b} h_a h_b h_ab => ?_)
    have := h_last a h_a; have := h_last b h_b
    split <;> split <;> simp_all [eq_comm]
  · intro x
    simp only [List.mem_map, List.mem_append, List.mem_singleton] at h_id ⊢
    constructor
    · rintro ⟨y, h_y, rfl⟩
      split
      · next h_y' =>
        subst h_y'
        exact ⟨.inr rfl, fun h => h_last _ h_y h.symm⟩
      · next h_ne => exact ⟨.inl h_y, h_ne⟩
    · rintro ⟨h_x | rfl, h_ne⟩
      · exact ⟨x, h_x, by simp [h_ne]⟩
      · rcases h_id with h_id | rfl
        · exact ⟨id, h_id, by simp⟩
        · exact (h_ne rfl).elim

/-- A seat that is changed is still there, and the others are as they were. -/
private theorem getElem?_change {seats : List Seat} {id x : Nat} {f : Seat → Seat} {seat : Seat}
    (h : seats[x]? = some seat) :
    (seats.modify id f)[x]? = some (if id = x then f seat else seat) := by
  rw [List.getElem?_modify, h]; split <;> rfl

/-- What holds of the draw of `period` after every call, `due` as soon as no
    later call can change it. -/
private structure Sound (s : SeatList) (period : Nat) (due : Prop) : Prop where
  /-- No seat is in it twice. -/
  nodup : (s.drawn period).Nodup
  /-- Each in it is a seat that has not left. -/
  held : ∀ id ∈ s.drawn period, ∃ seat, s.seats[id]? = some seat ∧ seat.leaves.all (period < ·) = true
  /-- And each that has not left is in it. -/
  whole : due → ∀ id seat, s.seats[id]? = some seat → seat.leaves = none → id ∈ s.drawn period

private theorem Sound.leave {s : SeatList} {period now : Nat} {due : Prop} (h : Sound s period due)
    (h_due : due → now + 2 ≤ period) (id : Nat) : Sound (s.leave now id) period due := by
  unfold SeatList.leave
  split
  case isFalse => exact h
  next h_any =>
  obtain ⟨old, h_old, h_none⟩ := Option.any_eq_true _ _ |>.mp h_any
  obtain ⟨h_nodup, h_mem⟩ := dropSeat_spec h.nodup id
  constructor <;> dsimp only
  · split
    · exact h_nodup
    · exact h.nodup
  · intro x h_x
    split at h_x
    · obtain ⟨h_x, h_ne⟩ := (h_mem x).mp h_x
      obtain ⟨seat, h_seat, h_all⟩ := h.held x h_x
      exact ⟨_, getElem?_change h_seat, by rw [ite_eq_right (Ne.symm h_ne)]; exact h_all⟩
    · next h_late =>
      obtain ⟨seat, h_seat, h_all⟩ := h.held x h_x
      refine ⟨_, getElem?_change h_seat, ?_⟩
      split
      · exact decide_eq_true (by omega)
      · exact h_all
  · intro h_d x seat h_x h_stays
    rw [ite_eq_left (h_due h_d)]
    rw [List.getElem?_modify] at h_x
    obtain ⟨seat', h_seat', h_eq⟩ := Option.map_eq_some_iff.mp h_x
    split at h_eq
    · subst h_eq; cases h_stays
    · next h_ne =>
      subst h_eq
      exact (h_mem x).mpr ⟨h.whole h_d x _ h_seat' h_stays, Ne.symm h_ne⟩

private theorem Sound.spend {s : SeatList} {period : Nat} {due : Prop} (h : Sound s period due)
    (id : Nat) : Sound (s.spend id) period due := by
  refine ⟨h.nodup, fun x h_x => ?_, fun h_d x seat h_x h_stays => ?_⟩
  · obtain ⟨seat, h_seat, h_all⟩ := h.held x h_x
    exact ⟨_, getElem?_change h_seat, by split <;> exact h_all⟩
  · unfold SeatList.spend at h_x; rw [List.getElem?_modify] at h_x
    obtain ⟨seat', h_seat', h_eq⟩ := Option.map_eq_some_iff.mp h_x
    refine h.whole h_d x _ h_seat' ?_
    split at h_eq <;> subst h_eq <;> exact h_stays

private theorem Sound.call {s : SeatList} {period now : Nat} {due : Prop} (h : Sound s period due)
    (h_due : due → now + 2 ≤ period) (caller : EthAddress) (c : SeatCall) :
    Sound (s.call caller now c) period due := by
  cases c with
  | enter =>
    have h_lt : ∀ x ∈ s.drawn period, x < s.seats.length := fun x h_x =>
      let ⟨_, h_seat, _⟩ := h.held x h_x
      (List.getElem?_eq_some_iff.mp h_seat).1
    constructor <;> dsimp only [SeatList.call]
    · split
      · refine List.nodup_append.mpr ⟨h.nodup, by simp, fun x h_x y h_y => ?_⟩
        rw [List.mem_singleton.mp h_y]; exact Nat.ne_of_lt (h_lt x h_x)
      · exact h.nodup
    · intro x h_x
      have h_cases : x ∈ s.drawn period ∨ x = s.seats.length := by
        split at h_x
        · simpa using h_x
        · exact .inl h_x
      rcases h_cases with h_x | rfl
      · obtain ⟨seat, h_seat, h_all⟩ := h.held x h_x
        exact ⟨seat, by rw [List.getElem?_append_left (h_lt x h_x)]; exact h_seat, h_all⟩
      · exact ⟨_, List.getElem?_concat_length, rfl⟩
    · intro h_d x seat h_x h_stays
      rw [ite_eq_left (h_due h_d)]
      rcases Nat.lt_or_ge x s.seats.length with h_old | h_new
      · rw [List.getElem?_append_left h_old] at h_x
        exact List.mem_append_left _ (h.whole h_d x seat h_x h_stays)
      · have := (List.getElem?_eq_some_iff.mp h_x).1
        simp only [List.length_append, List.length_singleton] at this
        exact List.mem_append_right _ (List.mem_singleton.mpr (by omega))
  | leave id =>
    dsimp only [SeatList.call]; split
    · exact h.leave h_due id
    · exact h
  | slash id => exact (h.leave h_due id).spend id
  | release id =>
    dsimp only [SeatList.call]; split
    · exact h.spend id
    · exact h

/-- **A list has no empty place.**  Whatever was called: each place in the
    list of a period has a seat that has not left by then, none has two, and
    once no call can change the list any more, every seat that stays is in
    it. -/
@[headline "SQ" "A list of sequencers has no empty place"]
theorem draw_has_no_empty_place (calls : List (EthAddress × Nat × SeatCall)) (period : Nat) :
    let s := SeatList.ofCalls calls
    (s.drawn period).Nodup ∧
      (∀ id ∈ s.drawn period, ∃ seat, s.seats[id]? = some seat ∧
        seat.leaves.all (period < ·) = true) ∧
      ((∀ c ∈ calls, c.2.1 + 2 ≤ period) →
        ∀ id seat, s.seats[id]? = some seat → seat.leaves = none → id ∈ s.drawn period) := by
  suffices ∀ s, Sound s period (∀ c ∈ calls, c.2.1 + 2 ≤ period) →
      Sound (calls.foldl (fun s c => s.call c.1 c.2.1 c.2.2) s) period
        (∀ c ∈ calls, c.2.1 + 2 ≤ period) from
    let h := this {} ⟨.nil, by simp, by simp⟩
    ⟨h.nodup, h.held, h.whole⟩
  generalize h_due : (∀ c ∈ calls, c.2.1 + 2 ≤ period) = due
  replace h_due : due → ∀ c ∈ calls, c.2.1 + 2 ≤ period := h_due ▸ id
  induction calls with
  | nil => exact fun _ h => h
  | cons c calls ih =>
    exact fun s h => ih (fun d x h_x => h_due d x (List.mem_cons_of_mem _ h_x)) _
      (h.call (fun d => h_due d c List.mem_cons_self) c.1 c.2.2)

/-! ## Who is drawn is fixed before the draw -/

/-- What calls keep of the seats there are: whose they are, and that a bond
    that is gone stays so. -/
private def Keeps (s s' : SeatList) : Prop :=
  ∀ (id : Nat) (seat : Seat), s.seats[id]? = some seat → ∃ seat' : Seat, s'.seats[id]? = some seat' ∧
    seat'.owner = seat.owner ∧ (seat.gone = true → seat'.gone = true)

private theorem Keeps.trans {s s' s'' : SeatList} (h : Keeps s s') (h' : Keeps s' s'') :
    Keeps s s'' := fun id seat h_seat =>
  let ⟨seat', h_seat', h_owner, h_gone⟩ := h id seat h_seat
  let ⟨seat'', h_seat'', h_owner', h_gone'⟩ := h' id seat' h_seat'
  ⟨seat'', h_seat'', h_owner'.trans h_owner, h_gone' ∘ h_gone⟩

private theorem Keeps.refl (s : SeatList) : Keeps s s := fun _ seat h => ⟨seat, h, rfl, _root_.id⟩

private theorem leave_keeps (s : SeatList) (now id : Nat) : Keeps s (s.leave now id) := by
  unfold SeatList.leave
  split
  · exact fun x seat h => ⟨_, getElem?_change h, by split <;> rfl, by split <;> exact _root_.id⟩
  · exact .refl s

private theorem spend_keeps (s : SeatList) (id : Nat) : Keeps s (s.spend id) := fun x seat h =>
  ⟨_, getElem?_change h, by split <;> rfl, by split <;> simp⟩

private theorem call_keeps (s : SeatList) (caller : EthAddress) (now : Nat) (c : SeatCall) :
    Keeps s (s.call caller now c) := by
  cases c with
  | enter =>
    exact fun x seat h => ⟨seat, by
      show (s.seats ++ _)[x]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h, rfl, _root_.id⟩
  | leave id =>
    dsimp only [SeatList.call]; split
    · exact leave_keeps s now id
    · exact .refl s
  | slash id => exact (leave_keeps s now id).trans (spend_keeps _ id)
  | release id =>
    dsimp only [SeatList.call]; split
    · exact spend_keeps s id
    · exact .refl s

private theorem leave_drawn (s : SeatList) {now period : Nat} (h : period ≤ now + 1) (id : Nat) :
    (s.leave now id).drawn period = s.drawn period := by
  unfold SeatList.leave; split
  · exact ite_eq_right (by omega)
  · rfl

/-- A call changes no list of a period before the second one after it. -/
private theorem call_drawn (s : SeatList) (caller : EthAddress) {now period : Nat}
    (h : period ≤ now + 1) (c : SeatCall) :
    (s.call caller now c).drawn period = s.drawn period := by
  cases c with
  | enter => exact ite_eq_right (by omega)
  | leave id =>
    dsimp only [SeatList.call]; split
    · exact leave_drawn s h id
    · exact rfl
  | slash id => exact leave_drawn s h id
  | release id => dsimp only [SeatList.call]; split <;> rfl

/-- **Nobody who knows a period's randomness can change who has its
    turns.**  Whatever is called from the period before it on, in which the
    randomness is drawn: a turn keeps its holder, or loses it because the bond
    of that seat is gone. -/
@[headline "SQ" "Nobody who knows the draw can change it"]
theorem holder_fixed (pick : Nat → Nat → Nat) (random turn : Nat)
    (before after : List (EthAddress × Nat × SeatCall))
    (h : ∀ c ∈ after, turn / periodTurns ≤ c.2.1 + 1) :
    let now := (SeatList.ofCalls before).holder pick random turn
    let later := (SeatList.ofCalls (before ++ after)).holder pick random turn
    later = now ∨ later = none := by
  have h_held := (draw_has_no_empty_place before (turn / periodTurns)).2.1
  revert h_held
  simp only [SeatList.ofCalls, List.foldl_append]
  generalize before.foldl _ _ = s
  intro h_held
  have h_all : ∀ s, Keeps s (after.foldl (fun s c => s.call c.1 c.2.1 c.2.2) s) ∧
      (after.foldl (fun s c => s.call c.1 c.2.1 c.2.2) s).drawn (turn / periodTurns) =
        s.drawn (turn / periodTurns) := by
    induction after with
    | nil => exact fun s => ⟨.refl s, rfl⟩
    | cons c after ih =>
      intro s
      obtain ⟨h_keeps, h_drawn⟩ := ih (fun x h_x => h x (List.mem_cons_of_mem _ h_x))
        (s.call c.1 c.2.1 c.2.2)
      exact ⟨(call_keeps s c.1 c.2.1 c.2.2).trans h_keeps,
        h_drawn.trans (call_drawn s c.1 (h c List.mem_cons_self) c.2.2)⟩
  obtain ⟨h_keeps, h_drawn⟩ := h_all s
  simp only [SeatList.holder, SeatList.drawnSeat, h_drawn]
  generalize pick random turn % _ = place
  cases h_id : (s.drawn (turn / periodTurns))[place]? with
  | none => exact .inl rfl
  | some id =>
    obtain ⟨seat, h_seat, -⟩ := h_held id (List.mem_of_getElem? h_id)
    obtain ⟨seat', h_seat', h_owner, h_gone⟩ := h_keeps id seat h_seat
    simp only [Option.bind_some, h_seat, h_seat', h_owner]
    cases h_g' : seat'.gone
    · cases h_g : seat.gone
      · exact .inl rfl
      · rw [h_gone h_g] at h_g'; cases h_g'
    · exact .inr rfl

end LegalKernel.Bridge
