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
LegalKernel.Bridge.Seats — who may post in a turn (remediation plan SQ.1,
`docs/planning/open_sequencing_design.md` §2 and §3, Genesis Plan §15B).

Whoever locks a bond has a seat.  A turn belongs to the seat that L1's
randomness draws for it.  The randomness of a period is recorded in the
period before; entering and leaving take effect two periods later.  So
nobody who knows the randomness can still change who is drawn
(`holder_fixed`).

Bonds, and what proves that a seat is to be slashed, are the contract's.
-/

namespace LegalKernel.Bridge

/-- How often a draw tries to find a seat that is taken. -/
def drawTries : Nat := 32

/-- Periods after a seat's last one until its bond is given back and its
    place is free: a week.  Whoever has a promise it broke has a day to
    show it. -/
def exitPeriods : Nat := 28

/-- A place in the list of seats, with the last seat that had it. -/
structure Seat where
  /-- The first period in whose draw the place counts. -/
  listed : Nat
  /-- Who has the seat. -/
  owner : EthAddress
  /-- The first period it can be drawn for. -/
  enters : Nat
  /-- The first period it cannot be drawn for any more. -/
  leaves : Option Nat
  /-- Its bond is gone. -/
  slashed : Bool
  deriving Repr, DecidableEq

/-- Is the seat in the draw of `period`? -/
def Seat.holds (s : Seat) (period : Nat) : Bool :=
  decide (s.enters ≤ period) && s.leaves.all (decide <| period < ·)

/-- A change to the list, by the number of the place. -/
inductive SeatCall where
  /-- Take a place that is free, or a new one at the end. -/
  | enter (place : Nat)
  /-- Give up the seat. -/
  | leave (place : Nat)
  /-- The seat is slashed. -/
  | slash (place : Nat)

/-- The seat a caller gets in period `now`. -/
def Seat.new (owner : EthAddress) (listed now : Nat) : Seat := ⟨listed, owner, now + 2, none, false⟩

/-- The list after a call in period `now`.  A place is free once the bond
    of its last seat is.  A call that does not fit changes nothing. -/
def changeSeats (seats : List Seat) (caller : EthAddress) (now : Nat) : SeatCall → List Seat
  | .enter place =>
    match seats[place]? with
    | some s =>
      if s.leaves.any (· + exitPeriods ≤ now) then seats.set place (Seat.new caller s.listed now) else seats
    | none => if place = seats.length then seats ++ [Seat.new caller (now + 2) now] else seats
  | .leave place => seats.modify place fun s =>
      if s.owner = caller ∧ s.leaves = none then { s with leaves := some (now + 2) } else s
  | .slash place => seats.modify place fun s =>
      { s with slashed := true, leaves := some (s.leaves.getD (now + 2)) }

/-- The seat that is drawn for a turn.  `pick random turn i` is a hash, and
    the first of 32 tries that finds a seat decides. -/
def drawnSeat (pick : Nat → Nat → Nat → Nat) (seats : List Seat) (random turn : Nat) :
    Option Seat :=
  let count := seats.countP (·.listed ≤ turn / periodTurns)
  (List.range drawTries).findSome? fun i =>
    (seats[pick random turn i % count]?).filter (·.holds (turn / periodTurns))

/-- Who may post in a turn: the owner of the seat drawn, unless it has been
    slashed since. -/
def holder (pick : Nat → Nat → Nat → Nat) (seats : List Seat) (random turn : Nat) :
    Option EthAddress :=
  (drawnSeat pick seats random turn).bind fun s => if s.slashed then none else some s.owner

/-! ## Who is drawn is fixed before the draw -/

/-- What stays of a seat for the draw of `period`: whether it is in it,
    whose it is, and that it stays slashed. -/
private def Keeps (period : Nat) (s s' : Seat) : Prop :=
  s'.listed = s.listed ∧ s'.holds period = s.holds period ∧
    (s.holds period → s'.owner = s.owner ∧ (s.slashed → s'.slashed))

private theorem Keeps.refl (period : Nat) (s : Seat) : Keeps period s s :=
  ⟨rfl, rfl, fun _ => ⟨rfl, id⟩⟩

/-- A seat of period `now` is in no draw before two periods later. -/
private theorem new_holds {owner : EthAddress} {listed now period : Nat} (h : period < now + 2) :
    (Seat.new owner listed now).holds period = false := by
  change (decide (now + 2 ≤ period) && _) = false
  rw [decide_eq_false (by omega), Bool.false_and]

/-- A call in the period before `period`, in it, or in the one after it
    keeps every place, and adds none that counts. -/
private theorem changeSeats_keeps (seats : List Seat) (caller : EthAddress) {now period : Nat}
    (h_from : period ≤ now + 1) (h_to : now ≤ period + 1) (c : SeatCall) :
    ∃ kept more, changeSeats seats caller now c = kept ++ more ∧
      kept.length = seats.length ∧ (∀ s ∈ more, period < s.listed ∧ s.holds period = false) ∧
      ∀ i (h : i < seats.length) (h' : i < kept.length), Keeps period seats[i] kept[i] := by
  have same : ∃ kept more, seats = kept ++ more ∧ kept.length = seats.length ∧
      (∀ s ∈ more, period < s.listed ∧ s.holds period = false) ∧
      ∀ i (h : i < seats.length) (h' : i < kept.length), Keeps period seats[i] kept[i] :=
    ⟨seats, [], by simp, rfl, by simp, fun i _ _ => .refl _ _⟩
  cases c with
  | enter place =>
    simp only [changeSeats]
    split
    · next s h_s =>
      split
      · next h_free =>
        refine ⟨_, [], (List.append_nil _).symm, List.length_set, by simp, fun i h h' => ?_⟩
        rw [List.getElem_set]
        split
        · next h_i =>
          subst h_i
          obtain ⟨_, h_get⟩ := List.getElem?_eq_some_iff.mp h_s
          rw [h_get]
          -- The seat that had the place is in no draw from `period` on.
          have h_old : s.holds period = false := by
            cases h_l : s.leaves with
            | none => rw [h_l] at h_free; cases h_free
            | some l =>
              have h_lt : l + exitPeriods ≤ now := by simpa [h_l] using h_free
              simp [Seat.holds, h_l]; unfold exitPeriods at h_lt; omega
          exact ⟨rfl, by rw [new_holds (by omega), h_old], fun h => by rw [h_old] at h; cases h⟩
        · exact .refl _ _
      · exact same
    · split
      · refine ⟨seats, _, rfl, rfl, fun s h_s => ?_, fun i _ _ => .refl _ _⟩
        rw [List.mem_singleton.mp h_s]
        exact ⟨by show period < now + 2; omega, new_holds (by omega)⟩
      · exact same
  | leave place =>
    refine ⟨_, [], (List.append_nil _).symm, List.length_modify _ _ _, by simp, fun i h h' => ?_⟩
    simp only [changeSeats, List.getElem_modify]
    split
    · split
      · next h_c =>
        refine ⟨rfl, ?_, fun _ => ⟨rfl, id⟩⟩
        simp [Seat.holds, h_c.2]; omega
      · exact .refl _ _
    · exact .refl _ _
  | slash place =>
    refine ⟨_, [], (List.append_nil _).symm, List.length_modify _ _ _, by simp, fun i h h' => ?_⟩
    simp only [changeSeats, List.getElem_modify]
    split
    · refine ⟨rfl, ?_, fun _ => ⟨rfl, fun _ => rfl⟩⟩
      cases h_l : seats[i].leaves <;> simp [Seat.holds, h_l]
      omega
    · exact .refl _ _

/-- What stays of the seat drawn. -/
private def SameDraw : Option Seat → Option Seat → Prop
  | none, none => True
  | some s, some s' => s'.owner = s.owner ∧ (s.slashed → s'.slashed)
  | _, _ => False

/-- Such a call leaves the seat drawn for a turn of `period` as it is, or
    slashes it. -/
private theorem drawnSeat_changeSeats (pick : Nat → Nat → Nat → Nat) (seats : List Seat)
    (caller : EthAddress) (random turn : Nat) {now : Nat}
    (h_from : turn / periodTurns ≤ now + 1) (h_to : now ≤ turn / periodTurns + 1) (c : SeatCall) :
    SameDraw (drawnSeat pick seats random turn)
      (drawnSeat pick (changeSeats seats caller now c) random turn) := by
  obtain ⟨kept, more, h_eq, h_len, h_more, h_kept⟩ :=
    changeSeats_keeps seats caller h_from h_to c
  rw [h_eq]
  have h_count : (kept ++ more).countP (·.listed ≤ turn / periodTurns) =
      seats.countP (·.listed ≤ turn / periodTurns) := by
    have h_none : more.countP (·.listed ≤ turn / periodTurns) = 0 :=
      List.countP_eq_zero.mpr fun s hs => by simpa using (h_more s hs).1
    rw [List.countP_append, h_none, Nat.add_zero]
    have h_listed : kept.map (·.listed) = seats.map (·.listed) :=
      List.ext_getElem (by simpa using h_len) fun i h h' => by
        simp only [List.getElem_map]
        exact (h_kept i (by simpa using h') (by simpa using h)).1
    simpa [List.countP_map, Function.comp_def] using
      congrArg (List.countP (· ≤ turn / periodTurns)) h_listed
  unfold drawnSeat
  dsimp only
  rw [h_count]
  generalize h_n : seats.countP (·.listed ≤ turn / periodTurns) = count
  have h_n_le : count ≤ seats.length := h_n ▸ List.countP_le_length
  generalize List.range drawTries = tries
  induction tries with
  | nil => trivial
  | cons i tries ih =>
    simp only [List.findSome?_cons]
    generalize pick random turn i % count = place
    by_cases h_place : place < seats.length
    · have h_k := h_kept place h_place (h_len ▸ h_place)
      rw [List.getElem?_append_left (h_len ▸ h_place), List.getElem?_eq_getElem h_place,
        List.getElem?_eq_getElem (h_len ▸ h_place)]
      simp only [Option.filter_some, h_k.2.1]
      cases h_holds : seats[place].holds (turn / periodTurns) with
      | true => exact h_k.2.2 h_holds
      | false => exact ih
    · -- A new place is in no draw yet.
      rw [List.getElem?_eq_none (Nat.not_lt.mp h_place),
        List.getElem?_append_right (h_len ▸ Nat.not_lt.mp h_place)]
      cases h_new : more[place - kept.length]? with
      | none => exact ih
      | some s =>
        simp only [Option.filter_some, (h_more s (List.mem_of_getElem? h_new)).2]
        exact ih

/-- **Nobody who knows a period's randomness can change who has its
    turns.**  Whatever is done to the list from the period before it, in
    which the randomness is recorded, to the one after it, in which its last
    turn closes: a turn keeps its holder, or loses it because that seat was
    slashed. -/
@[headline "SQ" "Nobody who knows the draw can change it"]
theorem holder_fixed (pick : Nat → Nat → Nat → Nat) (random turn : Nat)
    (calls : List (EthAddress × Nat × SeatCall))
    (h : ∀ c ∈ calls, turn / periodTurns ≤ c.2.1 + 1 ∧ c.2.1 ≤ turn / periodTurns + 1)
    (seats : List Seat) :
    let after := calls.foldl (fun seats c => changeSeats seats c.1 c.2.1 c.2.2) seats
    holder pick after random turn = holder pick seats random turn ∨
      holder pick after random turn = none := by
  suffices ∀ seats, SameDraw (drawnSeat pick seats random turn)
      (drawnSeat pick (calls.foldl (fun seats c => changeSeats seats c.1 c.2.1 c.2.2) seats)
        random turn) by
    have := this seats
    dsimp only
    unfold holder
    revert this
    cases drawnSeat pick seats random turn <;>
      cases drawnSeat pick (calls.foldl _ seats) random turn <;> intro h
    · exact .inl rfl
    · cases h
    · cases h
    · next s s' =>
      obtain ⟨h_owner, h_slashed⟩ := h
      simp only [Option.bind_some]
      cases h_s' : s'.slashed
      · have h_s : s.slashed = false := by
          cases h_s : s.slashed
          · rfl
          · rw [h_slashed h_s] at h_s'; cases h_s'
        simp [h_s, h_owner]
      · exact .inr rfl
  induction calls with
  | nil =>
    intro seats
    show SameDraw _ (drawnSeat pick seats random turn)
    cases drawnSeat pick seats random turn
    · trivial
    · exact ⟨rfl, id⟩
  | cons c calls ih =>
    intro seats
    have h_c := h c List.mem_cons_self
    have h_one := drawnSeat_changeSeats pick seats c.1 random turn h_c.1 h_c.2 c.2.2
    have h_rest := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
      (changeSeats seats c.1 c.2.1 c.2.2)
    rw [List.foldl_cons]
    revert h_one h_rest
    cases drawnSeat pick seats random turn <;>
      cases drawnSeat pick (changeSeats seats c.1 c.2.1 c.2.2) random turn <;>
      cases drawnSeat pick (calls.foldl _ (changeSeats seats c.1 c.2.1 c.2.2)) random turn <;>
      intro h_one h_rest <;>
      first
      | exact trivial
      | exact h_one.elim
      | exact h_rest.elim
      | exact ⟨h_rest.1.trans h_one.1, fun h_s => h_rest.2 (h_one.2 h_s)⟩

end LegalKernel.Bridge
