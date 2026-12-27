-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Governance.Action
import LegalKernel.Meta.Attributes

/-!
LegalKernel.Bridge.InboxSchedule — which turn and which slots an entry of
the L1 inbox gets (remediation plan DA.6a, Genesis Plan §15B).

Queue entries, deposits and relayed batches each have a range of their own
in every turn, a `Lane`.  An entry is placed when L1 records it, and its
place never changes after that: in the first turn that opens at least
`delayBlocks` later, or in the first after it whose range has room for the
entry whole, and never before the entry in front of it.

Everything here is a function of what L1 recorded.  No sequencer appears in
it, so `forced_included` holds whoever has the turns and whatever they post.
-/

namespace LegalKernel.Bridge

/-! ## Turns and lanes -/

/-- L1 blocks from the opening of one turn to the opening of the next. -/
def turnBlocks : Nat := 30

/-- Turns in a period. -/
def periodTurns : Nat := 60

/-- The oldest draw a ballot may name, in periods before its own.  No case is
    open for as long (`Runtime.ballot_draw_recent`), and L1 keeps the draws
    for as long after the last dispute about a turn. -/
def drawPeriods : Nat := 32

/-- A turn closes this long after the next one opens. -/
def closingBlocks : Nat := 25

/-- The block that opens a turn. -/
def turnOpens (turn : Nat) : Nat := turn * turnBlocks

/-- The first block that is too late for a turn. -/
def turnCloses (turn : Nat) : Nat := turnOpens (turn + 1) + closingBlocks

/-- The period a block is in. -/
def periodAt (block : Nat) : Nat := block / (periodTurns * turnBlocks)

/-- L1 blocks an entry waits, at the least, for its turn to open. -/
def delayBlocks : Nat := 64

/-- How many turns ahead an entry can be placed.  Past it the entry is
    refused, or its data would be old before it runs. -/
def horizonTurns : Nat := 60

/-- One range of every turn. -/
structure Lane where
  /-- Its slots. -/
  capacity : Nat
  /-- The slots of the largest entry it takes. -/
  largest : Nat
  /-- Any entry it takes fits an empty turn. -/
  largest_le : largest ≤ capacity

/-- An entry as L1 records it. -/
structure InboxEntry where
  /-- The block that recorded it, counted from the opening of turn 0. -/
  block : Nat
  /-- The slots it needs. -/
  slots : Nat
  /-- The last turn its sender accepts. -/
  latest : Nat
  deriving Repr, DecidableEq

/-- The turn an entry could have if nobody were waiting: the first that
    opens `delayBlocks` after it, or later. -/
def InboxEntry.due (e : InboxEntry) : Nat := (e.block + delayBlocks + (turnBlocks - 1)) / turnBlocks

/-- The place of an entry in its range. -/
structure Placement where
  /-- The turn. -/
  turn : Nat
  /-- Its first slot, counted from the start of the range. -/
  first : Nat
  /-- How many it has. -/
  slots : Nat
  deriving Repr, DecidableEq

/-- The slots of `turn` that are taken.  The newest placement is the head
    of the list. -/
def usedIn (turn : Nat) : List Placement → Nat
  | [] => 0
  | p :: ps => (if p.turn = turn then p.slots else 0) + usedIn turn ps

/-- The slots taken in `turn` and after it: what an entry due in `turn`
    has in front of it. -/
def backlog (turn : Nat) : List Placement → Nat
  | [] => 0
  | p :: ps => (if turn ≤ p.turn then p.slots else 0) + backlog turn ps

/-- The last turn that has an entry. -/
def lastTurn : List Placement → Nat
  | [] => 0
  | p :: _ => p.turn

/-! ## Placing an entry -/

namespace Lane

variable (lane : Lane)

/-- The place `e` gets behind the entries of `placed`. -/
def place (placed : List Placement) (e : InboxEntry) : Placement :=
  let last := lastTurn placed
  if last < e.due then ⟨e.due, 0, e.slots⟩
  else if usedIn last placed + e.slots ≤ lane.capacity then ⟨last, usedIn last placed, e.slots⟩
  else ⟨last + 1, 0, e.slots⟩

/-- Whether L1 records `e`: it has a size the lane takes, and its place is
    neither too late for its sender nor past the horizon. -/
def accepts (placed : List Placement) (e : InboxEntry) : Prop :=
  0 < e.slots ∧ e.slots ≤ lane.largest ∧ (lane.place placed e).turn ≤ e.latest ∧
    (lane.place placed e).turn ≤ e.block / turnBlocks + horizonTurns

instance (placed : List Placement) (e : InboxEntry) : Decidable (lane.accepts placed e) := by
  unfold accepts; infer_instance

/-- The lane after `e`, which changes nothing if it is refused. -/
def record (placed : List Placement) (e : InboxEntry) : List Placement :=
  if lane.accepts placed e then lane.place placed e :: placed else placed

/-- The lane after the entries of `es`, the oldest first. -/
def schedule (es : List InboxEntry) : List Placement := es.foldl lane.record []

/-- An entry gets the slots it asked for. -/
theorem place_slots (placed : List Placement) (e : InboxEntry) :
    (lane.place placed e).slots = e.slots := by
  unfold place; dsimp only; repeat' split
  all_goals rfl

/-- No entry runs before it is due. -/
theorem due_le_place (placed : List Placement) (e : InboxEntry) :
    e.due ≤ (lane.place placed e).turn := by
  unfold place; dsimp only; repeat' split
  all_goals dsimp only
  all_goals omega

/-! ## Every place is where the one before it ended -/

/-- Each placement begins where its turn was full to, and ends inside the
    range; none has an earlier turn than the one before it. -/
def Packed : List Placement → Prop
  | [] => True
  | p :: ps => p.first = usedIn p.turn ps ∧ p.first + p.slots ≤ lane.capacity ∧
      lastTurn ps ≤ p.turn ∧ Packed ps

/-- Nothing is placed after the last turn. -/
theorem turn_le_lastTurn {placed : List Placement} (h : lane.Packed placed) :
    ∀ p ∈ placed, p.turn ≤ lastTurn placed := by
  induction placed with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨_, _, h_last, h_ps⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih h_ps p hp) h_last

/-- A turn nothing was placed in is empty. -/
theorem usedIn_eq_zero {turn : Nat} {placed : List Placement}
    (h : ∀ p ∈ placed, p.turn ≠ turn) : usedIn turn placed = 0 := by
  induction placed with
  | nil => rfl
  | cons p ps ih =>
    simp only [usedIn, ite_eq_right (h p (List.mem_cons_self ..)), Nat.zero_add]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A turn after the last is empty. -/
theorem usedIn_after_last {placed : List Placement} (h : lane.Packed placed) {turn : Nat}
    (hlt : lastTurn placed < turn) : usedIn turn placed = 0 :=
  usedIn_eq_zero fun p hp => Nat.ne_of_lt (Nat.lt_of_le_of_lt (lane.turn_le_lastTurn h p hp) hlt)

/-- Recording an entry keeps the lane packed. -/
theorem packed_record {placed : List Placement} (h : lane.Packed placed) (e : InboxEntry) :
    lane.Packed (lane.record placed e) := by
  unfold record
  split
  case isFalse => exact h
  case isTrue ha =>
    have h_fits : e.slots ≤ lane.capacity := Nat.le_trans ha.2.1 lane.largest_le
    unfold place
    dsimp only
    split
    case isTrue hlt =>
      exact ⟨(lane.usedIn_after_last h hlt).symm, by simpa using h_fits, Nat.le_of_lt hlt, h⟩
    case isFalse =>
      split
      case isTrue hroom => exact ⟨rfl, hroom, Nat.le_refl _, h⟩
      case isFalse =>
        exact ⟨(lane.usedIn_after_last h (Nat.lt_succ_self _)).symm, by simpa using h_fits,
          Nat.le_succ _, h⟩

/-- Folding `record` over a lane keeps what each step keeps. -/
theorem foldl_record_induction {P : List Placement → Prop}
    (step : ∀ placed e, P placed → P (lane.record placed e)) (es : List InboxEntry) :
    ∀ placed, P placed → P (es.foldl lane.record placed) := by
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun placed h => ih _ (step placed e h)

/-- A schedule is packed. -/
theorem packed_schedule (es : List InboxEntry) : lane.Packed (lane.schedule es) :=
  lane.foldl_record_induction (P := lane.Packed) (fun _ e h => lane.packed_record h e) es [] trivial

/-- No turn holds more than the range has. -/
theorem usedIn_le_capacity {placed : List Placement} (h : lane.Packed placed) (turn : Nat) :
    usedIn turn placed ≤ lane.capacity := by
  induction placed with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨h_first, h_end, _, h_ps⟩ := h
    simp only [usedIn]
    split
    · next h_turn => subst h_turn; omega
    · simpa using ih h_ps

/-- A slot is taken exactly when some placement has it. -/
theorem lt_usedIn_iff {placed : List Placement} (h : lane.Packed placed) (turn slot : Nat) :
    slot < usedIn turn placed ↔
      ∃ p ∈ placed, p.turn = turn ∧ p.first ≤ slot ∧ slot < p.first + p.slots := by
  induction placed with
  | nil => simp [usedIn]
  | cons p ps ih =>
    obtain ⟨h_first, _, _, h_ps⟩ := h
    simp only [List.mem_cons, exists_eq_or_imp, ← ih h_ps, usedIn]
    split
    · next h_turn => subst h_turn; omega
    · next h_turn => simp [h_turn]

/-- No placement ends past its turn's count. -/
theorem end_le_usedIn {placed : List Placement} (h : lane.Packed placed) :
    ∀ p ∈ placed, p.first + p.slots ≤ usedIn p.turn placed := by
  induction placed with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨h_first, _, _, h_ps⟩ := h
    intro p hp
    simp only [usedIn]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [ite_eq_left rfl]; omega
    · exact Nat.le_trans (ih h_ps p hp) (Nat.le_add_left _ _)

/-- An older placement of the same turn ends before a newer one begins. -/
theorem pairwise_of_packed {placed : List Placement} (h : lane.Packed placed) :
    placed.Pairwise fun newer older => older.turn = newer.turn →
      older.first + older.slots ≤ newer.first := by
  induction placed with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨h_first, _, _, h_ps⟩ := h
    refine .cons (fun q hq h_turn => ?_) (ih h_ps)
    rw [h_first]
    exact h_turn ▸ lane.end_le_usedIn h_ps q hq

/-- **No slot of a range has two entries, and none in front of the last is
    left out.**  Of two placements in one turn the newer begins at or after
    the end of the older; a slot is taken exactly when it is below the
    range's count; and the count is never more than the range has. -/
@[headline "DA" "An inbox slot has one entry"]
theorem batch_slots_disjoint (es : List InboxEntry) :
    ((lane.schedule es).Pairwise fun newer older => older.turn = newer.turn →
        older.first + older.slots ≤ newer.first) ∧
      ∀ turn, usedIn turn (lane.schedule es) ≤ lane.capacity ∧
        ∀ slot, slot < usedIn turn (lane.schedule es) ↔
          ∃ p ∈ lane.schedule es, p.turn = turn ∧ p.first ≤ slot ∧ slot < p.first + p.slots :=
  have h := lane.packed_schedule es
  ⟨lane.pairwise_of_packed h, fun turn =>
    ⟨lane.usedIn_le_capacity h turn, fun slot => lane.lt_usedIn_iff h turn slot⟩⟩

/-! ## Nobody can keep an entry out -/

/-- What is recorded stays where it is. -/
theorem mem_foldl_record {p : Placement} (es : List InboxEntry) (placed : List Placement)
    (h : p ∈ placed) : p ∈ es.foldl lane.record placed :=
  lane.foldl_record_induction (P := (p ∈ ·)) (fun placed e h => by
    unfold record; split
    · exact List.mem_cons_of_mem _ h
    · exact h) es placed h

/-- From turn `since` on, every turn before the last was closed because
    an entry did not fit: it has fewer free slots than the largest has. -/
def FullSince (since : Nat) (placed : List Placement) : Prop :=
  ∀ turn, since ≤ turn → turn < lastTurn placed → lane.capacity < usedIn turn placed + lane.largest

/-- Recording an entry due in `e.due` leaves the turns since then full. -/
theorem fullSince_record {since : Nat} {placed : List Placement}
    (h : lane.FullSince since placed) {e : InboxEntry} (h_since : since ≤ e.due) :
    lane.FullSince e.due (lane.record placed e) := by
  unfold record
  split
  case isFalse => exact fun turn h1 h2 => h turn (Nat.le_trans h_since h1) h2
  case isTrue ha =>
    intro turn h1 h2
    have h_fits := ha.2.1
    revert h2
    unfold place
    dsimp only
    split
    case isTrue => intro h2; exact absurd h2 (Nat.not_lt.mpr h1)
    case isFalse =>
      split
      case isTrue =>
        intro h2
        replace h2 : turn < lastTurn placed := h2
        have h_ne := Nat.ne_of_gt h2
        dsimp only [usedIn]
        rw [ite_eq_right h_ne, Nat.zero_add]
        exact h turn (Nat.le_trans h_since h1) h2
      case isFalse h_room =>
        intro h2
        replace h2 : turn < lastTurn placed + 1 := h2
        have h_ne := Nat.ne_of_gt h2
        dsimp only [usedIn]
        rw [ite_eq_right h_ne, Nat.zero_add]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with hlt | rfl
        · exact h turn (Nat.le_trans h_since h1) hlt
        · omega

/-- Full turns hold a backlog. -/
theorem full_turns_le_backlog {since : Nat} {placed : List Placement} {least : Nat} :
    ∀ n, (∀ turn, since ≤ turn → turn < since + n → least ≤ usedIn turn placed) →
      n * least ≤ backlog since placed := by
  -- The slots of `n` turns are part of what is placed from `since` on.
  have h_sum : ∀ n, ((List.range n).map fun i => usedIn (since + i) placed).sum ≤
      backlog since placed := by
    intro n
    induction placed with
    | nil => induction n with
      | zero => simp [backlog]
      | succ n ih => simpa [List.range_succ, usedIn, backlog] using ih
    | cons p ps ih =>
      have h_one : ∀ n, ((List.range n).map fun i => usedIn (since + i) (p :: ps)).sum =
          (if since ≤ p.turn ∧ p.turn < since + n then p.slots else 0) +
            ((List.range n).map fun i => usedIn (since + i) ps).sum := by
        intro n
        induction n with
        | zero => simp; omega
        | succ n ih =>
          simp only [List.range_succ, List.map_append, List.sum_append, ih, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil]
          dsimp only [usedIn]
          repeat' split
          all_goals omega
      rw [h_one]
      simp only [backlog]
      repeat' split
      all_goals omega
  intro n h
  refine Nat.le_trans ?_ (h_sum n)
  clear h_sum
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih fun turn h1 h2 => h turn h1 (by omega)
    have := h (since + n) (by omega) (by omega)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.succ_mul]
    omega

/-- Along a history whose blocks do not go back, the turns since the last
    entry was due are full. -/
theorem fullSince_schedule {es : List InboxEntry} {e : InboxEntry}
    (h_order : (es ++ [e]).Pairwise fun a b => a.block ≤ b.block) :
    lane.FullSince e.due (lane.schedule es) := by
  suffices ∀ (es : List InboxEntry) (placed : List Placement) (since : Nat),
      (es ++ [e]).Pairwise (fun a b => a.block ≤ b.block) → lane.FullSince since placed →
      (∀ a ∈ es ++ [e], since ≤ a.due) →
      lane.FullSince e.due (es.foldl lane.record placed) from
    this es [] 0 h_order (fun _ _ h => absurd h (Nat.not_lt_zero _))
      fun _ _ => Nat.zero_le _
  intro es
  induction es with
  | nil =>
    intro placed since _ h h_since
    exact fun turn h1 h2 => h turn (Nat.le_trans (h_since e (by simp)) h1) h2
  | cons a es ih =>
    intro placed since h_order h h_since
    rw [List.cons_append, List.pairwise_cons] at h_order
    refine ih _ a.due h_order.2 (lane.fullSince_record h (h_since a (by simp))) fun b hb => ?_
    have := h_order.1 b hb
    unfold InboxEntry.due
    exact Nat.div_le_div_right (by omega)

/-- **Nobody can keep an entry out.**  Behind `k` slots the entry's turn is
    at most `k / (capacity − largest + 1)` turns after the first that opens
    `delayBlocks` later, and never before that one.  An entry whose sender
    accepts that turn is recorded unless the horizon refuses it, and no
    later entry moves it.

    The schedule depends on nothing but what L1 recorded, so this holds
    whoever has the turns and whatever they post. -/
@[headline "DA" "Nobody can keep an inbox entry out"]
theorem forced_included (es : List InboxEntry) (e : InboxEntry)
    (h_order : (es ++ [e]).Pairwise fun a b => a.block ≤ b.block)
    (h_size : e.slots ≤ lane.largest) :
    let p := lane.place (lane.schedule es) e
    e.block + delayBlocks ≤ p.turn * turnBlocks ∧
      p.turn ≤ e.due + backlog e.due (lane.schedule es) / (lane.capacity - lane.largest + 1) ∧
      (lane.accepts (lane.schedule es) e →
        ∀ later, p ∈ lane.schedule (es ++ e :: later)) := by
  intro p
  have h_due : e.block + delayBlocks ≤ e.due * turnBlocks := by
    unfold InboxEntry.due turnBlocks; omega
  have h_full := lane.fullSince_schedule h_order
  have h_ge : e.due ≤ p.turn := lane.due_le_place _ e
  refine ⟨Nat.le_trans h_due (Nat.mul_le_mul_right _ h_ge), ?_, fun ha later => ?_⟩
  · -- Every turn the entry waits for is one it, or one before it, did not fit.
    have h_waits : ∀ turn, e.due ≤ turn → turn < e.due + (p.turn - e.due) →
        lane.capacity - lane.largest + 1 ≤ usedIn turn (lane.schedule es) := by
      intro turn h1 h2
      have h_lt : turn < p.turn := by omega
      have h_le := lane.largest_le
      suffices lane.capacity < usedIn turn (lane.schedule es) + lane.largest by omega
      revert h_lt
      show turn < (lane.place (lane.schedule es) e).turn → _
      unfold place; dsimp only
      split
      · intro h; exact absurd h (Nat.not_lt.mpr h1)
      · split
        · exact h_full turn h1
        · next h_room =>
          intro h
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
          · exact h_full turn h1 hlt
          · omega
    have h_sum := full_turns_le_backlog _ h_waits
    have := (Nat.le_div_iff_mul_le
      (show 0 < lane.capacity - lane.largest + 1 from Nat.succ_pos _)).mpr h_sum
    omega
  · show _ ∈ (es ++ e :: later).foldl lane.record []
    rw [List.foldl_append, List.foldl_cons]
    refine lane.mem_foldl_record later _ ?_
    show _ ∈ lane.record (lane.schedule es) e
    rw [record, ite_eq_left ha]
    exact List.mem_cons_self ..

end Lane

end LegalKernel.Bridge
