-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Cells
import Knomosis.StepVMRoot.Gaps

/-!
Knomosis.StepVMRoot.Loop: the two loops of `SmtMultiVerifier.roots`, from the
deployed bytes (MV.1b).

`settleLoop` takes one cell up and joins it with the halves that wait, and
`cellLoop` does so for each cell.  Together they are `runCells`.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot

variable {u v : U256}

/-- The loop over the cells, by its head. -/
abbrev cellLoop : Nat := 157

/-- The loop over the pending halves, by its head. -/
abbrev settleLoop : Nat := 148

/-- Where the walk keeps its things: the cursor, the pending halves' array of `n` places, and the
free memory from `free` on. -/
structure Layout where
  /-- The cursor. -/
  cur : Nat
  /-- The array of pending halves. -/
  pend : Nat
  /-- How many places it has. -/
  n : Nat
  /-- Where free memory begins. -/
  free : Nat
  /-- The cursor is past the scratch space. -/
  cur_ge : 96 ≤ cur
  /-- So is the array. -/
  pend_ge : 96 ≤ pend
  /-- The cursor is before free memory. -/
  cur_le : cur + 96 ≤ free
  /-- So is the array. -/
  pend_le : pend + 32 + 32 * n ≤ free
  /-- They do not overlap. -/
  apart : cur + 96 ≤ pend ∨ pend + 32 + 32 * n ≤ cur
  /-- No address overflows. -/
  small : free + 96 * n < 2 ^ 64

variable (L : Layout)

/-- The pending halves, deepest first, in memory that is in use up to `top`. -/
def PendAt (m : Memory) (top : Nat) : List Pending → Prop
  | [] => True
  | (l, a, b) :: P => (∃ q, L.free ≤ q ∧ q + 96 ≤ top ∧
      m.wordAt (L.pend + 32 + 32 * P.length) = q.toU256 ∧ Holds m q l.toU256 a b) ∧ l ≤ 256 ∧
      PendAt m top P

/-- An address that the walk leaves alone: neither the cursor nor a pending half's place. -/
def Fixed (a : Nat) : Prop :=
  96 ≤ a ∧ a < L.free ∧ (a < L.cur ∨ L.cur + 96 ≤ a) ∧
    (a < L.pend + 32 ∨ L.pend + 32 + 32 * L.n ≤ a)

/-- The walk's memory at gap `g`, with `P` pending. -/
structure State (W : Nat → U256) (m₀ m : Memory) (g top : Nat) (P : List Pending) : Prop where
  /-- Free memory begins at `top`. -/
  top_eq : m.wordAt 64 = top.toU256
  /-- It only grows. -/
  top_ge : L.free ≤ top
  /-- The cursor's gap. -/
  gap : m.wordAt L.cur = g.toU256
  /-- How many siblings are taken. -/
  sibling : m.wordAt (L.cur + 32) = (taken W g).toU256
  /-- The gap mask's word. -/
  mask : m.wordAt (L.cur + 64) = W (g / 256)
  /-- The pending halves. -/
  pending : PendAt L m top P
  /-- The rest is as it was. -/
  rest : ∀ a, Fixed L a → m.byteAt a = m₀.byteAt a

variable {L} {ctx : Env} {Q : Res → Prop} {pf : U256} {W sib : Nat → U256}

/-- No more siblings are taken than there are gaps. -/
theorem taken_le (g : Nat) : taken W g ≤ g := by
  induction g with
  | zero => exact Nat.le_refl _
  | succ g ih => rw [taken]; split <;> omega

/-- The pending halves survive a change elsewhere. -/
theorem PendAt.same {m m' : Memory} {top : Nat} {top' : Nat} (ht : top ≤ top')
    (h2 : Same m m' L.free (top - L.free)) : ∀ {P : List Pending},
    Same m m' (L.pend + 32) (32 * P.length) → PendAt L m top P → PendAt L m' top' P
  | [], _, _ => trivial
  | (l, a, b) :: P, h1, ⟨⟨q, q1, q2, q3, q4⟩, h5, h6⟩ => by
    rw [List.length_cons] at h1
    exact ⟨⟨q, q1, by omega, (h1.wordAt (by omega) (by omega)).trans q3,
      q4.same (h2.part q1 (by omega))⟩, h5,
      PendAt.same ht h2 (h1.part (Nat.le_refl _) (by omega)) h6⟩

/-- The walk's memory after a climb. -/
theorem State.climbed {m₀ m m' : Memory} {g g' top : Nat} {P : List Pending}
    (h : State L W m₀ m g top P) (hP : P.length ≤ L.n) (hr : Rest L.cur m m')
    (h1 : m'.wordAt L.cur = g'.toU256) (h2 : m'.wordAt (L.cur + 32) = (taken W g').toU256)
    (h3 : m'.wordAt (L.cur + 64) = W (g' / 256)) : State L W m₀ m' g' top P where
  top_eq := by
    have := L.cur_ge
    exact (Same.wordAt (a := 64) (n := 32) (fun j _ _ => hr j (by omega) (by omega))
      (by omega) (by omega)).trans h.top_eq
  top_ge := h.top_ge
  gap := h1
  sibling := h2
  mask := h3
  pending := by
    have := L.pend_ge; have := L.apart; have := L.cur_le; have := L.pend_le
    exact h.pending.same (Nat.le_refl _) (fun j _ _ => hr j (by omega) (by omega))
      (fun j _ _ => hr j (by omega) (by omega))
  rest := fun a ha => (hr a (by have := ha.1; omega) ha.2.2.1).trans (h.rest a ha)

/-- The pending array's length is where it was. -/
theorem State.length_eq {m₀ m : Memory} {g top : Nat} {P : List Pending}
    (h : State L W m₀ m g top P) (hn : m₀.wordAt L.pend = L.n.toU256) :
    m.wordAt L.pend = L.n.toU256 := by
  have := L.pend_ge; have := L.apart; have := L.cur_le; have := L.pend_le
  exact (Same.wordAt (a := L.pend) (n := 32)
    (fun j _ _ => h.rest j ⟨by omega, by omega, by omega, by omega⟩)
    (by omega) (by omega)).trans hn

/-- Changes to the scratch space leave the walk's memory as it is. -/
theorem State.kept {m₀ m m' : Memory} {g top : Nat} {P : List Pending}
    (h : State L W m₀ m g top P) (hk : Kept m m') : State L W m₀ m' g top P := by
  have := L.pend_ge; have := L.cur_ge; have := L.pend_le
  exact ⟨(hk.wordAt (by omega)).trans h.top_eq, h.top_ge, (hk.wordAt (by omega)).trans h.gap,
    (hk.wordAt (by omega)).trans h.sibling, (hk.wordAt (by omega)).trans h.mask,
    h.pending.same (Nat.le_refl _) (fun j _ _ => hk j (by omega)) (fun j _ _ => hk j (by omega)),
    fun a ha => (hk a (by have := ha.1; omega)).trans (h.rest a ha)⟩

/-- Growing memory is no change. -/
theorem Kept.extend (m : Memory) (a n : Nat) : Kept m (m.extend a n) :=
  fun _ _ => Memory.byteAt_extend ..

/-- Reading leaves the walk's memory as it is. -/
theorem State.extend {m₀ m : Memory} {g top a n : Nat} {P : List Pending}
    (h : State L W m₀ m g top P) : State L W m₀ (m.extend a n) g top P := h.kept (Kept.extend _ _ _)

/-- One pending half less. -/
theorem State.tail {m₀ m : Memory} {g top : Nat} {c : Pending} {P : List Pending}
    (h : State L W m₀ m g top (c :: P)) : State L W m₀ m g top P :=
  ⟨h.top_eq, h.top_ge, h.gap, h.sibling, h.mask, h.pending.2.2, h.rest⟩

/-- The end of `settleLoop`: the cell's last climb, and its place among the pending. -/
def Push (ctx : Env) (q : St) (Q : Res → Prop) : Prop := Ends prog ctx t_07cc_c6 q Q

/-- That end, by its name. -/
theorem at_push {q : St} : Ends prog ctx t_07cc_c6 q Q ↔ Push ctx q Q := Iff.rfl

/-- **The last climb**, and the new pending half. -/
theorem push_enter (R : Reads ctx pf W sib) (hunfit : R.Unfit Q)
    {m₀ : Memory} (hn : m₀.wordAt L.pend = L.n.toU256)
    {cells ap path : U256} {e i top : Nat} {s : List U256} (he : e ≤ 256)
    (htop : top + 96 < 2 ^ 64) {P : List Pending} {lvl g : Nat} {pre post : U256} {m : Memory}
    (hP : P.length < L.n) (hl : lvl ≤ 257) (hg : g + 256 < 2 ^ 64) (hS : State L W m₀ m g top P)
    (hnone : rise (gapOf W sib) path (e - lvl) lvl g pre post = none → ∀ out, Q (.reverted out))
    (hsome : ∀ r, rise (gapOf W sib) path (e - lvl) lvl g pre post = some r →
      ∀ m', State L W m₀ m' (g + (e - lvl)) (top + 96) ((e, r) :: P) →
      Enter prog ctx cellLoop ⟨((e, r) :: P).length.toU256 :: cells :: L.n.toU256 :: (i + 1).toU256 :: L.pend.toU256 :: u :: pf :: L.cur.toU256 :: ap ::
        v :: L.pend.toU256 :: s, m'⟩ Q) :
    Push ctx ⟨P.length.toU256 :: pre :: post :: lvl.toU256 :: L.n.toU256 :: cells :: u :: ap :: v ::
        L.pend.toU256 :: i.toU256 :: e.toU256 :: L.cur.toU256 :: pf :: path :: L.pend.toU256 :: s, m⟩
      Q := by
  have := L.pend_ge; have := L.apart; have := L.cur_le; have := L.pend_le; have := L.cur_ge
  have := L.small; have ht := taken_le (W := W) g; have := hS.top_ge
  simp only [List.length_cons] at hsome
  unfold Push
  steps []
  refine climb_enter R (Q := Then _ _ _ Q) (fun h out => hunfit h out) he (by omega) (by omega) rfl (by omega)
    (by omega) (by omega) hS.gap hS.sibling hS.mask ?_ ?_
  · rw [climb_eq_rise, Option.map_eq_none_iff]
    intro h out
    exact hnone h out
  · intro i' pre' post' hc m1 hr h1 h2 h3
    rw [climb_eq_rise, Option.map_eq_some_iff] at hc
    obtain ⟨r, hr1, hr2⟩ := hc
    cases hr2
    have hS1 := hS.climbed (by omega) hr h1 h2 h3
    have hn1 := hS1.length_eq hn
    have ht1 := hS1.top_ge
    generalize hm2 : ((((m1.extend 64 32).write 64 (Nat.toU256 (top + 96)).toBytes).write top
      (Nat.toU256 e).toBytes).write (top + 32) r.1.toBytes).write (top + 64) r.2.toBytes = m2
    have w1 : ∀ a n, 96 ≤ a → a + n ≤ top → Same m1 m2 a n := by
      intro a n h1 h2 j h3 h4
      rw [← hm2, Memory.byteAt_write_of_lt (by omega), Memory.byteAt_write_of_lt (by omega),
        Memory.byteAt_write_of_lt (by omega),
        Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega), Memory.byteAt_extend]
    steps [hS1.top_eq, alloc_enter htop, Nat.toU256_add_toU256, toNat_word (show top < 2 ^ 256 by omega),
      toNat_word (show top + 32 < 2 ^ 256 by omega), toNat_word (show top + 64 < 2 ^ 256 by omega),
      hm2, item_enter (show L.pend + 32 + 32 * L.n < 2 ^ 64 by omega) hP
        (((w1 L.pend 32 (by omega) (by omega)).wordAt (by omega) (by omega)).trans hn1)]
    generalize hm3 : (m2.extend L.pend 32).write (L.pend + 32 + 32 * P.length)
      (Nat.toU256 top).toBytes = m3
    have w2 : ∀ a n, a + n ≤ L.pend + 32 + 32 * P.length ∨ L.pend + 64 + 32 * P.length ≤ a →
        Same m2 m3 a n := by
      intro a n h1 j h3 h4
      rw [← hm3]
      rcases h1 with h1 | h1
      · rw [Memory.byteAt_write_of_lt (by omega), Memory.byteAt_extend]
      · rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega), Memory.byteAt_extend]
    have w3 := fun a n h1 h2 h3 => (w1 a n h1 h2).trans (w2 a n h3)
    steps [toNat_word (show L.pend + 32 + 32 * P.length < 2 ^ 256 by omega), hm3,
      item_enter (show L.pend + 32 + 32 * L.n < 2 ^ 64 by omega) hP
        (((w3 L.pend 32 (by omega) (by omega) (by omega)).wordAt (by omega) (by omega)).trans hn1),
      Nat.toU256_add_toU256]
    refine hsome r hr1 _ ?_
    have hslot : m3.wordAt (L.pend + 32 + 32 * P.length) = top.toU256 := by
      rw [← hm3, Memory.wordAt_write_self]
    have hcell : Holds m2 top e.toU256 r.1 r.2 := by
      subst hm2
      refine ⟨?_, ?_, ?_⟩
      · rw [Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
          Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
          Memory.wordAt_write_self]
      · rw [Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
          Memory.wordAt_write_self]
      · rw [Memory.wordAt_write_self]
    have hfree : m2.wordAt 64 = (top + 96).toU256 := by
      rw [← hm2, Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
        Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
        Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
        Memory.wordAt_write_self]
    have hc : Same m1 m3 L.cur 96 := w3 _ _ (by omega) (by omega) (by omega)
    refine ⟨?_, by omega, ?_, ?_, ?_, ⟨⟨top, ht1, by omega, ?_, ?_⟩, he, ?_⟩, ?_⟩
    · rw [wordAt_extend, (w2 64 32 (by omega)).wordAt (by omega) (by omega), hfree]
    · rw [wordAt_extend, hc.wordAt (by omega) (by omega), hS1.gap]
    · rw [wordAt_extend, hc.wordAt (by omega) (by omega), hS1.sibling]
    · rw [wordAt_extend, hc.wordAt (by omega) (by omega), hS1.mask]
    · rw [wordAt_extend, hslot]
    · exact (hcell.same (w2 _ _ (by omega))).same Same.extend
    · refine (hS1.pending.same (by omega) (w3 _ _ (by omega) (by omega) (by omega)) ?_).same
        (Nat.le_refl _) Same.extend Same.extend
      exact w3 _ _ (by omega) (by omega) (by omega)
    · intro a ha
      obtain ⟨a1, a2, a3, a4⟩ := ha
      rw [Memory.byteAt_extend, w3 a 1 (by omega) (by omega) (by omega) a (by omega) (by omega)]
      exact hS1.rest a ⟨a1, a2, a3, a4⟩

/-- **One pending half**: when the cell passes the level where the half waits, the code takes the
cell up to it and joins the two; otherwise it goes on to the last climb. -/
theorem pop_enter (R : Reads ctx pf W sib) (hunfit : R.Unfit Q)
    {m₀ : Memory} (hn : m₀.wordAt L.pend = L.n.toU256)
    {cells ap path : U256} {e i top l lvl g : Nat} {a b pre post : U256} {s : List U256}
    {P : List Pending} {m : Memory} (he : e ≤ 256) (hP : P.length < L.n) (hl : lvl ≤ 257)
    (hg : g + 256 < 2 ^ 64) (hS : State L W m₀ m g top ((l, a, b) :: P)) (htop : top < 2 ^ 64)
    (hlast : ¬ l < e → ∀ m', State L W m₀ m' g top ((l, a, b) :: P) →
      Push ctx ⟨(P.length + 1).toU256 :: pre :: post :: lvl.toU256 :: L.n.toU256 :: cells :: u :: ap :: v ::
        L.pend.toU256 :: i.toU256 :: e.toU256 :: L.cur.toU256 :: pf :: path :: L.pend.toU256 :: s, m'⟩ Q)
    (hnone : l < e → rise (gapOf W sib) path (l - lvl) lvl g pre post = none →
      ∀ out, Q (.reverted out))
    (hsome : l < e → ∀ r, rise (gapOf W sib) path (l - lvl) lvl g pre post = some r →
      ∀ m', State L W m₀ m' (g + (l - lvl)) top P →
      Enter prog ctx settleLoop ⟨P.length.toU256 :: join a r.1 :: join b r.2 :: (l + 1).toU256 :: L.n.toU256 :: cells :: u :: ap :: v ::
        L.pend.toU256 :: i.toU256 :: e.toU256 :: L.cur.toU256 :: pf ::
        path :: L.pend.toU256 :: s, m'⟩ Q) :
    Enter prog ctx settleLoop ⟨(P.length + 1).toU256 :: pre :: post :: lvl.toU256 :: L.n.toU256 :: cells :: u :: ap :: v :: L.pend.toU256 ::
      i.toU256 :: e.toU256 :: L.cur.toU256 :: pf ::
        path :: L.pend.toU256 :: s, m⟩ Q := by
  have := L.pend_ge; have := L.apart; have := L.cur_le; have := L.pend_le; have := L.cur_ge
  have := L.small
  obtain ⟨⟨q, q1, q2, q3, q4⟩, hl1, hPs⟩ := hS.pending
  have hne : ¬ Nat.toU256 (P.length + 1) = 0 := fun h => by
    have := congrArg U256.toNat h
    rw [← word_zero, toNat_word (by omega), toNat_word (by omega)] at this
    omega
  steps [code settleLoop, ↓at_push, U256.eqCheck_eq_zero_iff, ne_eq, not_not, hne,
    not_true_eq_false, not_false_eq_true, ite_true, ite_false, word_pred, word_pred',
    item_enter (show L.pend + 32 + 32 * L.n < 2 ^ 64 by omega) (show P.length < L.n by omega)
      (hS.length_eq hn), toNat_word (show L.pend + 32 + 32 * P.length < 2 ^ 256 by omega), q3,
    toNat_word (show q < 2 ^ 256 by omega), q4.1]
  replace hS := (((hS.extend (a := L.pend) (n := 32)).extend (a := L.pend + 32 + 32 * P.length)
    (n := 32)).extend (a := q) (n := 32))
  clear q3 q4 hPs
  generalize ((m.extend L.pend 32).extend (L.pend + 32 + 32 * P.length) 32).extend q 32 = m1 at hS ⊢
  obtain ⟨⟨q, q1, q2, q3, q4⟩, -, hPs⟩ := hS.pending
  by_cases hle : l < e
  · have hlt : ¬ (Nat.toU256 l).ltCheck (Nat.toU256 e) = 0 := U256.ltCheck_ne_zero_of_toNat_lt
      (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    steps [code 6, ↓at_push, U256.eqCheck_eq_zero_iff, ne_eq, hlt, not_true_eq_false,
      not_false_eq_true, ite_true, ite_false, word_pred, word_pred',
      item_enter (show L.pend + 32 + 32 * L.n < 2 ^ 64 by omega) (show P.length < L.n by omega)
        (hS.length_eq hn), toNat_word (show L.pend + 32 + 32 * P.length < 2 ^ 256 by omega), q3,
      toNat_word (show q < 2 ^ 256 by omega), q4.1]
    replace hS := (((hS.extend (a := L.pend) (n := 32)).extend (a := L.pend + 32 + 32 * P.length)
    (n := 32)).extend (a := q) (n := 32))
    replace q4 := ((q4.same (Same.extend (b := L.pend) (k := 32))).same
      (Same.extend (b := L.pend + 32 + 32 * P.length) (k := 32))).same (Same.extend (b := q) (k := 32))
    clear q3 hPs
    generalize ((m1.extend L.pend 32).extend (L.pend + 32 + 32 * P.length) 32).extend q 32 = m1'
      at hS q4 ⊢
    have ht := taken_le (W := W) g
    refine climb_enter R (Q := Then _ _ _ Q) (fun h out => hunfit h out) hl1 (by omega) (by omega) rfl (by omega)
      (by omega) (by omega) hS.gap hS.sibling hS.mask ?_ ?_
    · rw [climb_eq_rise, Option.map_eq_none_iff]
      intro h out
      exact hnone hle h out
    intro i' pre' post' hc m2 hr h1 h2 h3
    rw [climb_eq_rise, Option.map_eq_some_iff] at hc
    obtain ⟨r, hr1, hr2⟩ := hc
    cases hr2
    have hS2 := hS.climbed (by rw [List.length_cons]; omega) hr h1 h2 h3
    have q5 : Holds m2 q l.toU256 a b :=
      q4.same fun j _ _ => hr j (by omega) (by omega)
    steps [toNat_word (show q < 2 ^ 256 by omega), Nat.toU256_add_toU256, join_enter,
      toNat_word (show q + 32 < 2 ^ 256 by omega), toNat_word (show q + 64 < 2 ^ 256 by omega),
      q5.1, q5.2.1, q5.2.2]
    have k1 := (Kept.extend m2 (q + 32) 32).trans (Kept.join a r.1 _)
    have j1 : (joinMem a r.1 (m2.extend (q + 32) 32)).wordAt (q + 64) = b :=
      (k1.wordAt (by omega)).trans q5.2.2
    rw [j1]
    have k2 := (k1.trans (Kept.extend _ (q + 64) 32)).trans (Kept.join b r.2 _)
    have j2 := (k2.wordAt (i := q) (by omega)).trans q5.1
    rw [j2, Nat.toU256_add_toU256]
    exact hsome hle r hr1 _ (hS2.tail.kept (k2.trans (Kept.extend _ q 32)))
  · have hlt : (Nat.toU256 l).ltCheck (Nat.toU256 e) = 0 := U256.ltCheck_eq_zero_of_toNat_le
      (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    steps [code 6, ↓at_push, hlt, U256.eqCheck_eq_zero_iff, ne_eq, not_true_eq_false,
      not_false_eq_true, ite_true, ite_false]
    exact hlast hle _ hS

/-- **One cell**: the deployed code takes its hashes up to `e` and joins the halves on the way,
as `settle` does. -/
theorem settle_loop (R : Reads ctx pf W sib) (hunfit : R.Unfit Q)
    {m₀ : Memory} (hn : m₀.wordAt L.pend = L.n.toU256)
    {cells ap path : U256} {e i top : Nat} {s : List U256} (he : e ≤ 256)
    (htop : top + 96 < 2 ^ 64) :
    ∀ (P : List Pending) (lvl g : Nat) (pre post : U256) (m : Memory), P.length < L.n →
    lvl ≤ 257 → g + 256 * (P.length + 1) < 2 ^ 64 → State L W m₀ m g top P →
    (settle (gapOf W sib) path e P lvl g pre post = none → ∀ out, Q (.reverted out)) →
    (∀ g' P', settle (gapOf W sib) path e P lvl g pre post = some (g', P') →
      ∀ m', State L W m₀ m' g' (top + 96) P' →
      Enter prog ctx cellLoop ⟨P'.length.toU256 :: cells :: L.n.toU256 :: (i + 1).toU256 :: L.pend.toU256 :: u :: pf :: L.cur.toU256 :: ap ::
        v :: L.pend.toU256 :: s, m'⟩ Q) →
    Enter prog ctx settleLoop ⟨P.length.toU256 :: pre :: post :: lvl.toU256 :: L.n.toU256 :: cells :: u :: ap :: v :: L.pend.toU256 :: i.toU256 ::
      e.toU256 :: L.cur.toU256 :: pf ::
        path :: L.pend.toU256 :: s, m⟩
      Q := by
  intro P
  induction P with
  | nil =>
    intro lvl g pre post m hP hl hg hS hnone hsome
    rw [List.length_nil] at hg
    rw [settle, Option.map_eq_none_iff] at hnone
    steps [code settleLoop, ↓at_push, List.length_nil, U256.eqCheck_eq_zero_iff, word_zero, ne_eq, not_not,
      not_true_eq_false, not_false_eq_true, ite_true, ite_false]
    rw [← word_zero]
    have h := push_enter R hunfit (Q := Q) hn (cells := cells) (ap := ap) (i := i)
      (s := s) he htop
      hP hl (by omega) hS hnone
      fun r hr m' hS' => hsome _ _ (by rw [settle, hr, Option.map_some]) m' hS'
    exact h
  | cons c P ih =>
    obtain ⟨l, a, b⟩ := c
    intro lvl g pre post m hP hl hg hS hnone hsome
    simp only [List.length_cons] at hP hg ⊢
    have := hS.pending.2.1
    obtain ⟨hg1, hg2, hP2, hl2, ht2⟩ : g + 256 < 2 ^ 64 ∧
        g + (l - lvl) + 256 * (P.length + 1) < 2 ^ 64 ∧ P.length < L.n ∧ l + 1 ≤ 257 ∧
        top < 2 ^ 64 := by
      clear hsome hnone hS ih; omega
    refine pop_enter R hunfit hn he hP2 hl hg1 hS ht2 ?_ ?_ ?_
    · intro hle m' hS'
      simp only [settle, hle, ite_false, Option.map_eq_none_iff] at hnone
      exact push_enter R hunfit (Q := Q) hn he htop (P := (l, a, b) :: P) hP hl hg1 hS' hnone
        fun r hr m' hS' => hsome _ _ (by simp only [settle, hle, ite_false, hr, Option.map_some]) m' hS'
    · intro hle h
      exact hnone (by simp only [settle, hle, ite_true, h, Option.bind_none])
    · intro hle r hr m' hS'
      simp only [settle, hle, ite_true, hr, Option.bind_some] at hnone hsome
      exact ih _ _ _ _ m' hP2 hl2 hg2 hS' hnone hsome

/-- What one cell adds, at most. -/
theorem settle_bound {gap : Nat → U256} {path : U256} {e : Nat} (he : e ≤ 256) :
    ∀ {P : List Pending} {lvl g : Nat} {pre post : U256} {g' : Nat} {P' : List Pending},
    (∀ c ∈ P, c.1 ≤ 256) → settle gap path e P lvl g pre post = some (g', P') →
    P'.length ≤ P.length + 1 ∧ g' + 256 * P'.length ≤ g + 256 * P.length + 512
  | [], lvl, g, pre, post, g', P', _, h => by
    simp only [settle, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, -, rfl, rfl⟩ := h
    simp only [List.length_cons, List.length_nil]
    omega
  | (l, a, b) :: P, lvl, g, pre, post, g', P', hP, h => by
    have hl := hP _ (List.mem_cons_self ..)
    simp only [settle] at h
    split at h
    · obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.1 h
      have := settle_bound he (fun c hc => hP c (List.mem_cons_of_mem _ hc)) h
      simp only [List.length_cons] at hl ⊢
      omega
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r, -, rfl, rfl⟩ := h
      simp only [List.length_cons]
      omega

/-- Every pending half's level is one of the tree's. -/
theorem PendAt.levels {m : Memory} {top : Nat} :
    ∀ {P : List Pending}, PendAt L m top P → ∀ c ∈ P, c.1 ≤ 256
  | (_, _, _) :: _, ⟨_, h, h'⟩, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h
    · exact PendAt.levels h' c hc

variable (L) in
/-- The cells, sorted, in an array at `base` that the walk leaves alone. -/
structure LeavesAt (m : Memory) (base : Nat) (cs : List Cell) : Prop where
  /-- There are as many as the pending array has places. -/
  count : cs.length = L.n
  /-- No address overflows. -/
  small : base + 32 + 32 * L.n < 2 ^ 64
  /-- The array is left alone. -/
  fixed : ∀ a, base ≤ a → a < base + 32 + 32 * L.n → Fixed L a
  /-- The array's length. -/
  length : m.wordAt base = L.n.toU256
  /-- Each cell, at the place that the array names. -/
  item : ∀ j (h : j < cs.length), ∃ q, q + 96 < 2 ^ 64 ∧ (∀ a, q ≤ a → a < q + 96 → Fixed L a) ∧
    m.wordAt (base + 32 + 32 * j) = q.toU256 ∧ Holds m q cs[j].path cs[j].pre cs[j].post

/-- The head of `settleLoop`, where `cellLoop` runs into it. -/
theorem at_settle {q : St} : Ends prog ctx t_0760_c157 q Q ↔ Enter prog ctx settleLoop q Q :=
  (Enter.of (show prog[settleLoop]? = some t_0760_c157 from rfl)).symm

/-- **One cell's start**: its hashes, and the level where it meets the next. -/
theorem leafWord_enter {m₀ : Memory} {cs : List Cell} {base : Nat} (hc : LeavesAt L m₀ base cs)
    {ap : U256} {i top g : Nat} {s : List U256} {P : List Pending} {m : Memory}
    (hi : i < cs.length) (hS : State L W m₀ m g top P)
    (hne : ∀ h : i + 1 < cs.length, cs[i].path ≠ cs[i + 1].path)
    (h : ∀ m', State L W m₀ m' g top P →
      Enter prog ctx settleLoop ⟨P.length.toU256 :: cs[i].pre :: cs[i].post :: (0 : Nat).toU256 :: L.n.toU256 :: base.toU256 :: u :: ap :: v ::
        L.pend.toU256 :: i.toU256 :: (endOf cs[i].path (cs.drop (i + 1))).toU256 :: L.cur.toU256 :: pf ::
        cs[i].path :: L.pend.toU256 :: s, m'⟩ Q) :
    Enter prog ctx cellLoop ⟨P.length.toU256 :: base.toU256 :: L.n.toU256 :: i.toU256 :: L.pend.toU256 :: u :: pf :: L.cur.toU256 :: ap ::
        v :: L.pend.toU256 :: s, m⟩ Q := by
  have hsm := hc.small
  have hcount := hc.count
  have hn : m.wordAt base = L.n.toU256 := (Same.wordAt (a := base) (n := 32)
    (fun j _ _ => hS.rest j (hc.fixed j (by omega) (by omega))) (by omega) (by omega)).trans
    hc.length
  have hcell : ∀ j (h : j < cs.length), ∃ q, q + 96 < 2 ^ 64 ∧
      m.wordAt (base + 32 + 32 * j) = q.toU256 ∧ Holds m q cs[j].path cs[j].pre cs[j].post := by
    intro j h
    obtain ⟨q, q1, q2, q3, q4⟩ := hc.item j h
    exact ⟨q, q1, (Same.wordAt (a := base) (n := 32 + 32 * L.n)
      (fun a _ _ => hS.rest a (hc.fixed a (by omega) (by omega))) (by omega) (by omega)).trans q3,
      q4.same fun a h1 h2 => hS.rest a (q2 a h1 h2)⟩
  obtain ⟨q, q1, q2, q3⟩ := hcell i hi
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 L.n) = 0 := U256.ltCheck_ne_zero_of_toNat_lt
    (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have it {j : Nat} (hj : j < L.n) {M : Memory} {ret : U256} {s' : List U256} {Q' : Res → Prop}
      (hM : M.wordAt base = L.n.toU256) := item_enter (ctx := ctx) (ret := ret) (s := s') (Q := Q')
        hsm hj hM
  steps [code cellLoop, hlt, ite_false, hn, wordAt_extend,
    it (show i < L.n by omega), toNat_word (show q < 2 ^ 256 by omega),
    toNat_word (show q + 32 < 2 ^ 256 by omega), toNat_word (show q + 64 < 2 ^ 256 by omega),
    toNat_word (show base + 32 + 32 * i < 2 ^ 256 by omega), q2, q3.1, q3.2.1, q3.2.2,
    Nat.toU256_add_toU256]
  by_cases hlast : i + 1 < L.n
  · have hlt2 : ¬ (Nat.toU256 (i + 1)).ltCheck (Nat.toU256 L.n) = 0 :=
      U256.ltCheck_ne_zero_of_toNat_lt
        (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    obtain ⟨q', q1', q2', q3'⟩ := hcell (i + 1) (by omega)
    have hx : U256.xor cs[i + 1].path cs[i].path ≠ 0 := fun e => hne (by omega) (by
      have := congrArg U256.toNat e
      rw [U256.toNat_xor] at this
      exact U256.toNat_inj _ _ (Nat.xor_eq_zero_iff.1 this).symm)
    have he : endOf cs[i].path (cs.drop (i + 1)) = (U256.xor cs[i + 1].path cs[i].path).toNat.log2 := by
      rw [List.drop_eq_getElem_cons (by omega), endOf, U256.toNat_xor, Nat.xor_comm]
    rw [ite_eq_left (by rw [U256.eqCheck_eq_zero_iff, word_zero]; exact fun e => hlt2 e.symm)]
    steps [hn, wordAt_extend, ↓at_settle, it hlast, toNat_word (show q < 2 ^ 256 by omega), q2, q3.1,
      toNat_word (show base + 32 + 32 * (i + 1) < 2 ^ 256 by omega), q2', q3'.1,
      toNat_word (show q' < 2 ^ 256 by omega), msb_enter hx]
    rw [← he]
    exact h _ (by iterate 12 apply State.extend
                  exact hS)
  · have hlt2 : (Nat.toU256 (i + 1)).ltCheck (Nat.toU256 L.n) = 0 :=
      U256.ltCheck_eq_zero_of_toNat_le
        (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    have he : endOf cs[i].path (cs.drop (i + 1)) = 256 := by
      rw [List.drop_eq_nil_of_le (by omega), endOf]
    rw [hlt2, ite_eq_right (by decide +kernel), ← he]
    exact h _ (by iterate 9 apply State.extend
                  exact hS)

/-- What follows the walk: the proof must be used up, and the roots are read. -/
def Finish (ctx : Env) (q : St) (Q : Res → Prop) : Prop := Ends prog ctx t_05dd_c157 q Q

/-- That end, by its name. -/
theorem at_finish {q : St} : Ends prog ctx t_05dd_c157 q Q ↔ Finish ctx q Q := Iff.rfl

/-- **The walk of the deployed code is `runCells`.** -/
theorem cell_loop (R : Reads ctx pf W sib) (hunfit : R.Unfit Q)
    {m₀ : Memory} {cs : List Cell} {base : Nat}
    (hc : LeavesAt L m₀ base cs) (hn : m₀.wordAt L.pend = L.n.toU256) (hsm : L.n < 2 ^ 32)
    (hne : ∀ j (h : j + 1 < cs.length), cs[j].path ≠ cs[j + 1].path) {ap : U256} {s : List U256} :
    ∀ (k i top g : Nat) (P : List Pending) (m : Memory), i + k = L.n → State L W m₀ m g top P →
    top ≤ L.free + 96 * i → P.length ≤ i → g + 256 * P.length ≤ 512 * i →
    (runCells (gapOf W sib) (cs.drop i) P g = none → ∀ out, Q (.reverted out)) →
    (∀ g' P', runCells (gapOf W sib) (cs.drop i) P g = some (g', P') →
      ∀ m' top', State L W m₀ m' g' top' P' → top' < 2 ^ 64 →
      g' + 256 * P'.length ≤ 512 * L.n →
      Finish ctx ⟨P'.length.toU256 :: base.toU256 :: L.n.toU256 :: L.n.toU256 :: L.pend.toU256 ::
        u :: pf :: L.cur.toU256 :: ap :: v :: L.pend.toU256 :: s, m'⟩ Q) →
    Enter prog ctx cellLoop ⟨P.length.toU256 :: base.toU256 :: L.n.toU256 :: i.toU256 :: L.pend.toU256 :: u :: pf :: L.cur.toU256 :: ap ::
        v :: L.pend.toU256 :: s, m⟩ Q := by
  have hcount := hc.count; have hsmall := L.small
  intro k
  induction k with
  | zero =>
    intro i top g P m hi hS ht hP hg hnone hsome
    obtain rfl : i = L.n := by omega
    have hlt : (Nat.toU256 L.n).ltCheck (Nat.toU256 L.n) = 0 :=
      U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
    rw [List.drop_eq_nil_of_le (by omega)] at hsome
    steps [code cellLoop, ↓at_finish, hlt, ite_true]
    exact hsome g P rfl m top hS (by omega) hg
  | succ k ih =>
    intro i top g P m hi hS ht hP hg hnone hsome
    have hil : i < cs.length := by omega
    rw [List.drop_eq_getElem_cons hil, runCells] at hnone hsome
    have he : endOf cs[i].path (cs.drop (i + 1)) ≤ 256 := by
      cases cs.drop (i + 1) with
      | nil => exact Nat.le_refl _
      | cons c _ =>
        rw [endOf]
        by_cases h0 : cs[i].path.toNat ^^^ c.path.toNat = 0
        · rw [h0]; decide
        · exact Nat.le_of_lt ((Nat.log2_lt h0).2
            (Nat.xor_lt_two_pow (U256.toNat_lt _) (U256.toNat_lt _)))
    refine leafWord_enter hc hil hS (hne i) fun m1 hS1 => ?_
    refine settle_loop R hunfit hn he (by omega) P 0 g _ _ m1 (by omega) (by omega) (by omega)
      hS1 ?_ ?_
    · intro h
      exact hnone (by rw [h, Option.bind_none])
    · intro g' P' h m' hS'
      rw [h, Option.bind_some] at hnone hsome
      obtain ⟨b1, b2⟩ := settle_bound he hS1.pending.levels h
      exact ih (i + 1) (top + 96) g' P' m' (by omega) hS' (by omega) (by omega) (by omega)
        hnone hsome

end Knomosis.StepVMRoot
