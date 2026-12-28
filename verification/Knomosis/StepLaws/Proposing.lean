-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Copies
import Knomosis.StepLaws.Tally

/-!
Knomosis.StepLaws.Proposing: the law that opens a proposal, from the deployed
bytes (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}
  {f C : Nat} {P : Nat → Nat} {now : Turn} {signer : ActorId} {c : RoomCells}

/-- Reading the start of what was written. -/
theorem read_here {a n : Nat} {zs : Bytes} (h : n ≤ zs.length) : ((m.write a zs).read a n).1 = zs.take n := by
  rw [Memory.read_eq_map]
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_take, Nat.min_eq_left h]) fun i h1 h2 => ?_
  rw [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, Memory.byteAt_write_in (by omega) (by omega), Nat.add_sub_cancel_left,
    List.getElem_take, List.getD_eq_getElem]

/-- The record that the compiler concatenates: the effect, and twelve zeros. -/
theorem record_made {E Y Z : List UInt8} {e : Nat} (hf : Free m f) (hE : E.length = e) (he : e ≤ 203) (hY : Y.length = 108)
    (hp : f + 2 ^ 20 < 2 ^ 64) :
    ∀ M, M = ((((((((((((m.extend 64 32).write 64 (Nat.toU256 (f + 160)).toBytes).write f (Nat.toU256 108).toBytes).write
                (f + 32) Z).extend 64 32).write (f + 160 + 32) E).write (f + 160 + (18 + e) + 14) (Nat.toU256 0).toBytes).extend
              f 32).extend (f + 32) 108).write (f + 160 + (18 + e) + 14) Y).write
          (f + 160 + (18 + e) + 108 + 14) (Nat.toU256 0).toBytes).write (f + 160)
        (Nat.toU256 (f + 160 + (18 + e) + 108 + 14 - (f + 160) - 32)).toBytes).write 64
      (f + 160 + (f + 160 + (18 + e) + 108 + 14 - (f + 160) + 31) / 32 * 32).toU256.toBytes →
    Grown m M f (f + 160 + (f + 160 + (18 + e) + 108 + 14 - (f + 160) + 31) / 32 * 32) ∧
      Held M (f + 160 + (f + 160 + (18 + e) + 108 + 14 - (f + 160) + 31) / 32 * 32) (f + 160) (E ++ Y) := by
  have h0 := hf.low
  rintro _ rfl
  refine ⟨hf.grow (by omega) (by omega) (wordAt_same rfl) ?_, Laid.held (Laid.append (b := f + 160 + (18 + e) + 14) ?_ ?_ (by omega)) ?_ (by omega) ?_⟩
  · unwritten
  · still_laid
  · still_laid
  · rw [List.length_append, hE, hY, wordAt_other (by omega), wordAt_same rfl]
    exact congrArg Nat.toU256 (by omega)
  · simp only [List.length_append, hE, hY]; omega

/-- A rule's six numbers. -/
def ruleNums (r : VoteRule) : List Nat :=
  [r.quorumBps.toNat, r.thresholdBps.toNat, r.minApprovals.toNat, r.window.toNat, r.delay.toNat, r.grace.toNat]

/-- They stand one after another. -/
theorem RuleAt.at {R : List UInt8} {o : Nat} {r : VoteRule} (h : RuleAt R o r) {j : Nat} (hj : j < 6) : Num R (o + 9 * j) (ruleNums r)[j] := by
  match j, hj with
  | 0, _ => exact h.quorum
  | 1, _ => exact h.threshold
  | 2, _ => exact h.least
  | 3, _ => exact h.window
  | 4, _ => exact h.delay
  | 5, _ => exact h.grace

/-- A number of a new record changed: older memory is as it was. -/
theorem put_made {M0 : Memory} {fr f' q i k : Nat} {E : List UInt8} {l : List Nat} (gr : Grown M0 m fr f')
    (hm : Held m f' q (E ++ nums l)) (hq : fr ≤ q) (h0 : 128 ≤ fr) (hi : i < l.length) (hp : Puts m m' (q + (E.length + 9 * i) + 33) k) :
    Grown M0 m' fr f' ∧ Held m' f' q (E ++ nums (l.set i k)) := by
  have hl := hm.high
  have hl' {k : Nat} : (E ++ nums (l.set i k)).length = (E ++ nums l).length := by
    rw [List.length_append, List.length_append, nums_length, nums_length, List.length_set]
  have hs {a n : Nat} (ha : a + n ≤ q) : Same m m' a n := hp.same (.inl (by omega))
  refine ⟨⟨⟨((hs (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans gr.free.ptr, gr.free.low, gr.free.top,
    ((hs (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans gr.free.zero⟩, gr.le, gr.same.trans (hs (by omega))⟩, ?_, hm.low, ?_⟩
  · have h' := nums_split hi l[i]
    rw [List.set_getElem_self] at h'
    have h1 := hm.str
    rw [h', ← List.append_assoc] at h1
    rw [nums_split hi, ← List.append_assoc]
    exact str_put h1 (by rwa [List.length_append, nums_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)])
  · rw [hl']; exact hl

/-- **One number of the rule** copied to the proposal. -/
theorem rule_step {M0 : Memory} {fr f' q p0 o j k : Nat} {E R : List UInt8} {l : List Nat} {r : VoteRule} {u w C : U256}
    (gr : Grown M0 m fr f') (hm : Held m f' q (E ++ nums l)) (hq : fr ≤ q) (hfr : 128 ≤ fr) (hR : Held M0 fr p0 R) (hr : RuleAt R o r) (ho : o ≤ 151)
    (hj : j < 6) (hl : l.length = 12) (hf : f' + 2 ^ 16 < 2 ^ 64) (hk : k = 9 * j)
    (next : ∀ m', Grown M0 m' fr f' → Held m' f' q (E ++ nums (l.set j (ruleNums r)[j])) →
      Enter prog ctx 231 ⟨(k + 9).toU256 :: o.toU256 :: w :: u :: p0.toU256 :: C :: E.length.toU256 :: q.toU256 :: ret :: s, m'⟩ Q) :
    Enter prog ctx 231 ⟨k.toU256 :: o.toU256 :: w :: u :: p0.toU256 :: C :: E.length.toU256 :: q.toU256 :: ret :: s, m⟩ Q := by
  have hh := hm.high
  rw [List.length_append, nums_length, hl] at hh
  have hw := num_word (hR.grown gr).str (hr.at hj)
  have hh2 := hR.high
  have hl' := hR.low
  have hl2 := gr.le
  have h0 := gr.free.low
  generalize hn : (ruleNums r)[j] = n at *
  have hn' : n < 2 ^ 64 := by rw [← hw]; omega
  have at_loop {q : St} : Ends prog ctx t_1697_c231 q Q ↔ Enter prog ctx 231 q Q := (code 231).symm
  rw [show p0 + 33 + (o + 9 * j) = p0 + (o + k) + 33 by omega] at hw
  rw [code 231]
  steps_mem [↓at_loop, yes_lt, yes_eq_zero, yes_not, sum_enter, reverse_enter, and_mask, and_mask', hw]
  rw [ite_eq_right (by omega)]
  refine put_enter (by omega) hn' fun m' h' => ?_
  obtain ⟨h1, h2⟩ := put_made ⟨gr.free.extend.free, gr.le, gr.same.trans Same.extend⟩ (hm.grown gr.free.extend) hq hfr (i := j) (by omega) (hk ▸ h')
  steps_mem [↓at_loop, yes_gt, yes_eq_zero, yes_not]
  rw [ite_eq_right (by omega)]
  exact next m' h1 h2

set_option maxRecDepth 4000 in
/-- **The last two numbers**, and the record is the cell's value. -/
theorem rule_end {M0 : Memory} {fr f' q u : Nat} {E A B : List UInt8} {l : List Nat} {w : U256} {now n : Nat} {v : Nat → List UInt8}
    {P : Nat → Nat} (t : Table M0 fr C P v) (gr : Grown M0 m fr f') (hm : Held m f' q (E ++ nums l)) (hq : fr ≤ q)
    (hv : v 0 = A ++ (num n ++ B)) (hA : A.length = 88) (hn : n < 2 ^ 64) (hw : now < 2 ^ 64) (hu : u = E.length + 108)
    (hl : l.length = 12) (hf : f' + 2 ^ 16 < 2 ^ 64)
    (hQ : ∀ m', Table m' f' C (fun j => if j = 2 then q else P j) (upd v 2 (E ++ nums ((l.set 6 now).set 7 n))) → Q (.returned ⟨Nat.toU256 1 :: s, m'⟩)) :
    Enter prog ctx 231 ⟨Nat.toU256 54 :: w :: now.toU256 :: u.toU256 :: (P 0).toU256 :: C.toU256 :: E.length.toU256 :: q.toU256 :: ret :: s, m⟩ Q := by
  subst hu
  have hh := hm.high
  rw [List.length_append, nums_length, hl] at hh
  have h0 := t.held 0 (by omega)
  have hh2 := h0.high
  have hl2 := gr.le
  have hf0 := t.free.low
  have ht := t.high
  steps_mem [code 231, sub_lit, lit_sub', yes_gt, yes_eq_zero]
  rw [ite_eq_left (by omega)]
  refine put_enter (by omega) hw fun m1 h' => ?_
  obtain ⟨g1, k1⟩ := put_made gr hm hq hf0 (i := 6) (by omega) (by rwa [show E.length + 9 * 6 = E.length + 108 - 54 by omega])
  have hw' := num_word (h0.grown g1).str (hv ▸ num_after hA hn)
  rw [show P 0 + 33 + 88 = P 0 + 121 by omega] at hw'
  steps_mem [lit_sub', yes_gt, yes_eq_zero, reverse_enter, and_mask, and_mask', hw']
  rw [ite_eq_left (by omega)]
  refine put_enter (by omega) hn fun m2 h2 => ?_
  obtain ⟨g2, k2⟩ := put_made (m := m1.extend (P 0 + 121) 32) ⟨g1.free.extend.free, g1.le, g1.same.trans Same.extend⟩ (k1.grown g1.free.extend) hq hf0
    (i := 7) (by rw [List.length_set]; omega) (by rwa [show E.length + 9 * 7 = E.length + 108 - 45 by omega])
  steps_mem []
  exact hQ _ (t.set (i := 2) (by omega) g2 k2 (.inl hq))

set_option maxRecDepth 4000 in
/-- **The rule, when it opened, and the electorate** copied to the new record. -/
theorem rule_loop {M0 : Memory} {fr f' q o u : Nat} {E A B : List UInt8} {r : VoteRule} {now n : Nat} {v : Nat → List UInt8}
    {P : Nat → Nat} (t : Table M0 fr C P v) (gr : Grown M0 m fr f') (hm : Held m f' q (E ++ nums (List.replicate 12 0))) (hq : fr ≤ q)
    (hv : v 0 = A ++ (num n ++ B)) (hA : A.length = 88) (hr : RuleAt (v 0) o r) (ho : o ≤ 151) (hn : n < 2 ^ 64) (hw : now < 2 ^ 64)
    (hu : u = E.length + 108) (hf : f' + 2 ^ 16 < 2 ^ 64)
    (hQ : ∀ m', Table m' f' C (fun j => if j = 2 then q else P j) (upd v 2 (E ++ nums (ruleNums r ++ [now, n, 0, 0, 0, 0]))) →
      Q (.returned ⟨Nat.toU256 1 :: s, m'⟩)) :
    Enter prog ctx 34 ⟨o.toU256 :: now.toU256 :: u.toU256 :: (P 0).toU256 :: C.toU256 :: E.length.toU256 :: q.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_1697_c34 q Q ↔ Enter prog ctx 231 q Q := (code 231).symm
  have hR := t.held 0 (by omega)
  have h0 := t.free.low
  steps [code 34, ↓at_loop]
  refine rule_step gr hm hq h0 hR hr ho (j := 0) (by omega) rfl hf (by omega) fun m gr hm => ?_
  refine rule_step gr hm hq h0 hR hr ho (j := 1) (by omega) rfl hf (by omega) fun m gr hm => ?_
  refine rule_step gr hm hq h0 hR hr ho (j := 2) (by omega) rfl hf (by omega) fun m gr hm => ?_
  refine rule_step gr hm hq h0 hR hr ho (j := 3) (by omega) rfl hf (by omega) fun m gr hm => ?_
  refine rule_step gr hm hq h0 hR hr ho (j := 4) (by omega) rfl hf (by omega) fun m gr hm => ?_
  refine rule_step gr hm hq h0 hR hr ho (j := 5) (by omega) rfl hf (by omega) fun m gr hm => ?_
  exact rule_end t gr hm hq hv hA hn hw hu rfl hf hQ

set_option maxRecDepth 4000 in
/-- The part that makes the proposal's record. -/
theorem propose_made {v : Nat → List UInt8} {effect : Effect} {room : Room} (t : Table m f C P v) (hv : v 0 = cellBytes (some room))
    (hs : room.charterHash.size = 32) (he : Effect.fieldsBounded effect) (h : BytesIn ctx d xs) (h18 : Has xs 18 (Encodable.encode effect))
    (hxl : xs.length = 18 + (Encodable.encode effect).length) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : ∀ m' f' P', Table m' f' C P' (upd v 2 (Encodable.encode effect ++ nums (tally ⟨effect, room.ruleFor effect, now, room.members, 0, 0, 0, .pending⟩))) →
      f' ≤ f + 4096 → Q (.returned ⟨Nat.toU256 1 :: s, m'⟩)) :
    Enter prog ctx 33 ⟨Nat.toU256 0 :: d :: now.toNat.toU256 :: (P 0).toU256 :: C.toU256 :: (effectTag effect).toU256 ::
      xs.length.toU256 :: ret :: s, m⟩ Q := by
  have hlow := t.low
  have hhigh := t.high
  obtain ⟨e1, e2⟩ := effect_length he
  have hdl := h.high
  have hds := h.short
  obtain ⟨D, hD, rfl⟩ : ∃ D : Nat, (Nat.toU256 D).toNat = D ∧ d = D.toU256 := ⟨d.toNat, toNat_word d.toNat_lt, eq_word rfl⟩
  rw [hD] at hdl
  have sE := slice h (o := 18) (n := (Encodable.encode effect).length) (a := 18 + D) (by omega) (by rw [hD]; omega)
  rw [show (xs.drop 18).take _ = Encodable.encode effect from h18] at sE
  generalize hE : (Encodable.encode effect).length = e at *
  have r160 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 160) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  have at_loop {q : St} : Ends prog ctx t_1697_c34 q Q ↔ Enter prog ctx 231 q Q := (code 231).symm
  have hz : ctx.calldata.sliceD ctx.calldata.length 128 0 = List.replicate 128 0 := by
    rw [sliceD_eq_map]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_replicate, List.getD_eq_default _ _ (by omega)]
  have lz : (List.replicate 128 (0 : UInt8)).length = 128 := List.length_replicate
  have hy : (List.replicate 128 (0 : UInt8)).take 108 = nums (List.replicate 12 0) := by decide +kernel
  have ly := nums_length (List.replicate 12 0)
  revert lz hz hy
  generalize List.replicate 128 (0 : UInt8) = Z
  intro hz lz hy
  have rm {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := f + 160 + (18 + e) + 108 + 14 - (f + 160)) (ret := r) (s := s') (Q := Q') (p := f + 160) (by omega)
  have at21 {q : St} : Ends prog ctx t_1695_c34 q Q ↔ Enter prog ctx 34 q Q := (code 34).symm
  steps_mem [code 33, ↓at21, hxl, hz, t.free.ptr, r160, yes_gt, yes_eq_zero, lit_sub', sub_lit, wordAt_below, word_sub, sE, Nat.add_sub_cancel_left, read_below, read_extend, read_here, hy, rm]
  obtain ⟨g, hm⟩ := record_made (Y := nums (List.replicate 12 0)) t.free hE e2 (by rw [ly]; rfl) hf _ rfl
  obtain ⟨A, B, hA, -, -, -, hb⟩ := room_split room hs
  obtain ⟨r1, r2⟩ := room_rules room hs
  have hE' : f + 160 + (18 + e) + 108 + 14 - (f + 160) - 32 - 108 = (Encodable.encode effect).length := by omega
  have go {o : Nat} {r : VoteRule} (ho : o ≤ 151) (hr : RuleAt (v 0) o r) (hw : room.ruleFor effect = r) :=
    rule_loop (ctx := ctx) (ret := ret) (s := s) (Q := Q) (u := f + 160 + (18 + e) + 108 + 14 - (f + 160) - 32) t
      ⟨g.free.extend.free, g.le, g.same.trans (Same.extend (b := f + 160) (k := 32))⟩ (hm.grown g.free.extend) (by omega) (hv.trans (hb room.members)) hA hr ho room.members.toNat_lt
      now.toNat_lt (by omega) (by omega) fun m' t' => hQ m' _ _ (by subst hw; exact t') (by omega)
  rw [hE']
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  cases effect with
  | payout =>
    rw [ite_eq_left (by simp only [effectTag]; decide +kernel)]
    exact go (Nat.le_refl _) (hv ▸ r2) rfl
  | deal =>
    rw [ite_eq_left (by simp only [effectTag]; decide +kernel)]
    exact go (Nat.le_refl _) (hv ▸ r2) rfl
  | charter =>
    rw [ite_eq_right (by simp only [effectTag]; decide +kernel)]
    exact go (by omega) (hv ▸ r1) rfl
  | officers =>
    rw [ite_eq_right (by simp only [effectTag]; decide +kernel)]
    exact go (by omega) (hv ▸ r1) rfl

set_option maxRecDepth 4000 in
/-- **`_propose`** is the law. -/
theorem propose_enter {room number : UInt64} {effect : Effect} (t : Table m f C P c.values)
    (hx : xs = Encoding.Codec.roomAction.encodeFields (.propose room number effect)) (he : Effect.fieldsBounded effect)
    (hr : ∀ r, c.room = some r → r.charterHash.size = 32) (h : BytesIn ctx d xs)
    (hf : f + 2 ^ 20 < 2 ^ 64) (hQ : Lawful Q s f C c (roomLaw now signer c (.propose room number effect))) :
    Enter prog ctx 307 ⟨C.toU256 :: d :: xs.length.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hlow := t.low
  have hhigh := t.high
  have hxe : xs = num room.toNat ++ (num number.toNat ++ Encodable.encode effect) := hx
  obtain ⟨e1, e2⟩ := effect_length he
  have h18 : Has xs 18 (Encodable.encode effect) := by
    have := (num_of (num_of (n := room) (has_start (hx.trans (List.append_nil _).symm))).2).2
    exact this
  have hxl : xs.length = 18 + (Encodable.encode effect).length := by
    rw [hxe]
    simp only [List.length_append, num_length]; omega
  have hb : Num xs 18 (effectTag effect) := ⟨(effect_tag effect).1, by
    cases effect <;> exact Has.left h18⟩
  obtain ⟨hp0, hlen0, hhi0, hlo0⟩ := t.length (i := 0) (by omega)
  obtain ⟨hp1, hlen1, hhi1, hlo1⟩ := t.length (i := 1) (by omega)
  obtain ⟨hp2, hlen2, hhi2, hlo2⟩ := t.length (i := 2) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at hp0
  have ln := now.toNat_lt
  have e18 {st : List U256} {M' : Memory} {r : U256} {Q' : Res → Prop} := readUint18_at (Q := Q') (m := M') (s := st) (ret := r) h hb
  have lt := effectTag_lt effect
  generalize hE : (Encodable.encode effect).length = e at *
  cases hroom : c.room with
  | none =>
    have hz : (c.values 0).length = 0 := room_empty.2 hroom
    steps_mem [code 307, code 31, code 32, code 30, hp0, hlen0, hz]
    refine hQ.no ?_ t.extend.extend (by omega)
    simp only [roomLaw, RoomAction.rule, hroom]; rfl
  | some r =>
  obtain ⟨A, B, hA, hB, -, -, hv⟩ := room_split r (hr r hroom)
  have hv0 : c.values 0 = A ++ (num r.members.toNat ++ B) := by
    change cellBytes c.room = _
    rw [hroom, ← hv]
  have hz0 : (c.values 0).length = 205 := by rw [hv0]; simp only [List.length_append, num_length, hA, hB]
  have no (g : ¬ (c.role ≠ none ∧ c.proposal = none ∧ effect.valid)) :
      roomLaw now signer c (.propose room number effect) = none := by
    simp only [roomLaw, RoomAction.rule, hroom, Option.bind_eq_bind, Option.bind_some, g, guard, ite_false]; rfl
  by_cases g1 : c.role = none
  · have hz : (c.values 1).length = 0 := role_empty.2 g1
    steps_mem [code 307, code 31, code 32, code 30, hp0, hp1, hlen0, hlen1, hz0, hz]
    exact hQ.no (no fun g => g.1 g1) t.extend.extend.extend.extend (by omega)
  have hz1 : (c.values 1).length ≠ 0 := mt role_empty.1 g1
  have l1 : (c.values 1).length < 2 ^ 256 := by have := t.free.top; omega
  have l2 : (c.values 2).length < 2 ^ 256 := by have := t.free.top; omega
  by_cases g2 : c.proposal = none
  on_goal 2 =>
    have hz : (c.values 2).length ≠ 0 := mt proposal_empty.1 g2
    steps_mem [code 307, code 31, code 32, code 30, hp0, hp1, hp2, hlen0, hlen1, hlen2, hz0, hz1, hz, zero_test l1, zero_test l2, yes_not,
      yes_eq_zero, not_false_eq_true, not_true_eq_false]
    exact hQ.no (no fun g => g2 g.2.1) t.extend.extend.extend.extend.extend.extend (by omega)
  have hz2 : (c.values 2).length = 0 := proposal_empty.2 g2
  have at20 {q : St} : Ends prog ctx t_1617_c33 q Q ↔ Enter prog ctx 33 q Q := (code 33).symm
  steps_mem [code 307, code 31, code 32, code 36, ↓at20, hp0, hp1, hp2, hlen0, hlen1, hlen2, hz0, hz1, hz2, zero_test l1, yes_not,
      yes_eq_zero, not_false_eq_true, not_true_eq_false, e18, and_mask, and_mask']
  have made (hvalid : effect.valid = true) (M : Memory) (tM : Table M f C P c.values) :=
    propose_made (ret := ret) (s := s) (Q := Q) (now := now) tM (congrArg cellBytes hroom) (hr r hroom) he h h18 (hE ▸ hxl) hf fun m' f' P' t' hf' =>
      hQ.yes (c' := { c with proposal := some ⟨effect, r.ruleFor effect, now, r.members, 0, 0, 0, .pending⟩ }) (P := P') (by
        simp only [roomLaw, RoomAction.rule, hroom, Option.bind_eq_bind, Option.bind_some, g1, g2, hvalid, ne_eq, not_false_eq_true, and_self, guard, ite_true]; rfl)
        (Eq.mp (congrArg (Table _ _ _ _) (funext fun i => by
          match i with
          | 2 => exact (proposal_bytes ⟨effect, r.ruleFor effect, now, r.members, 0, 0, 0, .pending⟩).symm
          | 0 | 1 | 3 | _ + 4 => rfl)) t') hf'
  rw [Nat.mod_eq_of_lt (show effectTag effect < 2 ^ 64 by omega)]
  cases effect with
  | charter hash exit rule rule' =>
    simp only [effectTag, not_true_eq_false, ite_false]
    have hs : hash.size = 32 := he
    have key : Has xs 97 (Encodable.encode rule ++ (Encodable.encode rule' ++ [])) := by
      rw [show xs = (num room.toNat ++ (num number.toNat ++ (num 0 ++ (Encodable.encode hash ++ Encodable.encode exit)))) ++
        (Encodable.encode rule ++ (Encodable.encode rule' ++ [])) by rw [hxe]; simp only [List.append_assoc, List.append_nil]; rfl]
      exact has_after (by simp only [List.length_append, num_length, bytes_length, address_length, hs])
    obtain ⟨r1, h2⟩ := rule_of key
    have r2 := (rule_of h2).1
    have at23 {q : St} : Ends prog ctx t_1764_c36 q Q ↔ Enter prog ctx 36 q Q := (code 36).symm
    steps_mem [↓at23, rule97_enter h r1, rule151_enter h r2, yes_eq_zero]
    by_cases g3 : rule.valid = true
    on_goal 2 =>
      simp only [g3]
      steps_mem [code 36, code 33, code 35]
      exact hQ.no (no fun g => g3 (Bool.and_eq_true_iff.1 g.2.2).1) t.extend.extend.extend.extend.extend.extend (by omega)
    by_cases g4 : rule'.valid = true
    on_goal 2 =>
      simp only [g3, g4, not_true_eq_false, ite_false]
      steps_mem [code 36, code 33, code 35]
      exact hQ.no (no fun g => g4 (Bool.and_eq_true_iff.1 g.2.2).2) t.extend.extend.extend.extend.extend.extend (by omega)
    simp only [g3, g4, yes_true, not_true_eq_false, ite_false]
    have at20 {q : St} : Ends prog ctx t_1617_c33 q Q ↔ Enter prog ctx 33 q Q := (code 33).symm
    steps_mem [code 36, ↓at20]
    exact made (Bool.and_eq_true_iff.2 ⟨g3, g4⟩) _ t.extend.extend.extend.extend.extend.extend
  | officers =>
    simp only [effectTag, show ¬ 1 = 0 by omega, not_false_eq_true, ite_true, ite_false]
    exact made rfl _ t.extend.extend.extend.extend.extend.extend
  | payout =>
    simp only [effectTag, show ¬ 2 = 0 by omega, not_false_eq_true, ite_true, ite_false]
    exact made rfl _ t.extend.extend.extend.extend.extend.extend
  | deal =>
    simp only [effectTag, show ¬ 3 = 0 by omega, not_false_eq_true, ite_true, ite_false]
    exact made rfl _ t.extend.extend.extend.extend.extend.extend

end Knomosis.StepLaws
