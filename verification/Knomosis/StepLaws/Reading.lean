-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Pools
import Knomosis.StepLaws.Rounds
import Knomosis.StepLaws.Request
import Knomosis.StepVMRoot.Before

/-!
Knomosis.StepLaws.Reading: how `KnomosisStepLaws` reads the pool, the round
and the order of a swap from the opened cells (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws
open Knomosis.StepVMRoot hiding prog code
open LegalKernel.Encoding LegalKernel.Swaps

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f p : Nat}
  {k signer pos n : Nat} {turn w ord : U256} {xs : Bytes} {cs : Nat → Raw × Bytes} {room : Prop} [Decidable room] {T : List U256}

/-- The stack while the cells of a swap are read: the request at `w`, the pool at `p`, and what the round and the order hold. -/
def turning (l n : Nat) (turn w ord : U256) (p i orders amount : Nat) (T : List U256) : List U256 :=
  i.toU256 :: (p + 64).toU256 :: (p + 32).toU256 :: (p + 96).toU256 :: turn :: (p + 256).toU256 :: orders.toU256 :: amount.toU256 ::
    w :: ord :: (cellsAt l).toU256 :: n.toU256 :: p.toU256 :: Nat.toU256 128 :: T

set_option maxRecDepth 8000 in
/-- **Before the swap cells are read**: a request, and a pool and a round that are empty. -/
theorem swap_enter {P : Nat → Nat} {v : Nat → List UInt8} {q : Nat} {R : Request} (h : Question ctx k xs signer pos cs n room) (hk : k = 33 ∨ k = 34 ∨ k = 44) (hs : signer < 2 ^ 64)
    (hn : n ≤ 64) (hf : f + 2 ^ 20 < 2 ^ 63) (t : Table m f 128 P v) (A : Requests ctx k xs signer q m f R) {r e : U256} {T : List U256}
    (hQ : ∀ M w p, f ≤ w → w + 160 ≤ p → p ≤ f + 320 → RequestAt M w R → Grown m M f (p + 384) → Four M p 0 (p + 128) 0 0 → Four M (p + 128) 0 0 0 0 → Four M (p + 256) 0 0 0 0 →
      Enter prog ctx 218 ⟨turning xs.length n (pos.toU256 / Nat.toU256 3272) w.toU256 (yes (k ≠ 34)) p 0 0 0 (r :: e :: T), M⟩ Q) :
    Enter prog ctx 222 ⟨n.toU256 :: asked xs.length n pos q r e T, m⟩ Q := by
  have hsh := h.short
  have hlt : (Nat.toU256 n).ltCheck (Nat.toU256 n) = 0 := by rw [lt_zero (by omega) (by omega)]
  have fields {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := string_enter (ctx := ctx) (m := M) (ret := r) (s := s')
    (Q := Q') (b := 132) (a := 164) (o := 256) hsh h.fields (by omega) h.size h.inside
  have kd {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := byte_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
    h.kind (by decide) (show k < 256 by omega)
  have acc {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := account_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
    h.signer (by decide) hs
  have at3 {q : St} : Ends prog ctx t_0339_c3 q Q ↔ Enter prog ctx 3 q Q := (code 3).symm
  have at4 {q : St} : Ends prog ctx t_038d_c4 q Q ↔ Enter prog ctx 4 q Q := (code 4).symm
  have l26 : k.toU256.ltCheck (Nat.toU256 26) = yes (k < 26) := yes_lt (by omega) (by omega)
  have l35 : k.toU256.ltCheck (Nat.toU256 35) = yes (k < 35) := yes_lt (by omega) (by omega)
  have g31 : k.toU256.gtCheck (Nat.toU256 31) = yes (31 < k) := yes_lt (by omega) (by omega)
  have g42 : k.toU256.gtCheck (Nat.toU256 42) = yes (42 < k) := yes_lt (by omega) (by omega)
  have b' : k.toU256.and (Nat.toU256 255) = k.toU256 := kind_byte' (by omega)
  have b : (Nat.toU256 255).and k.toU256 = k.toU256 := kind_byte (by omega)
  suffices go : ∀ g, Enter prog ctx 4 ⟨g :: yes False :: q.toU256 :: Nat.toU256 132 :: (pos.toU256 / Nat.toU256 3272).and (Nat.toU256 1 <<< 64 - Nat.toU256 1) ::
      (cellsAt xs.length).toU256 :: n.toU256 :: pos.toU256 / Nat.toU256 3272 :: Nat.toU256 128 :: r :: e :: T, m⟩ Q by
    obtain hk | hk : k < 35 ∨ k = 44 := by omega
    · steps_mem [code 222, asked, hlt, kd, b, b', l35, hk, yes_not, yes_eq_zero, not_not, not_true_eq_false, not_false_eq_true, ↓reduceIte, ↓at3, code 3, l26, show ¬ k < 26 by omega, g31, show 31 < k by omega, ↓at4]
      exact go _
    · steps_mem [code 222, asked, hlt, kd, b, b', l35, show ¬ k < 35 by omega, yes_not, yes_eq_zero, not_not, not_true_eq_false, not_false_eq_true, ↓reduceIte, ↓at3, code 3, g42, show 42 < k by omega, l26, show ¬ k < 26 by omega, g31, show 31 < k by omega, ↓at4]
      exact go _
  intro g
  steps_mem [code 4, yes_eq_zero, not_false_eq_true, ↓reduceIte, kd, b, b', Nat.toU256_add_toU256, Nat.reduceAdd, fields, acc]
  refine A _ _ _ fun M w f' g hw hw' hf' hR => ?_
  steps_mem [g.free.ptr, four_enter (show f' + 128 < 2 ^ 64 by omega)]
  have hf0 := t.free.low
  refine round_enter (f := f' + 128) ⟨?_, by omega, by omega, ?_⟩ (by omega) fun M1 g1 r1 => ?_
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · simp (disch := omega) only [wordAt_other, wordAt_extend, g.free.zero]
  steps_mem [Nat.toU256_add_toU256]
  refine round_enter (f := f' + 256) ⟨?_, by omega, by omega, ?_⟩ (by omega) fun M2 g2 r2 => ?_
  · simp (disch := omega) only [wordAt_other, g1.free.ptr]
  · simp (disch := omega) only [wordAt_other, wordAt_other, g1.free.zero]
  have k1 : Same M M2 f (f' - f) := by
    refine .trans (.trans ?_ (g1.same.part (by omega) (by omega))) (.trans ?_ (g2.same.part (by omega) (by omega)))
    · untouched
    · untouched
  have k2 : Same M M2 96 (f' - 96) := by
    refine .trans (.trans ?_ (g1.same.part (Nat.le_refl _) (by omega))) (.trans ?_ (g2.same.part (Nat.le_refl _) (by omega)))
    · untouched
    · untouched
  steps_mem []
  have := hQ M2 w f' hw hw' hf' (hR.same (k1.part hw (by omega))) ⟨g2.free, by omega, g.same.trans (k2.part (Nat.le_refl _) (by omega))⟩ ?_ ?_ r2
  rw [code 218] at this
  revert this
  have e0 : (Nat.toU256 0).ltCheck n.toU256 = Nat.toU256 (if 0 < n then 1 else 0) := (yes_lt (by omega) (by omega)).trans (by unfold yes; split <;> rfl)
  have e1 : (Nat.toU256 (if k = 34 then 1 else 0)).eqCheck 0 = yes (k ≠ 34) := by
    by_cases h34 : k = 34
    · subst h34; decide +kernel
    · simp only [h34, ite_false, ne_eq, not_false_eq_true]; decide +kernel
  steps [turning, e0, e1]
  exact id
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g2.same.wordAt (by omega) (by omega)]
    · simp (disch := omega) only [wordAt_other]
      rw [g1.same.wordAt (by omega) (by omega)]
      simp (disch := omega) only [wordAt_same]
    all_goals simp (disch := omega) only [wordAt_other, wordAt_same]
  · exact (r1.same (by untouched)).same (g2.same.part (by omega) (by omega))

/-! ### One cell -/

/-- **A balance**, or no answer. -/
theorem decode_enter {ys : List UInt8} (h : Held m f p ys) (hf : f < 2 ^ 63) (hp : p + 32 + ys.length ≤ f)
    (no : amountOf ys = none → ∀ z, Q (.reverted z))
    (yes : ∀ v M, amountOf ys = some v → Same m M 0 f → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 215 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have bad {M : Memory} {s' : List U256} (hx : ¬ IsAmount ys) : Enter prog ctx 26 ⟨s', M⟩ Q := by
    steps [code 26]
    exact no (amountOf_none hx) _
  steps_mem [code 215, h.str.1]
  refine check (sub_zero (by omega) (by omega)) (fun hc => bad fun e => hc e.1) fun h33 => ?_
  have hb (i : Nat) (hi : i < 33) := h.str.2 i (by omega)
  have top : m.wordAt (p + 32) >>> 248 = (ys.getD 0 0).toNat.toU256 := eq_word (by
    rw [U256.toNat_shiftRight, word_top, wordAt_getD _ _ (by omega), hb 0 (by omega)])
  rw [h33, ite_eq_left (by decide +kernel), top]
  refine check (tag_sub (t := 6)) (fun hc => bad fun e => hc e.2) fun h6 => ?_
  steps [reverse_enter]
  have hamt := amountOf_some (w := m.wordAt (p + 33)) ⟨h33, h6⟩ fun i hi => by
    rw [wordAt_getD _ _ hi, show p + 33 + i = p + 32 + (i + 1) by omega, hb _ (by omega)]
  rw [show reverse (m.wordAt (p + 33)) = (reverse (m.wordAt (p + 33))).toNat.toU256 from eq_word rfl]
  exact yes _ _ hamt (by untouched)

set_option maxRecDepth 8000 in
/-- **A cell's kind and value**; a balance is one, or there is no answer. -/
theorem taken_enter {i j l orders amount : Nat} (h : Question ctx k xs signer pos cs n room) (hl : l = xs.length) (hi : i < n)
    (hj : (cs i).1.1 = j.toU256) (hj' : j < 256) (hlen : (cs i).2.length < 2 ^ 25) (hf : Free m f) (hff : f + 2 ^ 26 < 2 ^ 63)
    (no : j = 0 → amountOf (cs i).2 = none → ∀ z, Q (.reverted z))
    (hQ : (j = 0 → ∃ v, amountOf (cs i).2 = some v) → ∀ M f', f' ≤ f + 2 ^ 26 → Grown m M f f' →
      Enter prog ctx 5 ⟨j.toU256 :: p.toU256 :: (cs i).2.length.toU256 :: (cellPlace l cs n i + 160).toU256 :: turning l n turn w ord p i
        orders amount T, M⟩ Q) :
    Enter prog ctx 218 ⟨turning l n turn w ord p i orders amount T, m⟩ Q := by
  subst hl
  have hs := h.short
  have hc := h.places
  have hin := h.high i hi
  have hO : cellsAt xs.length ≤ cellPlace xs.length cs n i := by unfold cellPlace; omega
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  have kind {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := byte_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
    ((h.cellKind i hi).trans hj) (by omega) hj'
  have at2 {q : St} : Ends prog ctx t_04b2_c5 q Q ↔ Enter prog ctx 5 q Q := (code 5).symm
  have e : j.toU256.and (Nat.toU256 255) = j.toU256 := kind_byte' hj'
  have e' : (Nat.toU256 255).and j.toU256 = j.toU256 := kind_byte hj'
  refine (code 218).2 ?_
  steps [turning]
  rw [ite_eq_right hlt]
  steps [h.opened hi, kind, Nat.toU256_add_toU256, h.string hi, e, e', ↓at2]
  by_cases h0 : j = 0
  swap
  · rw [ite_eq_left (by rw [U256.eqCheck_eq_zero_iff, ← word_zero, ne_eq, word_inj (by omega) (by omega)]; exact h0)]
    exact hQ (absurd · h0) m f (by omega) ⟨hf, Nat.le_refl _, fun _ _ _ => rfl⟩
  subst h0
  rw [ite_eq_right (by decide +kernel)]
  refine copy_enter hf (by omega) (by omega) (e := ctx.calldata.length) (by omega) (by omega) fun M g hv => ?_
  rw [slice_bytes (h.held i hi) (by omega)] at hv
  steps []
  refine decode_enter hv (by omega) (by omega) (fun hc z => ?_) fun v M' hv' hs' => ?_
  · steps []
    exact no rfl hc z
  steps [↓at2]
  have hlow := g.free.low
  refine hQ (fun _ => ⟨v, hv'⟩) M' _ (by omega) (g.trans hf ⟨⟨?_, g.free.low, g.free.top, ?_⟩, Nat.le_refl _, hs'.part (by omega) (by omega)⟩)
  · rw [hs'.wordAt (by omega) (by omega)]; exact g.free.ptr
  · rw [hs'.wordAt (by omega) (by omega)]; exact g.free.zero

/-- **The pool and the round in memory**, while they are read. -/
structure Drafted (m : Memory) (p : Nat) (q : Pool) (r : Round) : Prop where
  /-- The pool. -/
  pool : Four m p q.number.toNat (p + 128) q.owedX q.owedY
  /-- Its last round. -/
  last : Four m (p + 128) q.round.x q.round.y q.round.tx q.round.ty
  /-- The round of the action. -/
  mine : Four m (p + 256) r.x r.y r.tx r.ty

/-- What a cell of kind `j` and value `v` leaves of the pool, the round's record and the order's amount. -/
def Takes (j : Nat) (v : List UInt8) (d d' : Pool × RoundRecord × Nat) : Prop :=
  if j < 19 ∨ 21 < j ∨ v = [] then d' = d
  else if j = 19 then ∃ q : Pool, Pool.fieldsBounded q ∧ v = Encodable.encode q ∧ d' = (q, d.2)
  else if j = 20 then ∃ r : RoundRecord, Round.fieldsBounded r.round ∧ v = Encodable.encode r ∧ d' = (d.1, r, d.2.2)
  else ∃ a : Order, a.amount < sizeLimit ∧ v = Encodable.encode a ∧ d' = (d.1, d.2.1, a.amount)

/-- Memory once the pool's cell is read. -/
theorem pool_drafted {q : Pool} {r : Round} {u x y tx ty ox oy : Nat} (hm : Drafted m p q r) :
    let M := (((((((m.write p u.toU256.toBytes).extend (p + 32) 32).write (p + 128) x.toU256.toBytes).write (p + 128 + 32) y.toU256.toBytes).write
      (p + 128 + 64) tx.toU256.toBytes).write (p + 128 + 96) ty.toU256.toBytes).write (p + 64) ox.toU256.toBytes).write (p + 96) oy.toU256.toBytes
    Four M p u (p + 128) ox oy ∧ Four M (p + 128) x y tx ty ∧ Four M (p + 256) r.x r.y r.tx r.ty ∧ Same m M 0 p := by
  intro M
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, by simp only [M]; unwritten⟩ <;>
    simp (disch := omega) only [M, wordAt_other, wordAt_same, wordAt_extend]
  · exact hm.pool.two
  · exact hm.mine.one
  · exact hm.mine.two
  · exact hm.mine.three
  · exact hm.mine.four

/-- **An order's cell**, or no answer. -/
theorem order_enter {i l : Nat} {v : List UInt8} {d a : U256} {p1 p2 p3 p4 o : U256} (hv : BytesIn ctx d v) (hv0 : v ≠ [])
    (no : (¬ ∃ a : Order, a.amount < sizeLimit ∧ v = Encodable.encode a) → ∀ z, Q (.reverted z))
    (yes : ∀ a : Order, a.amount < sizeLimit → v = Encodable.encode a →
      Enter prog ctx 218 ⟨(i + 1).toU256 :: p1 :: p2 :: p3 :: turn :: p4 :: o :: a.amount.toU256 :: w :: ord ::
        (cellsAt l).toU256 :: n.toU256 :: p.toU256 :: Nat.toU256 128 :: T, m⟩ Q) :
    Ends prog ctx t_055a_c7 ⟨o :: 0 :: v.length.toU256 :: i.toU256 :: p1 :: p2 :: p3 :: turn :: p4 :: d :: a :: w :: ord ::
        (cellsAt l).toU256 :: n.toU256 :: p.toU256 :: Nat.toU256 128 :: T, m⟩ Q := by
  have hs := hv.short
  have hh := hv.high
  have at93 {q : St} : Ends prog ctx t_058a_c7 q Q ↔ Enter prog ctx 219 q Q := (code 219).symm
  have at92 {q : St} : Ends prog ctx t_0432_c218 q Q ↔ Enter prog ctx 218 q Q := (code 218).symm
  have h0 : v.length ≠ 0 := fun e => hv0 (List.length_eq_zero_iff.1 e)
  have hz : (Nat.toU256 v.length).eqCheck 0 = 0 := by rw [zero_test (by omega), yes_eq_zero]; exact h0
  steps [t_055a_c7, ↓at93]
  rw [ite_eq_left hz, ite_eq_left hz]
  have ht := (tagged_iff (o := 0) (t := 6) (k := 32) hv (by omega)).1.mt
  have ht' := (tagged_iff (o := 0) (t := 6) (k := 32) hv (by omega)).2
  have h6 : (∃ a' : Order, a'.amount < sizeLimit ∧ v = Encodable.encode a') → 33 ≤ v.length ∧ v.getD 0 0 = 6 := fun ⟨a', h⟩ => by
    have := (tagged_iff (o := 0) (t := 6) (k := 32) hv (by omega)).1 ⟨_, (order_at.2 h).1.1⟩
    exact ⟨by omega, this.2⟩
  have has (a' : Order) (h : a'.amount < sizeLimit ∧ v = Encodable.encode a') : Small v 0 a'.amount ∧ 33 = v.length := order_at.2 h
  have p2 := (place hv (o := 1) (by omega)).1
  have p3 := tag_word hv (Nat.pos_of_ne_zero h0)
  rw [Nat.add_zero] at p3
  rw [show Bytes.toU256 (List.sliceD ctx.calldata d.toNat 32 0) = wordOf ctx d.toNat from rfl, p3, p2]
  simp only [tag_add]
  refine check Iff.rfl (fun hc => no (fun h => hc (h6 h).2) _) fun h2 => ?_
  refine check (gt_zero (by omega) (by omega)) (fun hc => no (fun h => hc (h6 h).1) _) fun h3 => ?_
  obtain ⟨u, hu⟩ := ht' ⟨by omega, h2⟩
  have hlow := hu.1
  have hlast : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have hg := hu.gather hv (by omega)
  rw [Nat.add_zero] at hg
  refine (gather202 32 0 rfl).2 ?_
  have hw : Nat.toU256 1 <<< 112 = Nat.toU256 (2 ^ 112) := by decide +kernel
  steps [code 219, hlast, ↓reduceIte, hg, hw]
  refine check (inside_check (by omega) (by omega)) (fun hc => no (fun ⟨a', h⟩ => hc (hu.inj (has a' h).1.1 ▸ (has a' h).1.2)) _) fun h4 => ?_
  refine consumed_enter (by omega) (by omega) (fun hc z => ?_) fun hc => ?_
  · steps []
    exact no (fun ⟨a', h⟩ => hc (has a' h).2) z
  steps [↓at92, Nat.toU256_add_toU256]
  have hq := order_at (a := ⟨u⟩).1 ⟨⟨hu, h4⟩, hc⟩
  exact yes _ hq.1 hq.2

set_option maxRecDepth 8000 in
/-- **A swap cell**: the pool, the round or the order in it, or no answer. -/
theorem kept_enter {i j l a : Nat} {q : Pool} {r : RoundRecord} {v : List UInt8} {d : U256} (hj : j < 256) (hv : BytesIn ctx d v)
    (hp : p + 384 < 2 ^ 64) (hl : 128 ≤ p) (hm : Drafted m p q r.round)
    (no : (∀ d', ¬ Takes j v (q, r, a) d') → ∀ z, Q (.reverted z))
    (hQ : ∀ M q' r' a', Takes j v (q, r, a) (q', r', a') → Drafted M p q' r'.round → Same m M 0 p →
      Enter prog ctx 218 ⟨turning l n turn w ord p (i + 1) r'.orders.toNat a' T, M⟩ Q) :
    Enter prog ctx 5 ⟨j.toU256 :: p.toU256 :: v.length.toU256 :: d :: turning l n turn w ord p i r.orders.toNat a T, m⟩ Q := by
  have at3 {q : St} : Ends prog ctx t_04c4_c7 q Q ↔ Enter prog ctx 7 q Q := (code 7).symm
  have at92 {q : St} : Ends prog ctx t_0432_c218 q Q ↔ Enter prog ctx 218 q Q := (code 218).symm
  have hs := hv.short
  have hh := hv.high
  have hn : (v.length.toU256).eqCheck 0 = yes (v = []) := by
    rw [← word_zero, yes_eq (by omega) (by omega)]; exact yes_iff List.length_eq_zero_iff
  have hlt : j.toU256.ltCheck (Nat.toU256 19) = yes (j < 19) := yes_lt (by omega) (by omega)
  have hlt' : j.toU256.ltCheck (Nat.toU256 22) = yes (j < 22) := yes_lt (by omega) (by omega)
  have at2 {q : St} : Ends prog ctx t_04bd_c6 q Q ↔ Enter prog ctx 6 q Q := (code 6).symm
  suffices go : Enter prog ctx 7 ⟨yes (j < 19 ∨ 21 < j ∨ v = []) :: j.toU256 :: p.toU256 :: v.length.toU256 :: d ::
      turning l n turn w ord p i r.orders.toNat a T, m⟩ Q by
    refine (code 5).2 ?_
    steps [hlt, hlt', hn, ↓at3, ↓at2, yes_not, yes_eq_zero, not_not]
    have on {c : Prop} [Decidable c] (hc : c) : (yes c).eqCheck 0 = 0 := by rw [yes_not, yes_eq_zero, not_not]; exact hc
    have off {c : Prop} [Decidable c] (hc : ¬ c) : ¬ (yes c).eqCheck 0 = 0 := by rw [yes_not, yes_eq_zero, not_not]; exact hc
    by_cases h : j < 19
    · rw [ite_eq_left h]
      refine (code 6).2 ?_
      steps [↓at3, h]
      rw [ite_eq_left (on trivial)]
      rwa [yes_congr (show True ↔ j < 19 ∨ 21 < j ∨ v = [] by simp only [h, true_or])]
    · rw [ite_eq_right h]
      refine (code 6).2 ?_
      steps [hn, ↓at3]
      by_cases h' : j < 22
      · rwa [ite_eq_right (off (not_not.2 h')), yes_congr (show v = [] ↔ j < 19 ∨ 21 < j ∨ v = [] by simp only [h, show ¬ 21 < j by omega, false_or])]
      · rwa [ite_eq_left (on h'), yes_congr (show ¬ j < 22 ↔ j < 19 ∨ 21 < j ∨ v = [] by simp only [h', show 21 < j by omega, true_or, or_true, not_false_eq_true])]
  refine (code 7).2 ?_
  steps [yes_eq_zero]
  by_cases hskip : j < 19 ∨ 21 < j ∨ v = []
  · rw [ite_eq_right (not_not.2 hskip)]
    steps [turning, code 220, ↓at92, Nat.toU256_add_toU256]
    exact hQ m q r a (by rw [Takes, ite_eq_left hskip]) hm fun _ _ _ => rfl
  rw [ite_eq_left hskip]
  have h20' : (Nat.toU256 20).eqCheck j.toU256 = yes (j = 20) := (yes_eq (by omega) (by omega)).trans (yes_iff eq_comm)

  by_cases h19 : j = 19
  · subst h19
    rw [ite_eq_left (by decide +kernel)]
    have fails (hc : ¬ ∃ q : Pool, Pool.fieldsBounded q ∧ v = Encodable.encode q) (z : Bytes) : Q (.reverted z) := by
      refine no (fun d' h => hc ?_) z
      rw [Takes, ite_eq_right hskip, ite_eq_left rfl] at h
      obtain ⟨q', h1, h2, -⟩ := h
      exact ⟨q', h1, h2⟩
    steps [turning]
    refine readUint_enter hv (Nat.zero_le v.length) (fun hc z => ?_) fun u hu => ?_
    · steps []
      exact fails (fun ⟨q', h⟩ => hc ⟨_, (pool_at.2 h).1⟩) z
    obtain ⟨u, rfl⟩ := uint64_of hu.1
    have hu' := hu.le
    have hp2 : (m.write p u.toNat.toU256.toBytes).wordAt (p + 32) = (p + 128).toU256 := by rw [wordAt_other (by omega)]; exact hm.pool.two
    have hp2' : (m.write p u.toNat.toU256.toBytes).wordAt (32 + p) = (p + 128).toU256 := by rw [Nat.add_comm]; exact hp2
    steps_mem [low64 hu.1, low64' hu.1, hp2, hp2']
    refine readRound_enter hv (by omega) (by omega) (fun hc z => ?_) fun x y tx ty hx hy htx hty => ?_
    · steps []
      exact fails (fun ⟨q', h⟩ => hc ⟨_, _, _, _, (pool_at.2 h).2.1⟩) z
    steps_mem []
    refine readAmount_enter hv hty.1.le (fun hc z => ?_) fun ox hox => ?_
    · steps []
      exact fails (fun ⟨q', h⟩ => hc ⟨_, (pool_at.2 h).2.2.1⟩) z
    steps_mem []
    refine readAmount_enter hv hox.le (fun hc z => ?_) fun oy hoy => ?_
    · steps []
      exact fails (fun ⟨q', h⟩ => hc ⟨_, (pool_at.2 h).2.2.2.1⟩) z
    have hoy' := hoy.le
    steps_mem []
    refine consumed_enter (by omega) (by omega) (fun hc z => ?_) fun hc => ?_
    · steps []
      exact fails (fun ⟨q', h⟩ => hc (pool_at.2 h).2.2.2.2) z
    steps [↓at92, Nat.toU256_add_toU256]
    have hq := pool_at (p := ⟨u, ⟨x, y, tx, ty⟩, ox, oy⟩).1 ⟨hu, ⟨hx, hy, htx, hty⟩, hox, hoy, hc⟩
    have hd := pool_drafted (u := u.toNat) (x := x) (y := y) (tx := tx) (ty := ty) (ox := ox) (oy := oy) hm
    refine hQ _ ⟨u, ⟨x, y, tx, ty⟩, ox, oy⟩ r a ?_ ⟨hd.1, hd.2.1, hd.2.2.1⟩ hd.2.2.2
    rw [Takes, ite_eq_right hskip, ite_eq_left rfl]
    exact ⟨_, hq.1, hq.2, rfl⟩
  rw [ite_eq_right (by rw [sub_zero (by omega) (by omega)]; exact h19)]
  obtain ⟨T, hT⟩ : ∃ T, T = t_055a_c7 := ⟨_, rfl⟩
  steps [turning, ← hT]
  subst hT
  by_cases h20 : j = 20
  · subst h20
    rw [ite_eq_left (by decide +kernel)]
    have fails (hc : ¬ ∃ r : RoundRecord, Round.fieldsBounded r.round ∧ v = Encodable.encode r) (z : Bytes) : Q (.reverted z) := by
      refine no (fun d' h => hc ?_) z
      rw [Takes, ite_eq_right hskip, ite_eq_right (by decide), ite_eq_left rfl] at h
      obtain ⟨r', h1, h2, -⟩ := h
      exact ⟨r', h1, h2⟩
    refine readRound_enter hv (Nat.zero_le v.length) (by omega) (fun hc z => ?_) fun x y tx ty hx hy htx hty => ?_
    · steps []
      exact fails (fun ⟨q', h⟩ => hc ⟨_, _, _, _, (record_at.2 h).1⟩) z
    steps_mem []
    refine readUint_enter hv hty.1.le (fun hc z => ?_) fun u hu => ?_
    · steps []
      exact fails (fun ⟨q', h⟩ => hc ⟨_, (record_at.2 h).2.1⟩) z
    obtain ⟨u, rfl⟩ := uint64_of hu.1
    have hu' := hu.le
    steps_mem []
    refine consumed_enter (by omega) (by omega) (fun hc z => ?_) fun hc => ?_
    · steps []
      exact fails (fun ⟨q', h⟩ => hc (record_at.2 h).2.2) z
    steps [↓at92, Nat.toU256_add_toU256]
    have hq := record_at (r := ⟨⟨x, y, tx, ty⟩, u⟩).1 ⟨⟨hx, hy, htx, hty⟩, hu, hc⟩
    refine hQ _ q ⟨⟨x, y, tx, ty⟩, u⟩ a ?_ ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ (by untouched)
    · rw [Takes, ite_eq_right hskip, ite_eq_right (by decide), ite_eq_left rfl]
      exact ⟨_, hq.1, hq.2, rfl⟩
    all_goals simp (disch := omega) only [wordAt_other, wordAt_same]
    · exact hm.pool.one
    · exact hm.pool.two
    · exact hm.pool.three
    · exact hm.pool.four
    · exact hm.last.one
    · exact hm.last.two
    · exact hm.last.three
    · exact hm.last.four
  rw [ite_eq_right (by rw [h20', yes_not', yes_eq_zero, not_not]; exact h20)]
  refine order_enter hv (fun e => hskip (.inr (.inr e))) (fun hc => no fun d' h => hc ?_) fun a' h1 h2 => ?_
  · rw [Takes, ite_eq_right hskip, ite_eq_right h19, ite_eq_right h20] at h
    obtain ⟨r', h1, h2, -⟩ := h
    exact ⟨r', h1, h2⟩
  refine hQ m q r a'.amount ?_ hm fun _ _ _ => rfl
  rw [Takes, ite_eq_right hskip, ite_eq_right h19, ite_eq_right h20]
  exact ⟨_, h1, h2, rfl⟩

/-! ### The loop -/

/-- What the first cells leave of the pool, the round's record and the order's amount. -/
def Drew (cs : Nat → Raw × Bytes) : Nat → Pool × RoundRecord × Nat → Prop
  | 0, d => d = (⟨0, .zero, 0, 0⟩, ⟨.zero, 0⟩, 0)
  | i + 1, d' => ∃ d, Drew cs i d ∧ Takes (cs i).1.1.toNat (cs i).2 d d'

set_option maxRecDepth 8000 in
/-- **The loop over the cells of a swap.** -/
theorem draft_enter {l : Nat} (h : Question ctx k xs signer pos cs n room) (hl : l = xs.length) (hn : n ≤ 64) (hj : ∀ i < n, (cs i).1.1.toNat < 256)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25) (hp : 128 ≤ p) (hp' : p ≤ 2 ^ 34)
    (bad : ∀ i < n, (cs i).1.1.toNat = 0 → amountOf (cs i).2 = none → ∀ z, Q (.reverted z))
    (no : ∀ i < n, ∀ d, (∀ d', ¬ Takes (cs i).1.1.toNat (cs i).2 d d') → ∀ z, Q (.reverted z))
    (hQ : ∀ M f' q r a, (∀ i < n, (cs i).1.1.toNat = 0 → ∃ v, amountOf (cs i).2 = some v) → Drew cs n (q, r, a) → Drafted M p q r.round →
      Same m M 96 (p - 96) → Free M f' → p + 384 ≤ f' → f' ≤ 2 ^ 35 →
      Enter prog ctx 218 ⟨turning l n turn w ord p n r.orders.toNat a T, M⟩ Q) :
    ∀ (c i f : Nat) (q : Pool) (r : RoundRecord) (a : Nat) (M : Memory), c + i = n → f ≤ p + 384 + 2 ^ 26 * i → p + 384 ≤ f → Free M f →
      Same m M 96 (p - 96) → Drafted M p q r.round → Drew cs i (q, r, a) → (∀ i' < i, (cs i').1.1.toNat = 0 → ∃ v, amountOf (cs i').2 = some v) →
      Enter prog ctx 218 ⟨turning l n turn w ord p i r.orders.toNat a T, M⟩ Q := by
  intro c
  induction c with
  | zero =>
    intro i f q r a M hi hf hf' hfr hs hd hw hb
    obtain rfl : i = n := by omega
    exact hQ M f q r a hb hw hd hs hfr hf' (by omega)
  | succ c ih =>
    intro i f q r a M hi hf hf' hfr hs hd hw hb
    have hi' : i < n := by omega
    refine taken_enter h hl hi' (eq_word rfl) (hj i hi') (hlen i hi') hfr (by omega) (bad i hi') fun hv M1 f1 hf1 g1 => ?_
    have hh := h.held i hi'
    rw [← hl] at hh
    have g2 := g1.same
    refine kept_enter (hj i hi') hh (by omega) hp
      ⟨hd.pool.same (g2.part (by omega) (by omega)), hd.last.same (g2.part (by omega) (by omega)), hd.mine.same (g2.part (by omega) (by omega))⟩
      (no i hi' _) fun M2 q' r' a' ht hd' hs' => ?_
    have hle := g1.le
    refine ih (i + 1) f1 q' r' a' M2 (by omega) (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.le_trans hf1 (Nat.add_le_add_right hf _)) (by omega)
      ⟨(hs'.wordAt (by omega) (by omega)).trans g1.free.ptr, g1.free.low, g1.free.top, (hs'.wordAt (by omega) (by omega)).trans g1.free.zero⟩
      ?_ hd' ⟨_, hw, ht⟩ fun i' hi1 => ?_
    · exact (hs.trans (g2.part (by omega) (by omega))).trans (hs'.part (by omega) (by omega))
    · by_cases e : i' = i
      · subst e; exact hv
      · exact hb i' (by omega)

end Knomosis.StepLaws
