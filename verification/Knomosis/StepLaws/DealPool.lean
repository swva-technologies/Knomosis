-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealTable
import Knomosis.StepLaws.DealRead

/-!
Knomosis.StepLaws.DealPool: opening a jury pool and filling a place (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {d ret : U256} {xs : List UInt8} {f f' C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId}

/-- Reading changes nothing. -/
theorem _root_.Knomosis.StepVMRoot.Grown.look {a k : Nat} (h : Grown m m' f f') : Grown m (m'.extend a k) f f' :=
  ⟨h.free.extend.free, h.le, h.same.trans .extend⟩

/-- **What the compiler's checks see of a field that is there**: its place is inside, so is its end, its tag, and what the loop gathers. -/
theorem Tagged.seen {o k n : Nat} {t : UInt8} (hn : Tagged xs o t k n) (h : BytesIn ctx d xs) (hk : k ≤ 32) :
    (o.toU256.ltCheck xs.length.toU256).eqCheck 0 = 0 ∧ (o + 1 + k).toU256.gtCheck xs.length.toU256 = 0 ∧
      wordOf ctx (d + o.toU256).toNat >>> 248 = t.toNat.toU256 ∧ StepVMRoot.gather (wordOf ctx (d + (o + 1).toU256).toNat) k = n.toU256 ∧
      StepVMRoot.gather (wordOf ctx ((o + 1).toU256 + d).toNat) k = n.toU256 := by
  have hs := h.short
  have hh := h.high
  have hl := hn.2.length (by simp)
  rw [List.length_cons, natToBytesLE_length] at hl
  obtain ⟨p1, p2⟩ := place_at h (o := o) (by omega)
  refine ⟨(inside_check (by omega) (by omega)).2 (by omega), (gt_zero (by omega) (by omega)).2 (by omega), ?_, ?_, ?_⟩
  · have e := hn.2.getD (i := 0) (by simp)
    rw [Nat.add_zero] at e
    rw [p1, tag_word h (by omega), e]; rfl
  · rw [U256.add_comm, p2]; exact hn.gather h hk
  · rw [p2]; exact hn.gather h hk

/-- The loop over an amount's bytes ends. -/
theorem full_turn : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel

/-- The test of an amount's tag. -/
theorem six_tag : Nat.toU256 6 - Nat.toU256 6 = 0 := by decide +kernel

gather_of 32 330 gather330

/-- **The amount at the ninth byte.** -/
theorem amount9_enter {n : Nat} (h : BytesIn ctx d xs) (hn : Tagged xs 9 6 32 n) (hQ : Q (.returned ⟨Nat.toU256 42 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 311 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_353c_c311 q Q ↔ Enter prog ctx 330 q Q := (code 330).symm
  obtain ⟨h1, h2, h3, h4, h5⟩ := hn.seen h (Nat.le_refl _)
  replace h3 : _ = Nat.toU256 6 := h3
  simp only [Nat.reduceAdd] at h2 h4 h5
  steps [code 311, ↓at_loop, h1, h2, h3, six_tag]
  refine (gather330 32 0 rfl).2 ?_
  steps [code 330, full_turn, ↓reduceIte, h4, h5]
  exact hQ

/-- The loop over the bytes of the amount after it. -/
theorem gather328 {w x0 x1 x2 x3 : U256} (k : Nat) : ∀ i, i + k = 32 →
    (Enter prog ctx 328 ⟨i.toU256 :: x0 :: gather w i :: x1 :: x2 :: x3 :: w :: s, m⟩ Q ↔
      Enter prog ctx 328 ⟨Nat.toU256 32 :: x0 :: gather w 32 :: x1 :: x2 :: x3 :: w :: s, m⟩ Q) := by
  induction k with
  | zero =>
    intro i hi
    have h8 : i = 32 := by omega
    subst h8
    exact Iff.rfl
  | succ k ih =>
    intro i hi
    rw [← ih (i + 1) (by omega), gather, code 328]
    generalize gather w i = g
    have hlt : ¬ i.toU256.ltCheck (Nat.toU256 32) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
      rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
    steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)]

/-- A pool's length. -/
theorem juryPool_length (q : JuryPool) : (Encodable.encode q).length = 117 := by
  have e : Encodable.encode q = Encodable.encode q.keeper ++ (Encodable.encode q.places ++ (encodeAmount q.maxDeal ++
    (encodeAmount q.maxOpen ++ encodeAmount q.opened))) := rfl
  rw [e]; simp only [List.length_append, amount_length, number_length]

/-- What the fields of an opened pool are. -/
theorem openPool_fields {pool : PoolId} {x y : Amount} (hx : xs = Codec.dealAction.encodeFields (.openPool pool x y)) (h1 : x < 2 ^ 256) (h2 : y < 2 ^ 256) :
    Tagged xs 0 0 8 pool.toNat ∧ Tagged xs 9 6 32 x ∧ Tagged xs 42 6 32 y := by
  rw [has_all, encode_deal] at hx
  simp only [has_both, number_length, amount_length, Nat.zero_add, Nat.reduceAdd] at hx
  exact ⟨number_iff.2 hx.1.1, ⟨h1, hx.1.2.1⟩, ⟨h2, hx.1.2.2⟩⟩

/-- **`_openPool`** is the law. -/
theorem openPool_enter {pool : PoolId} {x y : Amount} (w : Desk m f C P v O c) (hv : v = c.values) (h : BytesIn ctx d xs)
    (hx : xs = Codec.dealAction.encodeFields (.openPool pool x y))
    (hb : DealAction.fieldsBounded (.openPool pool x y)) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.openPool pool x y))) :
    Enter prog ctx 303 ⟨C.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hb : x < 2 ^ 112 ∧ y < 2 ^ 112 := hb
  have F := w.table.free
  have hlow := w.table.low; have := w.low; have := w.high
  have ls := signer.toNat_lt
  obtain ⟨hp7, hlen7, hhi7, hlo7⟩ := w.table.length (i := 7) (by omega)
  have hl : (v 7).length < 2 ^ 256 := by have := F.top; omega
  have big {n : Nat} (h : n < 2 ^ 112) : n < 2 ^ 256 := by omega
  obtain ⟨-, x1, x2⟩ := openPool_fields hx (big hb.1) (big hb.2)
  have r5 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} : Enter prog ctx 325 ⟨f.toU256 :: r :: s', M⟩ Q' ↔
      Q' (.returned ⟨s', M.write 64 (f + 160).toU256.toBytes⟩) := by
    have := room_ok (f := f) (n := 160) (by omega)
    steps [code 325, Nat.toU256_add_toU256, this]
    rw [ite_eq_left (by decide +kernel)]
  cases hc : c.pool with
  | some q =>
    have hz : (v 7).length = 117 := by
      subst hv; show (cellBytes c.pool).length = 117
      rw [hc]; exact juryPool_length q
    steps_mem [code 303, code 29, hp7, hlen7, hz]
    exact hQ.no (by simp [dealLaw, hc, guard]) (hv ▸ w.table.extend.extend) (by omega)
  | none =>
    have hz : (v 7).length = 0 := by subst hv; show (cellBytes c.pool).length = 0; rw [hc]; rfl
    steps_mem [code 303, code 29, hp7, hlen7, hz]
    refine amount9_enter h x1 ?_
    steps_mem []
    have at_loop {q : St} : Ends prog ctx t_22a7_c303 q Q ↔ Enter prog ctx 328 q Q := (code 328).symm
    obtain ⟨h1, h2, h3, h4, h5⟩ := x2.seen h (Nat.le_refl _)
    replace h3 : _ = Nat.toU256 6 := h3
    simp only [Nat.reduceAdd] at h2 h4 h5
    steps_mem [↓at_loop, h1, h2, h3, six_tag]
    refine (gather328 31 1 rfl).2 ?_
    steps_mem [code 328, full_turn, ↓reduceIte, h4, h5, F.ptr, r5, low64 ls]
    generalize hM : Memory.write _ (f + 128) _ = M0
    have g0 : Grown m M0 f (f + 160) := F.grow (by omega) (by omega)
      (by rw [← hM]; simp (disch := omega) only [wordAt_other, wordAt_same]) (by rw [← hM]; unwritten)
    have r : Row M0 f (poolWords (some ⟨signer, 0, x, y, 0⟩)) := by
      intro i hi
      have hi' : i < 5 := hi
      rw [← hM]
      obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      all_goals simp (disch := omega) only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, wordAt_other, wordAt_same]
      all_goals rfl
    refine poolValue_enter (q := ⟨signer, 0, x, y, 0⟩) g0.free (by omega) r (by omega) (by omega) ⟨hb.1, hb.2, show 0 < sizeLimit by decide⟩ fun M f' p' g1 l1 l2 k => ?_
    steps_mem []
    exact hQ.yes (c' := { c with pool := some ⟨signer, 0, x, y, 0⟩ }) (by simp only [dealLaw, hc, guard, ite_true]; rfl)
      (w.put (i := 7) (by omega) (g0.trans F g1) k (by omega)).table (by subst hv; exact values_pool) (by omega)

/-- The loop where what it has gathered stands before its count. -/
macro "gather_on" n:num fn:num name:ident : command => `(
  /-- The loop over the bytes of a number. -/
  theorem $name {ctx : Env} {Q : Res → Prop} {m : Memory} {w : U256} {s : List U256} (k : Nat) : ∀ i, i + k = $n →
      (Enter prog ctx $fn ⟨w :: gather w i :: i.toU256 :: s, m⟩ Q ↔ Enter prog ctx $fn ⟨w :: gather w $n :: Nat.toU256 $n :: s, m⟩ Q) := by
    induction k with
    | zero =>
      intro i hi
      have h8 : i = $n := by omega
      subst h8
      exact Iff.rfl
    | succ k ih =>
      intro i hi
      rw [← ih (i + 1) (by omega), gather, code $fn]
      generalize gather w i = g
      have hlt : ¬ i.toU256.ltCheck (Nat.toU256 $n) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
      have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
        rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
      steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)])

gather_on 8 327 gather327

/-- What the fields of a filled place are. -/
theorem setPlace_fields {pool : PoolId} {i juror : UInt64} (hx : xs = Codec.dealAction.encodeFields (.setPlace pool i juror)) :
    Tagged xs 0 0 8 pool.toNat ∧ Tagged xs 9 0 8 i.toNat ∧ Tagged xs 18 0 8 juror.toNat := by
  rw [has_all, encode_deal] at hx
  simp only [has_both, number_length, Nat.zero_add, Nat.reduceAdd] at hx
  exact ⟨number_iff.2 hx.1.1, number_iff.2 hx.1.2.1, number_iff.2 hx.1.2.2⟩

/-- A place's length. -/
theorem place_length (l : Place) : (Encodable.encode l).length = if l.left.isSome then 36 else 27 := by
  have e : Encodable.encode l = Encodable.encode l.actor ++ (Encodable.encode l.since ++ Encodable.encode l.left) := rfl
  rw [e]
  cases h : l.left <;> rfl

/-- What a step read, word by word. -/
theorem Desk.words (w : Desk m f C P v O c) : m.wordAt O = (O + 128).toU256 ∧ m.wordAt (O + 32) = (O + 1088).toU256 ∧
    m.wordAt (32 + O) = (O + 1088).toU256 ∧ m.wordAt (O + 64) = (O + 1248).toU256 ∧ m.wordAt (O + 96) = (c.count.elim 0 (·.toNat)).toU256 :=
  have h := w.opened.head
  ⟨h 0 (by simp), h 1 (by simp), by rw [Nat.add_comm]; exact h 1 (by simp), h 2 (by simp), h 3 (by simp)⟩

/-- The pool's words. -/
theorem Desk.poolWords (w : Desk m f C P v O c) {q : JuryPool} (h : c.pool = some q) : m.wordAt (O + 1088) = q.keeper.toNat.toU256 ∧
    m.wordAt (O + 1120) = q.places.toNat.toU256 ∧ m.wordAt (O + 1152) = q.maxDeal.toU256 ∧ m.wordAt (O + 1184) = q.maxOpen.toU256 ∧
    m.wordAt (O + 1216) = q.opened.toU256 := by
  have w := w.opened.pool
  rw [h] at w
  exact ⟨w 0 (by simp [StepLaws.poolWords]), w 1 (by simp [StepLaws.poolWords]), w 2 (by simp [StepLaws.poolWords]), w 3 (by simp [StepLaws.poolWords]),
    w 4 (by simp [StepLaws.poolWords])⟩

/-- The place's words. -/
theorem Desk.placeWords (w : Desk m f C P v O c) {l : Place} (h : c.place = some l) : m.wordAt (O + 1248) = l.actor.toNat.toU256 ∧
    m.wordAt (O + 1280) = l.since.toNat.toU256 ∧ m.wordAt (O + 1312) = (flagWord l.left.isSome).toU256 ∧
    m.wordAt (O + 1344) = (l.left.elim 0 (·.toNat)).toU256 := by
  have w := w.opened.place
  rw [h] at w
  exact ⟨w 0 (by simp [StepLaws.placeWords]), w 1 (by simp [StepLaws.placeWords]), w 2 (by simp [StepLaws.placeWords]), w 3 (by simp [StepLaws.placeWords])⟩

/-- **The pointer and the length of a value**, whichever way the compiler adds. -/
theorem Desk.value (w : Desk m f C P v O c) (i : Nat) (hi : i < 12) : m.wordAt (C + 32 * i) = (P i).toU256 ∧ m.wordAt (32 * i + C) = (P i).toU256 ∧
    m.wordAt (P i) = (v i).length.toU256 := by
  obtain ⟨h1, h2, -, -⟩ := w.table.length hi
  exact ⟨h1, by rw [Nat.add_comm]; exact h1, h2⟩

/-- **A juror is marked as gone.** -/
theorem left_enter {l : Place} (w : Desk m f C P v O c) (hl : c.place = some l) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' (upd v 8 (Encodable.encode { l with left := some now })) → f' ≤ f + 2 ^ 12 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 62 ⟨(O + 1248).toU256 :: (C + 256).toU256 :: ret :: s,
      (m.write (O + 1248 + 96) now.toNat.toU256.toBytes).write (O + 1248 + 64) (Nat.toU256 1).toBytes⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have t := (w.table.poke (a := O + 1248 + 96) (w := now.toNat.toU256) w.low w.clear (by omega) (by omega)).poke (a := O + 1248 + 64) (w := Nat.toU256 1)
    w.low w.clear (by omega) (by omega)
  obtain ⟨w0, w1, -⟩ := w.placeWords hl
  refine placeValue_enter (l := { l with left := some now }) t.free (by omega) (fun i hi => ?_) (by omega) (by omega) (by omega) fun M f' p' g l1 l2 k =>
    hQ _ _ _ (t.set (i := 8) (by omega) g k (.inl l2)) (by omega)
  have hi' : i < 4 := hi
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals simp (disch := omega) only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, wordAt_other, wordAt_same]
  exacts [w0, w1, rfl, rfl]

/-- The law of a juror who goes. -/
theorem setPlace_gone {pool : PoolId} {i : UInt64} {q : JuryPool} {l : Place} (hc : c.pool = some q) (hl : c.place = some l) :
    dealLaw now signer c (.setPlace pool i 0) = if (signer = q.keeper ∨ signer = l.actor) ∧ l.left = none then
      some { c with place := some { l with left := some now } } else none := by
  simp only [dealLaw, hc, hl, Option.bind_eq_bind, Option.bind_some, ite_true, guard]
  split <;> rfl

/-- The law of a juror who comes. -/
theorem setPlace_come {pool : PoolId} {i juror : UInt64} {q : JuryPool} (hc : c.pool = some q) (hj : juror ≠ 0) :
    dealLaw now signer c (.setPlace pool i juror) =
      if signer = q.keeper ∧ i.toNat + 1 < 2 ^ 64 ∧ (i = q.places ∨ c.place.any (·.free now)) then
        some { c with pool := some { q with places := max q.places (i + 1) }, place := some ⟨juror, now, none⟩ } else none := by
  simp only [dealLaw, hc, Option.bind_eq_bind, Option.bind_some, ite_eq_right hj, guard]
  split <;> rfl

set_option maxRecDepth 8000 in
/-- The pool is written, and the juror's place after it: the memory `m` holds the pool as it is now. -/
theorem fill_then {juror : ActorId} {q : JuryPool} (t : Table m f C P v) (hO : C + 384 ≤ O) (hO' : O + 1376 ≤ f) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hq : JuryPool.fieldsBounded q) (r : Row m (O + 1088) (poolWords (some q)))
    (hQ : ∀ M f' P', Table M f' C P' (upd (upd v 7 (Encodable.encode q)) 8 (Encodable.encode (Place.mk juror now none))) → f' ≤ f + 2 ^ 13 →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 156 ⟨(O + 1088).toU256 :: Nat.toU256 9454 :: (C + 224).toU256 :: now.toNat.toU256 :: (Nat.toU256 1 <<< 64 - Nat.toU256 1) :: juror.toNat.toU256 :: (C + 256).toU256 :: ret :: s, m⟩
      (Then prog ctx t_24ee_c67 Q) := by
  have lj := juror.toNat_lt; have ln := now.toNat_lt; have := t.low
  refine poolValue_enter t.free (by omega) r (by omega) (by omega) hq fun M f' p' g l1 l2 k => ?_
  have t1 := t.set (i := 7) (by omega) g k (.inl l2)
  have := g.le
  have F := t1.free
  simp only [Nat.reduceMul] at t1 F
  have r4 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := four_enter (ctx := ctx) (m := M) (p := f') (ret := r) (s := s') (Q := Q') (by omega)
  steps_mem [F.ptr, r4, low64 lj, low64' lj, low64 ln, low64' ln]
  generalize hM : Memory.write _ (f' + 96) _ = M0
  have g0 : Grown (M.write (C + 224) p'.toU256.toBytes) M0 f' (f' + 128) := F.grow (by omega) (by omega)
    (by rw [← hM]; simp (disch := omega) only [wordAt_other, wordAt_same]) (by rw [← hM]; unwritten)
  refine placeValue_enter (l := ⟨juror, now, none⟩) g0.free (by omega) (fun i hi => ?_) (by omega) (by omega) (by omega) fun M2 f2 p2 g2 l3 l4 k2 =>
    hQ _ _ _ ((t1.grown g0).set (i := 8) (by omega) g2 k2 (.inl l4)) (by omega)
  have hi' : i < 4 := hi
  rw [← hM]
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals simp (disch := omega) only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, wordAt_other, wordAt_same]
  all_goals rfl

/-- The checks of a place to fill, once it is known whether whoever had it is past any case. -/
theorem come_then {pool : PoolId} {i juror : UInt64} {q : JuryPool} (w : Desk m f C P v O c) (hv : v = c.values)
    (hc : c.pool = some q) (hj : juror ≠ 0) (hq : JuryPool.fieldsBounded q) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.setPlace pool i juror))) :
    Enter prog ctx 65 ⟨Nat.toU256 32 :: O.toU256 :: yes (c.place.any (·.free now) = true) :: signer.toNat.toU256 :: (C + 224).toU256 :: now.toNat.toU256 :: i.toNat.toU256 ::
      juror.toNat.toU256 :: (C + 256).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have ls := signer.toNat_lt; have li := i.toNat_lt; have lk := q.keeper.toNat_lt; have lp := q.places.toNat_lt
  have W := w.words
  have W1 := w.poolWords hc
  have k1 : signer.toNat < 2 ^ 256 := by omega
  rw [setPlace_come hc hj] at hQ
  have mx : Nat.toU256 1 <<< 64 - Nat.toU256 1 = (2 ^ 64 - 1).toU256 := by decide +kernel
  have mi : i.toNat.toU256.eqCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = yes (i.toNat = 2 ^ 64 - 1) := by rw [mx, yes_eq (by omega) (by omega)]
  have no {M : Memory} (t : Table M f C P v) (hh : ¬ (signer = q.keeper ∧ i.toNat + 1 < 2 ^ 64 ∧ (i = q.places ∨ c.place.any (·.free now)))) :
      Q (.returned ⟨Nat.toU256 0 :: s, M⟩) := hQ.no (ite_eq_right hh) (hv ▸ t) (by omega)
  by_cases a1 : signer.toNat = q.keeper.toNat
  · have e1 := UInt64.toNat_inj.1 a1
    by_cases a2 : i.toNat = 2 ^ 64 - 1
    · steps_mem [code 65, code 66, code 67, code 68, code 14, W, W1, low64 ls, low64 lk, low64 lp, low64' lp, yes_eq, yes_lt, mi, yes_not, yes_eq_zero, not_false_eq_true, not_true_eq_false, a1, eq_true a2]
      exact no w.table.extend.extend (fun e => by omega)
    · have ok (hh : i = q.places ∨ c.place.any (·.free now)) :
          (if signer = q.keeper ∧ i.toNat + 1 < 2 ^ 64 ∧ (i = q.places ∨ c.place.any (·.free now)) then
            some { c with pool := some { q with places := max q.places (i + 1) }, place := some ⟨juror, now, none⟩ } else none) =
            some { c with pool := some { q with places := max q.places (i + 1) }, place := some ⟨juror, now, none⟩ } :=
        ite_eq_left ⟨e1, by omega, hh⟩
      have ms : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have : (1 : UInt64).toNat = 1 := rfl; omega)
      have more (hp : ¬ i.toNat < q.places.toNat) (hh : i = q.places ∨ c.place.any (·.free now)) :
          Enter prog ctx 229 ⟨i.toNat.toU256 :: Nat.toU256 9503 :: (32 + O).toU256 :: Nat.toU256 9454 :: (C + 224).toU256 :: now.toNat.toU256 ::
            (Nat.toU256 1 <<< 64 - Nat.toU256 1) :: juror.toNat.toU256 :: (C + 256).toU256 :: ret :: s,
            (((m.extend (32 + O) 32).extend (O + 1088) 32).extend (O + 1088 + 32) 32).extend (O + 1088 + 32) 32⟩ (Then prog ctx t_251f_c67 Q) := by
        have mq : max q.places (i + 1) = i + 1 := max_eq_right (by rw [UInt64.le_iff_toNat_le, ms]; omega)
        rw [mq] at ok hQ
        refine (succ_enter (by omega)).2 ?_
        steps_mem [W, low64' (show i.toNat + 1 < 2 ^ 64 by omega), low64 (show i.toNat + 1 < 2 ^ 64 by omega), code 246]
        refine fill_then (P := P) (v := v) (q := { q with places := i + 1 }) ?_ w.low w.high hf hq (fun k hk => ?_) fun M f' P' t l => hQ.yes (ok hh) t (by rw [hv, values_pool, values_place]) (by omega)
        · have w' := (((w.extend (a := 32 + O) (n := 32)).extend (a := O + 1088) (n := 32)).extend (a := O + 1088 + 32) (n := 32)).extend (a := O + 1088 + 32) (n := 32)
            |>.extend (a := 32 + O) (n := 32)
          exact (w'.table.poke w.low w.clear (by omega) (by omega)).extend
        · have hk' : k < 5 := hk
          obtain ⟨-, -, h2, h3, h4⟩ := W1
          have h0 := (w.poolWords hc).1
          obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
          all_goals simp (disch := omega) only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, wordAt_extend, wordAt_other, wordAt_same]
          exacts [h0, congrArg _ ms.symm, h2, h3, h4]
      have same (hp : i.toNat < q.places.toNat) (hh : i = q.places ∨ c.place.any (·.free now)) :
          Enter prog ctx 156 ⟨(O + 1088).toU256 :: Nat.toU256 9454 :: (C + 224).toU256 :: now.toNat.toU256 ::
            (Nat.toU256 1 <<< 64 - Nat.toU256 1) :: juror.toNat.toU256 :: (C + 256).toU256 :: ret :: s,
            ((((m.extend (32 + O) 32).extend (O + 1088) 32).extend (O + 1088 + 32) 32).extend (O + 1088 + 32) 32).extend (32 + O) 32⟩
              (Then prog ctx t_24ee_c67 Q) := by
        have mq : max q.places (i + 1) = q.places := max_eq_left (by rw [UInt64.le_iff_toNat_le, ms]; omega)
        rw [mq] at ok hQ
        have w' := (((w.extend (a := 32 + O) (n := 32)).extend (a := O + 1088) (n := 32)).extend (a := O + 1088 + 32) (n := 32)).extend (a := O + 1088 + 32) (n := 32)
          |>.extend (a := 32 + O) (n := 32)
        exact fill_then w'.table w.low w.high hf hq (hc ▸ w'.opened.pool) fun M f' P' t l => hQ.yes (ok hh) t (by rw [hv, values_pool, values_place]) (by omega)
      by_cases a3 : i.toNat = q.places.toNat
      · have a5 : ¬ i.toNat < q.places.toNat := by omega
        steps_mem [code 65, code 66, code 67, code 68, code 14, W, W1, low64 ls, low64 lk, low64 lp, low64' lp, yes_eq, yes_lt, mi, yes_not, yes_eq_zero, not_false_eq_true, not_true_eq_false, a1, a2, eq_true a3, a5]
        exact more a5 (.inl (UInt64.toNat_inj.1 a3))
      · by_cases a4 : c.place.any (·.free now) = true
        · by_cases a5 : i.toNat < q.places.toNat
          · steps_mem [code 65, code 66, code 67, code 68, code 14, W, W1, low64 ls, low64 lk, low64 lp, low64' lp, yes_eq, yes_lt, mi, yes_not, yes_eq_zero, not_false_eq_true, not_true_eq_false, a1, a2, a3, a4, a5]
            exact same a5 (.inr a4)
          · steps_mem [code 65, code 66, code 67, code 68, code 14, W, W1, low64 ls, low64 lk, low64 lp, low64' lp, yes_eq, yes_lt, mi, yes_not, yes_eq_zero, not_false_eq_true, not_true_eq_false, a1, a2, a3, a4, a5]
            exact more a5 (.inr a4)
        · steps_mem [code 65, code 66, code 67, code 68, code 14, W, W1, low64 ls, low64 lk, low64 lp, low64' lp, yes_eq, yes_lt, mi, yes_not, yes_eq_zero, not_false_eq_true, not_true_eq_false, a1, a2, a3, a4]
          exact no w.table.extend.extend.extend (fun e => e.2.2.elim (fun e => a3 (congrArg _ e)) a4)
  · steps_mem [code 65, code 66, code 67, code 68, code 14, W, W1, low64 ls, low64 lk, low64 lp, low64' lp, yes_eq, yes_lt, mi, yes_not, yes_eq_zero, not_false_eq_true, not_true_eq_false, a1]
    exact no w.table.extend.extend (fun e => a1 (congrArg _ e.1))

/-- `_setPlace` for a juror who goes. -/
theorem gone_enter {pool : PoolId} {i : UInt64} {q : JuryPool} (w : Desk m f C P v O c) (hv : v = c.values) (h : BytesIn ctx d xs)
    (hx : xs = Codec.dealAction.encodeFields (.setPlace pool i 0)) (hc : c.pool = some q) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.setPlace pool i 0))) :
    Enter prog ctx 302 ⟨C.toU256 :: O.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hlow := w.table.low; have := w.low; have := w.high; have := w.table.free.top
  have ls := signer.toNat_lt; have ln := now.toNat_lt
  obtain ⟨-, -, x2⟩ := setPlace_fields hx
  have v7 := w.value 7 (by omega)
  have v8 := w.value 8 (by omega)
  obtain ⟨-, -, b7, -⟩ := w.table.length (i := 7) (by omega)
  obtain ⟨-, -, b8, -⟩ := w.table.length (i := 8) (by omega)
  simp only [Nat.reduceMul] at v7 v8
  have W := w.words
  have hz : (v 7).length = 117 := by subst hv; show (cellBytes c.pool).length = 117; rw [hc]; exact juryPool_length q
  have W1 := w.poolWords hc
  have lk := q.keeper.toNat_lt; have lp := q.places.toNat_lt
  have k1 : signer.toNat < 2 ^ 256 := by omega
  have h0 : (0 : UInt64).toNat = 0 := rfl
  cases hl : c.place with
  | none =>
    have hz8 : (v 8).length = 0 := by subst hv; show (cellBytes c.place).length = 0; rw [hl]; rfl
    steps_mem [code 302, code 25, code 14, v7, v8, W, hz, hz8, readUint18_at h x2, h0]
    exact hQ.no (by simp [dealLaw, hc, hl]) (hv ▸ w.table.extend.extend.extend.extend.extend) (by omega)
  | some l =>
    have hz8 : (v 8).length ≠ 0 := by subst hv; show (cellBytes c.place).length ≠ 0; rw [hl, cellBytes, place_length]; split <;> decide
    have hz8' : (v 8).length < 2 ^ 256 := by omega
    have W2 := w.placeWords hl
    have la := l.actor.toNat_lt; have lt := l.since.toNat_lt
    have m0 : (Nat.toU256 0).and (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by decide +kernel
    rw [setPlace_gone hc hl] at hQ
    cases hg : l.left with
    | some t =>
      rw [hg] at W2
      have z : (((flagWord (some t).isSome).toU256).eqCheck 0).eqCheck 0 = Nat.toU256 1 := by show ((Nat.toU256 1).eqCheck 0).eqCheck 0 = _; decide +kernel
      steps_mem [code 302, code 25, code 14, code 60, code 61, code 63, v7, v8, W, W1, W2, hz, hz8, readUint18_at h x2, h0, m0, zero_test, yes_eq_zero, yes_not, yes_eq,
          low64 ls, low64' ls, low64 lk, low64' lk, low64 la, low64' la, low64' ln, not_false_eq_true, not_true_eq_false, z]
      exact hQ.no (ite_eq_right fun e => by simp [hg] at e) (hv ▸ w.table.extend.extend.extend.extend.extend.extend) (by omega)
    | none =>
      rw [hg] at W2
      have z : ((flagWord (none : Option Turn).isSome).toU256.eqCheck 0).eqCheck 0 = Nat.toU256 0 := by decide +kernel
      have w' := ((((((((w.extend (a := C + 224) (n := 32)).extend (a := P 7) (n := 32)).extend (a := O + 64) (n := 32)).extend (a := C + 256) (n := 32)).extend
          (a := P 8) (n := 32)).extend (a := O + 1248 + 64) (n := 32)).extend (a := 32 + O) (n := 32)).extend (a := O + 1088) (n := 32))
      have done (hh : signer = q.keeper ∨ signer = l.actor) {M : Memory} {f' : Nat} {P' : Nat → Nat}
          (t : Table M f' C P' (upd v 8 (Encodable.encode { l with left := some now }))) (hf' : f' ≤ f + 2 ^ 12) :=
        hQ.yes (ite_eq_left ⟨hh, hg⟩) t (by rw [hv]; exact values_place) (by omega)
      by_cases a1 : signer.toNat = q.keeper.toNat
      · have go := left_enter (ctx := ctx) (now := now) (ret := ret) w' hl hf fun M f' P' t l => done (.inl (UInt64.toNat_inj.1 a1)) t l
        rw [code 62] at go
        revert go
        steps_mem [code 302, code 25, code 14, code 60, code 61, code 63, v7, v8, W, W1, W2, hz, hz8, readUint18_at h x2, h0, m0, zero_test, yes_eq_zero, yes_not, yes_eq,
          low64 ls, low64' ls, low64 lk, low64' lk, low64 la, low64' la, low64' ln, not_false_eq_true, not_true_eq_false, z, a1]
        exact id
      have a1' : ¬ q.keeper.toNat = signer.toNat := fun e => a1 e.symm
      by_cases a2 : l.actor.toNat = signer.toNat
      · have go := left_enter (ctx := ctx) (now := now) (ret := ret) (w'.extend (a := O + 1248) (n := 32)) hl hf
          fun M f' P' t l => done (.inr (UInt64.toNat_inj.1 a2).symm) t l
        rw [code 62] at go
        revert go
        steps_mem [code 302, code 25, code 14, code 60, code 61, code 63, v7, v8, W, W1, W2, hz, hz8, readUint18_at h x2, h0, m0, zero_test, yes_eq_zero, yes_not, yes_eq,
          low64 ls, low64' ls, low64 lk, low64' lk, low64 la, low64' la, low64' ln, not_false_eq_true, not_true_eq_false, z, a1, a1', a2]
        exact id
      · have a2' : ¬ signer.toNat = l.actor.toNat := fun e => a2 e.symm
        steps_mem [code 302, code 25, code 14, code 60, code 61, code 63, v7, v8, W, W1, W2, hz, hz8, readUint18_at h x2, h0, m0, zero_test, yes_eq_zero, yes_not, yes_eq,
          low64 ls, low64' ls, low64 lk, low64' lk, low64 la, low64' la, low64' ln, not_false_eq_true, not_true_eq_false, z, a1, a1', a2, a2']
        exact hQ.no (ite_eq_right fun e => e.1.elim (fun e => a1 (congrArg _ e)) (fun e => a2' (congrArg _ e)))
          (hv ▸ w'.table.extend) (by omega)

set_option maxRecDepth 8000 in
/-- `_setPlace` for a juror who comes. -/
theorem come_enter {pool : PoolId} {i juror : UInt64} {q : JuryPool} (w : Desk m f C P v O c) (hv : v = c.values) (h : BytesIn ctx d xs)
    (hx : xs = Codec.dealAction.encodeFields (.setPlace pool i juror)) (hc : c.pool = some q) (hj : juror ≠ 0) (hq : JuryPool.fieldsBounded q) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.setPlace pool i juror))) :
    Enter prog ctx 302 ⟨C.toU256 :: O.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hlow := w.table.low; have := w.low; have := w.high; have := w.table.free.top
  have ls := signer.toNat_lt; have ln := now.toNat_lt
  obtain ⟨-, x1, x2⟩ := setPlace_fields hx
  have v7 := w.value 7 (by omega)
  have v8 := w.value 8 (by omega)
  obtain ⟨-, -, b7, -⟩ := w.table.length (i := 7) (by omega)
  obtain ⟨-, -, b8, -⟩ := w.table.length (i := 8) (by omega)
  simp only [Nat.reduceMul] at v7 v8
  have W := w.words
  have hz : (v 7).length = 117 := by subst hv; show (cellBytes c.pool).length = 117; rw [hc]; exact juryPool_length q
  have W1 := w.poolWords hc
  have lk := q.keeper.toNat_lt; have lp := q.places.toNat_lt
  have k1 : signer.toNat < 2 ^ 256 := by omega
  have lj := juror.toNat_lt; have li := i.toNat_lt
  have hj' : ¬ juror.toNat.toU256 = 0 := fun e => hj (UInt64.toNat_inj.1 (by have := congrArg U256.toNat e; rwa [toNat_word (by omega)] at this))
  obtain ⟨i1, i2, i3, i4, i5⟩ := x1.seen h (by omega)
  replace i3 : _ = Nat.toU256 0 := i3
  simp only [Nat.reduceAdd] at i2 i4 i5
  have n0 : Nat.toU256 0 = 0 := rfl
  cases hl : c.place with
  | none =>
    have hz8 : (v 8).length = 0 := by subst hv; show (cellBytes c.place).length = 0; rw [hl]; rfl
    steps_mem [code 302, code 14, v7, v8, W, hz, hz8, readUint18_at h x2, low64' lj, low64 lj, hj', i1, i2, i3]
    refine (gather327 7 1 rfl).2 ?_
    steps_mem [code 327, i4, i5]
    have go := come_then (ctx := ctx) (i := i) (juror := juror) (now := now) (signer := signer) (ret := ret) (((((w.extend (a := C + 224) (n := 32)).extend (a := P 7) (n := 32)).extend (a := O + 64) (n := 32)).extend (a := C + 256) (n := 32)).extend
          (a := P 8) (n := 32)) hv hc hj hq hf hQ
    rw [show yes (c.place.any (·.free now) = true) = Nat.toU256 0 by rw [hl]; rfl, code 65] at go
    revert go
    steps_mem [W, W1, low64 ls, low64 lk, low64 li, low64' li, low64 lp, low64' lp]
    exact id
  | some l => 
    have hz8 : (v 8).length ≠ 0 := by subst hv; show (cellBytes c.place).length ≠ 0; rw [hl, cellBytes, place_length]; split <;> decide
    have hz8' : (v 8).length < 2 ^ 256 := by omega
    have W2 := w.placeWords hl
    cases hg : l.left with
    | none =>
      rw [hg] at W2
      have z : ((flagWord (none : Option Turn).isSome).toU256.eqCheck 0).eqCheck 0 = Nat.toU256 0 := by decide +kernel
      steps_mem [code 302, code 14, code 64, v7, v8, W, hz, hz8, W2, z, readUint18_at h x2, low64' lj, low64 lj, hj', i1, i2, i3, zero_test, yes_eq_zero, yes_not, not_false_eq_true, not_true_eq_false]
      refine (gather327 7 1 rfl).2 ?_
      steps_mem [code 327, i4, i5, W2, yes_eq_zero, not_true_eq_false, code 64, z]
      have go := come_then (ctx := ctx) (i := i) (juror := juror) (now := now) (signer := signer) (ret := ret) ((((((w.extend (a := C + 224) (n := 32)).extend (a := P 7) (n := 32)).extend (a := O + 64) (n := 32)).extend
        (a := C + 256) (n := 32)).extend (a := P 8) (n := 32)).extend (a := O + 1248 + 64) (n := 32)) hv hc hj hq hf hQ
      rw [show yes (c.place.any (·.free now) = true) = Nat.toU256 0 by rw [hl]; simp only [Option.any, Place.free, hg]; rfl, code 65] at go
      revert go
      steps_mem [W, W1, low64 ls, low64 lk, low64 li, low64' li, low64 lp, low64' lp]
      exact id
    | some t =>
      rw [hg] at W2
      have z : (((flagWord (some t).isSome).toU256).eqCheck 0).eqCheck 0 = Nat.toU256 1 := by show ((Nat.toU256 1).eqCheck 0).eqCheck 0 = _; decide +kernel
      steps_mem [code 302, code 14, code 64, v7, v8, W, hz, hz8, W2, z, readUint18_at h x2, low64' lj, low64 lj, hj', i1, i2, i3, zero_test, yes_eq_zero, yes_not, not_false_eq_true, not_true_eq_false]
      refine (gather327 7 1 rfl).2 ?_
      have lt := t.toNat_lt
      have w96 : m.wordAt (96 + (O + 1248)) = t.toNat.toU256 := by rw [Nat.add_comm]; exact W2.2.2.2
      have o1 : (t.toNat.toU256).gtCheck (t.toNat + 1680).toU256 = 0 := (gt_zero (by omega) (by omega)).2 (by omega)
      have o2 : (t.toNat + 1680).toU256.gtCheck (t.toNat + 1680 + 240).toU256 = 0 := (gt_zero (by omega) (by omega)).2 (by omega)
      have o3 : (now.toNat.toU256.ltCheck (t.toNat + 1680 + 240).toU256).eqCheck 0 = yes (c.place.any (·.free now) = true) := by
        rw [yes_lt (by omega) (by omega), yes_not]
        refine yes_congr ?_
        rw [hl]
        simp only [Option.any, Place.free, hg, decide_eq_true_eq]
        exact Nat.not_lt
      steps_mem [code 327, i4, i5, code 64, z, yes_eq_zero, not_true_eq_false, W2, w96, low64 lt, low64 ln, o1, o2, o3, low64 li]
      exact come_then ((((((w.extend (a := C + 224) (n := 32)).extend (a := P 7) (n := 32)).extend (a := O + 64) (n := 32)).extend
        (a := C + 256) (n := 32)).extend (a := P 8) (n := 32)).extend (a := O + 1248 + 64) (n := 32)|>.extend (a := 96 + (O + 1248)) (n := 32)) hv hc hj hq hf hQ

/-- **`_setPlace`** is the law. -/
theorem setPlace_enter {pool : PoolId} {i juror : UInt64} (w : Desk m f C P v O c) (hv : v = c.values) (h : BytesIn ctx d xs)
    (hx : xs = Codec.dealAction.encodeFields (.setPlace pool i juror)) (hb : ∀ q, c.pool = some q → JuryPool.fieldsBounded q) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.setPlace pool i juror))) :
    Enter prog ctx 302 ⟨C.toU256 :: O.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have := (w.table.length (i := 7) (by omega)).2.2.1
  cases hc : c.pool with
  | none =>
    have v7 := w.value 7 (by omega)
    simp only [Nat.reduceMul] at v7
    have hz : (v 7).length = 0 := by subst hv; show (cellBytes c.pool).length = 0; rw [hc]; rfl
    have W := w.words
    steps_mem [code 302, code 14, v7, hz]
    exact hQ.no (by simp only [dealLaw, hc]; rfl) (hv ▸ w.table.extend.extend) (by omega)
  | some q =>
    by_cases hj : juror = 0
    · subst hj; exact gone_enter w hv h hx hc hf hQ
    · exact come_enter w hv h hx hc hj (hb q hc) hf hQ

end Knomosis.StepLaws
