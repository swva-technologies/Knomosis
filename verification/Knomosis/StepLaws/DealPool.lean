-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealTable
import Knomosis.StepLaws.DealOpen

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

gather_of 32 336 gather330

/-- **The amount at 18.** -/
theorem amount18_enter {n : Nat} (h : BytesIn ctx d xs) (hn : Tagged xs 18 6 32 n) (hQ : Q (.returned ⟨Nat.toU256 51 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 321 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_35f7_c321 q Q ↔ Enter prog ctx 336 q Q := (code 336).symm
  obtain ⟨h1, h2, h3, h4, h5⟩ := hn.seen h (Nat.le_refl _)
  replace h3 : _ = Nat.toU256 6 := h3
  simp only [Nat.reduceAdd] at h2 h4 h5
  steps [code 321, ↓at_loop, h1, h2, h3, six_tag]
  refine (gather330 32 0 rfl).2 ?_
  steps [code 336, full_turn, ↓reduceIte, h4, h5]
  exact hQ

gather_of 8 338 gather338

/-- **The number at 9.** -/
theorem number9_enter {n : Nat} (h : BytesIn ctx d xs) (hn : Tagged xs 9 0 8 n) (hQ : Q (.returned ⟨Nat.toU256 18 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 335 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_494d_c335 q Q ↔ Enter prog ctx 338 q Q := (code 338).symm
  obtain ⟨h1, h2, h3, h4, h5⟩ := hn.seen h (by omega)
  have hlow := hn.1
  simp only [Nat.reduceMul, Nat.reduceAdd] at h2 h4 h5 hlow
  steps [code 335, ↓at_loop, h1, h2, h3, tag_zero]
  refine (gather338 8 0 rfl).2 ?_
  steps [code 338, last_turn, ↓reduceIte, h4, h5, low64 hlow]
  exact hQ

gather_of 8 337 gather337

/-- **The number at 50.** -/
theorem number50_enter {n : Nat} (h : BytesIn ctx d xs) (hn : Tagged xs 50 0 8 n) (hQ : Q (.returned ⟨Nat.toU256 59 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 334 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_48ed_c334 q Q ↔ Enter prog ctx 337 q Q := (code 337).symm
  obtain ⟨h1, h2, h3, h4, h5⟩ := hn.seen h (by omega)
  have hlow := hn.1
  simp only [Nat.reduceMul, Nat.reduceAdd] at h2 h4 h5 hlow
  steps [code 334, ↓at_loop, h1, h2, h3, tag_zero]
  refine (gather337 8 0 rfl).2 ?_
  steps [code 337, last_turn, ↓reduceIte, h4, h5, low64 hlow]
  exact hQ

/-- A pool's length. -/
theorem juryPool_length (q : JuryPool) : (Encodable.encode q).length = 60 := by
  have e : Encodable.encode q = Encodable.encode q.keeper ++ (Encodable.encode q.places ++ (Encodable.encode q.resource ++ encodeAmount q.maxDeal)) := rfl
  rw [e]; simp only [List.length_append, amount_length, number_length]

/-- What the fields of an opened pool are. -/
theorem openPool_fields {pool : PoolId} {x : ResourceId} {y : Amount} (hx : xs = Codec.dealAction.encodeFields (.openPool pool x y)) (h2 : y < 2 ^ 256) :
    Tagged xs 0 0 8 pool.toNat ∧ Tagged xs 9 0 8 x.toNat ∧ Tagged xs 18 6 32 y := by
  rw [has_all, encode_deal] at hx
  simp only [has_both, number_length, Nat.zero_add, Nat.reduceAdd] at hx
  exact ⟨number_iff.2 hx.1.1, number_iff.2 hx.1.2.1, ⟨h2, hx.1.2.2⟩⟩

/-- **The pointer and the length of a value**, whichever way the compiler adds. -/
theorem Desk.value (w : Desk m f C P v O c) (i : Nat) (hi : i < 12) : m.wordAt (C + 32 * i) = (P i).toU256 ∧ m.wordAt (32 * i + C) = (P i).toU256 ∧
    m.wordAt (P i) = (v i).length.toU256 := by
  obtain ⟨h1, h2, -, -⟩ := w.table.length hi
  exact ⟨h1, by rw [Nat.add_comm]; exact h1, h2⟩

/-- **`_openPool`** is the law. -/
theorem openPool_enter {pool : PoolId} {x : ResourceId} {y : Amount} (w : Desk m f C P v O c) (hv : v = c.values) (h : BytesIn ctx d xs)
    (hx : xs = Codec.dealAction.encodeFields (.openPool pool x y))
    (hb : DealAction.fieldsBounded (.openPool pool x y)) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.openPool pool x y))) :
    Enter prog ctx 313 ⟨C.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hb : y < 2 ^ 112 := hb
  have F := w.table.free
  have hlow := w.table.low; have := w.low; have := w.high
  have ls := signer.toNat_lt; have lx := x.toNat_lt
  obtain ⟨-, x1, x2⟩ := openPool_fields hx (Nat.lt_trans hb (by decide))
  have w7 := w.value 7 (by omega)
  obtain ⟨-, -, b7, -⟩ := w.table.length (i := 7) (by omega)
  have := F.top
  simp only [Nat.reduceMul] at w7
  cases hc : c.pool with
  | some q =>
    have hz : (v 7).length = 60 := by
      subst hv; show (cellBytes c.pool).length = 60
      rw [hc]; exact juryPool_length q
    steps_mem [code 313, code 28, w7, hz]
    exact hQ.no (by simp [dealLaw, hc, guard]) (hv ▸ w.table.extend.extend) (by omega)
  | none =>
    have hz : (v 7).length = 0 := by subst hv; show (cellBytes c.pool).length = 0; rw [hc]; rfl
    steps_mem [code 313, code 28, w7, hz]
    refine number9_enter h x1 ?_
    steps_mem []
    refine amount18_enter h x2 ?_
    steps_mem [F.ptr, four_enter (p := f) (by omega), low64 ls, low64 lx]
    generalize hM : Memory.write _ (f + 96) _ = M0
    have g0 : Grown m M0 f (f + 128) := F.grow (by omega) (by omega)
      (by rw [← hM]; simp (disch := omega) only [wordAt_other, wordAt_same]) (by rw [← hM]; unwritten)
    have r : Row M0 f (poolWords (some ⟨signer, 0, x, y⟩)) := by
      rw [← hM]
      row 4
    refine poolValue_enter (q := ⟨signer, 0, x, y⟩) g0.free (by omega) r (by omega) (by omega) hb fun M f' p' g1 l1 l2 k => ?_
    steps_mem []
    rw [Nat.add_comm 224 C]
    exact hQ.yes (c' := { c with pool := some ⟨signer, 0, x, y⟩ }) (by simp only [dealLaw, hc, guard, ite_true]; rfl)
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

/-- What the fields of a filled place are. -/
theorem setPlace_fields {pool : PoolId} {i juror : UInt64} (hx : xs = Codec.dealAction.encodeFields (.setPlace pool i juror)) :
    Tagged xs 0 0 8 pool.toNat ∧ Tagged xs 9 0 8 i.toNat ∧ Tagged xs 18 0 8 juror.toNat := by
  rw [has_all, encode_deal] at hx
  simp only [has_both, number_length, Nat.zero_add, Nat.reduceAdd] at hx
  exact ⟨number_iff.2 hx.1.1, number_iff.2 hx.1.2.1, number_iff.2 hx.1.2.2⟩

/-- A place's value is not empty. -/
theorem place_length (l : Place) : 18 ≤ (Encodable.encode l).length := by
  have e : Encodable.encode l = Encodable.encode l.actor ++ (Encodable.encode l.since ++ (Encodable.encode l.left ++ Encodable.encode l.removed)) := rfl
  rw [e]; simp only [List.length_append, number_length]; omega

/-- What a step read, word by word. -/
theorem Desk.words (w : Desk m f C P v O c) : m.wordAt O = (O + 128).toU256 ∧ m.wordAt (O + 32) = (O + 1088).toU256 ∧
    m.wordAt (32 + O) = (O + 1088).toU256 ∧ m.wordAt (O + 64) = (O + 1216).toU256 ∧ m.wordAt (O + 96) = (c.count.elim 0 (·.toNat)).toU256 :=
  have h := w.opened.head
  ⟨h 0 (by simp), h 1 (by simp), by rw [Nat.add_comm]; exact h 1 (by simp), h 2 (by simp), h 3 (by simp)⟩

/-- The pool's words. -/
theorem Desk.poolWords (w : Desk m f C P v O c) {q : JuryPool} (h : c.pool = some q) : m.wordAt (O + 1088) = q.keeper.toNat.toU256 ∧
    m.wordAt (O + 1120) = q.places.toNat.toU256 ∧ m.wordAt (O + 1152) = q.resource.toNat.toU256 ∧ m.wordAt (O + 1184) = q.maxDeal.toU256 := by
  have w := w.opened.pool
  rw [h] at w
  exact ⟨w 0 (by simp [StepLaws.poolWords]), w 1 (by simp [StepLaws.poolWords]), w 2 (by simp [StepLaws.poolWords]), w 3 (by simp [StepLaws.poolWords])⟩

/-- The place's words. -/
theorem Desk.placeWords (w : Desk m f C P v O c) {l : Place} (h : c.place = some l) : m.wordAt (O + 1216) = l.actor.toNat.toU256 ∧
    m.wordAt (O + 1248) = l.since.toNat.toU256 ∧ m.wordAt (O + 1280) = (flagWord l.left.isSome).toU256 ∧
    m.wordAt (O + 1312) = (l.left.elim 0 (·.toNat)).toU256 ∧ m.wordAt (O + 1344) = (flagWord l.removed.isSome).toU256 ∧
    m.wordAt (O + 1376) = (l.removed.elim 0 (·.toNat)).toU256 := by
  have w := w.opened.place
  rw [h] at w
  exact ⟨w 0 (by simp [StepLaws.placeWords]), w 1 (by simp [StepLaws.placeWords]), w 2 (by simp [StepLaws.placeWords]), w 3 (by simp [StepLaws.placeWords]),
    w 4 (by simp [StepLaws.placeWords]), w 5 (by simp [StepLaws.placeWords])⟩

/-- The law of a juror who goes. -/
theorem setPlace_gone {pool : PoolId} {i : UInt64} {q : JuryPool} {l : Place} (hc : c.pool = some q) (hl : c.place = some l) :
    dealLaw now signer c (.setPlace pool i 0) = if signer = l.actor ∧ l.left = none then
      some { c with place := some { l with left := some now } } else if signer = q.keeper ∧ l.removed = none then
      some { c with place := some { l with removed := some now } } else none := by
  simp only [dealLaw, hc, hl, Option.bind_eq_bind, Option.bind_some, ite_true, guard]
  split
  · rfl
  · split <;> rfl

/-- The law of a juror who comes. -/
theorem setPlace_come {pool : PoolId} {i juror : UInt64} {q : JuryPool} (hc : c.pool = some q) (hj : juror ≠ 0) :
    dealLaw now signer c (.setPlace pool i juror) = if signer = q.keeper ∧ i = q.places ∧ i.toNat + 1 < 2 ^ 64 then
      some { c with pool := some { q with places := i + 1 }, place := some ⟨juror, now, none, none⟩ } else none := by
  simp only [dealLaw, hc, Option.bind_eq_bind, Option.bind_some, ite_eq_right hj, guard]
  split <;> rfl

/-- **The place is written back**, and the place of its value kept. -/
theorem marked_enter {l : Place} (t : Table m f C P v) (_ : C + 384 ≤ O) (hO' : O + 1408 ≤ f) (hf : f + 2 ^ 14 < 2 ^ 64)
    (r : Row m (O + 1216) (placeWords (some l)))
    (hQ : ∀ M f' (p' : Nat) P', Table (M.write (C + 256) p'.toU256.toBytes) f' C P' (upd v 8 (Encodable.encode l)) → f' ≤ f + 2 ^ 11 → Q (.returned ⟨p'.toU256 :: s, M⟩)) :
    Enter prog ctx 245 ⟨(O + 1216).toU256 :: ret :: s, m⟩ Q := by
  have := t.low
  exact placeValue_enter t.free (by omega) r (by omega) (by omega) fun M f' p' g l1 l2 k => hQ _ _ _ _ (t.set (i := 8) (by omega) g k (.inl l2)) l1

set_option maxRecDepth 8000 in
/-- `_setPlace` for a juror who goes. -/
theorem gone_enter {pool : PoolId} {i : UInt64} {q : JuryPool} (w : Desk m f C P v O c) (hv : v = c.values) (h : BytesIn ctx d xs)
    (hx : xs = Codec.dealAction.encodeFields (.setPlace pool i 0)) (hc : c.pool = some q) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.setPlace pool i 0))) :
    Enter prog ctx 312 ⟨C.toU256 :: O.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hlow := w.table.low; have := w.low; have := w.high; have := w.table.free.top
  have ls := signer.toNat_lt; have ln := now.toNat_lt
  obtain ⟨-, -, x2⟩ := setPlace_fields hx
  have v7 := w.value 7 (by omega)
  have v8 := w.value 8 (by omega)
  obtain ⟨-, -, b7, -⟩ := w.table.length (i := 7) (by omega)
  obtain ⟨-, -, b8, -⟩ := w.table.length (i := 8) (by omega)
  simp only [Nat.reduceMul] at v7 v8
  have W := w.words
  have hz : (v 7).length = 60 := by subst hv; show (cellBytes c.pool).length = 60; rw [hc]; exact juryPool_length q
  have W1 := w.poolWords hc
  have lk := q.keeper.toNat_lt
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have m0 : (Nat.toU256 0).and (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by decide +kernel
  cases hl : c.place with
  | none =>
    have hz8 : (v 8).length = 0 := by subst hv; show (cellBytes c.place).length = 0; rw [hl]; rfl
    steps_mem [code 312, code 29, code 13, v7, v8, W, hz, hz8, readUint18_at h x2, h0, m0]
    exact hQ.no (by simp [dealLaw, hc, hl]) (hv ▸ w.table.extend.extend.extend.extend.extend) (by omega)
  | some l =>
    have hz8 : (v 8).length ≠ 0 := by subst hv; show (cellBytes c.place).length ≠ 0; rw [hl, cellBytes]; have := place_length l; omega
    have hz8' : (v 8).length < 2 ^ 256 := by omega
    have W2 := w.placeWords hl
    have la := l.actor.toNat_lt
    rw [setPlace_gone hc hl] at hQ
    have fl {b : Bool} : (flagWord b).toU256.eqCheck 0 = yes (b = false) := by cases b <;> decide +kernel
    have no {M : Memory} (t : Table M f C P v) (h1 : ¬ (signer = l.actor ∧ l.left = none)) (h2 : ¬ (signer = q.keeper ∧ l.removed = none)) :
        Q (.returned ⟨Nat.toU256 0 :: s, M⟩) := hQ.no (by rw [ite_eq_right h1, ite_eq_right h2]) (hv ▸ t) (by omega)
    have w' := (((((w.extend (a := C + 224) (n := 32)).extend (a := P 7) (n := 32)).extend (a := O + 64) (n := 32)).extend (a := C + 256) (n := 32)).extend
      (a := P 8) (n := 32)).extend (a := O + 1216) (n := 32)
    have keeper {M : Memory} (w : Desk M f C P v O c) (h1 : ¬ (signer = l.actor ∧ l.left = none)) (h2 : signer = q.keeper ∧ l.removed = none) :
        Enter prog ctx 245 ⟨(O + 1216).toU256 :: Nat.toU256 6225 :: Nat.toU256 256 :: C.toU256 :: ret :: s,
          (M.write (O + 1216 + 160) now.toNat.toU256.toBytes).write (O + 1216 + 128) (Nat.toU256 1).toBytes⟩ (Then prog ctx t_1851_c61 Q) := by
      have t := (w.table.poke (a := O + 1216 + 160) (w := now.toNat.toU256) w.low w.clear (by omega) (by omega)).poke (a := O + 1216 + 128)
        (w := Nat.toU256 1) w.low w.clear (by omega) (by omega)
      obtain ⟨w0, w1, w2, w3, -⟩ := w.placeWords hl
      refine marked_enter (l := { l with removed := some now }) t w.low w.high (by omega) (fun i hi => ?_) fun M f' p' P' t l1 => ?_
      · have hi' : i < 6 := hi
        obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        all_goals simp (disch := omega) only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, wordAt_other, wordAt_same]
        exacts [w0, w1, w2, w3, rfl, rfl]
      · steps_mem []
        exact hQ.yes (by rw [ite_eq_right h1, ite_eq_left h2]) t (by rw [hv]; exact values_place) (by omega)
    have own {M : Memory} (w : Desk M f C P v O c) (h1 : signer = l.actor ∧ l.left = none) :
        Ends prog ctx t_22a8_c60 ⟨(O + 1216).toU256 :: Nat.toU256 6225 :: Nat.toU256 256 :: C.toU256 :: ret :: s,
          (M.write (O + 1216 + 96) now.toNat.toU256.toBytes).write (O + 1216 + 64) (Nat.toU256 1).toBytes⟩ Q := by
      have t := (w.table.poke (a := O + 1216 + 96) (w := now.toNat.toU256) w.low w.clear (by omega) (by omega)).poke (a := O + 1216 + 64)
        (w := Nat.toU256 1) w.low w.clear (by omega) (by omega)
      obtain ⟨w0, w1, -, -, w4, w5⟩ := w.placeWords hl
      refine placeValue_then (l := { l with left := some now }) t.free (by omega) (fun i hi => ?_) (by omega) (by omega) fun M f' p' g l1 l2 k => ?_
      · have hi' : i < 6 := hi
        obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        all_goals simp (disch := omega) only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, wordAt_other, wordAt_same]
        exacts [w0, w1, rfl, rfl, w4, w5]
      · steps_mem []
        exact hQ.yes (ite_eq_left h1) (t.set (i := 8) (by omega) g k (.inl l2)) (by rw [hv]; exact values_place) (by omega)
    have key {M : Memory} (w : Desk M f C P v O c) (h1 : ¬ (signer = l.actor ∧ l.left = none)) :
        Enter prog ctx 60 ⟨Nat.toU256 0 :: O.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 1216).toU256 :: C.toU256 :: ret :: s, M⟩ Q := by
      have W := w.words; have W1 := w.poolWords hc; have W2 := w.placeWords hl
      by_cases h3 : signer = q.keeper
      · have e3 : q.keeper.toNat = signer.toNat := congrArg _ h3.symm
        by_cases h4 : l.removed = none
        · steps_mem [code 60, code 61, W, W1, W2, h4, e3, low64 ls, low64' ls, Option.isSome_none, yes_eq, yes_eq_zero, low64 ln, fl, yes_not, not_false_eq_true, not_true_eq_false]
          exact keeper (((w.extend (a := 32 + O) (n := 32)).extend (a := O + 1088) (n := 32)).extend (a := O + 1216 + 128) (n := 32)) h1 ⟨h3, h4⟩
        · have h4' : l.removed.isSome = true := Option.isSome_iff_ne_none.2 h4
          steps_mem [code 60, code 24, W, W1, W2, h4', e3, low64 ls, low64' ls, code 61, Bool.true_eq_false, yes_eq, yes_eq_zero, low64 ln, fl, yes_not, not_false_eq_true, not_true_eq_false]
          exact no w.table.extend.extend.extend h1 fun e => h4 e.2
      · have e3 : ¬ q.keeper.toNat = signer.toNat := fun e => h3 (UInt64.toNat_inj.1 e).symm
        steps_mem [code 60, code 24, W, W1, W2, e3, low64 lk, low64' lk, yes_eq, yes_eq_zero, low64 ln, fl, yes_not, not_false_eq_true, not_true_eq_false]
        exact no w.table.extend.extend h1 fun e => h3 e.1
    by_cases h1 : signer = l.actor
    · have e1 : signer.toNat = l.actor.toNat := congrArg _ h1
      by_cases h2 : l.left = none
      · have go := own (w'.extend (a := O + 1216 + 64) (n := 32)) ⟨h1, h2⟩
        revert go
        steps_mem [code 312, code 29, code 13, code 60, Option.isSome_none, Bool.true_eq_false, v7, v8, W, W1, W2, hz, hz8, readUint18_at h x2, h0, m0, zero_test, yes_eq_zero, yes_not, yes_eq,
          low64 la, low64' la, low64 ln, not_false_eq_true, not_true_eq_false, fl, e1, h2]
        exact id
      · have h2' : l.left.isSome = true := Option.isSome_iff_ne_none.2 h2
        have go := key (w'.extend (a := O + 1216 + 64) (n := 32)) fun e => h2 e.2
        rw [code 60] at go
        revert go
        steps_mem [code 312, code 29, code 13, code 60, Option.isSome_none, Bool.true_eq_false, v7, v8, W, W1, W2, hz, hz8, readUint18_at h x2, h0, m0, zero_test, yes_eq_zero, yes_not, yes_eq,
          low64 la, low64' la, low64 ln, not_false_eq_true, not_true_eq_false, fl, e1, h2']
        exact id
    · have e1 : ¬ signer.toNat = l.actor.toNat := fun e => h1 (UInt64.toNat_inj.1 e)
      have go := key w' fun e => h1 e.1
      rw [code 60] at go
      revert go
      steps_mem [code 312, code 29, code 13, code 60, Option.isSome_none, Bool.true_eq_false, v7, v8, W, W1, W2, hz, hz8, readUint18_at h x2, h0, m0, zero_test, yes_eq_zero, yes_not, yes_eq,
          low64 la, low64' la, low64 ln, not_false_eq_true, not_true_eq_false, fl, e1, low64 ls, low64' lk, low64 lk]
      exact id

set_option maxRecDepth 8000 in
/-- `_setPlace` for a juror who comes. -/
theorem come_enter {pool : PoolId} {i juror : UInt64} {q : JuryPool} (w : Desk m f C P v O c) (hv : v = c.values) (h : BytesIn ctx d xs)
    (hx : xs = Codec.dealAction.encodeFields (.setPlace pool i juror)) (hc : c.pool = some q) (hj : juror ≠ 0) (hq : JuryPool.fieldsBounded q) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.setPlace pool i juror))) :
    Enter prog ctx 312 ⟨C.toU256 :: O.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hlow := w.table.low; have := w.low; have := w.high; have := w.table.free.top
  have ls := signer.toNat_lt; have ln := now.toNat_lt
  obtain ⟨-, x1, x2⟩ := setPlace_fields hx
  have v7 := w.value 7 (by omega)
  obtain ⟨-, -, b7, -⟩ := w.table.length (i := 7) (by omega)
  simp only [Nat.reduceMul] at v7
  have W := w.words
  have hz : (v 7).length = 60 := by subst hv; show (cellBytes c.pool).length = 60; rw [hc]; exact juryPool_length q
  have W1 := w.poolWords hc
  have lk := q.keeper.toNat_lt; have lp := q.places.toNat_lt
  have W3 : m.wordAt (32 + (O + 1088)) = q.places.toNat.toU256 := by rw [Nat.add_comm]; exact W1.2.1
  have lj := juror.toNat_lt; have li := i.toNat_lt
  have hj' : ¬ juror.toNat.toU256 = 0 := fun e => hj (UInt64.toNat_inj.1 (by have := congrArg U256.toNat e; rwa [toNat_word (by omega)] at this))
  steps_mem [code 312, code 13, v7, W, hz, readUint18_at h x2, low64' lj, low64 lj, hj']
  refine number9_enter h x1 ?_
  rw [setPlace_come hc hj] at hQ
  have no {M : Memory} (t : Table M f C P v) (h1 : ¬ (signer = q.keeper ∧ i = q.places ∧ i.toNat + 1 < 2 ^ 64)) :
      Q (.returned ⟨Nat.toU256 0 :: s, M⟩) := hQ.no (ite_eq_right h1) (hv ▸ t) (by omega)
  by_cases a1 : signer = q.keeper
  · have e1 : signer.toNat = q.keeper.toNat := congrArg _ a1
    by_cases a2 : i = q.places
    · have e2 : i.toNat = q.places.toNat := congrArg _ a2
      by_cases a3 : i.toNat = 2 ^ 64 - 1
      · have a3' := eq_true (e2 ▸ a3)
        steps_mem [code 62, code 63, code 34, W, W1, W3, e1, e2, low64 lk, low64' lk, low64 lp, low64' lp, yes_eq, yes_eq_zero, yes_not, top_test lp, a3', not_false_eq_true, not_true_eq_false]
        exact no w.table.extend.extend.extend.extend.extend.extend fun e => by omega
      · have a3' := eq_false (e2 ▸ a3)
        steps_mem [code 62, code 63, code 34, W, W1, W3, e1, e2, low64 lk, low64' lk, low64 lp, low64' lp, yes_eq, yes_eq_zero, yes_not, top_test lp, a3', not_false_eq_true, not_true_eq_false]
        have ms : (i + 1).toNat = q.places.toNat + 1 := by rw [UInt64.toNat_add, e2]; exact Nat.mod_eq_of_lt (by have : (1 : UInt64).toNat = 1 := rfl; omega)
        have w' := ((((((w.extend (a := C + 224) (n := 32)).extend (a := P 7) (n := 32)).extend (a := O + 64) (n := 32)).extend (a := O + 32) (n := 32)).extend
          (a := O + 1088) (n := 32)).extend (a := 32 + (O + 1088)) (n := 32)).extend (a := O + 32) (n := 32)
        refine (succ_enter (by omega)).2 ?_
        steps_mem [W, low64' (show q.places.toNat + 1 < 2 ^ 64 by omega), low64 (show q.places.toNat + 1 < 2 ^ 64 by omega)]
        have t := (w'.table.poke (a := O + 1088 + 32) (w := (q.places.toNat + 1).toU256) w.low w.clear (by omega) (by omega)).extend (a := O + 32) (n := 32)
        refine poolValue_enter (q := { q with places := i + 1 }) t.free (by omega) (fun k hk => ?_) (by omega) (by omega) hq fun M f' p' g l1 l2 k => ?_
        · have hk' : k < 4 := hk
          obtain ⟨h0, -, h2, h3⟩ := W1
          obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          all_goals simp (disch := omega) only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, wordAt_extend, wordAt_other, wordAt_same]
          exacts [h0, congrArg _ ms.symm, h2, h3]
        have t1 := t.set (i := 7) (by omega) g k (.inl l2)
        have := g.le
        have F := t1.free
        simp only [Nat.reduceMul] at t1 F
        steps_mem [F.ptr, code 247, room_ok (f := f') (n := 192) (by omega), low64 lj, low64' lj, low64 ln, low64' ln]
        generalize hM : Memory.write _ (f' + 160) _ = M0
        have g0 : Grown (M.write (C + 224) p'.toU256.toBytes) M0 f' (f' + 192) := F.grow (by omega) (by omega)
          (by rw [← hM]; simp (disch := omega) only [wordAt_other, wordAt_same]) (by rw [← hM]; unwritten)
        have r : Row M0 f' (placeWords (some ⟨juror, now, none, none⟩)) := by
          rw [← hM]
          row 6
        refine placeValue_enter g0.free (by omega) r (by omega) (by omega) fun M2 f2 p2 g2 l3 l4 k2 => ?_
        steps_mem []
        exact hQ.yes (ite_eq_left ⟨a1, a2, by omega⟩) ((t1.grown g0).set (i := 8) (by omega) g2 k2 (.inl l4)) (by rw [hv, values_pool, values_place]) (by omega)
    · have e2 : ¬ i.toNat = q.places.toNat := fun e => a2 (UInt64.toNat_inj.1 e)
      steps_mem [code 62, code 63, code 34, W, W1, W3, e1, e2, low64 lk, low64' lk, low64 lp, low64' lp, low64 li, low64' li, yes_eq, yes_eq_zero, yes_not, top_test li, not_false_eq_true, not_true_eq_false]
      exact no w.table.extend.extend.extend.extend.extend.extend fun e => a2 e.2.1
  · have e1 : ¬ signer.toNat = q.keeper.toNat := fun e => a1 (UInt64.toNat_inj.1 e)
    steps_mem [code 62, code 63, code 34, W, W1, W3, e1, low64 lk, low64' lk, low64 lp, low64' lp, low64 li, low64' li, low64 ls, low64' ls, yes_eq, yes_eq_zero, yes_not, top_test li, not_false_eq_true, not_true_eq_false]
    exact no w.table.extend.extend.extend.extend.extend fun e => a1 e.1

set_option maxRecDepth 8000 in
/-- **`_setPlace`** is the law. -/
theorem setPlace_enter {pool : PoolId} {i juror : UInt64} (w : Desk m f C P v O c) (hv : v = c.values) (h : BytesIn ctx d xs)
    (hx : xs = Codec.dealAction.encodeFields (.setPlace pool i juror)) (hb : ∀ q, c.pool = some q → JuryPool.fieldsBounded q) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.setPlace pool i juror))) :
    Enter prog ctx 312 ⟨C.toU256 :: O.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have := (w.table.length (i := 7) (by omega)).2.2.1
  cases hc : c.pool with
  | none =>
    have v7 := w.value 7 (by omega)
    simp only [Nat.reduceMul] at v7
    have hz : (v 7).length = 0 := by subst hv; show (cellBytes c.pool).length = 0; rw [hc]; rfl
    have W := w.words
    steps_mem [code 312, code 13, v7, hz]
    exact hQ.no (by simp only [dealLaw, hc]; rfl) (hv ▸ w.table.extend.extend) (by omega)
  | some q =>
    by_cases hj : juror = 0
    · subst hj; exact gone_enter w hv h hx hc hf hQ
    · exact come_enter w hv h hx hc hj (hb q hc) hf hQ

end Knomosis.StepLaws
