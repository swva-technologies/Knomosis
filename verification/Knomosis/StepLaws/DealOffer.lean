-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealResult

/-!
Knomosis.StepLaws.DealOffer: an offer, and the case that the second one begins
(MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret D : U256} {xs : List UInt8} {f f' C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d d' : Deal}

gather_on 8 268 gather268
gather_of 32 270 gather270
gather_of 32 315 gather315 x y

/-- What the fields of an offer are. -/
theorem offer_fields {deal : DealId} {pool : PoolId} {share dep : Amount} {file : ByteArray} {r : ResourceId}
    (hx : xs = DealAction.encodeFields (.offer deal pool share file r dep)) (h1 : share < 2 ^ 256) (h2 : dep < 2 ^ 256) (hf : file.size = 32) :
    Tagged xs 18 0 8 pool.toNat ∧ Tagged xs 27 6 32 share ∧ Tagged xs 101 0 8 r.toNat ∧ Tagged xs 110 6 32 dep := by
  rw [has_all, DealAction.encodeFields] at hx
  have l1 : (Encodable.encode deal).length = 18 := by
    show (Encodable.encode deal.1 ++ Encodable.encode deal.2).length = 18
    rw [List.length_append, number_length, number_length]
  simp only [has_both, number_length, amount_length, bytes_length, hf, l1, Nat.zero_add, Nat.reduceAdd] at hx
  exact ⟨number_iff.2 hx.1.2.1, ⟨h1, hx.1.2.2.1⟩, number_iff.2 hx.1.2.2.2.2.1, ⟨h2, hx.1.2.2.2.2.2⟩⟩

/-- **The changed deal goes back**, and the law applies. -/
theorem back_enter (w : Desk m f C P v O c) (hv : v 10 = Encodable.encode d) (T : Table m' f C P v)
    (a : DealAt m' (O + 128) (O + 640) (O + 864) (some d')) (ht : d'.terms = d.terms) (bd : Deal.fieldsBounded d') (hf : f + 2 ^ 19 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' (upd v 10 (Encodable.encode d')) → f' ≤ f + 2 ^ 13 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 116 ⟨C.toU256 :: Nat.toU256 320 :: Nat.toU256 0x22ea :: (O + 128).toU256 :: ret :: s, m'⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have hp := (T.length (i := 10) (by omega)).1
  simp only [Nat.reduceMul] at hp
  steps_mem [code 116, hp]
  refine rewrite_enter (m' := m'.extend (C + 320) 32) w hv (a.same .extend .extend .extend) T.extend ht bd hf fun M f' P' p T' l1 l2 _ => ?_
  steps_mem []
  exact hQ _ f' P' T' l2

/-- What `_begin` writes at `p`. -/
def begunAt (m : Memory) (p : Nat) (now : Turn) (places : UInt64) : Memory :=
  (((((m.write (p + 64) places.toNat.toU256.toBytes).write (p + 32) now.toNat.toU256.toBytes).write p (Nat.toU256 1).toBytes).write
    (p + 192) (Nat.toU256 0).toBytes).write (p + 128) (Nat.toU256 0).toBytes).write (p + 96) (Nat.toU256 0).toBytes

/-- **A round begins**, whatever was there. -/
theorem begun_row {p : Nat} {places : UInt64} : ∃ u, Row (begunAt m p now places) p (roundWords u (some (.begin now places))) := by
  refine ⟨(m.wordAt (p + 160)).toNat, fun i hi => ?_⟩
  have hi' : i < 7 := hi
  unfold begunAt
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  all_goals simp (disch := omega) only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, wordAt_other, wordAt_same]
  case inr.inr.inr.inr.inr.inl =>
    show _ = (m.wordAt (p + 160)).toNat.toU256
    exact eq_word rfl
  all_goals rfl

/-- A table stays when a round begins. -/
theorem Desk.begun {a : Nat} {places : UInt64} (w : Desk m f C P v O c) (h1 : O ≤ a) (h2 : a + 224 ≤ O + 1376) : Table (begunAt m a now places) f C P v := by
  have p {M : Memory} {b : Nat} {x : U256} (T : Table M f C P v) (hb : O ≤ b) (hb' : b + 32 ≤ O + 1376) : Table (M.write b x.toBytes) f C P v :=
    T.poke w.low w.clear hb hb'
  exact p (p (p (p (p (p w.table (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega))
    (by omega) (by omega)

/-- What is elsewhere stays. -/
theorem begun_same {a b k : Nat} {places : UInt64} (h : b + k ≤ a ∨ a + 224 ≤ b) : Same m (begunAt m a now places) b k :=
  ((((Same.trans (.word (by omega)) (.word (by omega))).trans (.word (by omega))).trans (.word (by omega))).trans (.word (by omega))).trans (.word (by omega))

/-- **After an offer is written**: the first one starts the other side's time, and the second one begins the case unless the two meet. -/
theorem second_enter {o : Option Amount} {q : JuryPool} (w : Desk m f C P v O c) (hv : v 10 = Encodable.encode d) (hd : c.deal = some d')
    (hq : c.pool = some q) (ht : d'.terms = d.terms) (bd : Deal.fieldsBounded d') (bo : offerWord o < 2 ^ 256) (hf : f + 2 ^ 19 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' (upd v 10 (Encodable.encode (if o = none then { d' with offered := now } else if d'.meets then d' else
      { d' with first := some (.begin now q.places) }))) → f' ≤ f + 2 ^ 13 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 115 ⟨(offerWord o).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.words
  have W1 := w.poolWords hq
  have W2 := w.dealWords hd
  have ln := now.toNat_lt; have lp := q.places.toNat_lt
  have a := w.opened.deal
  rw [hd] at a
  have l7 (u : Nat) (r : Option JuryRound) := roundWords_length (u := u) r
  have l16 : (dealWords (O + 640) (O + 864) (some d')).length = 16 := rfl
  cases o with
  | none =>
    rw [ite_eq_left rfl] at hQ
    have go := back_enter (ctx := ctx) (Q := Q) (s := s) (ret := ret) (d' := { d' with offered := now })
      (m' := m.write (O + 128 + 384) now.toNat.toU256.toBytes) w hv (w.table.poke w.low w.clear (by omega) (by omega))
      ⟨(a.own.set 12 (v := now.toNat) rfl).to rfl, a.first.imp fun _ a => a.other (by rw [l7]; omega), a.appeal.imp fun _ a => a.other (by rw [l7]; omega)⟩
      ht bd hf hQ
    rw [code 116] at go
    revert go
    steps_mem [code 115, offerWord, Option.elim_none, low64 ln]
    exact id
  | some x =>
    rw [ite_eq_right (by simp)] at hQ
    have n0 : ¬ (offerWord (some x)).toU256 = 0 := fun e => by
      have := (word_inj bo (Nat.two_pow_pos _)).1 (e.trans word_zero.symm)
      exact absurd this (Nat.succ_ne_zero _)
    steps_mem [code 115, n0]
    refine gap_enter (d := d') W2.2.2.2.2.2.2.2.2.2.2.1 W2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) bd fun M hM => ?_
    have w := hM.desk w
    have W := w.words
    have W1 := w.poolWords hq
    have W2 := w.dealWords hd
    have cv {n : Nat} (h : n < sizeLimit) : 3 * n < 2 ^ 256 ∧ n < 2 ^ 256 := by
      have h : n < 2 ^ 112 := h
      omega
    obtain ⟨c1, c2⟩ := cv bd.1.2.2.2
    have bg : d'.gap < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by
      cases h : d'.byPayee with
      | none => exact Nat.two_pow_pos _
      | some x => exact Nat.lt_trans (bd.2.2 x h) (by decide))
    obtain ⟨m1, m2⟩ := lit_mul (c := 3) (a := d'.terms.minPay) (by decide) c1
    have me : d'.meets = decide (d'.gap ≤ 3 * d'.terms.minPay) := rfl
    by_cases h : 3 * d'.terms.minPay < d'.gap
    · rw [me, ite_eq_right (by rw [decide_eq_true_eq]; exact Nat.not_le.2 h)] at hQ
      steps_mem [W, W1, W2, m1, m2, sub_zero c2 c2, yes_gt bg c1, yes_eq_zero, h, not_true_eq_false, low64 lp, low64 ln, code 272, code 117]
      have w' := (((w.extend (a := O + 128 + 256) (n := 32)).extend (a := O + 128 + 416) (n := 32)).extend (a := O + 32) (n := 32)).extend (a := O + 1088 + 32) (n := 32)
      have a := w'.opened.deal
      rw [hd] at a
      exact back_enter (d' := { d' with first := some (.begin now q.places) }) w' hv (w'.begun (a := O + 640) (by omega) (by omega))
        ⟨(a.own.same (begun_same (.inl (by rw [dealWords_length])))).to rfl, begun_row, a.appeal.imp fun _ a => a.same (begun_same (.inr (by omega)))⟩ ht bd hf hQ
    · rw [me, ite_eq_left (by rw [decide_eq_true_eq]; exact Nat.le_of_not_lt h)] at hQ
      steps_mem [W, W1, W2, m1, m2, sub_zero c2 c2, yes_gt bg c1, yes_eq_zero, h, not_false_eq_true]
      have w' := w.extend (a := O + 128 + 256) (n := 32)
      exact back_enter w' hv w'.table (hd ▸ w'.opened.deal) ht bd hf hQ

/-- **The offer is written**, and the case begins if it is the second and they do not meet. -/
theorem offered_enter {a b : U256} {side : Side} {share : Amount} {q : JuryPool} (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d)
    (hq : c.pool = some q) (bd : Deal.fieldsBounded d) (bs : share < sizeLimit) (hf : f + 2 ^ 19 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' { c with deal := some (d.afterOffer side now q.places share) }.values → f' ≤ f + 2 ^ 13 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 113 ⟨a :: b :: Nat.toU256 0 :: share.toU256 :: (sideWord side - 1).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 ::
      (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W2 := w.dealWords hd
  have cv {n : Nat} (h : n < sizeLimit) : (n.toU256.gtCheck (n + 1).toU256) = 0 := by
    have h : n < 2 ^ 112 := h
    exact (gt_zero (by omega) (by omega)).2 (by omega)
  have n1 := cv bs
  have hv10 : v 10 = Encodable.encode d := by rw [hv]; show cellBytes c.deal = _; rw [hd]; rfl
  have of {o : Option Amount} (h : ∀ x ∈ o, x < sizeLimit) : offerWord o < 2 ^ 256 := by
    cases o with
    | none => exact Nat.two_pow_pos _
    | some a => exact Nat.lt_trans (Nat.succ_lt_succ (h a rfl)) (by decide)
  have a := w.opened.deal
  rw [hd] at a
  have l7 (u : Nat) (r : Option JuryRound) := roundWords_length (u := u) r
  have w1 {d' : Deal} {k : Nat} (hk : O + 128 ≤ k) (hk' : k + 32 ≤ O + 640) (o : Row (m.write k (share + 1).toU256.toBytes) (O + 128) (dealWords (O + 640) (O + 864) (some d')))
      (e1 : d'.first = d.first) (e2 : d'.appeal = d.appeal) :
      Desk (m.write k (share + 1).toU256.toBytes) f C P v O { c with deal := some d' } := by
    refine w.poke (by omega) (by omega) ⟨w.opened.head.other (by simp; omega), ⟨o, ?_, ?_⟩, w.opened.pool.other (by rw [poolWords_length]; omega),
      w.opened.place.other (by rw [placeWords_length]; omega)⟩
    · show ∃ u, Row _ _ (StepLaws.roundWords u d'.first)
      rw [e1]
      exact a.first.imp fun _ a => a.other (by rw [l7]; omega)
    · show ∃ u, Row _ _ (StepLaws.roundWords u (d'.appeal.map (·.1)))
      rw [e2]
      exact a.appeal.imp fun _ a => a.other (by rw [l7]; omega)
  cases side with
  | payer =>
    have go := second_enter (ctx := ctx) (Q := Q) (s := s) (ret := ret) (now := now) (d' := { d with byPayer := some share }) (o := d.byPayee) (q := q)
      ((w1 (d' := { d with byPayer := some share }) (k := O + 128 + 320) (by omega) (by omega) ((a.own.set 10 (v := share + 1) rfl).to rfl) rfl rfl).extend (a := O + 128 + 352) (n := 32)) hv10 rfl hq rfl
      ⟨bd.1, fun x h => by obtain rfl := Option.some.inj h; exact bs, bd.2.2⟩ (of bd.2.2) hf fun M f' P' T l => hQ M f' P' (T.to (by rw [hv]; exact values_deal)) l
    steps_mem [code 113, code 114, sideWord, Nat.sub_self, W2, n1]
    exact go
  | payee =>
    have go := second_enter (ctx := ctx) (Q := Q) (s := s) (ret := ret) (now := now) (d' := { d with byPayee := some share }) (o := d.byPayer) (q := q)
      ((w1 (d' := { d with byPayee := some share }) (k := O + 128 + 352) (by omega) (by omega) ((a.own.set 11 (v := share + 1) rfl).to rfl) rfl rfl).extend (a := O + 128 + 320) (n := 32)) hv10 rfl hq rfl
      ⟨bd.1, bd.2.1, fun x h => by obtain rfl := Option.some.inj h; exact bs⟩ (of bd.2.1) hf fun M f' P' T l => hQ M f' P' (T.to (by rw [hv]; exact values_deal)) l
    rw [code 115] at go
    revert go
    steps_mem [code 113, code 114, sideWord, Nat.reduceSub, W2, n1]
    exact id

/-- The desk stays when memory grows. -/
theorem Desk.grown (w : Desk m f C P v O c) (g : Grown m m' f f') : Desk m' f' C P v O c := by
  have := w.low; have := w.high; have := w.table.low
  exact ⟨w.table.grown g, w.opened.same (g.same.part (by omega) (by omega)), w.low, Nat.le_trans w.high g.le, w.clear⟩

/-- **Once something is refused**, nothing else is looked at. -/
theorem refused_enter {a b e x y z w : U256} : ∀ k ∈ [108, 109, 110, 111, 112, 113],
    (Enter prog ctx k ⟨a :: b :: Nat.toU256 1 :: e :: x :: y :: z :: w :: D :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl | rfl | rfl | rfl | rfl := hk
  all_goals steps_mem [code 108, code 109, code 110, code 111, code 112, code 113, code 35]

/-- **One more thing that must hold.** -/
theorem holds_enter {p : Prop} [Decidable p] {a b e x y z w : U256} (k : Nat) (hk : k ∈ [108, 109, 110, 111, 112, 113])
    (yes : p → Enter prog ctx k ⟨a :: b :: Nat.toU256 0 :: e :: x :: y :: z :: w :: D :: ret :: s, m⟩ Q)
    (no : ¬ p → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx k ⟨a :: b :: StepVMRoot.yes (¬ p) :: e :: x :: y :: z :: w :: D :: ret :: s, m⟩ Q := by
  by_cases h : p
  · simpa only [StepVMRoot.yes, h, not_true_eq_false, ite_false] using yes h
  · simpa only [StepVMRoot.yes, h, not_false_eq_true, ite_true] using (refused_enter k hk).2 (no h)

/-- What the contract sees of a field that is there. -/
theorem field_at {o k n : Nat} {t : UInt8} (h : BytesIn ctx D xs) (hn : Tagged xs o t k n) (hk : k ≤ 32) :
    (D + Nat.toU256 o).toNat = D.toNat + o ∧ (Nat.toU256 (o + 1) + D).toNat = D.toNat + o + 1 ∧ (D + Nat.toU256 (o + 1)).toNat = D.toNat + o + 1 ∧
      wordOf ctx (D.toNat + o) >>> 248 = t.toNat.toU256 ∧ ((o < xs.length) = True) ∧ ((xs.length < o + (k + 1)) = False) := by
  have ho := (tagged_iff h hk).1 ⟨n, hn⟩
  refine ⟨(place_at h (by omega)).1, (place_at h (by omega)).2, (place_at h (o := o + 1) (by omega)).1, ?_, eq_true (by omega), eq_false (by omega)⟩
  rw [tag_word h (by omega), ho.2]

/-- An amount is a word. -/
theorem size_word {n : Nat} (h : n < sizeLimit) : n < 2 ^ 256 := Nat.lt_trans h (by decide)

/-- An offer's word is zero when there is none. -/
theorem offer_word {o : Option Amount} (h : ∀ x ∈ o, x < sizeLimit) : ((offerWord o).toU256.eqCheck 0).eqCheck 0 = StepVMRoot.yes (¬ o = none) := by
  cases o with
  | none => rw [show offerWord none = 0 from rfl]; exact (by decide +kernel : ((Nat.toU256 0).eqCheck 0).eqCheck 0 = Nat.toU256 0)
  | some a =>
    have h : a + 1 < 2 ^ 256 := Nat.lt_trans (Nat.succ_lt_succ (h a rfl)) (by decide)
    rw [show offerWord (some a) = a + 1 from rfl, zero_test h, yes_not]
    exact yes_congr (by simp)

/-- A deposit is a word. -/
theorem deposit_word {a b : Nat} (ha : a < sizeLimit) (hb : b < sizeLimit) : 3 * max b (a / 30) < 2 ^ 256 := by
  have ha : a < 2 ^ 112 := ha
  have hb : b < 2 ^ 112 := hb
  omega

/-- **The deposit** is the side's. -/
theorem deposit_stage {side : Side} {dep : Amount} {e : U256} (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hx : BytesIn ctx D xs)
    (hn : Tagged xs 110 6 32 dep) (hf : f < 2 ^ 64)
    (yes : dep = (if side = .payee then d.terms.deposit else 0) → ∀ M a b, Looked m M →
      Enter prog ctx 113 ⟨a :: b :: Nat.toU256 0 :: e :: (sideWord side - 1).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, M⟩ Q)
    (no : ¬ dep = (if side = .payee then d.terms.deposit else 0) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 112 ⟨xs.length.toU256 :: D :: Nat.toU256 0 :: e :: (sideWord side - 1).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_316a_c112 q Q ↔ Enter prog ctx 270 q Q := (code 270).symm
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have g5 : UInt8.toNat 6 = 6 := rfl
  rw [g5] at g1
  steps_mem [code 112, at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3]
  refine (gather270 31 1 rfl).2 ?_
  rw [hg]
  have ha : d.terms.amount < 2 ^ 112 := bd.1.2.1
  have hm : d.terms.minPay < 2 ^ 112 := bd.1.2.2.2
  have hd1 := deposit_word bd.1.2.1 bd.1.2.2.2
  have hd2 := hn.1
  cases side with
  | payee =>
    steps_mem [code 270, code 118, sideWord, W, g4, Nat.reduceSub, deposit_enter ha hm, yes_eq, yes_not]
    exact holds_enter _ (by decide) (fun h => yes h _ _ _ (.extend (.extend .refl))) fun h => no h _ (.extend (.extend .refl))
  | payer =>
    steps_mem [code 270, code 118, sideWord, W, g4, Nat.sub_self, yes_eq, yes_not]
    exact holds_enter _ (by decide) (fun h => yes h _ _ _ .refl) fun h => no h _ .refl

/-- **The resource** is the deal's. -/
theorem resource_stage {side : Side} {r : ResourceId} {e : U256} (w : Desk m f C P v O c) (hd : c.deal = some d) (hx : BytesIn ctx D xs)
    (hn : Tagged xs 101 0 8 r.toNat) (hf : f < 2 ^ 64)
    (yes : r = d.terms.resource → ∀ M, Looked m M → Enter prog ctx 112 ⟨xs.length.toU256 :: D :: Nat.toU256 0 :: e :: (sideWord side - 1).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, M⟩ Q)
    (no : ¬ r = d.terms.resource → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 111 ⟨xs.length.toU256 :: D :: Nat.toU256 0 :: e :: (sideWord side - 1).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_31e8_c111 q Q ↔ Enter prog ctx 268 q Q := (code 268).symm
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have g5 : (UInt8.toNat 0).toU256 = 0 := rfl
  have l1 := r.toNat_lt; have l2 := d.terms.resource.toNat_lt
  rw [g5] at g1
  steps_mem [code 111, at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3]
  refine (gather268 7 1 rfl).2 ?_
  rw [hg]
  steps_mem [code 268, W, g4, low64 l1, low64 l2, low64' l1, low64' l2, yes_eq, yes_not]
  simp only [eq_comm (a := d.terms.resource.toNat), UInt64.toNat_inj]
  exact holds_enter _ (by decide) (fun h => yes h _ (.extend .refl)) fun h => no h _ (.extend .refl)

/-- **The share** is no more than the amount. -/
theorem share_stage {side : Side} {share : Amount} {a b : U256} (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hs : share < 2 ^ 256) (hf : f < 2 ^ 64)
    (yes : share ≤ d.terms.amount → ∀ M, Looked m M → Enter prog ctx 111 ⟨a :: b :: Nat.toU256 0 :: share.toU256 :: (sideWord side - 1).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, M⟩ Q)
    (no : ¬ share ≤ d.terms.amount → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 110 ⟨a :: b :: Nat.toU256 0 :: share.toU256 :: (sideWord side - 1).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  have ha := size_word bd.1.2.1
  steps_mem [code 110, W, yes_gt]
  rw [yes_congr (Nat.not_le (a := share) (b := d.terms.amount)).symm]
  exact holds_enter _ (by decide) (fun h => yes h _ (.extend .refl)) fun h => no h _ (.extend .refl)

/-- **The side** has no offer yet. -/
theorem own_stage {side : Side} {a b e : U256} (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f < 2 ^ 64)
    (yes : d.offer side = none → ∀ M, Looked m M → Enter prog ctx 110 ⟨a :: b :: Nat.toU256 0 :: e :: (sideWord side - 1).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, M⟩ Q)
    (no : ¬ d.offer side = none → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 109 ⟨a :: b :: Nat.toU256 0 :: e :: (sideWord side - 1).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  cases side with
  | payee =>
    steps_mem [code 109, code 119, W, sideWord, Nat.reduceSub, offer_word bd.2.2]
    exact holds_enter _ (by decide) (fun h => yes h _ (.extend .refl)) fun h => no h _ (.extend .refl)
  | payer =>
    steps_mem [code 109, code 119, W, sideWord, Nat.sub_self, offer_word bd.2.1]
    exact holds_enter _ (by decide) (fun h => yes h _ (.extend .refl)) fun h => no h _ (.extend .refl)

/-- Whether a result says that the deal has ended. -/
theorem done_word {res : Option Deal.Result} (r : Row m f (resultWords res)) : (m.wordAt f).eqCheck 0 = StepVMRoot.yes (res = none) := by
  rw [show m.wordAt f = _ from r 0 (by cases res <;> exact Nat.zero_lt_succ _)]
  cases res with
  | none => exact (by decide +kernel : (Nat.toU256 0).eqCheck 0 = Nat.toU256 1)
  | some r => exact ((by decide +kernel : (Nat.toU256 1).eqCheck 0 = 0)).trans (yes_eq_zero.2 (by simp)).symm

/-- **The deal** has not ended. -/
theorem result_stage {side : Side} {e : U256} (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : d.result now = none → ∀ M, Desk M (f + 96) C P v O c → Enter prog ctx 109 ⟨xs.length.toU256 :: D :: Nat.toU256 0 :: e :: (sideWord side - 1).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, M⟩ Q)
    (no : ¬ d.result now = none → ∀ M, Desk M (f + 96) C P v O c → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 108 ⟨xs.length.toU256 :: D :: Nat.toU256 0 :: e :: (sideWord side - 1).toU256 :: O.toU256 :: now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have ln := now.toNat_lt
  steps_mem [code 108, low64 ln]
  refine result_enter w hd bd hf fun M g r => ?_
  have w' := w.grown g
  have e0 := done_word r
  steps_mem [e0, yes_not]
  exact holds_enter _ (by decide) (fun h => yes h _ w'.extend) fun h => no h _ w'.extend

/-- A guard before an answer. -/
theorem guard_some {α : Type} {p : Prop} [Decidable p] {x : α} : ((if p then pure () else failure : Option Unit).bind fun _ => pure x) = if p then some x else none := by
  split <;> rfl

/-- **`_offer`** is the law. -/
theorem offer_enter {deal : DealId} {share dep : Amount} {file : ByteArray} {r : ResourceId} {q : JuryPool} (w : Desk m f C P v O c) (hv : v = c.values)
    (hd : c.deal = some d) (hp : c.pool = some q) (bd : Deal.fieldsBounded d) (b1 : share < 2 ^ 256) (b2 : dep < 2 ^ 256) (hz : file.size = 32)
    (hx : BytesIn ctx D xs) (he : xs = DealAction.encodeFields (.offer deal d.terms.pool share file r dep)) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.offer deal d.terms.pool share file r dep))) :
    Enter prog ctx 212 ⟨C.toU256 :: O.toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  obtain ⟨-, n1, n2, n3⟩ := offer_fields he b1 b2 hz
  have at_loop {q : St} : Ends prog ctx t_2fef_c212 q Q ↔ Enter prog ctx 315 q Q := (code 315).symm
  have W := w.words
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx n1 (by decide)
  have hg := n1.gather hx (by decide)
  have g4 : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have g5 : UInt8.toNat 6 = 6 := rfl
  rw [g5] at g1
  steps_mem [code 212, W]
  refine sideOf_enter w.extend hd (by omega) fun M w => ?_
  steps_mem [at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3]
  refine (gather315 31 1 rfl).2 ?_
  rw [hg]
  cases h1 : d.sideOf signer with
  | none =>
    steps_mem [code 315, code 108, code 109, code 110, code 111, code 112, code 113, code 35, g4, Option.elim, sided_enter]
    exact hQ.no (by simp only [dealLaw, hd, h1, Option.bind_eq_bind, Option.bind_some, Option.bind_none]) (hv ▸ w.table) (by omega)
  | some side =>
    have fl : (flagWord d.accepted).toU256.eqCheck 0 = StepVMRoot.yes (¬ d.accepted = true) := by cases d.accepted <;> decide +kernel
    have eq : dealLaw now signer c (.offer deal d.terms.pool share file r dep) = if d.accepted = true ∧ d.result now = none ∧ d.offer side = none ∧
        share ≤ d.terms.amount ∧ r = d.terms.resource ∧ dep = (if side = .payee then d.terms.deposit else 0) then
        some { c with deal := some (d.afterOffer side now q.places share) } else none := by
      simp only [dealLaw, hd, hp, h1, Option.bind_eq_bind, Option.bind_some, guard, true_and]
      exact guard_some
    rw [eq] at hQ
    have no {M : Memory} {f'} (T : Desk M f' C P v O c) (h : f' ≤ f + 96) (hh : ¬ (d.accepted = true ∧ d.result now = none ∧ d.offer side = none ∧
        share ≤ d.terms.amount ∧ r = d.terms.resource ∧ dep = (if side = .payee then d.terms.deposit else 0))) : Q (.returned ⟨Nat.toU256 0 :: s, M⟩) :=
      hQ.no (ite_eq_right hh) (hv ▸ T.table) (by omega)
    have W := w.dealWords hd
    suffices go : Enter prog ctx 108 ⟨xs.length.toU256 :: D :: StepVMRoot.yes (¬ d.accepted = true) :: share.toU256 :: (sideWord side - 1).toU256 :: O.toU256 ::
        now.toNat.toU256 :: C.toU256 :: (O + 128).toU256 :: ret :: s, M.extend (O + 128 + 288) 32⟩ Q by
      cases side with
      | payer =>
        steps_mem [code 315, g4, Option.elim, sideWord, sided_enter, W, fl]
        exact go
      | payee =>
        steps_mem [code 315, g4, Option.elim, sideWord, sided_enter, W, fl]
        exact go
    refine holds_enter _ (by decide) (fun a1 => ?_) fun h => no w.extend (by omega) fun e => h e.1
    refine result_stage w.extend hd bd (by omega) (fun a2 M w => ?_) fun h M w => no w (by omega) fun e => h e.2.1
    refine own_stage w hd bd (by omega) (fun a3 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.1
    replace w := l.desk w
    refine share_stage w hd bd b1 (by omega) (fun a4 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.2.1
    replace w := l.desk w
    refine resource_stage w hd hx n2 (by omega) (fun a5 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.2.2.1
    replace w := l.desk w
    refine deposit_stage w hd bd hx n3 (by omega) (fun a6 M a b l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.2.2.2
    replace w := l.desk w
    exact offered_enter w hv hd hp bd (Nat.lt_of_le_of_lt a4 bd.1.2.1) (by omega) fun M f' P' T l => hQ.yes (ite_eq_left ⟨a1, a2, a3, a4, a5, a6⟩) T rfl (by omega)

end Knomosis.StepLaws
