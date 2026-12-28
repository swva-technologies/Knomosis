-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealPool
import Knomosis.StepLaws.Enacting

/-!
Knomosis.StepLaws.DealWork: accepting an open deal, and how any law of an open
deal writes it back (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f f' C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d d' : Deal}

/-- The values by another name. -/
theorem Table.to {v' : Nat → List UInt8} (T : Table m f C P v) (e : v = v') : Table m f C P v' := e ▸ T

/-- **The deal is written back**: its terms are taken from the value before. -/
theorem rewrite_enter (w : Desk m f C P v O c) (hv : v 10 = Encodable.encode d) (a : DealAt m' (O + 128) (O + 640) (O + 864) (some d'))
    (T : Table m' f C P v) (ht : d'.terms = d.terms) (hd : Deal.fieldsBounded d') (hf : f + 2 ^ 19 < 2 ^ 64)
    (hQ : ∀ (M : Memory) (f' : Nat) (P' : Nat → Nat) (p : Nat), Table (M.write (C + 320) p.toU256.toBytes) f' C P' (upd v 10 (Encodable.encode d')) → f ≤ f' → f' ≤ f + 2 ^ 13 →
      Same m' M O 1376 → Q (.returned ⟨p.toU256 :: s, M⟩)) :
    Enter prog ctx 260 ⟨(O + 128).toU256 :: (P 10).toU256 :: ret :: s, m'⟩ Q := by
  have lo := w.low; have hi := w.high; have lt := T.low
  have cl := w.clear 10 (by omega)
  have ts := hd.1.1
  rw [ht] at ts
  obtain ⟨hP, T1⟩ := T.cut hv ts
  have h10 := T1.held 10 (by omega)
  have hl : 194 ≤ (v 10).length := by
    rw [hv, show Encodable.encode d = Encodable.encode d.terms ++ (Encodable.encode d.accepted ++ (Codec.offer.encode d.byPayer ++ (Codec.offer.encode d.byPayee ++
      (Encodable.encode d.offered ++ (Encodable.encode d.first ++ Encodable.encode d.appeal))))) from rfl, List.length_append, terms_length ts]
    omega
  simp only [upd, ite_true] at h10
  rw [← ht] at h10
  refine dealValue_enter (d := d') T.free (by omega) a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd hd.1.1 h10 (by omega) (by omega)
    (by omega) (by omega) fun M f' p g l1 l2 k => ?_
  have T2 := T1.set (i := 10) (by omega) g k (.inl l2)
  refine hQ M f' _ p (T2.to ?_) g.le l1 (.trans (.word (by omega)) (g.same.part (by omega) (by omega)))
  funext i; unfold upd; split <;> rfl

/-- The deal's words. -/
theorem Desk.dealWords (w : Desk m f C P v O c) (h : c.deal = some d) : m.wordAt (O + 128) = d.terms.resource.toNat.toU256 ∧
    m.wordAt (O + 128 + 32) = d.terms.payer.toNat.toU256 ∧ m.wordAt (O + 128 + 64) = d.terms.agent.toNat.toU256 ∧
    m.wordAt (O + 128 + 96) = d.terms.payee.toNat.toU256 ∧ m.wordAt (O + 128 + 128) = d.terms.pool.toNat.toU256 ∧
    m.wordAt (O + 128 + 160) = d.terms.amount.toU256 ∧ m.wordAt (O + 128 + 192) = d.terms.fallback.toU256 ∧
    m.wordAt (O + 128 + 224) = d.terms.last.toNat.toU256 ∧ m.wordAt (O + 128 + 256) = d.terms.minPay.toU256 ∧
    m.wordAt (O + 128 + 288) = (flagWord d.accepted).toU256 ∧ m.wordAt (O + 128 + 320) = (offerWord d.byPayer).toU256 ∧
    m.wordAt (O + 128 + 352) = (offerWord d.byPayee).toU256 ∧ m.wordAt (O + 128 + 384) = d.offered.toNat.toU256 ∧
    m.wordAt (O + 128 + 416) = (O + 640).toU256 ∧ m.wordAt (O + 128 + 448) = (O + 864).toU256 := by
  have w := w.opened.deal.own
  rw [h] at w
  exact ⟨w 0 (by simp [StepLaws.dealWords]), w 1 (by simp [StepLaws.dealWords]), w 2 (by simp [StepLaws.dealWords]), w 3 (by simp [StepLaws.dealWords]),
    w 4 (by simp [StepLaws.dealWords]), w 5 (by simp [StepLaws.dealWords]), w 6 (by simp [StepLaws.dealWords]), w 7 (by simp [StepLaws.dealWords]),
    w 8 (by simp [StepLaws.dealWords]), w 9 (by simp [StepLaws.dealWords]), w 10 (by simp [StepLaws.dealWords]), w 11 (by simp [StepLaws.dealWords]),
    w 12 (by simp [StepLaws.dealWords]), w 13 (by simp [StepLaws.dealWords]), w 14 (by simp [StepLaws.dealWords])⟩

/-- The values with another deal and pool. -/
theorem values_two {q : JuryPool} : upd (upd c.values 10 (Encodable.encode d)) 7 (Encodable.encode q) =
    { c with deal := some d, pool := some q }.values :=
  (congrArg (fun v => upd v 7 (Encodable.encode q)) (values_deal (c := c) (d := d))).trans (values_pool (c := { c with deal := some d }))

/-- The pool is written back last. -/
theorem repool_enter {q : JuryPool} {o : Nat} (T : Table m f C P v) (r : Row m o (poolWords (some q))) (ho : 128 ≤ o) (ho' : o + 160 ≤ f)
    (bq : JuryPool.fieldsBounded q) (hf : f + 2 ^ 19 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' (upd v 7 (Encodable.encode q)) → f' ≤ f + 2 ^ 11 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 156 ⟨o.toU256 :: Nat.toU256 6308 :: Nat.toU256 224 :: C.toU256 :: ret :: s, m⟩ (Then prog ctx t_18a4_c107 Q) := by
  have := T.low; have := T.high
  have e1 : (Nat.toU256 224 + C.toU256) = (C + 224).toU256 := by rw [Nat.toU256_add_toU256, Nat.add_comm]
  refine poolValue_enter T.free (by omega) r ho ho' bq fun M2 f2 p2 g2 l2 l3 k2 => ?_
  steps_mem [e1]
  exact hQ _ f2 _ (T.set (i := 7) (by omega) g2 k2 (.inl l3)) (by omega)

/-- So after the deal. -/
theorem repool_then {q : JuryPool} {p : Nat} (T : Table (m.write (C + 320) p.toU256.toBytes) f C P v) (r : Row m (O + 1088) (poolWords (some q)))
    (wO : m.wordAt (O + 32) = (O + 1088).toU256) (hO : C + 384 ≤ O) (ho' : O + 1376 ≤ f)
    (bq : JuryPool.fieldsBounded q) (hf : f + 2 ^ 19 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' (upd v 7 (Encodable.encode q)) → f' ≤ f + 2 ^ 11 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Then prog ctx t_2f58_c107 Q (.returned ⟨p.toU256 :: (C + 320).toU256 :: (O + 32).toU256 :: Nat.toU256 6308 :: Nat.toU256 224 :: C.toU256 :: ret :: s, m⟩) := by
  have := T.low
  steps_mem [wO]
  exact repool_enter T.extend (r.other (by simp only [poolWords, List.length_cons, List.length_nil]; omega)).extend (by omega) (by omega) bq hf hQ

/-- The deal and then the pool are written back. -/
theorem both_enter {q' : JuryPool} (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d) (T : Table m' f C P v)
    (a : DealAt m' (O + 128) (O + 640) (O + 864) (some d')) (r : Row m' (O + 1088) (poolWords (some q'))) (wO : m'.wordAt (O + 32) = (O + 1088).toU256)
    (ht : d'.terms = d.terms) (bd : Deal.fieldsBounded d') (bq : JuryPool.fieldsBounded q') (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' { c with deal := some d', pool := some q' }.values → f' ≤ f + 2 ^ 15 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 260 ⟨(O + 128).toU256 :: (P 10).toU256 :: Nat.toU256 12120 :: (C + 320).toU256 :: (O + 32).toU256 :: Nat.toU256 6308 :: Nat.toU256 224 ::
      C.toU256 :: ret :: s, m'⟩ (Then prog ctx t_2f58_c107 Q) := by
  have := w.low; have := w.high; have := w.table.low
  have h1 : (poolWords (some q')).length = 5 := rfl
  refine rewrite_enter (d := d) (d' := d') w (by rw [hv]; show cellBytes c.deal = _; rw [hd]; rfl) a T ht bd (by omega) fun M f' P' p T1 l0 l1 s1 => ?_
  exact repool_then T1 (r.same (s1.part (by omega) (by rw [h1]; omega))) (by rw [s1.wordAt (by omega) (by omega), wO]) w.low (by omega) bq (by omega)
    fun M2 f2 P2 T2 l2 => hQ M2 f2 P2 (T2.to (by rw [hv]; exact values_two)) (by omega)

/-- The deal is accepted, and its amount counts for the pool. -/
theorem accept_then {q : JuryPool} (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d) (hp : c.pool = some q)
    (bd : Deal.fieldsBounded d) (bq : q.maxDeal < sizeLimit ∧ q.maxOpen < sizeLimit ∧ q.opened + d.terms.amount < sizeLimit) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' { c with deal := some { d with accepted := true }, pool := some { q with opened := q.opened + d.terms.amount } }.values →
      f' ≤ f + 2 ^ 15 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 260 ⟨(O + 128).toU256 :: (P 10).toU256 :: Nat.toU256 12120 :: (C + 320).toU256 :: (O + 32).toU256 :: Nat.toU256 6308 :: Nat.toU256 224 ::
      C.toU256 :: ret :: s, (((m.write (O + 128 + 288) (Nat.toU256 1).toBytes).extend (O + 32) 32).write (O + 1088 + 128)
        (q.opened + d.terms.amount).toU256.toBytes).extend (C + 320) 32⟩ (Then prog ctx t_2f58_c107 Q) := by
  have := w.low; have := w.high; have := w.table.low
  have T := (((w.table.poke (a := O + 128 + 288) (w := Nat.toU256 1) w.low w.clear (by omega) (by omega)).extend (a := O + 32) (n := 32)).poke
    (a := O + 1088 + 128) (w := (q.opened + d.terms.amount).toU256) w.low w.clear (by omega) (by omega)).extend (a := C + 320) (n := 32)
  have a := w.opened.deal
  have r := w.opened.pool
  rw [hd] at a
  rw [hp] at r
  have l5 : (poolWords (some q)).length = 5 := rfl
  have l16 : (dealWords (O + 640) (O + 864) (some d)).length = 16 := rfl
  have l7 (u : Nat) (r : Option JuryRound) := roundWords_length (u := u) r
  refine both_enter w hv hd T ⟨?_, ?_, ?_⟩ ?_ ?_ (d' := { d with accepted := true }) rfl bd (q' := { q with opened := q.opened + d.terms.amount }) bq hf hQ
  · exact ((((a.own.set 9 (v := 1) rfl).extend).other (by rw [List.length_set]; omega)).extend).to rfl
  · exact a.first.imp fun _ a => (((a.other (by rw [l7]; omega)).extend).other (by rw [l7]; omega)).extend
  · exact a.appeal.imp fun _ a => (((a.other (by rw [l7]; omega)).extend).other (by rw [l7]; omega)).extend
  · exact ((((r.other (by rw [l5]; omega)).extend).set 4 (v := q.opened + d.terms.amount) rfl).extend).to rfl
  · simp (disch := omega) only [wordAt_extend, wordAt_other]
    exact w.words.2.1

/-- **`_accept`** is the law. -/
theorem accept_enter {deal : DealId} {q : JuryPool} (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d) (hp : c.pool = some q)
    (bd : Deal.fieldsBounded d) (bq : JuryPool.fieldsBounded q) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.accept deal d.terms.pool))) :
    Enter prog ctx 213 ⟨C.toU256 :: O.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have ls := signer.toNat_lt; have ln := now.toNat_lt; have lp := d.terms.payee.toNat_lt; have ll := d.terms.last.toNat_lt
  have b112 {n : Nat} (h : n < sizeLimit) : n < 2 ^ 112 := h
  have b1 := b112 bd.1.2.1; have b2 := b112 bq.1; have b3 := b112 bq.2.1; have b4 := b112 bq.2.2
  have W := w.words
  have W1 := w.poolWords hp
  have W2 := w.dealWords hd
  have ab {a b : Nat} (h1 : a < 2 ^ 112) (h2 : b < 2 ^ 112) : a + b < 2 ^ 113 ∧ a + b < 2 ^ 256 ∧ a < 2 ^ 256 ∧ b < 2 ^ 256 := by omega
  obtain ⟨c1, c2, c3, c4⟩ := ab b4 b1
  obtain ⟨-, -, c5, c6⟩ := ab b2 b3
  have sum {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := sum_enter (ctx := ctx) (m := M) (x := q.opened) (y := d.terms.amount) (ret := r) (s := s') (Q := Q') c2
  have eq : dealLaw now signer c (.accept deal d.terms.pool) = if signer = d.terms.payee ∧ d.accepted = false ∧ now < d.terms.last ∧
      d.terms.amount ≤ q.maxDeal ∧ q.opened + d.terms.amount ≤ q.maxOpen then
      some { c with deal := some { d with accepted := true }, pool := some { q with opened := q.opened + d.terms.amount } } else none := by
    simp only [dealLaw, hd, hp, Option.bind_eq_bind, Option.bind_some, guard, true_and]
    split <;> rfl
  rw [eq] at hQ
  have no {M : Memory} (T : Table M f C P v) (hh : ¬ (signer = d.terms.payee ∧ d.accepted = false ∧ now < d.terms.last ∧
      d.terms.amount ≤ q.maxDeal ∧ q.opened + d.terms.amount ≤ q.maxOpen)) : Q (.returned ⟨Nat.toU256 0 :: s, M⟩) :=
    hQ.no (ite_eq_right hh) (hv ▸ T) (by omega)
  have f0 : ((Nat.toU256 (flagWord false)).eqCheck 0).eqCheck 0 = Nat.toU256 0 := by decide +kernel
  have f1 : ((Nat.toU256 (flagWord true)).eqCheck 0).eqCheck 0 = Nat.toU256 1 := by decide +kernel
  by_cases a1 : signer.toNat = d.terms.payee.toNat
  case neg =>
    steps_mem [code 213, code 104, code 105, code 106, code 107, code 29, W, W1, W2, sum, low64 ls, low64 lp, low64' lp, low64 ln, low64' ll, low64 ll, yes_eq, yes_lt, yes_gt, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, a1]
    refine no (by still_table w.table) fun e => a1 (congrArg _ e.1)
  cases a2 : d.accepted with
  | true =>
    rw [a2] at W2
    steps_mem [code 213, code 104, code 105, code 106, code 107, code 29, W, W1, W2, sum, low64 ls, low64 lp, low64' lp, low64 ln, low64' ll, low64 ll, yes_eq, yes_lt, yes_gt, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, a1, f1]
    refine no (by still_table w.table) fun e => by simp [a2] at e
  | false =>
    rw [a2] at W2
    by_cases a3 : now.toNat < d.terms.last.toNat
    case neg =>
      steps_mem [code 213, code 104, code 105, code 106, code 107, code 29, W, W1, W2, sum, low64 ls, low64 lp, low64' lp, low64 ln, low64' ll, low64 ll, yes_eq, yes_lt, yes_gt, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, a1, f0, a3]
      refine no (by still_table w.table) fun e => a3 e.2.2.1
    by_cases a4 : q.maxDeal < d.terms.amount
    case pos =>
      steps_mem [code 213, code 104, code 105, code 106, code 107, code 29, W, W1, W2, sum, low64 ls, low64 lp, low64' lp, low64 ln, low64' ll, low64 ll, yes_eq, yes_lt, yes_gt, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, a1, f0, a3, a4]
      refine no (by still_table w.table) fun e => absurd e.2.2.2.1 (Nat.not_le.2 a4)
    by_cases a5 : q.maxOpen < q.opened + d.terms.amount
    case pos =>
      steps_mem [code 213, code 104, code 105, code 106, code 107, code 29, W, W1, W2, sum, low64 ls, low64 lp, low64' lp, low64 ln, low64' ll, low64 ll, yes_eq, yes_lt, yes_gt, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, a1, f0, a3, a4, a5]
      refine no (by still_table w.table) fun e => absurd e.2.2.2.2 (Nat.not_le.2 a5)
    steps_mem [code 213, code 104, code 105, code 106, code 107, code 29, W, W1, W2, sum, low64 ls, low64 lp, low64' lp, low64 ln, low64' ll, low64 ll, yes_eq, yes_lt, yes_gt, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, a1, f0, a3, a4, a5, (w.value 10 (by omega)).1]
    refine accept_then (m := _) ?_ hv hd hp bd ⟨bq.1, bq.2.1, Nat.lt_of_le_of_lt (Nat.le_of_not_lt a5) bq.2.1⟩ hf fun M f' P' T l => hQ.yes (ite_eq_left ?_) T rfl (by omega)
    · iterate 12 with_reducible apply Desk.extend
      exact w
    · exact ⟨UInt64.toNat_inj.1 a1, a2, a3, Nat.le_of_not_lt a4, Nat.le_of_not_lt a5⟩

end Knomosis.StepLaws
