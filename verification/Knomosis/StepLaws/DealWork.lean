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

variable {e3 : U256}

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f f' C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d d' : Deal}

/-- The values by another name. -/
theorem Table.to {v' : Nat → List UInt8} (T : Table m f C P v) (e : v = v') : Table m f C P v' := e ▸ T

/-- **The deal is written back**: its terms are taken from the value before. -/
theorem rewrite_enter (w : Desk m f C P v O c) (hv : v 10 = Encodable.encode d) (a : DealAt m' (O + 128) (O + 704) (O + 896) (some d'))
    (T : Table m' f C P v) (ht : d'.terms = d.terms) (hd : Deal.fieldsBounded d') (hf : f + 2 ^ 19 < 2 ^ 64)
    (hQ : ∀ (M : Memory) (f' : Nat) (P' : Nat → Nat) (p : Nat), Table (M.write (C + 320) p.toU256.toBytes) f' C P' (upd v 10 (Encodable.encode d')) → f ≤ f' → f' ≤ f + 2 ^ 13 →
      Same m' M O 1408 → Q (.returned ⟨p.toU256 :: s, M⟩)) :
    Enter prog ctx 267 ⟨(O + 128).toU256 :: (P 10).toU256 :: ret :: s, m'⟩ Q := by
  have lo := w.low; have hi := w.high; have lt := T.low
  have cl := w.clear 10 (by omega)
  have ts := hd.1.1
  rw [ht] at ts
  obtain ⟨hP, T1⟩ := T.cut hv ts
  have h10 := T1.held 10 (by omega)
  have hl : 194 ≤ (v 10).length := by
    rw [hv, show Encodable.encode d = Encodable.encode d.terms ++ (Encodable.encode d.opened ++ (Encodable.encode d.places ++ (Encodable.encode d.accepted ++ (Codec.offer.encode d.byPayer ++ (Codec.offer.encode d.byPayee ++
      (Encodable.encode d.offered ++ (Encodable.encode d.first ++ Encodable.encode d.appeal))))))) from rfl, List.length_append, terms_length ts]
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
    m.wordAt (O + 128 + 288) = d.opened.toNat.toU256 ∧ m.wordAt (O + 128 + 320) = d.places.toNat.toU256 ∧
    m.wordAt (O + 128 + 352) = (flagWord d.accepted).toU256 ∧ m.wordAt (O + 128 + 384) = (offerWord d.byPayer).toU256 ∧
    m.wordAt (O + 128 + 416) = (offerWord d.byPayee).toU256 ∧ m.wordAt (O + 128 + 448) = d.offered.toNat.toU256 ∧
    m.wordAt (O + 128 + 480) = (O + 704).toU256 ∧ m.wordAt (O + 128 + 512) = (O + 896).toU256 := by
  have w := w.opened.deal.own
  rw [h] at w
  exact ⟨w 0 (by simp [StepLaws.dealWords]), w 1 (by simp [StepLaws.dealWords]), w 2 (by simp [StepLaws.dealWords]), w 3 (by simp [StepLaws.dealWords]),
    w 4 (by simp [StepLaws.dealWords]), w 5 (by simp [StepLaws.dealWords]), w 6 (by simp [StepLaws.dealWords]), w 7 (by simp [StepLaws.dealWords]),
    w 8 (by simp [StepLaws.dealWords]), w 9 (by simp [StepLaws.dealWords]), w 10 (by simp [StepLaws.dealWords]), w 11 (by simp [StepLaws.dealWords]),
    w 12 (by simp [StepLaws.dealWords]), w 13 (by simp [StepLaws.dealWords]), w 14 (by simp [StepLaws.dealWords]), w 15 (by simp [StepLaws.dealWords]),
    w 16 (by simp [StepLaws.dealWords])⟩

/-- **`_accept`** is the law. -/
theorem accept_enter {deal : DealId} (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d)
    (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.accept deal))) :
    Enter prog ctx 310 ⟨C.toU256 :: (O + 128).toU256 :: signer.toNat.toU256 :: e3 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have ls := signer.toNat_lt; have ln := now.toNat_lt; have lp := d.terms.payee.toNat_lt; have ll := d.terms.last.toNat_lt
  have W := w.words
  have W2 := w.dealWords hd
  have eq : dealLaw now signer c (.accept deal) = if signer = d.terms.payee ∧ d.accepted = false ∧ now < d.terms.last then
      some { c with deal := some { d with accepted := true } } else none := by
    simp only [dealLaw, hd, Option.bind_eq_bind, Option.bind_some, guard]
    split <;> rfl
  rw [eq] at hQ
  have no {M : Memory} (T : Table M f C P v) (hh : ¬ (signer = d.terms.payee ∧ d.accepted = false ∧ now < d.terms.last)) : Q (.returned ⟨Nat.toU256 0 :: s, M⟩) :=
    hQ.no (ite_eq_right hh) (hv ▸ T) (by omega)
  have f0 : ((Nat.toU256 (flagWord false)).eqCheck 0).eqCheck 0 = Nat.toU256 0 := by decide +kernel
  have f1 : ((Nat.toU256 (flagWord true)).eqCheck 0).eqCheck 0 = Nat.toU256 1 := by decide +kernel
  have V := w.value 10 (by omega)
  simp only [Nat.reduceMul] at V
  by_cases a1 : signer.toNat = d.terms.payee.toNat
  case neg =>
    steps_mem [code 310, code 89, code 90, code 65, W, W2, low64 ls, low64 lp, low64' lp, low64 ln, low64' ll, low64 ll, yes_eq, yes_lt, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, a1]
    exact no (by still_table w.table) fun e => a1 (congrArg _ e.1)
  cases a2 : d.accepted with
  | true =>
    rw [a2] at W2
    steps_mem [code 310, code 89, code 90, code 65, W, W2, low64 ls, low64 lp, low64' lp, low64 ln, low64' ll, low64 ll, yes_eq, yes_lt, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, a1, f1]
    exact no (by still_table w.table) fun e => by simp [a2] at e
  | false =>
    rw [a2] at W2
    by_cases a3 : now.toNat < d.terms.last.toNat
    case neg =>
      steps_mem [code 310, code 89, code 90, code 65, W, W2, low64 ls, low64 lp, low64' lp, low64 ln, low64' ll, low64 ll, yes_eq, yes_lt, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, a1, f0, a3]
      exact no (by still_table w.table) fun e => a3 e.2.2
    steps_mem [code 310, code 89, code 90, code 65, W, W2, low64 ls, low64 lp, low64' lp, low64 ln, low64' ll, low64 ll, yes_eq, yes_lt, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, a1, f0, a3, V]
    have w' := (((w.extend (a := O + 128 + 96) (n := 32)).extend (a := O + 128 + 352) (n := 32)).extend (a := O + 128 + 224) (n := 32))
    have a := w'.opened.deal
    rw [hd] at a
    refine rewrite_enter (d := d) (d' := { d with accepted := true }) w' (by rw [hv]; show cellBytes c.deal = _; rw [hd]; rfl) ⟨?_, ?_, ?_⟩
      (w'.table.poke (a := O + 128 + 352) (w := Nat.toU256 1) w.low w.clear (by omega) (by omega)).extend rfl bd (by omega) fun M f' P' p T l0 l1 _ => ?_
    · exact ((a.own.set 11 (v := 1) rfl).extend).to rfl
    · exact a.first.imp fun _ a => (a.other (by rw [roundWords_length]; omega)).extend
    · exact a.appeal.imp fun _ a => (a.other (by rw [roundWords_length]; omega)).extend
    steps_mem []
    exact hQ.yes (ite_eq_left ⟨UInt64.toNat_inj.1 a1, a2, a3⟩) T (by rw [hv]; exact values_deal) (by omega)

end Knomosis.StepLaws
