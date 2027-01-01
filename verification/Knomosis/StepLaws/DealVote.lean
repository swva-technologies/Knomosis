-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealDraw

/-!
Knomosis.StepLaws.DealVote: a juror's vote is counted (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' M : Memory} {s : List U256} {ret D : U256} {xs : List UInt8} {f f' C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d d' : Deal} {on : Bool} {p : Nat} {j J : JuryRound} {choice : Side}

gather_of 8 267 gather267

/-- Where a round stands in memory. -/
def roundAt (O : Nat) (on : Bool) : Nat := if on then O + 896 else O + 704

/-- **What a vote leaves in memory**: the round `J`, and all else as it was. -/
structure Voted (m M : Memory) (f C : Nat) (P : Nat → Nat) (v : Nat → List UInt8) (O p : Nat) (J : JuryRound) : Prop where
  /-- The values. -/
  table : Table M f C P v
  /-- The round. -/
  round : ∃ u, Row M p (roundWords u (some J))
  /-- What is elsewhere. -/
  same : ∀ a k, a + k ≤ p ∨ p + 192 ≤ a → Same m M a k

/-- It is a deal with that round. -/
theorem Voted.deal (V : Voted m M f C P v O (roundAt O on) J) (w : Desk m f C P v O c) (hd : c.deal = some d) (hj : d.round on = some j) :
    DealAt M (O + 128) (O + 704) (O + 896) (some (d.afterBallot on J)) := by
  have a := w.opened.deal
  rw [hd] at a
  have rr := V.round
  cases on with
  | false =>
    exact ⟨(a.own.same (V.same _ _ (.inl (by rw [dealWords_length]; exact Nat.le_refl _)))).to rfl, V.round,
      a.appeal.imp fun _ a => a.same (V.same _ _ (.inr (Nat.le_refl _)))⟩
  | true =>
    cases h : d.appeal with
    | none => rw [Deal.round, h] at hj; exact nomatch hj
    | some r =>
      refine ⟨(a.own.same (V.same _ _ (.inl (by rw [dealWords_length]; show _ ≤ O + 896; omega)))).to ?_,
        a.first.imp fun _ a => a.same (V.same _ _ (.inl (by rw [roundWords_length]; exact Nat.le_refl _))), ?_⟩
      · simp only [dealWords, Deal.afterBallot, h, ite_true, Option.map_some, Option.elim_some]
      · simpa only [Deal.afterBallot, h, ite_true, Option.map_some, Option.bind_some] using (show ∃ u, Row M (O + 896) _ from rr)

/-- A ballot's bytes. -/
theorem side_bytes : Encodable.encode choice = num (sideWord choice - 1) := by cases choice <;> rfl

/-- The values with a deal and a ballot. -/
theorem values_ballot_deal : upd (upd c.values 10 (Encodable.encode d)) 11 (Encodable.encode choice) =
    { c with deal := some d, ballot := some choice }.values :=
  (congrArg (fun v => upd v 11 (Encodable.encode choice)) (values_deal (c := c) (d := d))).trans (values_ballot (c := { c with deal := some d }))

/-- **The deal and the ballot go to their cells.** -/
theorem voted_enter {a b e : U256} (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d) (hj : d.round on = some j)
    (bd : Deal.fieldsBounded d) (V : Voted m M f C P v O (roundAt O on) J) (hf : f + 2 ^ 19 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' { c with deal := some (d.afterBallot on J), ballot := some choice }.values → f' ≤ f + 2 ^ 14 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 123 ⟨a :: b :: e :: (O + 128).toU256 :: (sideWord choice - 1).toU256 :: C.toU256 :: ret :: s, M⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have hv10 : v 10 = Encodable.encode d := by rw [hv]; show cellBytes c.deal = _; rw [hd]; rfl
  have ht : (d.afterBallot on J).terms = d.terms := by cases on <;> rfl
  have hb : Deal.fieldsBounded (d.afterBallot on J) := by cases on <;> exact bd
  have hp := (V.table.length (i := 10) (by omega)).1
  simp only [Nat.reduceMul] at hp
  steps_mem [code 123, hp]
  refine rewrite_enter w hv10 ((V.deal w hd hj).same .extend .extend .extend) V.table.extend ht hb hf fun M1 f1 P1 p1 T l1 l2 _ => ?_
  have go {M2 : Memory} (g : Grown (M1.write (C + 320) p1.toU256.toBytes) M2 f1 (f1 + 64)) (h : Held M2 (f1 + 64) f1 (num (sideWord choice - 1))) :
      Q (.returned ⟨Nat.toU256 1 :: s, M2.write (C + 352) f1.toU256.toBytes⟩) := by
    rw [← side_bytes] at h
    exact hQ _ _ _ ((T.set (i := 11) (by omega) g h (.inl (Nat.le_refl _))).to (by rw [hv]; exact values_ballot_deal)) (by omega)
  cases choice with
  | payer =>
    steps_mem [sideWord, Nat.sub_self, code 285]
    refine made_enter T.free (by omega) (by omega) fun M2 g h => ?_
    steps_mem []
    exact go g h
  | payee =>
    steps_mem [sideWord, Nat.reduceSub]
    refine made_enter T.free (by omega) (by omega) fun M2 g h => ?_
    steps_mem []
    exact go g h

/-- Twice a count. -/
theorem twice {n : Nat} (h : n < 2 ^ 64) : (Nat.toU256 0x1fffffffffffffffe).and (n.toU256 <<< 1) = (2 * n).toU256 := by
  refine eq_word ?_
  rw [U256.toNat_and, U256.toNat_shiftLeft, toNat_word (by omega), toNat_word (by omega), show (0x1fffffffffffffffe : Nat) = (2 ^ 64 - 1) <<< 1 from rfl,
    Nat.shiftLeft_eq n, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h,
    Nat.shiftLeft_eq, Nat.mul_comm]

/-- A write to the round. -/
theorem Voted.write {a : Nat} {x : U256} (V : Voted m M f C P v O (roundAt O on) j) (w : Desk m f C P v O c) (h1 : roundAt O on ≤ a) (h2 : a + 32 ≤ roundAt O on + 192)
    (r : ∃ u, Row (M.write a x.toBytes) (roundAt O on) (roundWords u (some J))) : Voted m (M.write a x.toBytes) f C P v O (roundAt O on) J := by
  have hp : O + 704 ≤ roundAt O on ∧ roundAt O on + 192 ≤ O + 1088 := by cases on <;> simp [roundAt]
  refine ⟨V.table.poke w.low w.clear (by omega) (by omega), r, fun b k h => (V.same b k h).trans (.word (by omega))⟩

/-- Reading leaves it. -/
theorem Voted.looked (V : Voted m M f C P v O p J) (l : Looked M m') : Voted m m' f C P v O p J := by
  induction l with
  | refl => exact V
  | extend _ ih => exact ⟨ih.table.extend, ih.round.imp fun _ r => r.same .extend, fun a k h => (ih.same a k h).trans .extend⟩

/-- The round is decided. -/
theorem Voted.decide {t : Turn} {b : Side} (V : Voted m M f C P v O (roundAt O on) J) (w : Desk m f C P v O c) :
    Voted m ((M.write (roundAt O on + 160) (sideWord b).toU256.toBytes).write (roundAt O on + 128) t.toNat.toU256.toBytes) f C P v O (roundAt O on)
      { J with decided := some (t, b) } := by
  have hp : O + 704 ≤ roundAt O on ∧ roundAt O on + 192 ≤ O + 1088 := by cases on <;> simp [roundAt]
  have T := V.table.poke w.low w.clear (a := roundAt O on + 160) (w := (sideWord b).toU256) (by omega) (by omega)
  refine ⟨T.poke w.low w.clear (by omega) (by omega), V.round.imp fun u r => ((r.set 5 (v := sideWord b) rfl).set 4 (v := t.toNat) rfl).to rfl,
    fun a k h => ((V.same a k h).trans (.word (by omega))).trans (.word (by omega))⟩

/-- **The vote that makes a majority decides.** -/
theorem decide_enter {x : U256} (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d) (hj : d.round on = some j)
    (bd : Deal.fieldsBounded d) (V : Voted m M f C P v O (roundAt O on) J) (hf : f + 2 ^ 19 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' { c with deal := some (d.afterBallot on (if J.decided = none ∧ jurySize on < 2 * J.votes choice then { J with decided := some (now, choice) } else J)), ballot := some choice }.values → f' ≤ f + 2 ^ 14 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 121 ⟨(jurySize on).toU256 :: x :: (J.votes choice).toU256 :: now.toNat.toU256 :: (roundAt O on).toU256 :: (O + 128).toU256 :: (sideWord choice - 1).toU256 ::
      C.toU256 :: ret :: s, M⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have hp : O + 704 ≤ roundAt O on ∧ roundAt O on + 192 ≤ O + 1088 := by cases on <;> simp [roundAt]
  obtain ⟨u, r⟩ := V.round
  have R := round_words r
  have ln := now.toNat_lt
  have lv : J.votes choice < 2 ^ 64 := by cases choice <;> exact UInt64.toNat_lt _
  have sz : jurySize on < 16 := by cases on <;> decide
  have at90 {q : St} : Ends prog ctx t_30b1_c122 q Q ↔ Enter prog ctx 122 q Q := (code 122).symm
  have at91 {q : St} : Ends prog ctx t_30b8_c123 q Q ↔ Enter prog ctx 123 q Q := (code 123).symm
  cases h1 : J.decided with
  | some x =>
    obtain ⟨t, b⟩ := x
    rw [h1] at R
    rw [ite_eq_right (fun e => by rw [h1] at e; exact nomatch e.1)] at hQ
    have V' : ∀ M', Looked M M' → Voted m M' f C P v O (roundAt O on) J := fun M' l => V.looked l
    cases b <;>
    · simp only [Option.elim, sideWord] at R
      steps_mem [code 121, ↓at90, ↓at91, R, sided_enter]
      steps_mem [code 122, ↓at91]
      exact voted_enter w hv hd hj bd (V' _ (by only_read)) hf hQ
  | none =>
    rw [h1] at R
    simp only [Option.elim] at R
    steps_mem [code 121, ↓at90, ↓at91, R, sided_enter, twice lv, yes_gt]
    by_cases h : jurySize on < 2 * J.votes choice
    · rw [ite_eq_left ⟨h1, h⟩] at hQ
      have go {a b e : U256} := voted_enter (a := a) (b := b) (e := e) (ret := ret) (ctx := ctx) w hv hd hj bd ((V.looked (.extend (a := roundAt O on + 160) (n := 32) .refl)).decide w (t := now) (b := choice)) hf hQ
      cases choice <;>
      · simp only [sideWord, Nat.sub_self, Nat.reduceSub] at go
        steps_mem [StepVMRoot.yes, h, sideWord, Nat.sub_self, Nat.reduceSub, code 122, code 124, ↓at91, sided_enter, low64 ln]
        exact go
    · rw [ite_eq_right (fun e => h e.2)] at hQ
      steps_mem [StepVMRoot.yes, h, code 122, ↓at91]
      exact voted_enter w hv hd hj bd (V.looked (by only_read)) hf hQ

/-- One more vote, as 64 bits count it. -/
theorem one_more {n : UInt64} : (n.toNat + 1).toU256.and (Nat.toU256 1 <<< 64 - Nat.toU256 1) = (n + 1).toNat.toU256 := by
  have := n.toNat_lt
  refine eq_word ?_
  rw [mask64, U256.toNat_and, toNat_word (by omega), toNat_word (by omega), Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_add]
  rfl

/-- **The vote** is counted. -/
theorem vote_enter (hx : BytesIn ctx D xs) (hn : Tagged xs 72 0 8 (sideWord choice - 1)) (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d) (hj : d.round on = some j)
    (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 19 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' { c with deal := some (d.afterBallot on (j.vote on now choice)), ballot := some choice }.values → f' ≤ f + 2 ^ 14 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 120 ⟨Nat.toU256 0 :: Nat.toU256 0 :: xs.length.toU256 :: D :: (jurySize on).toU256 :: now.toNat.toU256 :: (roundAt O on).toU256 :: (O + 128).toU256 :: Nat.toU256 36 :: C.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_29d0_c98 q Q ↔ Enter prog ctx 284 q Q := (code 284).symm
  have at89 {q : St} : Ends prog ctx t_3090_c121 q Q ↔ Enter prog ctx 121 q Q := (code 121).symm
  have := w.low; have := w.high; have := w.table.low
  have hp : O + 704 ≤ roundAt O on ∧ roundAt O on + 192 ≤ O + 1088 := by cases on <;> simp [roundAt]
  have r : ∃ u, Row m (roundAt O on) (roundWords u (some j)) := by
    cases on with
    | false => have r := w.first hd; rwa [show d.first = some j from hj] at r
    | true => have r := w.appeal hd; rwa [show d.appeal.map (·.1) = some j from hj] at r
  have V : Voted m m f C P v O (roundAt O on) j := ⟨w.table, r, fun _ _ _ => .refl⟩
  obtain ⟨u, r⟩ := r
  have R := round_words r
  have l1 := j.forPayer.toNat_lt; have l2 := j.forPayee.toNat_lt
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have g5 : (UInt8.toNat 0).toU256 = 0 := rfl
  rw [g5] at g1
  steps_mem [code 120, ↓at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3, not_false_eq_true]
  refine (gather267 8 0 rfl).2 ?_
  rw [hg]
  have q0 : (Nat.toU256 1).eqCheck ((Nat.toU256 1 <<< 64 - Nat.toU256 1).and (Nat.toU256 0)) = Nat.toU256 0 := by decide +kernel
  have q1 : (Nat.toU256 1).eqCheck ((Nat.toU256 1 <<< 64 - Nat.toU256 1).and (Nat.toU256 1)) = Nat.toU256 1 := by decide +kernel
  have q2 : ((Nat.toU256 0).eqCheck 0 = 0) = False := by decide +kernel
  have q3 : ((Nat.toU256 1).eqCheck 0 = 0) = True := by decide +kernel
  have o1 := one_more (n := j.forPayer)
  have o2 := one_more (n := j.forPayee)
  cases choice with
  | payer =>
    have go := decide_enter (x := Nat.toU256 36) (choice := .payer) (J := { j with forPayer := j.forPayer + 1 }) (now := now) (s := s) (ret := ret) (ctx := ctx) (Q := Q) w hv hd hj bd
      ((V.looked (.extend (a := roundAt O on + 64) (n := 32) .refl)).write w (a := roundAt O on + 64) (x := (j.forPayer + 1).toNat.toU256) (by omega) (by omega)
        ⟨u, ((r.same .extend).set 2 (v := (j.forPayer + 1).toNat) rfl).to rfl⟩) hf hQ
    steps_mem [code 284, g4, sideWord, Nat.sub_self, ↓at89, R, low64 l1, q0, q2, ite_false, o1]
    exact go
  | payee =>
    have go := decide_enter (x := Nat.toU256 36) (choice := .payee) (J := { j with forPayee := j.forPayee + 1 }) (now := now) (s := s) (ret := ret) (ctx := ctx) (Q := Q) w hv hd hj bd
      ((V.looked (.extend (a := roundAt O on + 96) (n := 32) .refl)).write w (a := roundAt O on + 96) (x := (j.forPayee + 1).toNat.toU256) (by omega) (by omega)
        ⟨u, ((r.same .extend).set 3 (v := (j.forPayee + 1).toNat) rfl).to rfl⟩) hf hQ
    steps_mem [code 284, g4, sideWord, Nat.reduceSub, ↓at89, R, low64 l2, q1, q3, ite_true, o2]
    exact go

end Knomosis.StepLaws
