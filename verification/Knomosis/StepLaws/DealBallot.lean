-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealAppeal

/-!
Knomosis.StepLaws.DealBallot: who may vote on a deal, and when (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret D : U256} {xs : List UInt8} {f f' C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d d' : Deal} {on : Bool} {p : Nat} {j : JuryRound} {D' : U256}

set_option quotPrecheck false in
/-- What the stages keep below what they look at. -/
local notation "tail" => ((flagWord on).toU256 :: xs.length.toU256 :: D :: D' :: now.toNat.toU256 :: p.toU256 :: (O + 128).toU256 :: Nat.toU256 36 :: C.toU256 :: ret :: s)

gather_on 8 256 gather256
gather_of 32 259 gather259

/-- **Once something is refused**, nothing else is looked at. -/
theorem refused_ballot {a b e x y z w t g h i : U256} : ∀ k ∈ [82, 83, 84, 85, 86, 87, 88, 89, 90],
    (Enter prog ctx k ⟨a :: b :: Nat.toU256 1 :: e :: x :: y :: z :: w :: t :: g :: h :: i :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hk
  all_goals steps_mem [code 104, code 105, code 106, code 107, code 108, code 109, code 110, code 111, code 112, code 113, code 114]

/-- **One more thing that must hold.** -/
theorem ballot_holds {q : Prop} [Decidable q] {a b e x y z w t g h i : U256} (k : Nat) (hk : k ∈ [82, 83, 84, 85, 86, 87, 88, 89, 90])
    (yes : q → Enter prog ctx k ⟨a :: b :: Nat.toU256 0 :: e :: x :: y :: z :: w :: t :: g :: h :: i :: ret :: s, m⟩ Q)
    (no : ¬ q → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx k ⟨a :: b :: StepVMRoot.yes (¬ q) :: e :: x :: y :: z :: w :: t :: g :: h :: i :: ret :: s, m⟩ Q := by
  by_cases h : q
  · simpa only [StepVMRoot.yes, h, not_true_eq_false, ite_false] using yes h
  · simpa only [StepVMRoot.yes, h, not_false_eq_true, ite_true] using (refused_ballot k hk).2 (no h)


/-- **The place** has a juror. -/
theorem place_there  (hp : O + 704 ≤ p ∧ p + 192 ≤ O + 1088) (w : Desk m f C P v O c) (hv : v = c.values) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : c.place ≠ none → ∀ M, Looked m M → Enter prog ctx 105 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (c.place ≠ none) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 104 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  obtain ⟨v1, -, v2⟩ := w.value 8 (by decide)
  obtain ⟨-, -, l1, l2⟩ := w.table.length (i := 8) (by decide)
  simp only [Nat.reduceMul] at v1
  have e : (v 8).length = 0 ↔ c.place = none := by
    rw [hv]
    exact cell_empty fun a => by have := place_length a; omega
  steps_mem [code 104, v1, v2, zero_test, yes_not]
  rw [yes_congr (e.trans not_not.symm)]
  exact ballot_holds _ (by decide) (fun h => yes h _ (.extend (.extend .refl))) fun h => no h _ (.extend (.extend .refl))


/-- **The seat** has not voted. -/
theorem no_ballot  (hp : O + 704 ≤ p ∧ p + 192 ≤ O + 1088) (w : Desk m f C P v O c) (hv : v = c.values) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : c.ballot = none → ∀ M, Looked m M → Enter prog ctx 106 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (c.ballot = none) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 105 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  obtain ⟨v1, -, v2⟩ := w.value 11 (by decide)
  obtain ⟨-, -, l1, l2⟩ := w.table.length (i := 11) (by decide)
  simp only [Nat.reduceMul] at v1
  have e : (v 11).length = 0 ↔ c.ballot = none := by
    rw [hv]
    exact cell_empty fun a => by cases a <;> decide
  steps_mem [code 105, v1, v2, zero_test, yes_not]
  rw [yes_congr (not_congr e)]
  exact ballot_holds _ (by decide) (fun h => yes h _ (.extend (.extend .refl))) fun h => no h _ (.extend (.extend .refl))


/-- **The pool** is the deal's. -/
theorem ballot_pool {q : PoolId} (hp : O + 704 ≤ p ∧ p + 192 ≤ O + 1088) (w : Desk m f C P v O c) (hd : c.deal = some d) (hx : BytesIn ctx D xs) (hn : Tagged xs 18 0 8 q.toNat) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : q = d.terms.pool → ∀ M, Looked m M → Enter prog ctx 107 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (q = d.terms.pool) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 106 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have W := w.dealWords hd
  have l1 := q.toNat_lt; have l2 := d.terms.pool.toNat_lt
  steps_mem [code 106]
  refine (readUint18_at hx hn).2 ?_
  steps_mem [W, low64 l1, low64 l2, low64' l1, low64' l2, yes_eq, yes_not]
  simp only [UInt64.toNat_inj]
  exact ballot_holds _ (by decide) (fun h => yes h _ (.extend .refl)) fun h => no h _ (.extend .refl)

/-- **The deal** has not ended. -/
theorem ballot_result  (hp : O + 704 ≤ p ∧ p + 192 ≤ O + 1088) (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : d.result now = none → ∀ M, Desk M (f + 96) C P v O c → Enter prog ctx 108 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (d.result now = none) → ∀ M, Desk M (f + 96) C P v O c → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 107 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have ln := now.toNat_lt
  steps_mem [code 107, low64 ln]
  refine result_enter w hd bd hf fun M g r => ?_
  have w' := w.grown g
  have e0 := done_word r
  steps_mem [e0, yes_not]
  exact ballot_holds _ (by decide) (fun h => yes h _ w'.extend) fun h => no h _ w'.extend


/-- **The resource** is the deal's. -/
theorem ballot_resource {r : ResourceId} (hp : O + 704 ≤ p ∧ p + 192 ≤ O + 1088) (w : Desk m f C P v O c) (hd : c.deal = some d) (hx : BytesIn ctx D xs) (hn : Tagged xs 81 0 8 r.toNat) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : r = d.terms.resource → ∀ M, Looked m M → Enter prog ctx 109 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (r = d.terms.resource) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 108 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have at_loop {q : St} : Ends prog ctx t_2fd2_c86 q Q ↔ Enter prog ctx 274 q Q := (code 274).symm
  have W := w.dealWords hd
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have g5 : (UInt8.toNat 0).toU256 = 0 := rfl
  have l1 := r.toNat_lt; have l2 := d.terms.resource.toNat_lt
  rw [g5] at g1
  steps_mem [code 108, at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3]
  refine (gather256 7 1 rfl).2 ?_
  rw [hg]
  steps_mem [code 274, W, g4, low64 l1, low64 l2, low64' l1, low64' l2, yes_eq, yes_not]
  simp only [eq_comm (a := d.terms.resource.toNat), UInt64.toNat_inj]
  exact ballot_holds _ (by decide) (fun h => yes h _ (.extend .refl)) fun h => no h _ (.extend .refl)


/-- **The pay** is a juror's. -/
theorem ballot_pay {x : Amount} (hp : O + 704 ≤ p ∧ p + 192 ≤ O + 1088) (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hx : BytesIn ctx D xs) (hn : Tagged xs 90 6 32 x) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : x = d.jurorPay on → ∀ M, Looked m M → Enter prog ctx 110 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (x = d.jurorPay on) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 109 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have at_loop {q : St} : Ends prog ctx t_2f3e_c87 q Q ↔ Enter prog ctx 277 q Q := (code 277).symm
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have g5 : UInt8.toNat 6 = 6 := rfl
  rw [g5] at g1
  steps_mem [code 109, at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3, not_false_eq_true]
  refine (gather259 31 1 rfl).2 ?_
  rw [hg]
  have b1 := hn.1
  cases on with
  | false =>
    have c2 : d.jurorPay false < 2 ^ 256 := size_word (pay_lt bd)
    have e1 : (flagWord false).toU256 = Nat.toU256 0 := rfl
    steps_mem [code 277, g4, e1]
    refine pay_enter w hd bd (by omega) fun M l => ?_
    steps_mem [code 131, show d.pay = d.jurorPay false from rfl, yes_eq b1 c2, yes_not]
    exact ballot_holds _ (by decide) (fun h => yes h _ l) fun h => no h _ l
  | true =>
    have c3 : d.bond < 2 ^ 256 := Nat.lt_trans (bond_lt bd) (by decide)
    have c2 : d.jurorPay true < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) c3
    have e1 : (flagWord true).toU256 = Nat.toU256 1 := rfl
    steps_mem [code 277, g4, e1]
    refine bond_enter w hd bd (by omega) fun M l => ?_
    steps_mem [code 131, word_div (b := 15) c3 (by decide) (by decide), show d.bond / 15 = d.jurorPay true from rfl, yes_eq b1 c2, yes_not]
    exact ballot_holds _ (by decide) (fun h => yes h _ l) fun h => no h _ l

/-- **The signer** is the place's juror. -/
theorem ballot_juror {l : Place} (hp : O + 704 ≤ p ∧ p + 192 ≤ O + 1088) (w : Desk m f C P v O c) (hl : c.place = some l) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : l.actor = signer → ∀ M, Looked m M → Enter prog ctx 111 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (l.actor = signer) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 110 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have W := w.words
  have W1 := w.placeWords hl
  have l1 := signer.toNat_lt; have l2 := l.actor.toNat_lt
  steps_mem [code 110, W, W1, low64 l1, low64 l2, yes_eq, yes_not]
  rw [yes_congr (not_congr (eq_comm.trans UInt64.toNat_inj))]
  exact ballot_holds _ (by decide) (fun h => yes h _ (.extend (.extend .refl))) fun h => no h _ (.extend (.extend .refl))

/-- What a flag's test says when it is down. -/
theorem flag_down : (Nat.toU256 (flagWord (none : Option Turn).isSome)).eqCheck 0 = Nat.toU256 1 := by decide +kernel

/-- What a flag's test says when it is up. -/
theorem flag_up {y : Turn} : (Nat.toU256 (flagWord (some y).isSome)).eqCheck 0 = Nat.toU256 0 := by rw [Option.isSome_some]; decide +kernel

set_option maxRecDepth 8000 in
/-- **The place** was not left when the round began. -/
theorem sits_left {l : Place} {q : Prop} [Decidable q] {a : U256} (w : Desk m f C P v O c) (hl : c.place = some l) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : q ∧ (∀ y ∈ l.left, j.start.toNat < y.toNat) → ∀ M, Looked m M → Enter prog ctx 112 ⟨Nat.toU256 0 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (q ∧ ∀ y ∈ l.left, j.start.toNat < y.toNat) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 127 ⟨a :: j.start.toNat.toU256 :: (O + 1216).toU256 :: StepVMRoot.yes q :: signer.toNat.toU256 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W1 := w.placeWords hl
  have l2 := j.start.toNat_lt
  by_cases h : q
  · cases h1 : l.left with
    | none =>
      rw [h1] at W1
      steps_mem [code 127, W1, StepVMRoot.yes, h, flag_down, code 129, code 128]
      exact yes ⟨h, by rw [h1]; exact fun _ h => nomatch h⟩ _ (by only_read)
    | some y =>
      have l3 := y.toNat_lt
      rw [h1] at W1
      have W2 : m.wordAt (96 + (O + 1216)) = _ := (congrArg m.wordAt (by omega)).trans W1.2.2.2.1
      steps_mem [code 127, W1, W2, StepVMRoot.yes, h, flag_up, Option.elim_some, low64' l3, code 129, code 128]
      rw [yes_gt (by omega) (by omega), yes_not, yes_congr (q := ¬ (q ∧ ∀ y ∈ l.left, j.start.toNat < y.toNat)) (by
        rw [h1]
        exact not_congr ⟨fun e => ⟨h, fun _ e' => Option.some.inj e' ▸ e⟩, fun e => e.2 y rfl⟩)]
      exact ballot_holds _ (by decide) (fun h => yes h _ (by only_read)) fun h => no h _ (by only_read)
  · steps_mem [code 127, StepVMRoot.yes, h, code 128]
    exact (refused_ballot 90 (by decide)).2 (no (fun e => h e.1) _ (by only_read))

set_option maxRecDepth 8000 in
/-- **The juror** may sit in this round. -/
theorem ballot_sits {l : Place} (hp : O + 704 ≤ p ∧ p + 192 ≤ O + 1088) (w : Desk m f C P v O c) (hd : c.deal = some d) (hl : c.place = some l) (R : ∃ u, Row m p (roundWords u (some j))) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : l.sits d.opened j.start = true → ∀ M, Looked m M → Enter prog ctx 112 ⟨Nat.toU256 0 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (l.sits d.opened j.start = true) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 111 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have W := w.words
  have W1 := w.placeWords hl
  have W2 := w.dealWords hd
  obtain ⟨u, R⟩ := R
  replace R := round_words R
  have l1 := l.since.toNat_lt; have l2 := j.start.toNat_lt; have l3 := d.opened.toNat_lt
  have e : l.sits d.opened j.start = true ↔ ¬ d.opened.toNat < l.since.toNat + 6720 ∧ (∀ y ∈ l.removed, ¬ y.toNat < d.opened.toNat) ∧ ∀ y ∈ l.left, j.start.toNat < y.toNat := by
    simp only [Place.sits, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true, Nat.not_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, and_assoc]
    rfl
  rw [e] at yes no
  have n1 : (l.since.toNat + 6720 < l.since.toNat) = False := eq_false (by omega)
  by_cases h2 : d.opened.toNat < l.since.toNat + 6720
  · steps_mem [code 111, W, W1, W2, R, low64 l1, low64 l2, low64 l3, n1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, h2, not_true_eq_false, not_false_eq_true]
    exact (refused_ballot 90 (by decide)).2 (no (fun e => e.1 h2) _ (by only_read))
  · cases h1 : l.removed with
    | none =>
      rw [h1] at W1 yes no
      steps_mem [code 111, flag_down, W, W1, W2, R, low64 l1, low64 l2, low64 l3, n1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, h2, not_true_eq_false, not_false_eq_true]
      refine sits_left (q := True) (((((w.extend).extend).extend).extend).extend) hl hf (fun h M l => yes ⟨h2, (fun _ h => nomatch h), h.2⟩ M (.trans (by only_read) l))
        fun h M l => no (fun e => h ⟨trivial, e.2.2⟩) M (.trans (by only_read) l)
    | some y =>
      have l4 := y.toNat_lt
      rw [h1] at W1 yes no
      steps_mem [code 111, flag_up, W, W1, W2, R, Option.elim_some, low64 l1, low64 l2, low64 l3, low64 l4, n1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, h2, not_true_eq_false, not_false_eq_true, code 130]
      refine sits_left (q := ¬ y.toNat < d.opened.toNat) (((((w.extend).extend).extend).extend).extend.extend) hl hf (fun h M l => yes ⟨h2, (fun _ e => Option.some.inj e ▸ h.1), h.2⟩ M (.trans (by only_read) l))
        fun h M l => no (fun e => h ⟨e.2.1 y rfl, e.2.2⟩) M (.trans (by only_read) l)

/-- **Once something is refused**, nothing else is looked at. -/
theorem refused_ballot' {a e x y z w t g h i : U256} : ∀ k ∈ [91, 92],
    (Enter prog ctx k ⟨a :: Nat.toU256 1 :: e :: x :: y :: z :: w :: t :: g :: h :: i :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl := hk
  all_goals steps_mem [code 113, code 114]

/-- **One more thing that must hold.** -/
theorem ballot_holds' {q : Prop} [Decidable q] {a e x y z w t g h i : U256} (k : Nat) (hk : k ∈ [91, 92])
    (yes : q → Enter prog ctx k ⟨a :: Nat.toU256 0 :: e :: x :: y :: z :: w :: t :: g :: h :: i :: ret :: s, m⟩ Q)
    (no : ¬ q → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx k ⟨a :: StepVMRoot.yes (¬ q) :: e :: x :: y :: z :: w :: t :: g :: h :: i :: ret :: s, m⟩ Q := by
  by_cases h : q
  · simpa only [StepVMRoot.yes, h, not_true_eq_false, ite_false] using yes h
  · simpa only [StepVMRoot.yes, h, not_false_eq_true, ite_true] using (refused_ballot' k hk).2 (no h)

/-- **The juror** is on no side. -/
theorem ballot_side {a : U256} (w : Desk m f C P v O c) (hd : c.deal = some d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : d.sideOf signer = none → ∀ M, Desk M f C P v O c → Enter prog ctx 113 ⟨signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ d.sideOf signer = none → ∀ M, Desk M f C P v O c → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 112 ⟨a :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  steps_mem [code 112]
  refine sideOf_enter w hd (by omega) fun M w => ?_
  cases h : d.sideOf signer with
  | none =>
    steps_mem [Option.elim, sided_enter]
    exact yes h _ w
  | some b =>
    cases b <;> steps_mem [Option.elim, sideWord, sided_enter] <;>
      exact (refused_ballot' 91 (by decide)).2 (no (by rw [h]; exact nofun) _ w)

/-- **Nor** does the juror pay for the deal. -/
theorem ballot_payer (w : Desk m f C P v O c) (hd : c.deal = some d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : signer ≠ d.terms.payer → ∀ M, Looked m M → Enter prog ctx 114 ⟨Nat.toU256 0 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ signer ≠ d.terms.payer → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 113 ⟨signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  have l1 := signer.toNat_lt; have l2 := d.terms.payer.toNat_lt
  steps_mem [code 113, W, low64 l1, low64 l2, yes_eq]
  rw [yes_congr (UInt64.toNat_inj.trans not_not.symm)]
  exact ballot_holds' _ (by decide) (fun h => yes h _ (.extend .refl)) fun h => no h _ (.extend .refl)

end Knomosis.StepLaws
