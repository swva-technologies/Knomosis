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
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d d' : Deal} {on : Bool} {p : Nat} {j : JuryRound}

set_option quotPrecheck false in
/-- What the stages keep below what they look at. -/
local notation "tail" => ((flagWord on).toU256 :: D :: now.toNat.toU256 :: p.toU256 :: (O + 128).toU256 :: xs.length.toU256 :: C.toU256 :: ret :: s)

gather_on 8 249 gather249
gather_of 32 251 gather251

/-- **Once something is refused**, nothing else is looked at. -/
theorem refused_ballot {a b e x y z w t g : U256} : ∀ k ∈ [73, 74, 75, 76, 77, 78, 79, 80],
    (Enter prog ctx k ⟨a :: b :: Nat.toU256 1 :: e :: x :: y :: z :: w :: t :: g :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hk
  all_goals steps_mem [code 73, code 74, code 75, code 76, code 77, code 78, code 79, code 80, code 81, code 82, code 14]

/-- **One more thing that must hold.** -/
theorem ballot_holds {q : Prop} [Decidable q] {a b e x y z w t g : U256} (k : Nat) (hk : k ∈ [73, 74, 75, 76, 77, 78, 79, 80])
    (yes : q → Enter prog ctx k ⟨a :: b :: Nat.toU256 0 :: e :: x :: y :: z :: w :: t :: g :: ret :: s, m⟩ Q)
    (no : ¬ q → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx k ⟨a :: b :: StepVMRoot.yes (¬ q) :: e :: x :: y :: z :: w :: t :: g :: ret :: s, m⟩ Q := by
  by_cases h : q
  · simpa only [StepVMRoot.yes, h, not_true_eq_false, ite_false] using yes h
  · simpa only [StepVMRoot.yes, h, not_false_eq_true, ite_true] using (refused_ballot k hk).2 (no h)


/-- **The place** has a juror. -/
theorem place_there  (hp : O + 640 ≤ p ∧ p + 224 ≤ O + 1088) (w : Desk m f C P v O c) (hv : v = c.values) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : c.place ≠ none → ∀ M, Looked m M → Enter prog ctx 74 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (c.place ≠ none) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 73 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  obtain ⟨v1, -, v2⟩ := w.value 8 (by decide)
  obtain ⟨-, -, l1, l2⟩ := w.table.length (i := 8) (by decide)
  simp only [Nat.reduceMul] at v1
  have e : (v 8).length = 0 ↔ c.place = none := by
    rw [hv]
    exact cell_empty fun a => by rw [place_length]; split <;> decide
  steps_mem [code 73, v1, v2, zero_test, yes_not]
  rw [yes_congr (e.trans not_not.symm)]
  exact ballot_holds _ (by decide) (fun h => yes h _ (.extend (.extend .refl))) fun h => no h _ (.extend (.extend .refl))


/-- **The seat** has not voted. -/
theorem no_ballot  (hp : O + 640 ≤ p ∧ p + 224 ≤ O + 1088) (w : Desk m f C P v O c) (hv : v = c.values) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : c.ballot = none → ∀ M, Looked m M → Enter prog ctx 75 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (c.ballot = none) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 74 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  obtain ⟨v1, -, v2⟩ := w.value 11 (by decide)
  obtain ⟨-, -, l1, l2⟩ := w.table.length (i := 11) (by decide)
  simp only [Nat.reduceMul] at v1
  have e : (v 11).length = 0 ↔ c.ballot = none := by
    rw [hv]
    exact cell_empty fun a => by cases a <;> decide
  steps_mem [code 74, v1, v2, zero_test, yes_not]
  rw [yes_congr (not_congr e)]
  exact ballot_holds _ (by decide) (fun h => yes h _ (.extend (.extend .refl))) fun h => no h _ (.extend (.extend .refl))


/-- **The deal** has not ended. -/
theorem ballot_result  (hp : O + 640 ≤ p ∧ p + 224 ≤ O + 1088) (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : d.result now = none → ∀ M, Desk M (f + 96) C P v O c → Enter prog ctx 76 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (d.result now = none) → ∀ M, Desk M (f + 96) C P v O c → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 75 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have ln := now.toNat_lt
  steps_mem [code 75, low64 ln]
  refine result_enter w hd bd hf fun M g r => ?_
  have w' := w.grown g
  have e0 := done_word r
  steps_mem [e0, yes_not]
  exact ballot_holds _ (by decide) (fun h => yes h _ w'.extend) fun h => no h _ w'.extend


/-- **The resource** is the deal's. -/
theorem ballot_resource {r : ResourceId} (hp : O + 640 ≤ p ∧ p + 224 ≤ O + 1088) (w : Desk m f C P v O c) (hd : c.deal = some d) (hx : BytesIn ctx D xs) (hn : Tagged xs 81 0 8 r.toNat) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : r = d.terms.resource → ∀ M, Looked m M → Enter prog ctx 77 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (r = d.terms.resource) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 76 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have at_loop {q : St} : Ends prog ctx t_2bf9_c76 q Q ↔ Enter prog ctx 249 q Q := (code 249).symm
  have W := w.dealWords hd
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have g5 : (UInt8.toNat 0).toU256 = 0 := rfl
  have l1 := r.toNat_lt; have l2 := d.terms.resource.toNat_lt
  rw [g5] at g1
  steps_mem [code 76, at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3]
  refine (gather249 7 1 rfl).2 ?_
  rw [hg]
  steps_mem [code 249, W, g4, low64 l1, low64 l2, low64' l1, low64' l2, yes_eq, yes_not]
  simp only [eq_comm (a := d.terms.resource.toNat), UInt64.toNat_inj]
  exact ballot_holds _ (by decide) (fun h => yes h _ (.extend .refl)) fun h => no h _ (.extend .refl)


/-- **The pay** is a juror's. -/
theorem ballot_pay {x : Amount} (hp : O + 640 ≤ p ∧ p + 224 ≤ O + 1088) (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hx : BytesIn ctx D xs) (hn : Tagged xs 90 6 32 x) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : x = d.pay → ∀ M, Looked m M → Enter prog ctx 78 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (x = d.pay) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 77 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have at_loop {q : St} : Ends prog ctx t_2b96_c77 q Q ↔ Enter prog ctx 251 q Q := (code 251).symm
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have g5 : UInt8.toNat 6 = 6 := rfl
  rw [g5] at g1
  steps_mem [code 77, at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3, not_false_eq_true]
  refine (gather251 31 1 rfl).2 ?_
  rw [hg]
  have c2 := size_word (pay_lt bd)
  have b1 := hn.1
  steps_mem [code 251, g4]
  refine pay_enter w hd bd (by omega) fun M l => ?_
  steps_mem [yes_eq c2 b1, yes_not]
  rw [yes_congr (not_congr (eq_comm (a := d.pay)))]
  exact ballot_holds _ (by decide) (fun h => yes h _ l) fun h => no h _ l


/-- **The signer** is the place's juror. -/
theorem ballot_juror {l : Place} (hp : O + 640 ≤ p ∧ p + 224 ≤ O + 1088) (w : Desk m f C P v O c) (hl : c.place = some l) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : l.actor = signer → ∀ M, Looked m M → Enter prog ctx 79 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (l.actor = signer) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 78 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have W := w.words
  have W1 := w.placeWords hl
  have l1 := signer.toNat_lt; have l2 := l.actor.toNat_lt
  steps_mem [code 78, W, W1, low64 l1, low64 l2, yes_eq, yes_not]
  rw [yes_congr (not_congr (eq_comm.trans UInt64.toNat_inj))]
  exact ballot_holds _ (by decide) (fun h => yes h _ (.extend (.extend .refl))) fun h => no h _ (.extend (.extend .refl))

set_option maxRecDepth 8000 in
/-- **The juror** may sit in this round: the place has not been left. -/
theorem sits_present {l : Place} (hp : O + 640 ≤ p ∧ p + 224 ≤ O + 1088) (w : Desk m f C P v O c) (hl : c.place = some l) (h1 : l.left = none) (R : ∃ u, Row m p (roundWords u (some j))) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : l.sits j.start = true → ∀ M, Looked m M → Enter prog ctx 80 ⟨Nat.toU256 0 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (l.sits j.start = true) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 79 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have W := w.words
  have W1 := w.placeWords hl
  obtain ⟨u, R⟩ := R
  replace R := round_words R
  have l1 := l.since.toNat_lt; have l2 := j.start.toNat_lt
  have e : l.sits j.start = true ↔ ¬ j.start.toNat < l.since.toNat + 6720 ∧ ∀ y ∈ l.left, j.start.toNat < y.toNat := by
    simp only [Place.sits, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true, Nat.not_lt, UInt64.lt_iff_toNat_lt]
    rfl
  rw [e] at yes no
  have n1 : (l.since.toNat + 6720 < l.since.toNat) = False := eq_false (by omega)
  rw [h1] at W1
  have f0 : (Nat.toU256 (flagWord (none : Option Turn).isSome)).eqCheck 0 = Nat.toU256 1 := by decide +kernel
  by_cases h2 : j.start.toNat < l.since.toNat + 6720
  · steps_mem [code 79, W, W1, R, low64 l1, low64 l2, n1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, h2, not_true_eq_false, not_false_eq_true]
    exact (refused_ballot 80 (by decide)).2 (no (fun e => e.1 h2) _ (by only_read))
  · steps_mem [code 79, code 93, f0, W, W1, R, low64 l1, low64 l2, n1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, h2, not_true_eq_false, not_false_eq_true]
    exact yes ⟨h2, by rw [h1]; exact fun _ h => nomatch h⟩ _ (by only_read)

set_option maxRecDepth 8000 in
/-- **The juror** may sit in this round: the place was left. -/
theorem sits_left {l : Place} (hp : O + 640 ≤ p ∧ p + 224 ≤ O + 1088) (w : Desk m f C P v O c) (hl : c.place = some l) {y : Turn} (h1 : l.left = some y) (R : ∃ u, Row m p (roundWords u (some j))) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : l.sits j.start = true → ∀ M, Looked m M → Enter prog ctx 80 ⟨Nat.toU256 0 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (l.sits j.start = true) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 79 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low; have := hp.1; have := hp.2
  have W := w.words
  have W1 := w.placeWords hl
  obtain ⟨u, R⟩ := R
  replace R := round_words R
  have l1 := l.since.toNat_lt; have l2 := j.start.toNat_lt
  have e : l.sits j.start = true ↔ ¬ j.start.toNat < l.since.toNat + 6720 ∧ ∀ y ∈ l.left, j.start.toNat < y.toNat := by
    simp only [Place.sits, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true, Nat.not_lt, UInt64.lt_iff_toNat_lt]
    rfl
  rw [e] at yes no
  have n1 : (l.since.toNat + 6720 < l.since.toNat) = False := eq_false (by omega)
  have l3 := y.toNat_lt
  rw [h1] at W1
  have W2 : m.wordAt (96 + (O + 1248)) = _ := (congrArg m.wordAt (by omega)).trans W1.2.2.2
  have f0 : (Nat.toU256 (flagWord (some y).isSome)).eqCheck 0 = Nat.toU256 0 := by rw [Option.isSome_some]; decide +kernel
  by_cases h2 : j.start.toNat < l.since.toNat + 6720
  · steps_mem [code 79, W, W1, R, low64 l1, low64 l2, n1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, h2, not_true_eq_false, not_false_eq_true]
    exact (refused_ballot 80 (by decide)).2 (no (fun e => e.1 h2) _ (by only_read))
  · steps_mem [code 79, code 93, code 94, f0, W2, Option.elim_some, low64 l3, low64' l3, W, W1, R, low64 l1, low64 l2, n1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, h2, not_true_eq_false, not_false_eq_true]
    rw [yes_congr (p := ¬ j.start.toNat < y.toNat) (q := ¬ (¬ j.start.toNat < l.since.toNat + 6720 ∧ ∀ y ∈ l.left, j.start.toNat < y.toNat)) (by
      rw [h1]
      exact not_congr ⟨fun h => ⟨h2, fun _ e => Option.some.inj e ▸ h⟩, fun h => h.2 y rfl⟩)]
    exact ballot_holds _ (by decide) (fun h => yes h _ (by only_read)) fun h => no h _ (by only_read)

/-- **The juror** may sit in this round. -/
theorem ballot_sits {l : Place} (hp : O + 640 ≤ p ∧ p + 224 ≤ O + 1088) (w : Desk m f C P v O c) (hl : c.place = some l) (R : ∃ u, Row m p (roundWords u (some j))) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : l.sits j.start = true → ∀ M, Looked m M → Enter prog ctx 80 ⟨Nat.toU256 0 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ (l.sits j.start = true) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 79 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  cases h1 : l.left with
  | none => exact sits_present hp w hl h1 R hf yes no
  | some y => exact sits_left hp w hl h1 R hf yes no

/-- **Once something is refused**, nothing else is looked at. -/
theorem refused_ballot' {a e x y z w t g : U256} : ∀ k ∈ [81, 82],
    (Enter prog ctx k ⟨a :: Nat.toU256 1 :: e :: x :: y :: z :: w :: t :: g :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl := hk
  all_goals steps_mem [code 81, code 82, code 14]

/-- **One more thing that must hold.** -/
theorem ballot_holds' {q : Prop} [Decidable q] {a e x y z w t g : U256} (k : Nat) (hk : k ∈ [81, 82])
    (yes : q → Enter prog ctx k ⟨a :: Nat.toU256 0 :: e :: x :: y :: z :: w :: t :: g :: ret :: s, m⟩ Q)
    (no : ¬ q → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx k ⟨a :: StepVMRoot.yes (¬ q) :: e :: x :: y :: z :: w :: t :: g :: ret :: s, m⟩ Q := by
  by_cases h : q
  · simpa only [StepVMRoot.yes, h, not_true_eq_false, ite_false] using yes h
  · simpa only [StepVMRoot.yes, h, not_false_eq_true, ite_true] using (refused_ballot' k hk).2 (no h)

/-- **The juror** is on no side. -/
theorem ballot_side {a : U256} (w : Desk m f C P v O c) (hd : c.deal = some d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : d.sideOf signer = none → ∀ M, Desk M f C P v O c → Enter prog ctx 81 ⟨signer.toNat.toU256 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ d.sideOf signer = none → ∀ M, Desk M f C P v O c → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 80 ⟨a :: signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  steps_mem [code 80]
  refine sideOf_enter w hd (by omega) fun M w => ?_
  cases h : d.sideOf signer with
  | none =>
    steps_mem [Option.elim, sided_enter]
    exact yes h _ w
  | some b =>
    cases b <;> steps_mem [Option.elim, sideWord, sided_enter] <;>
      exact (refused_ballot' 81 (by decide)).2 (no (by rw [h]; exact nofun) _ w)

/-- **Nor** does the juror pay for the deal. -/
theorem ballot_payer (w : Desk m f C P v O c) (hd : c.deal = some d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : signer ≠ d.terms.payer → ∀ M, Looked m M → Enter prog ctx 82 ⟨Nat.toU256 0 :: Nat.toU256 0 :: tail, M⟩ Q)
    (no : ¬ signer ≠ d.terms.payer → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 81 ⟨signer.toNat.toU256 :: Nat.toU256 0 :: tail, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  have l1 := signer.toNat_lt; have l2 := d.terms.payer.toNat_lt
  steps_mem [code 81, W, low64 l1, low64 l2, yes_eq]
  rw [yes_congr (UInt64.toNat_inj.trans not_not.symm)]
  exact ballot_holds' _ (by decide) (fun h => yes h _ (.extend .refl)) fun h => no h _ (.extend .refl)

end Knomosis.StepLaws
