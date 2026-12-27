-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealPart

/-!
Knomosis.StepLaws.DealClose: a deal is closed (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' M : Memory} {s : List U256} {ret D : U256} {xs : List UInt8} {f f' C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d d' : Deal} {j J : JuryRound} {R : U256}

/-- A test that must not fail. -/
theorem ne_yes {p : Prop} [Decidable p] : (Nat.toU256 0).eqCheck (StepVMRoot.yes p) = 0 ↔ p := by
  by_cases h : p
  · simp only [h, StepVMRoot.yes, ite_true, iff_true]; decide +kernel
  · simp only [h, StepVMRoot.yes, ite_false, iff_false]; decide +kernel

/-- With no deal. -/
theorem values_closed : upd c.values 10 [] = { c with deal := none }.values := by
  funext i; unfold upd; split
  · next e => subst e; rfl
  · next e => unfold DealCells.values; split <;> first | exact absurd rfl e | rfl

/-- **The deal's cell** is emptied. -/
theorem emptied_enter {a b : U256} (T : Table m f C P v) (hf : f + 2 ^ 10 < 2 ^ 64) (hv : v = c.values)
    (hQ : ∀ M f' P', Table M f' C P' { c with deal := none }.values → f' ≤ f + 32 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 99 ⟨a :: b :: C.toU256 :: ret :: s, m⟩ Q := by
  have := T.low; have := T.high
  steps_mem [code 99, T.free.ptr, room_enter]
  exact hQ _ _ _ ((T.clear (i := 10) (by decide) (by omega)).to (by rw [hv]; exact values_closed)) (Nat.le_refl _)

/-- What a close leaves. -/
def closed (c : DealCells) (d : Deal) : Option DealCells :=
  if d.accepted then
    match c.pool with
    | some q => some { c with deal := none, pool := some { q with opened := q.opened - d.terms.amount } }
    | none => none
  else some { c with deal := none }

/-- **The pool** counts the deal no more, and then the deal's cell is emptied. -/
theorem shrunk_enter {q : JuryPool} {x : Nat} (w : Desk m f C P v O c) (hv : v = c.values) (hp : c.pool = some q) (bq : JuryPool.fieldsBounded q) (hx : x ≤ q.opened)
    (hf : f + 2 ^ 14 < 2 ^ 64) (hQ : ∀ M f' P', Table M f' C P' { c with deal := none, pool := some { q with opened := x } }.values → f' ≤ f + 2 ^ 12 →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 263 ⟨x.toU256 :: (O + 32).toU256 :: Nat.toU256 11620 :: (C + 224).toU256 :: C.toU256 :: ret :: s, m⟩ (Then prog ctx t_2d64_c265 Q) := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.words
  have a := w.opened.pool
  rw [hp] at a
  have at99 {q : St} : Ends prog ctx t_2d08_c99 q Q ↔ Enter prog ctx 99 q Q := (code 99).symm
  steps_mem [code 263, W]
  have r : Row ((m.extend (O + 32) 32).write (O + 1088 + 128) x.toU256.toBytes) (O + 1088) (poolWords (some { q with opened := x })) := ((a.same .extend).set 4 (v := x) rfl).to rfl
  have T := w.table.extend (a := O + 32) (n := 32) |>.poke w.low w.clear (a := O + 1088 + 128) (w := x.toU256) (by omega) (by omega) |>.extend (a := O + 32) (n := 32)
  refine poolValue_enter T.free (by omega) r.extend (by omega) (by omega) ⟨bq.1, bq.2.1, Nat.lt_of_le_of_lt hx bq.2.2⟩ fun M f' p g l1 l2 k => ?_
  steps_mem [↓at99]
  have T' := T.set (i := 7) (by decide) g k (.inl l2)
  exact emptied_enter (c := { c with pool := some { q with opened := x } }) T' (by omega) (by rw [hv]; exact values_pool) fun M f'' P' T l => hQ M f'' P' T (by omega)

/-- **All three parts are right**: the cells are written. -/
theorem closed_enter (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (bq : ∀ q ∈ c.pool, JuryPool.fieldsBounded q)
    (hf : f + 2 ^ 14 < 2 ^ 64) (hQ : ∀ M f' P', Table M f' C P' ((closed c d).getD c).values → f' ≤ f + 2 ^ 12 →
      Q (.returned ⟨(if (closed c d).isSome = true then Nat.toU256 1 else Nat.toU256 0) :: s, M⟩)) :
    Enter prog ctx 265 ⟨Nat.toU256 3 :: xs.length.toU256 :: D :: R :: O.toU256 :: (O + 128).toU256 :: C.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have at99 {q : St} : Ends prog ctx t_2d08_c99 q Q ↔ Enter prog ctx 99 q Q := (code 99).symm
  have W := w.words; have W2 := w.dealWords hd
  have f0 : (Nat.toU256 (flagWord false)).eqCheck 0 = Nat.toU256 1 := by decide +kernel
  have f1 : (Nat.toU256 (flagWord true)).eqCheck 0 = Nat.toU256 0 := by decide +kernel
  have e0 : Nat.toU256 (flagWord false) = Nat.toU256 0 := rfl
  have e1 : Nat.toU256 (flagWord true) = Nat.toU256 1 := rfl
  cases ha : d.accepted with
  | false =>
    rw [ha] at W2
    have e : closed c d = some { c with deal := none } := by simp only [closed, ha, Bool.false_eq_true, ite_false]
    rw [e] at hQ
    steps_mem [code 265, ↓at99, W, W2, e0]
    exact emptied_enter w.table.extend (by omega) hv fun M f' P' T l => hQ M f' P' T (by omega)
  | true =>
    rw [ha] at W2
    cases hp : c.pool with
    | none =>
      obtain ⟨v1, -, v2⟩ := w.value 7 (by decide)
      obtain ⟨-, -, l1, l2⟩ := w.table.length (i := 7) (by decide)
      have e7 : (v 7).length = 0 := by rw [hv]; show (cellBytes c.pool).length = 0; rw [hp]; rfl
      rw [e7] at v2
      have e : closed c d = none := by simp only [closed, ha, hp, ite_true]
      rw [e] at hQ
      steps_mem [code 265, ↓at99, W, W2, e1, v1, v2, code 29]
      exact hQ _ f P (show Table _ f C P c.values from hv ▸ (by still_table w.table)) (by omega)
    | some q =>
      obtain ⟨v1, -, v2⟩ := w.value 7 (by decide)
      obtain ⟨-, -, l1, l2⟩ := w.table.length (i := 7) (by decide)
      have e7 : (v 7).length = 117 := by rw [hv]; show (cellBytes c.pool).length = 117; rw [hp]; exact juryPool_length q
      rw [e7] at v2
      have W1 := w.poolWords hp
      have e : closed c d = some { c with deal := none, pool := some { q with opened := q.opened - d.terms.amount } } := by simp only [closed, ha, hp, ite_true]
      rw [e] at hQ
      have b1 := size_word (bq q hp).2.2; have b2 := size_word bd.1.2.1
      have e2 : (Nat.toU256 0).eqCheck (q.opened.toU256.gtCheck d.terms.amount.toU256) = 0 ↔ d.terms.amount < q.opened := by rw [yes_gt b1 b2]; exact ne_yes
      steps_mem [code 265, ↓at99, W, W1, W2, e1, v1, v2, e2]
      have go {M : Memory} {x : Nat} (l : Looked m M) (hx : x = q.opened - d.terms.amount) :
          Enter prog ctx 263 ⟨x.toU256 :: (O + 32).toU256 :: Nat.toU256 11620 :: (C + 224).toU256 :: C.toU256 :: ret :: s, M⟩ (Then prog ctx t_2d64_c265 Q) :=
        hx ▸ shrunk_enter (l.desk w) hv hp (bq q hp) (Nat.sub_le _ _) hf hQ
      by_cases h : d.terms.amount < q.opened
      · rw [ite_eq_left h]
        refine (minus_enter b1 (Nat.le_of_lt h)).2 ?_
        suffices h : ∀ M, Looked m M → Ends prog ctx t_2d58_c265 ⟨(q.opened - d.terms.amount).toU256 :: (O + 32).toU256 :: Nat.toU256 11620 :: (C + 224).toU256 :: C.toU256 :: ret :: s, M⟩ Q from
          h _ (by only_read)
        intro M l
        have g := go l rfl
        rw [code 263] at g
        revert g
        steps_mem []
        exact id
      · rw [ite_eq_right h]
        exact go (by only_read) (Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)).symm

/-- The three parts, by their place in the call. -/
def partOf (d : Deal) (r : Deal.Result) (i : Nat) : Nat := if i = 2 then (d.split r).2.2 else if i = 0 then (d.split r).1 else (d.split r).2.1

/-- **`_part`**. -/
theorem part_enter {r : Deal.Result} {p : Nat} (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (h1 : m.wordAt (p + 32) = r.share.toU256) (h2 : m.wordAt (p + 64) = (r.loser.elim 0 sideWord).toU256) (hp : p < 2 ^ 64) (hr : r.share < 2 ^ 112) {i : Nat} (hi : i < 3)
    (hQ : ∀ M, Looked m M → Q (.returned ⟨(partOf d r i).toU256 :: s, M⟩)) :
    Enter prog ctx 264 ⟨(O + 128).toU256 :: p.toU256 :: i.toU256 :: ret :: s, m⟩ Q := by
  by_cases h : i = 2
  · subst h
    exact bond_part w hd bd hf hQ
  · exact party_part w hd bd hf h1 h2 hp hr (by omega) (by simpa only [partOf, h, ite_false] using hQ)

/-- A part is a word. -/
theorem part_lt {r : Deal.Result} (bd : Deal.fieldsBounded d) (hr : r.share < 2 ^ 112) (i : Nat) : partOf d r i < 2 ^ 256 := by
  have hA : d.terms.amount < 2 ^ 112 := bd.1.2.1
  have hB : d.terms.minPay < 2 ^ 112 := bd.1.2.2.2
  have hD : d.terms.deposit < 2 ^ 114 := deposit_lt hA hB
  have h1 : (d.split r).1 ≤ d.terms.amount + d.terms.deposit := by show _ - _ + _ - _ ≤ _; exact Nat.le_trans (Nat.sub_le _ _) (Nat.add_le_add_right (Nat.sub_le _ _) _)
  have h2 : (d.split r).2.1 ≤ r.share + d.terms.deposit := by
    show _ + _ - _ ≤ _
    refine Nat.le_trans (Nat.sub_le _ _) (Nat.add_le_add_left ?_ _)
    unfold Deal.payeeDeposit; split <;> [exact Nat.le_refl _; exact Nat.zero_le _]
  have h3 : (d.split r).2.2 ≤ 7 * d.pay := by
    show d.bondLeft ≤ _
    unfold Deal.bondLeft
    cases d.appeal with
    | none => exact Nat.zero_le _
    | some x => exact Nat.sub_le _ _
  have h4 : d.pay < 2 ^ 112 := pay_lt bd
  have lt {a b c : Nat} (h : a ≤ b + c) (hb : b < 2 ^ 112) (hc : c < 2 ^ 114) : a < 2 ^ 256 := by omega
  have lt' {a b : Nat} (h : a ≤ 7 * b) (hb : b < 2 ^ 112) : a < 2 ^ 256 := by omega
  unfold partOf
  split
  · exact lt' h3 h4
  · split
    · exact lt h1 hA hD
    · exact lt h2 hr hD

/-- **One part** is what the deal says. -/
theorem party_step {r : Deal.Result} {p x : Nat} (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (h1 : m.wordAt (p + 32) = r.share.toU256) (h2 : m.wordAt (p + 64) = (r.loser.elim 0 sideWord).toU256) (hp : p < 2 ^ 64) (hr : r.share < 2 ^ 112) {i : Nat} (hi : i < 3)
    (hx : BytesIn ctx D xs) (hn : Tagged xs (54 + 33 * i) 6 32 x)
    (yes : x = partOf d r i → ∀ M, Looked m M → Enter prog ctx 265 ⟨(i + 1).toU256 :: xs.length.toU256 :: D :: p.toU256 :: O.toU256 :: (O + 128).toU256 :: C.toU256 :: ret :: s, M⟩ Q)
    (no : ¬ x = partOf d r i → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 265 ⟨i.toU256 :: xs.length.toU256 :: D :: p.toU256 :: O.toU256 :: (O + 128).toU256 :: C.toU256 :: ret :: s, m⟩ Q := by
  have b1 := hn.1
  have b2 := part_lt bd hr i
  have hl : 54 + 33 * i ≤ xs.length := by have := hn.2.length (by simp); omega
  have go {r' : U256} {s' : List U256} {Q'} : Enter prog ctx 200 ⟨D :: xs.length.toU256 :: (54 + 33 * i).toU256 :: r' :: s', m⟩ Q' ↔ Q' (.returned ⟨(54 + 33 * i + 33).toU256 :: x.toU256 :: s', m⟩) :=
    known (readAmount_enter hx hl (fun hc => absurd ⟨x, hn⟩ hc) fun n' hn' => by rw [hn.inj hn'])
  have last {M : Memory} (l : Looked m M) : Then prog ctx t_2dae_c265 Q (.returned ⟨(partOf d r i).toU256 :: x.toU256 :: i.toU256 :: xs.length.toU256 :: D :: p.toU256 ::
      O.toU256 :: (O + 128).toU256 :: C.toU256 :: ret :: s, M⟩) := by
    have e : (partOf d r i).toU256 - x.toU256 = 0 ↔ partOf d r i = x := word_sub_eq_zero b2 b1
    have e1 : (Nat.toU256 1 + i.toU256) = (i + 1).toU256 := by rw [Nat.toU256_add_toU256, Nat.add_comm]
    steps_mem [e, e1, code 14]
    by_cases h : x = partOf d r i
    · rw [ite_eq_left h.symm]; exact yes h M l
    · rw [ite_eq_right (Ne.symm h)]; exact no h M l
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · have e1 : Nat.toU256 0 - Nat.toU256 33 * Nat.toU256 0 / Nat.toU256 33 = 0 := by decide +kernel
    have e2 : Nat.toU256 54 + Nat.toU256 33 * Nat.toU256 0 = Nat.toU256 (54 + 33 * 0) := by decide +kernel
    have e3 : (Nat.toU256 54).gtCheck (Nat.toU256 (54 + 33 * 0)) = 0 := by decide +kernel
    steps_mem [code 265, e1, e2, e3]
    refine go.2 ?_
    steps_mem [sided_enter]
    refine part_enter w hd bd hf h1 h2 hp hr hi fun M l => ?_
    exact last l
  · have e1 : Nat.toU256 1 - Nat.toU256 33 * Nat.toU256 1 / Nat.toU256 33 = 0 := by decide +kernel
    have e2 : Nat.toU256 54 + Nat.toU256 33 * Nat.toU256 1 = Nat.toU256 (54 + 33 * 1) := by decide +kernel
    have e3 : (Nat.toU256 54).gtCheck (Nat.toU256 (54 + 33 * 1)) = 0 := by decide +kernel
    steps_mem [code 265, e1, e2, e3]
    refine go.2 ?_
    steps_mem [sided_enter]
    refine part_enter w hd bd hf h1 h2 hp hr hi fun M l => ?_
    exact last l
  · have e1 : Nat.toU256 2 - Nat.toU256 33 * Nat.toU256 2 / Nat.toU256 33 = 0 := by decide +kernel
    have e2 : Nat.toU256 54 + Nat.toU256 33 * Nat.toU256 2 = Nat.toU256 (54 + 33 * 2) := by decide +kernel
    have e3 : (Nat.toU256 54).gtCheck (Nat.toU256 (54 + 33 * 2)) = 0 := by decide +kernel
    steps_mem [code 265, e1, e2, e3]
    refine go.2 ?_
    steps_mem [sided_enter]
    refine part_enter w hd bd hf h1 h2 hp hr hi fun M l => ?_
    exact last l

/-- **Once something is refused**, nothing else is looked at. -/
theorem refused_close {x y z w : U256} : ∀ k ∈ [97, 98],
    (Enter prog ctx k ⟨Nat.toU256 1 :: x :: D :: R :: y :: z :: w :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl := hk
  all_goals steps_mem [code 97, code 98, code 35]

/-- **One more thing that must hold.** -/
theorem close_holds {q : Prop} [Decidable q] {x y z w : U256} (k : Nat) (hk : k ∈ [97, 98])
    (yes : q → Enter prog ctx k ⟨Nat.toU256 0 :: x :: D :: R :: y :: z :: w :: ret :: s, m⟩ Q)
    (no : ¬ q → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx k ⟨StepVMRoot.yes (¬ q) :: x :: D :: R :: y :: z :: w :: ret :: s, m⟩ Q := by
  by_cases h : q
  · simpa only [StepVMRoot.yes, h, not_true_eq_false, ite_false] using yes h
  · simpa only [StepVMRoot.yes, h, not_false_eq_true, ite_true] using (refused_close k hk).2 (no h)

/-- **The three parts**, and then the cells. -/
theorem parts_enter {r : Deal.Result} {p : Nat} {x : Nat → Nat} (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d) (bd : Deal.fieldsBounded d)
    (bq : ∀ q ∈ c.pool, JuryPool.fieldsBounded q) (hf : f + 2 ^ 14 < 2 ^ 64)
    (h1 : m.wordAt (p + 32) = r.share.toU256) (h2 : m.wordAt (p + 64) = (r.loser.elim 0 sideWord).toU256) (hp : p < 2 ^ 64) (hr : r.share < 2 ^ 112)
    (hx : BytesIn ctx D xs) (hn : ∀ i < 3, Tagged xs (54 + 33 * i) 6 32 (x i))
    (yes : (∀ i < 3, x i = partOf d r i) → ∀ M f' P', Table M f' C P' ((closed c d).getD c).values → f' ≤ f + 2 ^ 12 →
      Q (.returned ⟨(if (closed c d).isSome = true then Nat.toU256 1 else Nat.toU256 0) :: s, M⟩))
    (no : (¬ ∀ i < 3, x i = partOf d r i) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 98 ⟨Nat.toU256 0 :: xs.length.toU256 :: D :: p.toU256 :: O.toU256 :: (O + 128).toU256 :: C.toU256 :: ret :: s, m⟩ Q := by
  have go : Enter prog ctx 265 ⟨Nat.toU256 0 :: xs.length.toU256 :: D :: p.toU256 :: O.toU256 :: (O + 128).toU256 :: C.toU256 :: ret :: s, m⟩ Q := by
    refine party_step w hd bd (by omega) h1 h2 hp hr (i := 0) (by decide) hx (hn 0 (by decide)) (fun a0 M l0 => ?_) fun h M l => no (fun e => h (e 0 (by decide))) M l
    refine party_step (l0.desk w) hd bd (by omega) ((l0.wordAt _).trans h1) ((l0.wordAt _).trans h2) hp hr (i := 1) (by decide) hx (hn 1 (by decide)) (fun a1 M' l1 => ?_)
      fun h M l => no (fun e => h (e 1 (by decide))) M (l0.trans l)
    replace l1 := l0.trans l1
    refine party_step (l1.desk w) hd bd (by omega) ((l1.wordAt _).trans h1) ((l1.wordAt _).trans h2) hp hr (i := 2) (by decide) hx (hn 2 (by decide)) (fun a2 M l2 => ?_)
      fun h M l => no (fun e => h (e 2 (by decide))) M (l1.trans l)
    replace l2 := l1.trans l2
    refine closed_enter (l2.desk w) hv hd bd bq hf (yes fun i hi => ?_)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [a0, a1, a2]
  rw [code 265] at go
  revert go
  steps_mem [code 98]
  exact id

/-- **The resource**, and who is paid. -/
theorem names_enter {p : Nat} {a : U256} {resource : ResourceId} {payee appellant : ActorId} (w : Desk m f C P v O c) (hd : c.deal = some d)
    (hf : f + 2 ^ 14 < 2 ^ 64) (hx : BytesIn ctx D xs) (n1 : Tagged xs 27 0 8 resource.toNat) (n2 : Tagged xs 36 0 8 payee.toNat) (n3 : Tagged xs 45 0 8 appellant.toNat)
    (yes : resource = d.terms.resource ∧ payee = d.terms.payee ∧ appellant = d.appellant → ∀ M, Looked m M →
      Enter prog ctx 98 ⟨Nat.toU256 0 :: xs.length.toU256 :: D :: p.toU256 :: O.toU256 :: (O + 128).toU256 :: C.toU256 :: ret :: s, M⟩ Q)
    (no : ¬ (resource = d.terms.resource ∧ payee = d.terms.payee ∧ appellant = d.appellant) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 96 ⟨a :: xs.length.toU256 :: D :: p.toU256 :: O.toU256 :: (O + 128).toU256 :: C.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have at97 {q : St} : Ends prog ctx t_2ce4_c97 q Q ↔ Enter prog ctx 97 q Q := (code 97).symm
  have W := w.words; have W2 := w.dealWords hd
  have l1 := resource.toNat_lt; have l2 := payee.toNat_lt; have l3 := appellant.toNat_lt
  have l4 := d.terms.resource.toNat_lt; have l5 := d.terms.payee.toNat_lt
  steps_mem [code 96]
  refine num27_enter hx n1 ?_
  by_cases a1 : resource = d.terms.resource
  case neg =>
    have e : resource.toNat = d.terms.resource.toNat ↔ False := iff_false_intro fun e => a1 (UInt64.toNat_inj.1 e)
    steps_mem [W, W2, ↓at97, low64 l1, low64 l4, yes_eq, e, StepVMRoot.yes, ite_false]
    refine (refused_close 97 (by decide)).2 (no (fun e => a1 e.1) _ (by only_read))
  have e : resource.toNat = d.terms.resource.toNat ↔ True := iff_true_intro (congrArg _ a1)
  steps_mem [W, W2, ↓at97, low64 l1, low64 l4, yes_eq, e, StepVMRoot.yes, ite_true]
  refine num36_enter hx n2 ?_
  steps_mem [W2, low64 l2, low64 l5, yes_eq, yes_not]
  refine close_holds 97 (by decide) (fun a2 => ?_) fun h => no (fun e => h (congrArg _ e.2.1)) _ (by only_read)
  have at98 {q : St} : Ends prog ctx t_2ceb_c98 q Q ↔ Enter prog ctx 98 q Q := (code 98).symm
  steps_mem [code 97, ↓at98]
  refine num45_enter hx n3 ?_
  obtain ⟨u, R2⟩ := w.appeal hd
  have a := w.opened.deal.own
  rw [hd] at a
  have w15 : m.wordAt (O + 128 + 480) = (d.appeal.elim 0 (·.2.toNat)).toU256 := a 15 (by simp [dealWords])
  have last {M : Memory} (l : Looked m M) : Enter prog ctx 98 ⟨StepVMRoot.yes (¬ appellant.toNat = d.appellant.toNat) :: xs.length.toU256 :: D :: p.toU256 :: O.toU256 :: (O + 128).toU256 ::
      C.toU256 :: ret :: s, M⟩ Q :=
    close_holds 98 (by decide) (fun a3 => yes ⟨a1, UInt64.toNat_inj.1 a2, UInt64.toNat_inj.1 a3⟩ _ l) fun h => no (fun e => h (congrArg _ e.2.2)) _ l
  cases h : d.appeal with
  | none =>
    rw [h] at R2
    replace R2 : m.wordAt (O + 864) = Nat.toU256 0 := R2 0 (by rw [roundWords_length]; omega)
    have e : d.appellant = d.terms.payee := by rw [Deal.appellant, h]; rfl
    rw [e] at last
    steps_mem [W2, low64 l3, R2, code 100, low64 l5, low64' l5, yes_eq, yes_not]
    exact last (by only_read)
  | some x =>
    rw [h] at R2 w15
    replace R2 : m.wordAt (O + 864) = Nat.toU256 1 := R2 0 (by rw [roundWords_length]; omega)
    have e : d.appellant = x.2 := by rw [Deal.appellant, h]; rfl
    have l6 := x.2.toNat_lt
    rw [e] at last
    rw [Option.elim_some] at w15
    steps_mem [W2, low64 l3, R2, w15, low64 l6, low64' l6, yes_eq, yes_not]
    exact last (by only_read)

/-- How a deal ends when its owner closes it. -/
def outcome (now : Turn) (signer : ActorId) (d : Deal) : Option Deal.Result :=
  (d.result now).or (if d.first = none then (d.sideOf signer).map d.giveUp else none)

/-- An offer that is there, or nothing, is small. -/
theorem offer_lt {o : Option Amount} (h : ∀ x ∈ o, x < sizeLimit) : o.getD 0 < 2 ^ 112 := by
  cases o with
  | none => exact Nat.two_pow_pos _
  | some x => exact h x rfl

/-- A result's share is small. -/
theorem result_lt {r : Deal.Result} (bd : Deal.fieldsBounded d) (h : d.result now = some r) : r.share < 2 ^ 112 := by
  have b1 := offer_lt bd.2.1; have b2 := offer_lt bd.2.2; have b3 : d.terms.fallback < 2 ^ 112 := bd.1.2.2.1
  have rule (b : Side) : (d.rule b).share < 2 ^ 112 := by cases b <;> [exact b1; exact b2]
  have half {a b : Nat} (h1 : a < 2 ^ 112) (h2 : b < 2 ^ 112) : (a + b) / 2 < 2 ^ 112 := by omega
  unfold Deal.result at h
  split at h
  · split at h
    · split at h <;> cases h
      split <;> [exact b3; exact Nat.two_pow_pos _]
    · next x e _ => split at h <;> cases h; rw [e] at b1; exact b1
    · next x _ e => split at h <;> cases h; rw [e] at b2; exact b2
    · next b a e1 e2 => cases h; rw [e1] at b1; rw [e2] at b2; exact half b2 b1
  · split at h
    · split at h <;> cases h; exact b3
    · split at h
      · split at h <;> cases h; exact rule _
      · split at h
        · cases h; exact rule _
        · split at h <;> cases h; exact rule _

/-- One less than a number that is not zero. -/
theorem one_less {x : Nat} (h : x < 2 ^ 112) : ((x + 1).toU256 = 0) = False ∧ (x + 1).toU256 + ~~~Nat.toU256 0 = x.toU256 ∧
    ((x.toU256.gtCheck (x + 1).toU256).eqCheck 0 = 0 ↔ False) := by
  refine ⟨eq_false fun e => ?_, by rw [sub_lit (by omega) (by omega)]; rfl, ?_⟩
  · have := congrArg U256.toNat e
    rw [toNat_word (by omega)] at this
    exact nomatch this
  · rw [yes_gt (by omega) (by omega), yes_not, yes_eq_zero, not_not]
    exact ⟨fun e => absurd e (by omega), False.elim⟩

/-- What is new stays new when memory is read. -/
theorem _root_.Knomosis.StepVMRoot.Grown.looked (g : Grown m M f f') (l : Looked M m') : Grown m m' f f' := by
  induction l with
  | refl => exact g
  | extend _ ih => exact ih.look

/-- **How the deal ends.** -/
theorem outcome_enter (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 14 < 2 ^ 64)
    (yes : ∀ r, outcome now signer d = some r → r.share < 2 ^ 112 → ∀ M a, Desk M (f + 96) C P v O c → M.wordAt (f + 32) = r.share.toU256 →
      M.wordAt (f + 64) = (r.loser.elim 0 sideWord).toU256 →
      Enter prog ctx 96 ⟨a :: xs.length.toU256 :: D :: f.toU256 :: O.toU256 :: (O + 128).toU256 :: C.toU256 :: ret :: s, M⟩ Q)
    (no : outcome now signer d = none → ∀ M, Desk M (f + 96) C P v O c → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 214 ⟨C.toU256 :: O.toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.words
  have ln := now.toNat_lt
  have at96 {q : St} : Ends prog ctx t_2cc1_c96 q Q ↔ Enter prog ctx 96 q Q := (code 96).symm
  steps_mem [code 214, W, low64 ln]
  refine result_enter w.extend hd bd (by omega) fun M g r => ?_
  have w0 := w
  replace w := w.extend.grown g
  cases h1 : d.result now with
  | some x =>
    rw [h1] at r
    have r0 : M.wordAt f = Nat.toU256 1 := r 0 (by simp [resultWords])
    have r1 : M.wordAt (f + 32) = x.share.toU256 := r 1 (by simp [resultWords])
    have r2 : M.wordAt (f + 64) = _ := r 2 (by simp [resultWords])
    steps_mem [r0, ↓at96]
    exact yes x (by rw [outcome, h1]; rfl) (result_lt bd h1) _ _ w.extend (by rw [wordAt_extend]; exact r1) (by rw [wordAt_extend]; exact r2)
  | none =>
    rw [h1] at r
    have r0 : M.wordAt f = Nat.toU256 0 := r 0 (by simp [resultWords])
    have r1 : M.wordAt (f + 32) = Nat.toU256 0 := r 1 (by simp [resultWords])
    have r2 : M.wordAt (f + 64) = Nat.toU256 0 := r 2 (by simp [resultWords])
    have ha : d.terms.amount < 2 ^ 112 := bd.1.2.1
    have p1 := offer_lt bd.2.1; have p2 := offer_lt bd.2.2
    have ow {o : Option Amount} (h : ∀ x ∈ o, x < sizeLimit) : offerWord o < 2 ^ 256 := by
      cases o with
      | none => exact Nat.two_pow_pos _
      | some x => exact Nat.lt_trans (Nat.succ_lt_succ (h x rfl)) (by decide)
    have o1 := ow bd.2.1; have o2 := ow bd.2.2
    -- The words of the result, once its share is written.
    have go {x : Nat} {b : Side} (h2 : d.first = none) (h3 : d.sideOf signer = some b) (e : (d.giveUp b).share = x) (hx : x < 2 ^ 112) {M' : Memory} (l : Looked M M') {a : U256} :
        Enter prog ctx 96 ⟨a :: xs.length.toU256 :: D :: f.toU256 :: O.toU256 :: (O + 128).toU256 :: C.toU256 :: ret :: s, M'.write (f + 32) x.toU256.toBytes⟩ Q := by
      have o : outcome now signer d = some (d.giveUp b) := by rw [outcome, h1, h2, h3]; rfl
      have ln : (d.giveUp b).loser = none := by cases b <;> rfl
      refine yes _ o (e ▸ hx) _ _ ?_ (by rw [wordAt_same rfl, e]) ?_
      · exact w0.extend.grown ((g.looked l).poke (by omega) (by omega))
      · rw [wordAt_other (by omega), l.wordAt, r2, ln]; rfl
    have go0 (h2 : d.first = none) {b : Side} (h3 : d.sideOf signer = some b) (e : (d.giveUp b).share = 0) {M' : Memory} (l : Looked M M') {a : U256} :
        Enter prog ctx 96 ⟨a :: xs.length.toU256 :: D :: f.toU256 :: O.toU256 :: (O + 128).toU256 :: C.toU256 :: ret :: s, M'⟩ Q := by
      have o : outcome now signer d = some (d.giveUp b) := by rw [outcome, h1, h2, h3]; rfl
      have ln : (d.giveUp b).loser = none := by cases b <;> rfl
      exact yes _ o (e ▸ Nat.two_pow_pos _) _ _ (l.desk w) (by rw [l.wordAt, r1, e]) (by rw [l.wordAt, r2, ln]; rfl)
    have F := w.dealWords hd
    obtain ⟨u, R1⟩ := w.first hd
    steps_mem [r0]
    refine side_looked w.extend hd (by omega) fun M1 l => ?_
    cases h3 : d.sideOf signer with
    | none =>
      have no {M'} (l : Looked M M') := no (by rw [outcome, h1, h3]; split <;> rfl) M' (l.desk w)
      steps_mem [Option.elim_none, sided_enter, code 101, code 14, ↓at96]
      exact no (.trans (.extend .refl) l)
    | some b =>
      cases h2 : d.first with
      | some j =>
        have no {M'} (l : Looked M M') := no (by rw [outcome, h1, h2]; rfl) M' (l.desk w)
        rw [h2] at R1
        have R0 := (round_words R1).1
        cases b with
        | payer =>
          steps_mem [Option.elim_some, sideWord, sided_enter, l.wordAt, F, R0, code 101, code 14, ↓at96]
          exact no (.trans (.extend .refl) (l.trans (by only_read)))
        | payee =>
          steps_mem [Option.elim_some, sideWord, sided_enter, l.wordAt, F, R0, code 101, code 14, ↓at96]
          exact no (.trans (.extend .refl) (l.trans (by only_read)))
      | none =>
        rw [h2] at R1
        have R0 : M.wordAt (O + 640) = Nat.toU256 0 := R1 0 (by rw [roundWords_length]; omega)
        cases b with
        | payer =>
          obtain ⟨q1, q2⟩ := offer_less d.byPayee
          cases h4 : d.accepted with
          | false =>
            have e0 : (flagWord false).toU256 = Nat.toU256 0 := rfl
            rw [h4] at F
            steps_mem [Option.elim_some, sideWord, sided_enter, l.wordAt, F, R0, e0, code 101, code 102, ↓at96]
            exact go0 h2 h3 (by simp only [Deal.giveUp, h4, Bool.false_eq_true, ite_false]) (.trans (.extend .refl) (l.trans (by only_read)))
          | true =>
            have e0 : (flagWord true).toU256 = Nat.toU256 1 := rfl
            rw [h4] at F
            cases h5 : d.byPayee with
            | none =>
              have e1 : (offerWord none).toU256 = Nat.toU256 0 := rfl
              rw [h5] at F
              steps_mem [Option.elim_some, sideWord, sided_enter, l.wordAt, F, R0, e0, e1, code 101, code 102, ↓at96]
              exact go h2 h3 (by simp only [Deal.giveUp, h4, h5, ite_true]; rfl) ha (.trans (.extend .refl) (l.trans (by only_read)))
            | some x =>
              have hx : x < 2 ^ 112 := bd.2.2 x h5
              have e1 : (offerWord (some x)).toU256 = (x + 1).toU256 := rfl
              obtain ⟨e2, e3, e4⟩ := one_less hx
              rw [h5] at F
              steps_mem [Option.elim_some, sideWord, sided_enter, l.wordAt, F, R0, e0, e1, e2, e3, e4, code 101, code 102, code 103, ↓at96]
              exact go h2 h3 (by simp only [Deal.giveUp, h4, h5, ite_true]; rfl) hx (.trans (.extend .refl) (l.trans (by only_read)))
        | payee =>
          obtain ⟨q1, q2⟩ := offer_less d.byPayer
          have p3 : offerWord d.byPayer - 1 < 2 ^ 112 := q1 ▸ p1
          steps_mem [Option.elim_some, sideWord, sided_enter, l.wordAt, F, R0, code 101, yes_gt, yes_not, yes_eq_zero, not_not]
          by_cases h : 1 < offerWord d.byPayer
          · rw [ite_eq_left h]
            refine (pred_enter o1 (by omega)).2 ?_
            steps_mem [↓at96]
            exact go h2 h3 q1.symm p3 (.trans (.extend .refl) (l.trans (by only_read)))
          · rw [ite_eq_right h]
            steps_mem [code 267, ↓at96]
            exact go h2 h3 (q2 (by omega)) (Nat.two_pow_pos _) (.trans (.extend .refl) (l.trans (by only_read)))

/-- Where a closing's fields are. -/
theorem close_fields {deal : DealId} {pool : PoolId} {r : ResourceId} {payee appellant : ActorId} {x y z : Amount}
    (hx : xs = DealAction.encodeFields (.close deal pool r payee appellant x y z)) (h1 : x < 2 ^ 256) (h2 : y < 2 ^ 256) (h3 : z < 2 ^ 256) :
    Tagged xs 27 0 8 r.toNat ∧ Tagged xs 36 0 8 payee.toNat ∧ Tagged xs 45 0 8 appellant.toNat ∧
      Tagged xs 54 6 32 x ∧ Tagged xs 87 6 32 y ∧ Tagged xs 120 6 32 z := by
  rw [has_all, DealAction.encodeFields] at hx
  have l1 : (Encodable.encode deal).length = 18 := by
    show (Encodable.encode deal.1 ++ Encodable.encode deal.2).length = 18
    rw [List.length_append, number_length, number_length]
  simp only [has_both, number_length, amount_length, l1, Nat.zero_add, Nat.reduceAdd] at hx
  obtain ⟨⟨-, -, a2, a3, a4, a5, a6, a7⟩, -⟩ := hx
  exact ⟨number_iff.2 a2, number_iff.2 a3, number_iff.2 a4, ⟨h1, a5⟩, ⟨h2, a6⟩, h3, a7⟩

/-- The law, from what the contract asks. -/
theorem close_law {deal : DealId} {resource : ResourceId} {payee appellant : ActorId} {x y z : Amount} (hd : c.deal = some d) :
    dealLaw now signer c (.close deal d.terms.pool resource payee appellant x y z) = (outcome now signer d).bind fun r =>
      if (resource = d.terms.resource ∧ payee = d.terms.payee ∧ appellant = d.appellant) ∧ (x, y, z) = d.split r then closed c d else none := by
  simp only [dealLaw, hd, Option.bind_eq_bind, Option.bind_some, outcome]
  refine congrArg _ (funext fun r => ?_)
  by_cases h : (resource = d.terms.resource ∧ payee = d.terms.payee ∧ appellant = d.appellant) ∧ (x, y, z) = d.split r
  · rw [ite_eq_left h, guard, ite_eq_left ⟨trivial, h.1.1, h.1.2.1, h.1.2.2, h.2⟩, closed]
    cases c.pool <;> rfl
  · rw [ite_eq_right h, guard, ite_eq_right fun e => h ⟨⟨e.2.1, e.2.2.1, e.2.2.2.1⟩, e.2.2.2.2⟩]
    rfl

/-- **`_close`** decides the law of a closing. -/
theorem close_enter {deal : DealId} {resource : ResourceId} {payee appellant : ActorId} {x y z : Amount} (w : Desk m f C P v O c) (hv : v = c.values)
    (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (bq : ∀ q ∈ c.pool, JuryPool.fieldsBounded q) (hf : f + 2 ^ 15 < 2 ^ 64) (hx : BytesIn ctx D xs)
    (b1 : x < 2 ^ 256) (b2 : y < 2 ^ 256) (b3 : z < 2 ^ 256) (he : xs = DealAction.encodeFields (.close deal d.terms.pool resource payee appellant x y z))
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.close deal d.terms.pool resource payee appellant x y z))) :
    Enter prog ctx 214 ⟨C.toU256 :: O.toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := close_fields he b1 b2 b3
  rw [close_law hd] at hQ
  refine outcome_enter w hd bd (by omega) (fun r hr hs M a w r1 r2 => ?_) fun h M w => hQ.no (by rw [h]; rfl) (hv ▸ w.table) (by omega)
  rw [hr, Option.bind_some] at hQ
  refine names_enter w hd (by omega) hx n1 n2 n3 (fun a M' l => ?_) fun h M' l => hQ.no (ite_eq_right fun e => h e.1) (hv ▸ (l.desk w).table) (by omega)
  replace w := l.desk w
  have parts : (∀ i < 3, [x, y, z].getD i 0 = partOf d r i) ↔ (x, y, z) = d.split r := by
    constructor
    · intro h
      have h0 : x = _ := h 0 (by decide); have h1 : y = _ := h 1 (by decide); have h2 : z = _ := h 2 (by decide)
      rw [h0, h1, h2]; rfl
    · intro h i hi
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      all_goals simp only [partOf, ← h]; rfl
  refine parts_enter (x := fun i => [x, y, z].getD i 0) w hv hd bd bq (by omega) (by rw [l.wordAt]; exact r1) (by rw [l.wordAt]; exact r2) (by omega) hs hx (fun i hi => ?_) (fun h M f' P' T l1 => ?_)
    fun h M l => hQ.no (ite_eq_right fun e => h (parts.2 e.2)) (hv ▸ (l.desk w).table) (by omega)
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [n4, n5, n6]
  · rw [ite_eq_left ⟨a, parts.1 h⟩] at hQ
    exact hQ M f' P' T (by omega)

end Knomosis.StepLaws
