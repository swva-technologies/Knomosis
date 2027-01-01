-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealOffer

/-!
Knomosis.StepLaws.DealAppeal: what a juror is paid, and an appeal (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {e0 e1 e7 : U256}

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret D : U256} {xs : List UInt8} {f f' C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d d' : Deal}

gather_of 32 287 gather287

/-- The gap is an amount. -/
theorem gap_lt (bd : Deal.fieldsBounded d) : d.gap < sizeLimit := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by
  cases h : d.byPayee with
  | none => exact Nat.two_pow_pos _
  | some x => exact bd.2.2 x h)

/-- So is what a juror is paid. -/
theorem pay_lt (bd : Deal.fieldsBounded d) : d.pay < sizeLimit :=
  Nat.max_lt.2 ⟨bd.1.2.2.2, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (gap_lt bd)⟩

/-- **`_pay`**. -/
theorem pay_enter (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f < 2 ^ 64)
    (hQ : ∀ M, Looked m M → Q (.returned ⟨d.pay.toU256 :: s, M⟩)) : Enter prog ctx 276 ⟨(O + 128).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  have b1 := size_word (gap_lt bd)
  have b2 := size_word bd.1.2.2.2
  steps_mem [code 276]
  refine gap_enter W.2.2.2.2.2.2.2.2.2.2.2.2.1 W.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) bd fun M l => ?_
  have b3 : d.gap / 30 < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) b1
  have go (M) (l : Looked m M) {x : Nat} (h : x = d.pay) : Q (.returned ⟨x.toU256 :: s, M⟩) := h ▸ hQ M l
  have l' {M'} (h : Looked (m.extend (O + 128 + 256) 32) M') : Looked m M' := (Looked.extend .refl).trans h
  steps_mem [W, word_div (b := 30) b1 (by decide) (by decide), yes_gt, yes_not, yes_eq_zero, not_not]
  split
  · next h => exact go _ (l' l) (Nat.max_eq_left (Nat.le_of_lt h)).symm
  · next h => exact go _ (l' l) (Nat.max_eq_right (Nat.le_of_not_lt h)).symm

/-- What the fields of an appeal are. -/
theorem appeal_fields {deal : DealId} {bond : Amount} {r : ResourceId}
    (hx : xs = Codec.dealAction.encodeFields (.appeal deal r bond)) (h1 : bond < 2 ^ 256) :
    Tagged xs 18 0 8 r.toNat ∧ Tagged xs 27 6 32 bond := by
  rw [has_all, encode_deal] at hx
  have l1 : (Encodable.encode deal).length = 18 := by
    show (Encodable.encode deal.1 ++ Encodable.encode deal.2).length = 18
    rw [List.length_append, number_length, number_length]
  simp only [has_both, number_length, l1, Nat.zero_add, Nat.reduceAdd] at hx
  exact ⟨number_iff.2 hx.1.2.1, ⟨h1, hx.1.2.2⟩⟩

/-- The bond is a word. -/
theorem bond_lt (bd : Deal.fieldsBounded d) : d.bond < 2 ^ 115 := by
  have h : 7 * d.pay < 7 * 2 ^ 112 := Nat.mul_lt_mul_of_pos_left (pay_lt bd) (by decide)
  exact Nat.lt_trans h (by decide)

/-- **`_bond`** is seven times a juror's pay. -/
theorem bond_enter (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f < 2 ^ 64)
    (hQ : ∀ M, Looked m M → Q (.returned ⟨d.bond.toU256 :: s, M⟩)) : Enter prog ctx 275 ⟨(O + 128).toU256 :: ret :: s, m⟩ Q := by
  have cv {n : Nat} (h : n < sizeLimit) : 7 * n < 2 ^ 256 ∧ n < 2 ^ 256 := by
    have h : n < 2 ^ 112 := h
    omega
  obtain ⟨c1, c2⟩ := cv (pay_lt bd)
  obtain ⟨m1, m2⟩ := lit_mul (c := 7) (a := d.pay) (by decide) c1
  steps_mem [code 275]
  refine pay_enter w hd bd hf fun M l => ?_
  steps_mem [m1, m2, sub_zero c2 c2]
  exact hQ _ l

/-- **Once something is refused**, nothing else is looked at. -/
theorem refused_appeal {a b x y z : U256} : ∀ k ∈ [135, 136, 137, 138],
    (Enter prog ctx k ⟨a :: b :: Nat.toU256 1 :: x :: y :: z :: D :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl | rfl | rfl := hk
  all_goals steps_mem [code 135, code 136, code 137, code 138, code 52]

/-- **One more thing that must hold.** -/
theorem appeal_holds {p : Prop} [Decidable p] {a b x y z : U256} (k : Nat) (hk : k ∈ [135, 136, 137, 138])
    (yes : p → Enter prog ctx k ⟨a :: b :: Nat.toU256 0 :: x :: y :: z :: D :: ret :: s, m⟩ Q)
    (no : ¬ p → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx k ⟨a :: b :: StepVMRoot.yes (¬ p) :: x :: y :: z :: D :: ret :: s, m⟩ Q := by
  by_cases h : p
  · simpa only [StepVMRoot.yes, h, not_true_eq_false, ite_false] using yes h
  · simpa only [StepVMRoot.yes, h, not_false_eq_true, ite_true] using (refused_appeal k hk).2 (no h)

/-- **The appeal is written.** -/
theorem appealed_enter {a b : U256} (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d)
    (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 19 < 2 ^ 64)
    (hQ : ∀ M f' P', Table M f' C P' { c with deal := some { d with appeal := some (.begin now, signer) } }.values → f' ≤ f + 2 ^ 13 →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 138 ⟨a :: b :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.words; have W2 := w.dealWords hd
  have ln := now.toNat_lt; have ls := signer.toNat_lt
  have hv10 : v 10 = Encodable.encode d := by rw [hv]; show cellBytes c.deal = _; rw [hd]; rfl
  steps_mem [code 138, W, W2, low64 ln, low64' ln]
  have w := w.extend (a := O + 128 + 512) (n := 32)
  have T := w.begun (a := O + 896) (now := now) (by omega) (by omega)
  have a := w.opened.deal
  rw [hd] at a
  have hp := (T.length (i := 10) (by omega)).1
  simp only [Nat.reduceMul] at hp
  have a1 : Row _ (O + 128) (dealWords (O + 704) (O + 896) (some d)) := a.own.same (begun_same (a := O + 896) (now := now) (.inl (by rw [dealWords_length]; omega)))
  have a2 := a.first.imp fun u a => a.same (begun_same (a := O + 896) (now := now) (.inl (by rw [roundWords_length])))
  have a3 := begun_row (m := m.extend (O + 128 + 512) 32) (p := O + 896) (now := now)
  change Enter prog ctx 288 ⟨_, begunAt _ (O + 896) now⟩ Q
  generalize begunAt _ (O + 896) now = m at *
  have T' := T.poke w.low w.clear (a := O + 128 + 544) (w := signer.toNat.toU256) (by omega) (by omega)
  have o1 : Row _ (O + 128) (dealWords (O + 704) (O + 896) (some { d with appeal := some (.begin now, signer) })) :=
    (a1.set 17 (v := signer.toNat) rfl).to rfl
  have A : DealAt (m.write (O + 128 + 544) signer.toNat.toU256.toBytes) (O + 128) (O + 704) (O + 896) (some { d with appeal := some (.begin now, signer) }) :=
    ⟨o1, a2.imp fun _ a => a.other (by rw [roundWords_length]; omega), a3.imp fun _ a => a.other (by rw [roundWords_length]; omega)⟩
  steps_mem [code 288, low64 ls, hp]
  refine rewrite_enter w hv10 (A.same .extend .extend .extend) T'.extend rfl bd hf fun M f' P' p T l1 l2 _ => ?_
  steps_mem []
  exact hQ _ _ _ (T.to (by rw [hv]; exact values_deal)) l2

/-- **The bond** is seven times a juror's pay. -/
theorem bond_stage {bond : Amount} (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hx : BytesIn ctx D xs)
    (hn : Tagged xs 27 6 32 bond) (hf : f < 2 ^ 64)
    (yes : bond = d.bond → ∀ M, Looked m M → ∀ a b, Enter prog ctx 138 ⟨a :: b :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, M⟩ Q)
    (no : ¬ bond = d.bond → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 137 ⟨xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_369e_c137 q Q ↔ Enter prog ctx 287 q Q := (code 287).symm
  have := w.low; have := w.high; have := w.table.low
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have g5 : UInt8.toNat 6 = 6 := rfl
  rw [g5] at g1
  steps_mem [code 137, at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3, not_false_eq_true]
  refine (gather287 31 1 rfl).2 ?_
  rw [hg]
  have b1 := hn.1
  have b2 : d.bond < 2 ^ 256 := Nat.lt_trans (bond_lt bd) (by decide)
  steps_mem [code 287, g4]
  refine bond_enter w hd bd hf fun M l => ?_
  steps_mem [yes_eq b2 b1, yes_not]
  rw [yes_congr (not_congr (eq_comm (a := d.bond)))]
  exact appeal_holds _ (by decide) (fun h => yes h _ l _ _) fun h => no h _ l

/-- **The resource** is the deal's. -/
theorem appeal_resource {r : ResourceId} (w : Desk m f C P v O c) (hd : c.deal = some d) (hx : BytesIn ctx D xs)
    (hn : Tagged xs 18 0 8 r.toNat) (hf : f < 2 ^ 64)
    (yes : r = d.terms.resource → ∀ M, Looked m M → Enter prog ctx 137 ⟨xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, M⟩ Q)
    (no : ¬ r = d.terms.resource → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 136 ⟨xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  have l1 := r.toNat_lt; have l2 := d.terms.resource.toNat_lt
  steps_mem [code 136]
  refine (readUint18_at hx hn).2 ?_
  steps_mem [W, low64 l1, low64 l2, low64' l1, low64' l2, yes_eq, yes_not]
  simp only [UInt64.toNat_inj]
  exact appeal_holds _ (by decide) (fun h => yes h _ (.extend .refl)) fun h => no h _ (.extend .refl)

/-- **The deal** has not ended. -/
theorem appeal_result (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (yes : d.result now = none → ∀ M, Desk M (f + 96) C P v O c → Enter prog ctx 136 ⟨xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, M⟩ Q)
    (no : ¬ d.result now = none → ∀ M, Desk M (f + 96) C P v O c → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 135 ⟨xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have ln := now.toNat_lt
  steps_mem [code 135, low64 ln]
  refine result_enter w hd bd hf fun M g r => ?_
  have w' := w.grown g
  have e0 := done_word r
  steps_mem [e0, yes_not]
  exact appeal_holds _ (by decide) (fun h => yes h _ w'.extend) fun h => no h _ w'.extend

/-- **Once something is refused**, nothing else is looked at. -/
theorem refused_side {a b e x y z : U256} :
    Enter prog ctx 134 ⟨a :: b :: e :: Nat.toU256 1 :: x :: y :: z :: D :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩) := by
  steps_mem [code 134, code 135, code 136, code 137, code 138, code 52]

/-- **Only the side that lost** appeals: the payer. -/
theorem payer_side {j : JuryRound} (w : Desk m f C P v O c) (hd : c.deal = some d) (h1 : d.first = some j) (hf : f < 2 ^ 64)
    (yes : ∀ t, j.decided = some (t, .payee) → ∀ a M, Looked m M → Enter prog ctx 134 ⟨a :: xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 ::
      signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, M⟩ Q)
    (no : (∀ x ∈ j.decided, ¬ Side.payer = x.2.other) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 133 ⟨(sideWord .payer).toU256 :: xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  obtain ⟨u1, R⟩ := w.first hd
  rw [h1] at R
  replace R := round_words R
  rcases h3 : j.decided with _ | ⟨t, _ | _⟩ <;> rw [h3] at R
  · steps_mem [code 133, code 286, W, R, Option.elim, sideWord, sided_enter]
    exact refused_side.2 (no (by rw [h3]; exact fun _ h => nomatch h) _ (by only_read))
  · steps_mem [code 133, code 286, W, R, Option.elim, sideWord, sided_enter]
    exact refused_side.2 (no (by rw [h3]; rintro _ ⟨⟩; exact Side.noConfusion) _ (by only_read))
  · steps_mem [code 133, code 286, W, R, Option.elim, sideWord, sided_enter]
    exact yes _ h3 _ _ (by only_read)

/-- **Only the side that lost** appeals: the payee. -/
theorem payee_side {j : JuryRound} (w : Desk m f C P v O c) (hd : c.deal = some d) (h1 : d.first = some j) (hf : f < 2 ^ 64)
    (yes : ∀ t, j.decided = some (t, .payer) → ∀ a M, Looked m M → Enter prog ctx 134 ⟨a :: xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 ::
      signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, M⟩ Q)
    (no : (∀ x ∈ j.decided, ¬ Side.payee = x.2.other) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 133 ⟨(sideWord .payee).toU256 :: xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  obtain ⟨u1, R⟩ := w.first hd
  rw [h1] at R
  replace R := round_words R
  rcases h3 : j.decided with _ | ⟨t, _ | _⟩ <;> rw [h3] at R
  · steps_mem [code 133, code 286, W, R, Option.elim, sideWord, sided_enter]
    exact refused_side.2 (no (by rw [h3]; exact fun _ h => nomatch h) _ (by only_read))
  · steps_mem [code 133, code 286, W, R, Option.elim, sideWord, sided_enter]
    exact yes _ h3 _ _ (by only_read)
  · steps_mem [code 133, code 286, W, R, Option.elim, sideWord, sided_enter]
    exact refused_side.2 (no (by rw [h3]; rintro _ ⟨⟩; exact Side.noConfusion) _ (by only_read))

/-- **There is no appeal** yet. -/
theorem fresh_stage (w : Desk m f C P v O c) (hd : c.deal = some d) (hf : f < 2 ^ 64)
    (yes : d.appeal = none → ∀ M, Looked m M → Enter prog ctx 135 ⟨xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, M⟩ Q)
    (no : ¬ d.appeal = none → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 134 ⟨e0 :: xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret
      :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  obtain ⟨u, R⟩ := w.appeal hd
  have e : ((m.wordAt (O + 896)).eqCheck 0).eqCheck 0 = StepVMRoot.yes (¬ d.appeal = none) := by
    rw [show m.wordAt (O + 896) = _ from R 0 (by rw [roundWords_length]; omega)]
    cases d.appeal with
    | none => exact (by decide +kernel : ((Nat.toU256 0).eqCheck 0).eqCheck 0 = Nat.toU256 0)
    | some r => exact (by decide +kernel : ((Nat.toU256 1).eqCheck 0).eqCheck 0 = Nat.toU256 1)
  steps_mem [code 134, W, e]
  exact appeal_holds _ (by decide) (fun h => yes h _ (.extend (.extend .refl))) fun h => no h _ (.extend (.extend .refl))

/-- **`_appeal`** is the law. -/
theorem appeal_enter {deal : DealId} {bond : Amount} {r : ResourceId} (w : Desk m f C P v O c) (hv : v = c.values)
    (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (b1 : bond < 2 ^ 256)
    (hx : BytesIn ctx D xs) (he : xs = Codec.dealAction.encodeFields (.appeal deal r bond)) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.appeal deal r bond))) :
    Enter prog ctx 307 ⟨C.toU256 :: (O + 128).toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  obtain ⟨n1, n2⟩ := appeal_fields he b1
  steps_mem [code 307]
  refine sideOf_enter w hd (by omega) fun M w => ?_
  have W := w.dealWords hd
  cases h1 : d.sideOf signer with
  | none =>
    steps_mem [code 133, code 134, code 135, code 136, code 137, code 138, code 52, Option.elim, sided_enter]
    exact hQ.no (by simp only [dealLaw, hd, h1, Option.bind_eq_bind, Option.bind_some, Option.bind_none]) (hv ▸ w.table) (by omega)
  | some side =>
    obtain ⟨u1, R1⟩ := w.first hd
    obtain ⟨u2, R2⟩ := w.appeal hd
    cases h2 : d.first with
    | none =>
      rw [h2] at R1
      have R0 : M.wordAt (O + 704) = Nat.toU256 0 := R1 0 (by rw [roundWords_length]; omega)
      have no : Q (.returned ⟨Nat.toU256 0 :: s, (M.extend (O + 128 + 480) 32).extend (O + 704) 32⟩) :=
        hQ.no (by simp only [dealLaw, hd, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.bind_none]) (hv ▸ w.extend.extend.table) (by omega)
      cases side with
      | payer =>
        steps_mem [code 133, code 134, code 135, code 136, code 137, code 138, code 52, W, R0, Option.elim, sideWord, sided_enter]
        exact no
      | payee =>
        steps_mem [code 133, code 134, code 135, code 136, code 137, code 138, code 52, W, R0, Option.elim, sideWord, sided_enter]
        exact no
    | some j =>
      rw [h2] at R1
      have R := round_words R1
      have out {M'} (T : Table M' f C P v) (h : ∀ x ∈ j.decided, ¬ side = x.2.other) : Q (.returned ⟨Nat.toU256 0 :: s, M'⟩) :=
        hQ.no (by
          cases h3 : j.decided with
          | none => simp only [dealLaw, hd, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
          | some x =>
            simp only [dealLaw, hd, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, guard, h x h3, false_and, ite_false]
            rfl) (hv ▸ T) (by omega)
      have rest (t) (h3 : j.decided = some (t, side.other)) (a) (M') (l : Looked ((M.extend (O + 128 + 480) 32).extend (O + 704) 32) M') : Enter prog ctx 134
          ⟨a :: xs.length.toU256 :: D :: Nat.toU256 0 :: C.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (O + 128).toU256 :: ret :: s, M'⟩ Q := by
        have eq : dealLaw now signer c (.appeal deal r bond) = if d.appeal = none ∧ d.result now = none ∧ r = d.terms.resource ∧ bond = d.bond then
            some { c with deal := some { d with appeal := some (.begin now, signer) } } else none := by
          have e : side = side.other.other := by cases side <;> rfl
          simp only [dealLaw, hd, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, guard, true_and, ← e]
          exact guard_some
        rw [eq] at hQ
        have no {M : Memory} {f'} (T : Desk M f' C P v O c) (h : f' ≤ f + 96) (hh : ¬ (d.appeal = none ∧ d.result now = none ∧ r = d.terms.resource ∧ bond = d.bond)) :
            Q (.returned ⟨Nat.toU256 0 :: s, M⟩) := hQ.no (ite_eq_right hh) (hv ▸ T.table) (by omega)
        replace w := l.desk w.extend.extend
        refine fresh_stage w hd (by omega) (fun a1 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.1
        replace w := l.desk w
        refine appeal_result w hd bd (by omega) (fun a2 M w => ?_) fun h M w => no w (by omega) fun e => h e.2.1
        refine appeal_resource w hd hx n1 (by omega) (fun a3 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.1
        replace w := l.desk w
        refine bond_stage w hd bd hx n2 (by omega) (fun a4 M l a b => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.2
        exact appealed_enter (l.desk w) hv hd bd (by omega) fun M f' P' T l => hQ.yes (ite_eq_left ⟨a1, a2, a3, a4⟩) T rfl (by omega)
      have out {M'} (l : Looked ((M.extend (O + 128 + 480) 32).extend (O + 704) 32) M') (h) := out (l.desk w.extend.extend).table h
      cases side with
      | payer =>
        steps_mem [W, R, Option.elim_some, sideWord, sided_enter]
        exact payer_side w.extend.extend hd h2 (by omega) rest fun h M l => out l h
      | payee =>
        steps_mem [W, R, Option.elim_some, sideWord, sided_enter]
        exact payee_side w.extend.extend hd h2 (by omega) rest fun h M l => out l h

end Knomosis.StepLaws
