-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealWords
import Knomosis.StepLaws.Fields

/-!
Knomosis.StepLaws.DealReads: how `DealSteps` reads an option, a round and the
terms of a deal (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.Deals
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {d ret : U256} {xs : List UInt8} {o p : Nat}

/-- **An amount that a deal may hold**, or no answer. -/
theorem readCapped_enter (h : BytesIn ctx d xs) (ho : o ≤ xs.length) (no : (¬ ∃ n, Small xs o n) → ∀ z, Q (.reverted z))
    (yes : ∀ n, Small xs o n → Q (.returned ⟨(o + 33).toU256 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 234 ⟨d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q := by
  steps [code 234]
  refine readAmount_enter h ho (fun hc => ?_) fun n hn => ?_
  · steps []
    exact no fun ⟨n, hn⟩ => hc ⟨n, hn.1⟩
  have hlow := hn.1
  have hw : (Nat.toU256 0xffffffffffffffffffffffffffff) = Nat.toU256 (2 ^ 112 - 1) := by decide +kernel
  steps [hw]
  exact check (gt_zero (by omega) (by omega)) (fun hc => no (fun ⟨n', hn'⟩ => hc (by have := hn.inj hn'.1; have := hn'.2; omega)) _)
    fun h1 => yes n ⟨hn, by omega⟩

/-- The loop over the bytes of an option's head. -/
theorem gather319 {w c : U256} (k : Nat) : ∀ i, i + k = 8 → (Enter prog ctx 319 ⟨w :: gather w i :: i.toU256 :: c :: s, m⟩ Q ↔
    Enter prog ctx 319 ⟨w :: gather w 8 :: Nat.toU256 8 :: c :: s, m⟩ Q) := by
  induction k with
  | zero =>
    intro i hi
    have h8 : i = 8 := by omega
    subst h8
    exact Iff.rfl
  | succ k ih =>
    intro i hi
    rw [← ih (i + 1) (by omega), gather, code 319]
    generalize gather w i = g
    have hlt : ¬ i.toU256.ltCheck (Nat.toU256 8) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
      rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
    steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)]

/-- **The head of an option**, or no answer. -/
theorem readPresent_enter (h : BytesIn ctx d xs) (ho : o ≤ xs.length) (no : (¬ ∃ n ≤ 1, Tagged xs o 4 8 n) → ∀ z, Q (.reverted z))
    (yes_ : ∀ b : Bool, Tagged xs o 4 8 (flagWord b) → Q (.returned ⟨(o + 9).toU256 :: yes (b = true) :: s, m⟩)) :
    Enter prog ctx 235 ⟨d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_3df3_c235 q Q ↔ Enter prog ctx 319 q Q := (code 319).symm
  have hs := h.short
  have hh := h.high
  have ht := (tagged_iff (o := o) (t := 4) (k := 8) h (by omega)).1.mt
  have ht' := (tagged_iff (o := o) (t := 4) (k := 8) h (by omega)).2
  obtain ⟨p1, p2, p3⟩ := place h (o := o) (by omega)
  have p4 : (d + o.toU256 + Nat.toU256 1).toNat = d.toNat + o + 1 := by
    rw [U256.toNat_add, p1, toNat_word (by omega), Nat.lowBits_eq]; omega
  have no' (hc : ¬ ∃ n, Tagged xs o 4 8 n) := no fun ⟨n, _, hn⟩ => hc ⟨n, hn⟩
  steps [code 235, code 220, ↓at_loop, Nat.toU256_add_toU256, p1, p2, p3, p4]
  refine check (inside_check (by omega) (by omega)) (fun hc => no' (ht (by omega)) _) fun h1 => ?_
  rw [ite_eq_left ((inside_check (by omega) (by omega)).2 h1), tag_word h h1]
  refine check (tag_sub (t := 4)) (fun hc => no' (ht (fun hx => hc hx.2)) _) fun h2 => ?_
  rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega)), ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
  refine check (gt_zero (by omega) (by omega)) (fun hc => no' (ht (by omega)) _) fun h3 => ?_
  obtain ⟨n, hn⟩ := ht' ⟨by omega, h2⟩
  have hlast : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  refine (gather319 8 0 rfl).2 ?_
  have hg := hn.gather h (by omega)
  have hlow := hn.1
  simp only [Nat.reduceMul] at hlow
  rw [show wordOf ctx (d.toNat + o + 1) = _ from rfl] at hg
  steps [code 319, hlast, ↓reduceIte, hg, low64 hlow]
  refine check (gt_zero (b := 1) (by omega) (by omega)) (fun hc => no (fun ⟨n', h', hn'⟩ => hc (hn.inj hn' ▸ h')) _) fun h4 => ?_
  have h5 : n = 0 ∨ n = 1 := by omega
  rcases h5 with rfl | rfl
  · exact Eq.mp (by congr 5) (yes_ false hn)
  · exact Eq.mp (by congr 5) (yes_ true hn)

/-! ### A round -/

/-- An option's bytes: whether there is something, and it. -/
theorem present_iff {α : Type} [Encodable α] {x : Option α} :
    Tagged xs o 4 8 (flagWord x.isSome) ∧ (∀ y, x = some y → Has xs (o + 9) (Encodable.encode y)) ↔ Has xs o (Encodable.encode x) := by
  cases x with
  | none => exact ⟨fun h => h.1.2, fun h => ⟨⟨by simp [flagWord], h⟩, fun _ hy => nomatch hy⟩⟩
  | some y =>
    refine (Iff.trans ?_ has_both.symm : _ ↔ Has xs o (cborHeadEncode _ 1 ++ Encodable.encode y))
    rw [cborHeadEncode_length]
    exact ⟨fun h => ⟨h.1.2, h.2 y rfl⟩, fun h => ⟨⟨by simp [flagWord], h.1⟩, fun _ hy => Option.some.inj hy ▸ h.2⟩⟩

/-- A side, as its bytes count it. -/
theorem side_iff {c : Side} : Tagged xs o 0 8 (sideWord c - 1) ↔ Has xs o (Encodable.encode c) := by
  cases c <;> exact ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

/-- The length of a side. -/
theorem side_length (c : Side) : (Encodable.encode c).length = 9 := cborHeadEncode_length _ _

/-- A round's fields in their places. -/
theorem jury_place {r : JuryRound} : Tagged xs o 0 8 r.start.toNat ∧ Tagged xs (o + 9) 0 8 r.places.toNat ∧ Tagged xs (o + 18) 0 8 r.forPayer.toNat ∧
    Tagged xs (o + 27) 0 8 r.forPayee.toNat ∧ Has xs (o + 36) (Encodable.encode r.decided) ↔ Has xs o (Encodable.encode r) := by
  have e : Encodable.encode r = Encodable.encode r.start ++ (Encodable.encode r.places ++ (Encodable.encode r.forPayer ++
    (Encodable.encode r.forPayee ++ Encodable.encode r.decided))) := rfl
  rw [e]
  simp only [number_iff, has_both, number_length, Nat.add_assoc, Nat.reduceAdd]

/-- When and how a round was decided, in their places. -/
theorem decided_place {x : UInt64 × Side} : Tagged xs o 0 8 x.1.toNat ∧ Tagged xs (o + 9) 0 8 (sideWord x.2 - 1) ↔ Has xs o (Encodable.encode x) := by
  rw [number_iff, side_iff, show Encodable.encode x = Encodable.encode x.1 ++ Encodable.encode x.2 from rfl, has_both, number_length]

/-- **A round, or that there is none**, and no answer to other bytes. -/
theorem readJury_enter (h : BytesIn ctx d xs) (ho : o ≤ xs.length) (hp : p + 224 < 2 ^ 64) (h0 : Row m p (roundWords 0 none))
    (no : (¬ ∃ r : Option JuryRound, Has xs o (Encodable.encode r)) → ∀ z, Q (.reverted z))
    (yes_ : ∀ (r : Option JuryRound) m', Has xs o (Encodable.encode r) → Row m' p (roundWords 0 r) →
      (∀ a n, a + n ≤ p ∨ p + 224 ≤ a → Same m m' a n) → Q (.returned ⟨(o + (Encodable.encode r).length).toU256 :: s, m'⟩)) :
    Enter prog ctx 239 ⟨p.toU256 :: d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q := by
  steps [code 239]
  refine readPresent_enter h ho (fun hc => ?_) fun b hb => ?_
  · steps []
    exact no fun ⟨r, hr⟩ => hc ⟨_, by cases r <;> simp [flagWord], (present_iff.2 hr).1⟩
  have l0 := hb.le
  cases b with
  | false =>
    have e : (yes (false = true)).eqCheck 0 = Nat.toU256 1 := by decide +kernel
    have e' : (Nat.toU256 1).eqCheck 0 = Nat.toU256 0 := by decide +kernel
    steps_mem [code 181, e, e']
    exact yes_ none _ (present_iff.1 ⟨hb, fun _ hy => nomatch hy⟩) ((h0.set 0 rfl).to rfl) fun a n _ => by same_mem
  | true =>
  have e : (yes True).eqCheck 0 = Nat.toU256 0 := by decide +kernel
  have e' : (Nat.toU256 0).eqCheck 0 = Nat.toU256 1 := by decide +kernel
  have bad (hc : ¬ ∃ r : JuryRound, Has xs (o + 9) (Encodable.encode r)) := no fun ⟨r, hr⟩ => by
    have hr' := present_iff.2 hr
    cases r with
    | none => exact absurd (hr'.1.inj hb) (by decide)
    | some r => exact hc ⟨r, hr'.2 r rfl⟩
  steps_mem [e, e']
  refine readUint_enter h (by omega) (fun hc => ?_) fun n hn => ?_
  · steps []
    exact bad fun ⟨r, hr⟩ => hc ⟨_, (jury_place.2 hr).1⟩
  obtain ⟨start, rfl⟩ := uint64_of hn.1
  have l1 := hn.le
  steps_mem [low64' hn.1]
  refine readUint_enter h (by omega) (fun hc => ?_) fun n hq => ?_
  · steps []
    exact bad fun ⟨r, hr⟩ => hc ⟨_, (jury_place.2 hr).2.1⟩
  obtain ⟨places, rfl⟩ := uint64_of hq.1
  have l2 := hq.le
  steps_mem [low64' hq.1]
  refine readUint_enter h (by omega) (fun hc => ?_) fun n hf => ?_
  · steps []
    exact bad fun ⟨r, hr⟩ => hc ⟨_, (jury_place.2 hr).2.2.1⟩
  obtain ⟨forPayer, rfl⟩ := uint64_of hf.1
  have l3 := hf.le
  steps_mem [low64' hf.1]
  refine readUint_enter h (by omega) (fun hc => ?_) fun n hg => ?_
  · steps []
    exact bad fun ⟨r, hr⟩ => hc ⟨_, (jury_place.2 hr).2.2.2.1⟩
  obtain ⟨forPayee, rfl⟩ := uint64_of hg.1
  have l4 := hg.le
  steps_mem [low64' hg.1]
  refine readPresent_enter h (by omega) (fun hc => ?_) fun b hd => ?_
  · steps []
    exact bad fun ⟨r, hr⟩ => hc ⟨_, by cases r.decided <;> simp [flagWord], (present_iff.2 (jury_place.2 hr).2.2.2.2).1⟩
  have l5 := hd.le
  have len : (cborHeadEncode cbeTagArray 1).length = 9 := cborHeadEncode_length _ _
  cases b with
  | false =>
    have e0 : (yes (false = true)) = 0 := by decide +kernel
    steps_mem [code 179, e0]
    refine Eq.mp ?_ (yes_ (some ⟨start, places, forPayer, forPayee, none⟩) _ (present_iff.1 ⟨hb, fun _ hy => Option.some.inj hy ▸
      jury_place.1 ⟨hn, hq, hf, hg, present_iff.1 ⟨hd, fun _ hy => nomatch hy⟩⟩⟩)
      ((((((h0.set 0 rfl).set 1 rfl).set 2 rfl).set 3 rfl).set 4 rfl).to rfl) fun a n _ => by same_mem)
    congr 5
  | true =>
    have e0 : (yes True) = Nat.toU256 1 := rfl
    have bad' (hc : ¬ ∃ x : UInt64 × Side, Has xs (o + 9 + 9 + 9 + 9 + 9 + 9) (Encodable.encode x)) := bad fun ⟨r, hr⟩ => by
      have hr' := present_iff.2 (jury_place.2 hr).2.2.2.2
      cases hx : r.decided with
      | none => rw [hx] at hr'; exact absurd (hr'.1.inj hd) (by decide)
      | some x => exact hc ⟨x, hr'.2 x hx⟩
    steps_mem [e0]
    refine readUint_enter h (by omega) (fun hc => ?_) fun n hi => ?_
    · steps []
      exact bad' fun ⟨r, hr⟩ => hc ⟨_, (decided_place.2 hr).1⟩
    obtain ⟨at_, rfl⟩ := uint64_of hi.1
    have l6 := hi.le
    steps_mem [low64' hi.1]
    refine readUint_enter h (by omega) (fun hc => ?_) fun n hj => ?_
    · steps []
      exact bad' fun ⟨r, hr⟩ => hc ⟨_, (decided_place.2 hr).2⟩
    have hj1 := hj.1
    steps_mem [low64' hj.1]
    have last (c : Side) (hc : Tagged xs (o + 9 + 9 + 9 + 9 + 9 + 9 + 9) 0 8 (sideWord c - 1)) :=
      yes_ (some ⟨start, places, forPayer, forPayee, some (at_, c)⟩) _ (present_iff.1 ⟨hb, fun _ hy => Option.some.inj hy ▸
        jury_place.1 ⟨hn, hq, hf, hg, present_iff.1 ⟨hd, fun _ hy => Option.some.inj hy ▸ decided_place.1 ⟨hi, hc⟩⟩⟩⟩)
        ((((((((h0.set 0 rfl).set 1 rfl).set 2 rfl).set 3 rfl).set 4 rfl).set 5 rfl).set 6 (v := sideWord c) rfl).to rfl)
        fun a n _ => by same_mem
    refine check (gt_zero (by omega) (by omega)) (fun hc => bad' (fun ⟨r, hr⟩ => hc ?_) _) fun h1 => ?_
    · rw [hj.inj (decided_place.2 hr).2]; cases r.2 <;> decide
    refine by_cases (p := n = 1) (fun e => ?_) fun e => ?_
    · subst e
      have e1 : Nat.toU256 1 - Nat.toU256 1 = 0 := by decide +kernel
      rw [ite_eq_left e1]
      steps_mem [code 253, code 180, code 179]
      exact Eq.mp (by congr 5) (last .payee hj)
    · obtain rfl : n = 0 := by omega
      have e1 : ¬ Nat.toU256 1 - Nat.toU256 0 = 0 := by decide +kernel
      rw [ite_eq_right e1]
      steps_mem [code 253, code 180, code 179]
      exact Eq.mp (by congr 5) (last .payer hj)

/-! ### The terms of a deal -/

/-- The words of a deal once its terms are read. -/
def termWords (q₁ q₂ : Nat) (t : DealTerms) : List Nat :=
  [t.resource.toNat, t.payer.toNat, t.agent.toNat, t.payee.toNat, t.pool.toNat, t.amount, t.fallback, t.last.toNat, t.minPay, 0, 0, 0, 0,
    q₁, q₂, 0]

/-- Reads the next number of the terms. -/
local macro "number" h:ident bad:ident u:ident g:ident l:ident : tactic => `(tactic| (
  refine readUint_enter $h (by omega) (fun hc => ?_) fun n hn => ?_
  · steps []
    exact $bad fun ⟨t, h⟩ => by casesm* _ ∧ _; exact hc ⟨_, by assumption⟩
  obtain ⟨$u, hu⟩ := uint64_of hn.1
  subst hu
  have $l := hn.le
  have $g := hn
  steps_mem [low64' hn.1]
  clear hn))

/-- Reads the next amount of the terms. -/
local macro "capped" h:ident bad:ident u:ident g:ident l:ident : tactic => `(tactic| (
  refine readCapped_enter $h (by omega) (fun hc => ?_) fun $u $g => ?_
  · steps []
    exact $bad fun ⟨t, h⟩ => by casesm* _ ∧ _; exact hc ⟨_, by assumption⟩
  have $l := ($g).1.le
  steps_mem []))

set_option maxRecDepth 4000 in
/-- **The terms at the start of a deal**, or no answer. -/
theorem readTerms_enter {q₁ q₂ : Nat} (h : BytesIn ctx d xs) (hp : p + 512 < 2 ^ 64) (h0 : Row m p (dealWords q₁ q₂ none))
    (no : (¬ ∃ t : DealTerms, DealTerms.fieldsBounded t ∧ Has xs 0 (Encodable.encode t)) → ∀ z, Q (.reverted z))
    (yes_ : ∀ (t : DealTerms) m', DealTerms.fieldsBounded t → Has xs 0 (Encodable.encode t) → 194 ≤ xs.length → Row m' p (termWords q₁ q₂ t) →
      (∀ a n, a + n ≤ p ∨ p + 512 ≤ a → Same m m' a n) → Q (.returned ⟨Nat.toU256 194 :: s, m'⟩)) :
    Enter prog ctx 238 ⟨p.toU256 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have hs := h.short
  have hh := h.high
  have bad (hc : ¬ ∃ t : DealTerms, t.text.size = 32 ∧ Tagged xs 0 2 8 32 ∧ 0 + 9 + 32 ≤ xs.length ∧ Tagged xs 41 0 8 t.resource.toNat ∧
      Tagged xs 50 0 8 t.payer.toNat ∧ Tagged xs 59 0 8 t.agent.toNat ∧ Tagged xs 68 0 8 t.payee.toNat ∧ Tagged xs 77 0 8 t.pool.toNat ∧
      Small xs 86 t.amount ∧ Small xs 119 t.fallback ∧ Tagged xs 152 0 8 t.last.toNat ∧ Small xs 161 t.minPay) := no fun ⟨t, h1, h2⟩ => by
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := (terms_place h1.1).2 h2
    obtain ⟨g10, g11⟩ := head_of (ys := t.text.data.toList) (by decide) h1.1 (by
      have : Encodable.encode t.text = head 32 ++ t.text.data.toList := by
        show cborHeadEncode _ t.text.size ++ _ = _; rw [h1.1]; rfl
      rwa [this] at g0)
    exact hc ⟨t, h1.1, g10, g11, g1, g2, g3, g4, g5, small_iff.2 ⟨h1.2.1, g6⟩, small_iff.2 ⟨h1.2.2.1, g7⟩, g8, small_iff.2 ⟨h1.2.2.2, g9⟩⟩
  steps [code 238]
  refine readHead_enter h (Nat.zero_le _) (fun hc => ?_) fun n hn => ?_
  · steps []
    exact bad fun ⟨t, h⟩ => hc ⟨_, h.2.1⟩
  have hlow := hn.1
  have hle := hn.le
  steps_mem [low64 hlow, low64' hlow, sum_enter]
  refine check (gt_zero (by omega) (by omega)) (fun hc => bad (fun ⟨t, h⟩ => hc (hn.inj h.2.1 ▸ h.2.2.1)) _) fun h1 => ?_
  refine check (sub_zero (b := 32) (by omega) (by omega)) (fun hc => bad (fun ⟨t, h⟩ => hc (hn.inj h.2.1)) _) fun h2 => ?_
  subst h2
  obtain ⟨h3, h4⟩ := head_field (by decide) hn ⟨rfl, h1⟩
  rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
  number h bad resource g1 l1
  number h bad payer g2 l2
  number h bad agent g3 l3
  number h bad payee g4 l4
  number h bad pool g5 l5
  capped h bad amount g6 l6
  capped h bad fallback g7 l7
  number h bad last g8 l8
  capped h bad minPay g9 l9
  have fits : DealTerms.fieldsBounded ⟨⟨((xs.drop 9).take 32).toArray⟩, resource, payer, agent, payee, pool, amount, fallback, last, minPay⟩ :=
    ⟨h3, g6.2, g7.2, g9.2⟩
  refine yes_ _ _ fits ((terms_place fits.1).1 ⟨?_, g1, g2, g3, g4, g5, g6.1.2, g7.1.2, g8, g9.1.2⟩) (by omega)
    (((((((((h0.set 0 rfl).set 1 rfl).set 2 rfl).set 3 rfl).set 4 rfl).set 5 rfl).set 6 rfl).set 7 rfl).set 8 (Nat.add_comm ..) |>.to rfl)
    fun a n _ => by same_mem
  show Has xs 0 (cborHeadEncode _ (ByteArray.size ⟨((xs.drop 9).take 32).toArray⟩) ++ ((xs.drop 9).take 32).toArray.toList)
  rw [show ByteArray.size ⟨((xs.drop 9).take 32).toArray⟩ = 32 from h3]
  exact h4

end Knomosis.StepLaws
