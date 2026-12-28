-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Rooms
import Knomosis.StepLaws.Cells
import Knomosis.StepLaws.ActionFields
import Knomosis.StepLaws.DealRun

/-!
Knomosis.StepLaws.Asked: the fields of a room action and of a deal action are
what the contract reads them as, and it says whether the ledger can hold what
they name (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance LegalKernel.Deals
open LegalKernel.Authority (Action)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {d ret : U256} {xs : List UInt8} {p k : Nat}

/-- The kinds of a room action and of a deal action. -/
def lawKinds : List Nat := [26, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42]

set_option maxRecDepth 8000 in
/-- **`actionFields`** gives the letters of the kind. -/
theorem actionText_enter (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hk : k ∈ lawKinds)
    (hQ : ∀ m' p', Grown m m' p p' → p' ≤ p + 64 → p + 32 + (actionText k).length ≤ p' → Text m' p (actionText k) → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx 292 ⟨k.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  have lit {cs : List UInt8} {n : Nat} {w : U256} :=
    Text.lit (m := m) (p := p) (cs := cs) (n := n) (w := w) hf (by omega)
  simp only [lawKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    steps_mem [code 292, hf.ptr, hroom]
    try rw [ite_eq_left (by decide +kernel)]
    try rw [ite_eq_right (by decide +kernel)]
    refine (fun gt => hQ _ (p + 64) gt.1 (by omega) (by simp [actionText]) gt.2) (lit ?_ ?_ ?_)
    · rfl
    · decide
    · decide +kernel

/-- **`hasEffect`** says whether the kind's fields end with an effect. -/
theorem hasEffect_enter (hk : k < 256) (hQ : Q (.returned ⟨yes (k = 28 ∨ k = 31) :: s, m⟩)) :
    Enter prog ctx 293 ⟨k.toU256 :: ret :: s, m⟩ Q := by
  have e : 255 &&& k = k := by rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod k 8]; exact Nat.mod_eq_of_lt hk
  have flag {p : Prop} [Decidable p] : Nat.toU256 (if p then 1 else 0) = yes p := by unfold StepVMRoot.yes; split <;> rfl
  steps_mem [code 293, e, yes_eq, yes_not, yes_eq_zero, not_not]
  by_cases h : k = 28
  · rw [ite_eq_left h]
    rwa [flag, yes_iff (show k = 28 ↔ k = 28 ∨ k = 31 by omega)]
  · rw [ite_eq_right h]
    rwa [flag, yes_iff (show k = 31 ↔ k = 28 ∨ k = 31 by omega)]

/-- Where a room action's effect begins, and a deal's terms. -/
theorem effect_at {a : RoomAction} {e : Effect} (he : effectOf a = some e) (hx : xs = Encoding.Codec.roomAction.encodeFields a) :
    Tagged xs 18 0 8 (effectTag e) ∧ ∀ t, e = .deal t → xs.drop 27 = Encodable.encode t := by
  have go {r n : UInt64} (h : xs = Encodable.encode r ++ (Encodable.encode n ++ Encodable.encode e)) :
      Tagged xs 18 0 8 (effectTag e) ∧ ∀ t, e = .deal t → xs.drop 27 = Encodable.encode t := by
    have l : (Encodable.encode r ++ Encodable.encode n).length = 18 := by rw [List.length_append, number_length, number_length]
    rw [← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := effect_tag e
    refine ⟨⟨h1, ?_⟩, fun t ht => ?_⟩
    · have := has_skip (xs := Encodable.encode r ++ Encodable.encode n) h2
      rw [l, Nat.zero_add, ← h] at this; exact this
    · subst ht
      rw [h, show Encodable.encode (Effect.deal t) = num 3 ++ Encodable.encode t from rfl, ← List.append_assoc]
      exact List.drop_left' (by rw [List.length_append, l, num_length])
  cases a with
  | propose r n e' | enact r n e' => cases Option.some.inj he; exact go hx
  | _ => cases he

/-- The amounts of terms. -/
theorem fit_terms {t : DealTerms} (h : BytesIn ctx d xs) (hx : xs = Encodable.encode t)
    (hb : t.text.size = 32 ∧ t.amount < 2 ^ 256 ∧ t.fallback < 2 ^ 256 ∧ t.minPay < 2 ^ 256)
    (hQ : Q (.returned ⟨yes (t.amount < Swaps.sizeLimit ∧ t.fallback < Swaps.sizeLimit ∧ t.minPay < Swaps.sizeLimit) :: s, m⟩)) :
    Enter prog ctx 210 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨-, -, -, -, -, -, g6, g7, -, g9⟩ := (terms_place (xs := xs) (o := 0) hb.1).2 (by rw [hx]; exact has_self _)
  rw [Nat.zero_add] at g6 g7 g9
  exact termsFit_enter h ⟨hb.2.1, g6⟩ ⟨hb.2.2.1, g7⟩ ⟨hb.2.2.2, g9⟩ hQ

/-- **`_fits`** on a kind whose fields need not end with terms. -/
theorem fits_else (hk : k < 256) (h35 : k ≠ 35) (h37 : k ≠ 37) (h : BytesIn ctx d xs) (one : Q (.returned ⟨yes True :: s, m⟩))
    (some : k = 28 ∨ k = 31 → ∃ e, Tagged xs 18 0 8 e ∧
      (e = 3 → 27 ≤ xs.length ∧ ∀ {r s'} {Q' : Res → Prop}, Q' (.returned ⟨yes True :: s', m⟩) →
        Enter prog ctx 210 ⟨(Nat.toU256 27 + d) :: (xs.drop 27).length.toU256 :: r :: s', m⟩ Q')) :
    Enter prog ctx 209 ⟨k.toU256 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have at9 {q : St} : Ends prog ctx t_07e1_c9 q Q ↔ Enter prog ctx 9 q Q := (code 9).symm
  have hh := h.high; have hs := h.short
  have e : k &&& 255 = k := by rw [Nat.and_two_pow_sub_one_eq_mod k 8]; exact Nat.mod_eq_of_lt hk
  steps_mem [code 209, e, kind_is, yes_eq, yes_eq_zero, h35, h37, h37.symm, not_false_eq_true, ite_true, ite_false, ↓at9]
  refine hasEffect_enter hk ?_
  by_cases hE : k = 28 ∨ k = 31
  · obtain ⟨e, h1, h3⟩ := some hE
    have l := h1.1
    rw [yes_is hE]
    steps_mem [readUint18_at h h1, low64 l, yes_eq, code 9]
    have y1 : (yes True).eqCheck 0 = 0 := by decide +kernel
    have y2 : (yes False).eqCheck 0 = yes True := by decide +kernel
    have y3 : ¬ (yes True) = 0 := by decide +kernel
    by_cases h' : e = 3
    · obtain ⟨h27, g⟩ := h3 h'
      have sub : ~~~Nat.toU256 26 + xs.length.toU256 = (xs.drop 27).length.toU256 := by
        rw [U256.add_comm, sub_lit (by omega) (by omega), List.length_drop]
      steps_mem [h', y1, sub, (gt_zero (a := 27) (b := xs.length) (by omega) (by omega)).2 h27]
      rw [ite_eq_right (by decide +kernel)]
      refine g ?_
      steps_mem []
      exact one
    · steps_mem [h', y1, y2, ite_true]
      exact one
  · rw [yes_isnt hE]
    steps_mem [code 9]
    exact one

gather_of 32 312 gather312

/-- **`_fits`** on a deal action. -/
theorem fits_deal {a : DealAction} (h : BytesIn ctx d xs) (hx : xs = Codec.dealAction.encodeFields a) (ha : InWords (.deal a))
    (hQ : Q (.returned ⟨yes (Holdable (.deal a)) :: s, m⟩)) :
    Enter prog ctx 209 ⟨a.tag.toU256 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have at9 {q : St} : Ends prog ctx t_07e1_c9 q Q ↔ Enter prog ctx 9 q Q := (code 9).symm
  have hh := h.high; have hs := h.short
  cases a with
  | openPool p x y =>
    obtain ⟨-, g1, g2⟩ := openPool_fields hx ha.1 ha.2
    have hl : Nat.toU256 1 <<< 112 = (2 ^ 112).toU256 := by decide +kernel
    have e : Holdable (.deal (.openPool p x y)) ↔ x < 2 ^ 112 ∧ y < 2 ^ 112 := Iff.rfl
    have hx1 := ha.1; have hy1 := ha.2
    rw [yes_congr e] at hQ
    generalize hX : (x : Nat) = X at *
    generalize hY : (y : Nat) = Y at *
    steps_mem [code 209, DealAction.tag, low8 (show 35 < 256 by omega), kind_is]
    refine amount9_enter h g1 ?_
    steps_mem [hl, yes_gt, yes_eq_zero]
    by_cases hX : X < 2 ^ 112
    · rw [ite_eq_right (not_not.2 hX)]
      have at_loop {q : St} : Ends prog ctx t_089b_c209 q Q ↔ Enter prog ctx 312 q Q := (code 312).symm
      obtain ⟨h1, h2, h3, h4, h5⟩ := g2.seen h (Nat.le_refl _)
      replace h3 : _ = Nat.toU256 6 := h3
      simp only [Nat.reduceAdd] at h2 h4 h5
      steps_mem [↓at_loop, h1, h2, h3, six_tag]
      rw [ite_eq_left (show ¬ xs.length < 75 by have := g2.2.length (by simp); rw [List.length_cons, natToBytesLE_length] at this; omega)]
      refine (gather312 31 1 rfl).2 ?_
      steps_mem [code 312, full_turn, ↓reduceIte, h4, h5, hl, yes_gt]
      rwa [yes_iff (show Y < 2 ^ 112 ↔ X < 2 ^ 112 ∧ Y < 2 ^ 112 from ⟨fun h => ⟨hX, h⟩, fun h => h.2⟩)]
    · rw [ite_eq_left hX]
      rwa [yes_iff (show X < 2 ^ 112 ↔ X < 2 ^ 112 ∧ Y < 2 ^ 112 from ⟨fun h => absurd h hX, fun h => h.1⟩)]
  | openDeal n t =>
    have hl : xs.length = 203 := by
      rw [show xs = Encodable.encode n ++ Encodable.encode t from hx, List.length_append, terms_length ha.1, number_length]
    have hd : xs.drop 9 = Encodable.encode t := by
      rw [show xs = Encodable.encode n ++ Encodable.encode t from hx]; exact List.drop_left' (number_length _)
    have h9 := h.from (d' := Nat.toU256 9 + d) (b := 9) (by rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega) (by omega)
    have sub : ~~~Nat.toU256 8 + xs.length.toU256 = (xs.drop 9).length.toU256 := by
      rw [U256.add_comm, sub_lit (by omega) (by omega), List.length_drop]
    steps_mem [code 209, DealAction.tag, low8 (show 37 < 256 by omega), kind_is, sub]
    rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
    refine fit_terms h9 hd ha ?_
    steps_mem []
    exact hQ
  | setPlace | accept | offer | ballot | appeal | close =>
    replace hQ : Q (.returned ⟨yes True :: s, m⟩) := hQ
    exact fits_else (by simp [DealAction.tag]) (by simp [DealAction.tag]) (by simp [DealAction.tag]) h hQ (fun h => absurd h (by simp [DealAction.tag]))

/-- **`_fits`** on a room action. -/
theorem fits_room {a : RoomAction} (h : BytesIn ctx d xs) (hx : xs = Encoding.Codec.roomAction.encodeFields a) (ha : Encoding.RoomAction.fieldsBounded a)
    (hQ : Q (.returned ⟨yes True :: s, m⟩)) :
    Enter prog ctx 209 ⟨a.tag.toU256 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have hk : a.tag < 32 := by cases a <;> simp [RoomAction.tag]
  refine fits_else (by omega) (by omega) (by omega) h hQ fun he => ?_
  have hh := h.high; have hs := h.short
  obtain ⟨e, he, hb⟩ : ∃ e, effectOf a = some e ∧ Encoding.Effect.fieldsBounded e := by
    cases a <;> first | exact ⟨_, rfl, ha⟩ | exact absurd he (by simp [RoomAction.tag])
  obtain ⟨h1, h2⟩ := effect_at he hx
  refine ⟨_, h1, fun h3 => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, e = .deal t := by cases e <;> first | exact ⟨_, rfl⟩ | exact absurd h3 (by simp [effectTag])
  have hd := h2 t rfl
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have hl := congrArg List.length hd
  rw [terms_length b1, List.length_drop] at hl
  have hz : Swaps.sizeLimit < 2 ^ 256 := by decide
  refine ⟨by omega, fun {r s' Q'} hQ => fit_terms (h.from (by rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega) (by omega)) hd
    ⟨b1, b2.trans hz, b3.trans hz, b4.trans hz⟩ ?_⟩
  rwa [yes_iff (iff_true_intro ⟨b2, b3, b4⟩)]

end Knomosis.StepLaws
