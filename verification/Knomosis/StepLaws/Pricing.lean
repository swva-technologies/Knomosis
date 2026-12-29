-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Order

/-! # An order's price -/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open LegalKernel.Swaps LegalKernel.FaultProof.StepVMCoherence

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f p r : Nat} {xs : Bytes}

/-- The stack once an order is priced. -/
def priced (paid a p C r orders : Nat) (ret : U256) (s : List U256) : List U256 :=
  paid.toU256 :: a.toU256 :: p.toU256 :: (C + 128).toU256 :: C.toU256 :: r.toU256 :: orders.toU256 :: Nat.toU256 0 :: ret :: s

/-- The stack once an order's round is known to be small. -/
def parked (l paid a p C r orders : Nat) (ret : U256) (s : List U256) : List U256 :=
  l.toU256 :: Nat.toU256 420 :: priced paid a p C r orders ret s

set_option maxRecDepth 4000 in
/-- **The sizes** of a round and an order. -/
theorem sizes_enter {number source paid least C a orders x y tx ty u ox oy : Nat} (hx : BytesIn ctx (Nat.toU256 420) xs)
    (F : OrderFields xs number source paid least) (hpd : paid < 2 ^ 256) (hq : Four m p u r ox oy) (hr : Four m r x y tx ty)
    (bx : x < 2 ^ 256) (by' : y < 2 ^ 256) (hp : p < 2 ^ 36) (hrf : r < 2 ^ 37)
    (no : ¬ (x < 2 ^ 112 ∧ y < 2 ^ 112 ∧ paid < 2 ^ 112) → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : x < 2 ^ 112 → y < 2 ^ 112 → paid < 2 ^ 112 → ∀ M, Like m M →
      Enter prog ctx 142 ⟨yes False :: source.toU256 :: Nat.toU256 32 :: parked xs.length paid a p C r orders ret s, M⟩ Q) :
    Enter prog ctx 140 ⟨pricing xs.length a p C source orders ret s, m⟩ Q := by
  have hw : Nat.toU256 1 <<< 112 = Nat.toU256 (2 ^ 112) := by decide +kernel
  have w16 := word_field hx F.paid hpd
  have hl := F.size
  rw [toNat_word (by omega)] at w16
  have at54 {M q} : Ends prog ctx t_39a0_c142 ⟨q, M⟩ Q ↔ Enter prog ctx 142 ⟨q, M⟩ Q := (code 142).symm
  have r32 : m.wordAt (32 + r) = y.toU256 := by rw [Nat.add_comm]; exact hr.two
  steps_mem [code 140, pricing, hl, hq.two, hr.one, r32, w16, hw, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, code 141, ↓at54, not_false_eq_true, ite_true]
  have last (c : Prop) [Decidable c] (hc : c → ¬ (x < 2 ^ 112 ∧ y < 2 ^ 112 ∧ paid < 2 ^ 112)) (hc' : ¬ c → x < 2 ^ 112 ∧ y < 2 ^ 112 ∧ paid < 2 ^ 112)
      {M : Memory} (hL : Like m M) :
      Enter prog ctx 142 ⟨yes c :: source.toU256 :: Nat.toU256 32 :: parked 80 paid a p C r orders ret s, M⟩ Q := by
    by_cases h : c
    · steps_mem [code 142, code 147, parked, priced, h, yes_eq_zero, not_true, ite_false]
      exact no (hc h) M hL
    · rw [yes_iff (iff_false_intro h), ← hl]
      exact go (hc' h).1 (hc' h).2.1 (hc' h).2.2 M hL
  split
  · next h =>
    exact last _ (fun h1 h2 => h1 h2.1) (fun h1 => absurd h h1) fun _ _ _ => rfl
  · next h =>
    split
    · next h' => exact last _ (fun h1 h2 => h1 h2.2.1) (fun h1 => absurd h' h1) fun _ _ _ => rfl
    · next h' => exact last _ (fun h1 h2 => h1 h2.2.2) (fun h1 => ⟨not_not.1 h, not_not.1 h', not_not.1 h1⟩) fun _ _ _ => rfl

set_option maxRecDepth 4000 in
/-- **The order in its round.** -/
theorem payIn_enter {l paid a C orders u ox oy : Nat} {source : LegalKernel.ResourceId} {R : Round} (hf : Free m f) (hff : f < 2 ^ 37) (hp : 128 ≤ p) (hpr : p + 128 ≤ r) (hrf : r + 128 ≤ f)
    (hq : Four m p u r ox oy) (hr : Four m r R.x R.y R.tx R.ty)
    (btx : R.tx < 2 ^ 112) (bty : R.ty < 2 ^ 112) (bp : paid < 2 ^ 112)
    (go : ∀ M, Free M f → Four M p u r ox oy → Four M r (R.payIn source paid).x (R.payIn source paid).y (R.payIn source paid).tx (R.payIn source paid).ty →
      Same m M 96 (p - 96) →
      Enter prog ctx 143 ⟨yes (source.toNat = 0) :: Nat.toU256 32 :: parked l paid a p C r orders ret s, M⟩ Q) :
    Enter prog ctx 142 ⟨yes False :: source.toNat.toU256 :: Nat.toU256 32 :: parked l paid a p C r orders ret s, m⟩ Q := by
  have := source.toNat_lt
  have at55 {M q} : Ends prog ctx t_39bd_c143 ⟨q, M⟩ Q ↔ Enter prog ctx 143 ⟨q, M⟩ Q := (code 143).symm
  steps_mem [code 142, parked, priced, yes_eq_zero, not_not, not_false_eq_true, ite_true, zero_test, yes_not, hr.three, hr.four, sum_enter, ↓at55]
  have h0 := hf.low
  have wtx : @LT.lt Nat _ R.tx _ := btx
  have wty : @LT.lt Nat _ R.ty _ := bty
  have hz : source = 0 ↔ source.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  split
  · next h =>
    rw [sum_enter (x := R.tx) (y := paid) (by omega)]
    steps_mem [↓at55]
    refine go _ ?_ ?_ ?_ ?_
    · exact ⟨by rw [wordAt_other (by omega)]; exact hf.extend.free.ptr, hf.low, hf.top, by rw [wordAt_other (by omega)]; exact hf.extend.free.zero⟩
    · exact hq.same (by unwritten)
    · rw [Round.payIn, ite_eq_left (hz.2 h)]
      exact ⟨by rw [wordAt_other (by omega)]; exact hr.one, by rw [wordAt_other (by omega)]; exact hr.two, wordAt_same rfl, by rw [wordAt_other (by omega)]; exact hr.four⟩
    · unwritten
  · next h =>
    rw [sum_enter (x := R.ty) (y := paid) (by omega)]
    steps_mem [↓at55]
    refine go _ ?_ ?_ ?_ ?_
    · exact ⟨by rw [wordAt_other (by omega)]; exact hf.extend.free.ptr, hf.low, hf.top, by rw [wordAt_other (by omega)]; exact hf.extend.free.zero⟩
    · exact hq.same (by unwritten)
    · rw [Round.payIn, ite_eq_right (mt hz.1 h)]
      exact ⟨by rw [wordAt_other (by omega)]; exact hr.one, by rw [wordAt_other (by omega)]; exact hr.two, by rw [wordAt_other (by omega)]; exact hr.three, wordAt_same rfl⟩
    · unwritten

set_option maxRecDepth 4000 in
/-- **The least that the order accepts**, against the least `w` that it can be paid. -/
theorem floor_enter {number source paid least a C orders w : Nat} (hx : BytesIn ctx (Nat.toU256 420) xs)
    (F : OrderFields xs number source paid least) (hls : least < 2 ^ 256) (hw : w < 2 ^ 256) (h1 : Like m m')
    (no : ¬ max 1 least ≤ w → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : max 1 least ≤ w → ∀ M g1 g2 g3 g4, Like m M → Enter prog ctx 145 ⟨g1 :: g2 :: g3 :: g4 :: yes False :: priced paid a p C r orders ret s, M⟩ Q) :
    Enter prog ctx 144 ⟨Nat.toU256 32 :: w.toU256 :: parked xs.length paid a p C r orders ret s, m'⟩ Q := by
  have hl := F.size
  have at57 {M q} : Ends prog ctx t_3a08_c145 ⟨q, M⟩ Q ↔ Enter prog ctx 145 ⟨q, M⟩ Q := (code 145).symm
  have w48 := word_field hx F.least hls
  rw [toNat_word (by omega)] at w48
  steps_mem [code 144, parked, priced, hl, zero_test, w48, yes_not, yes_eq_zero, yes_gt, not_not, ↓at57]
  split
  · next h =>
    rw [yes_iff (iff_true_intro h)]
    steps_mem [code 145, yes_eq_zero, not_true, ite_false]
    exact no (by omega) m' h1
  · next h =>
    rw [ite_eq_left not_false]
    by_cases h' : w < least
    · rw [yes_iff (iff_true_intro h')]
      steps_mem [code 145, yes_eq_zero, not_true, ite_false]
      exact no (by omega) m' h1
    · rw [yes_iff (iff_false_intro h')]
      exact go (by omega) m' _ _ _ _ h1

set_option maxRecDepth 4000 in
/-- **The band, and the least that the order can be paid.** -/
theorem banded_enter {number paid least a C orders : Nat} {source : LegalKernel.ResourceId} {R : Round} (hx : BytesIn ctx (Nat.toU256 420) xs)
    (F : OrderFields xs number source.toNat paid least) (hls : least < 2 ^ 256) (hrf : r < 2 ^ 38) (hr : Four m r R.x R.y R.tx R.ty)
    (bx : R.x < 2 ^ 112) (by' : R.y < 2 ^ 112) (btx : R.tx < 2 ^ 113) (bty : R.ty < 2 ^ 113) (bp : paid < 2 ^ 112)
    (no : ¬ (R.sound ∧ max 1 least ≤ R.least source paid) → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : R.sound → max 1 least ≤ R.least source paid → ∀ M g1 g2 g3 g4, Like m M →
      Enter prog ctx 145 ⟨g1 :: g2 :: g3 :: g4 :: yes False :: priced paid a p C r orders ret s, M⟩ Q) :
    Enter prog ctx 143 ⟨yes (source.toNat = 0) :: Nat.toU256 32 :: parked xs.length paid a p C r orders ret s, m⟩ Q := by
  have := source.toNat_lt
  have hl := F.size
  steps_mem [code 143, parked, priced, priced]
  refine sound_enter hr (by omega) bx by' btx bty fun M1 h1 => ?_
  have r1 := hr.like h1 (by omega)
  have wx : @LT.lt Nat _ R.x _ := bx
  have wy : @LT.lt Nat _ R.y _ := by'
  have at56 {M q} : Ends prog ctx t_39fe_c144 ⟨q, M⟩ Q ↔ Enter prog ctx 144 ⟨q, M⟩ Q := (code 144).symm
  obtain ⟨a1, a2⟩ := lit_mul (c := 98) (a := R.y) (by omega) (by omega)
  obtain ⟨b1, b2⟩ := lit_mul (c := 100) (a := R.x) (by omega) (by omega)
  obtain ⟨c1, c2⟩ := lit_mul (c := 102) (a := R.y) (by omega) (by omega)
  steps_mem [yes_not, yes_eq_zero, not_not, r1.one, r1.two, a1, a2, b1, b2, c1, c2, ite_true, payment_enter, ↓at56]
  have z {a : Nat} : a.toU256 - a.toU256 = 0 := U256.sub_self _
  have hz : source = 0 ↔ source.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  split
  swap
  · next h =>
    steps_mem [code 147]
    exact no (fun e => h e.1) M1 h1
  next h =>
  split
  · next h' =>
    rw [ite_eq_left z, ite_eq_left z]
    refine floor_enter hx F hls (payment_lt (a := paid) (num := 98 * R.y) bp (by omega) |>.trans (by omega)) h1.extend.extend (fun hc M hM => no (fun e => hc ?_) M hM) fun hc M g1 g2 g3 g4 hM => go h ?_ M g1 g2 g3 g4 hM
    · have := e.2; rwa [Round.least, ite_eq_left (hz.2 h')] at this
    · rwa [Round.least, ite_eq_left (hz.2 h')]
  · next h' =>
    rw [ite_eq_left z, ite_eq_left z]
    refine floor_enter hx F hls (payment_lt (a := paid) (num := 100 * R.x) bp (by omega) |>.trans (by omega)) h1.extend.extend (fun hc M hM => no (fun e => hc ?_) M hM) fun hc M g1 g2 g3 g4 hM => go h ?_ M g1 g2 g3 g4 hM
    · have := e.2; rwa [Round.least, ite_eq_right (mt hz.1 h')] at this
    · rwa [Round.least, ite_eq_right (mt hz.1 h')]

end Knomosis.StepLaws
