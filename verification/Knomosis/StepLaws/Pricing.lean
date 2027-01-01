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

variable {e0 : U256}

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f p r : Nat} {xs : Bytes}

/-- The stack once an order is priced. -/
def priced (paid a p C r orders : Nat) (ret : U256) (s : List U256) : List U256 :=
  paid.toU256 :: a.toU256 :: (C + 128).toU256 :: C.toU256 :: p.toU256 :: r.toU256 :: orders.toU256 :: ret :: s

/-- The stack once an order's round is known to be small. -/
def parked (w paid a p C r orders : Nat) (ret : U256) (s : List U256) : List U256 :=
  w.toU256 :: priced paid a p C r orders ret s

set_option maxRecDepth 4000 in
/-- **The sizes** of a round and an order. -/
theorem sizes_enter {source paid w C a orders x y tx ty u ox oy : Nat} (hw : w < 2 ^ 63) (w16 : m.wordAt (w + 96) = paid.toU256) (hpd : paid < 2 ^ 256) (hq : Four m p u r ox oy) (hr : Four m r x y tx ty)
    (bx : x < 2 ^ 256) (by' : y < 2 ^ 256) (hp : p < 2 ^ 36) (hrf : r < 2 ^ 37)
    (no : ¬ (x < 2 ^ 112 ∧ y < 2 ^ 112 ∧ paid < 2 ^ 112) → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : x < 2 ^ 112 → y < 2 ^ 112 → paid < 2 ^ 112 → ∀ M, Like m M →
      Enter prog ctx 41 ⟨yes False :: source.toU256 :: parked w paid a p C r orders ret s, M⟩ Q) :
    Enter prog ctx 39 ⟨pricing w a p C source orders ret s, m⟩ Q := by
  have hw' : Nat.toU256 1 <<< 112 = Nat.toU256 (2 ^ 112) := by decide +kernel
  have at54 {M q} : Ends prog ctx t_1819_c41 ⟨q, M⟩ Q ↔ Enter prog ctx 41 ⟨q, M⟩ Q := (code 41).symm
  have r32 : m.wordAt (32 + r) = y.toU256 := by rw [Nat.add_comm]; exact hr.two
  steps_mem [code 39, pricing, hq.two, hr.one, r32, hr.two, w16, hw', yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, code 40, ↓at54, not_false_eq_true, ite_true]
  have last (c : Prop) [Decidable c] (hc : c → ¬ (x < 2 ^ 112 ∧ y < 2 ^ 112 ∧ paid < 2 ^ 112)) (hc' : ¬ c → x < 2 ^ 112 ∧ y < 2 ^ 112 ∧ paid < 2 ^ 112)
      {M : Memory} (hL : Like m M) :
      Enter prog ctx 41 ⟨yes c :: source.toU256 :: parked w paid a p C r orders ret s, M⟩ Q := by
    by_cases h : c
    · steps_mem [code 41, code 45, parked, priced, yes_is h]
      exact no (hc h) M hL
    · rw [yes_iff (iff_false_intro h)]
      exact go (hc' h).1 (hc' h).2.1 (hc' h).2.2 M hL
  have kept {a b c d e f g h : Nat} : Like m ((((m.extend a b).extend c d).extend e f).extend g h) :=
    (((Same.extend (m := m)).trans Same.extend).trans Same.extend).trans Same.extend
  have kept' {a b c d e f : Nat} : Like m (((m.extend a b).extend c d).extend e f) :=
    ((Same.extend (m := m)).trans Same.extend).trans Same.extend
  by_cases h : x < 2 ^ 112
  swap
  · rw [ite_eq_left h, ite_eq_left h]
    exact last (¬ x < 2 ^ 112) (fun h1 h2 => h1 h2.1) (fun h1 => (h1 h).elim) kept'
  rw [ite_eq_right (not_not.2 h)]
  by_cases h' : y < 2 ^ 112
  · rw [ite_eq_right (not_not.2 h')]
    exact last (¬ paid < 2 ^ 112) (fun h1 h2 => h1 h2.2.2) (fun h1 => ⟨h, h', not_not.1 h1⟩) kept
  · rw [ite_eq_left h']
    exact last (¬ y < 2 ^ 112) (fun h1 h2 => h1 h2.2.1) (fun h1 => (h1 h').elim) kept

set_option maxRecDepth 4000 in
/-- **The order in its round.** -/
theorem payIn_enter {w paid a C orders u ox oy : Nat} {source : LegalKernel.ResourceId} {R : Round} (hf : Free m f) (hff : f < 2 ^ 37) (hp : 128 ≤ p) (hpr : p + 128 ≤ r) (hrf : r + 128 ≤ f)
    (hq : Four m p u r ox oy) (hr : Four m r R.x R.y R.tx R.ty)
    (btx : R.tx < 2 ^ 112) (bty : R.ty < 2 ^ 112) (bp : paid < 2 ^ 112)
    (go : ∀ M, Free M f → Four M p u r ox oy → Four M r (R.payIn source paid).x (R.payIn source paid).y (R.payIn source paid).tx (R.payIn source paid).ty →
      Same m M 96 (p - 96) →
      Enter prog ctx 42 ⟨yes (source.toNat = 0) :: parked w paid a p C r orders ret s, M⟩ Q) :
    Enter prog ctx 41 ⟨yes False :: source.toNat.toU256 :: parked w paid a p C r orders ret s, m⟩ Q := by
  have := source.toNat_lt
  have at55 {M q} : Ends prog ctx t_1836_c42 ⟨q, M⟩ Q ↔ Enter prog ctx 42 ⟨q, M⟩ Q := (code 42).symm
  steps_mem [code 41, parked, priced, yes_eq_zero, not_not, not_false_eq_true, ite_true, zero_test, yes_not, hr.three, hr.four, sum_enter, ↓at55]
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
/-- **The least that the order accepts**, against the least `g` that it can be paid. -/
theorem floor_enter {paid least a C orders w g : Nat} (hwb : w < 2 ^ 63) (w48 : m'.wordAt (w + 128) = least.toU256) (hls : least < 2 ^ 256) (hw : g < 2 ^ 256) (h1 : Like m m')
    (no : ¬ max 1 least ≤ g → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : max 1 least ≤ g → ∀ M g1 g2, Like m M → Enter prog ctx 43 ⟨g1 :: g2 :: yes False :: priced paid a p C r orders ret s, M⟩ Q) :
    Ends prog ctx t_1876_c42 ⟨g.toU256 :: parked w paid a p C r orders ret s, m'⟩ Q ∧
      Enter prog ctx 241 ⟨g.toU256 :: parked w paid a p C r orders ret s, m'⟩ Q := by
  have at57 {M q} : Ends prog ctx t_1880_c43 ⟨q, M⟩ Q ↔ Enter prog ctx 43 ⟨q, M⟩ Q := (code 43).symm
  have w48' : m'.wordAt (128 + w) = least.toU256 := by rw [Nat.add_comm]; exact w48
  have ended : Enter prog ctx 43 ⟨Nat.toU256 0 :: Nat.toU256 0 :: yes (g < least) :: priced paid a p C r orders ret s, m'.extend (128 + w) 32⟩ Q ∨ g = 0 := by
    by_cases h : g = 0
    · exact .inr h
    refine .inl ?_
    by_cases h' : g < least
    · rw [yes_is h']
      steps_mem [code 43, code 21, priced]
      exact no (by omega) _ fun i a b => h1 i a b
    · rw [yes_iff (iff_false_intro h')]
      exact go (by omega) _ _ _ fun i a b => h1 i a b
  by_cases h : g = 0
  · have e := no (by omega) _ h1
    constructor
    · steps_mem [parked, priced, zero_test, yes_is h, ↓at57]
      refine (code 43).2 ?_
      steps_mem [code 21]
      exact e
    · steps_mem [code 241, parked, priced, zero_test, yes_is h, ↓at57]
      refine (code 43).2 ?_
      steps_mem [code 21]
      exact e
  · have e := ended.resolve_right h
    constructor
    · steps_mem [parked, priced, zero_test, yes_isnt h, w48', yes_gt, ↓at57]
      exact e
    · steps_mem [code 241, parked, priced, zero_test, yes_isnt h, w48', yes_gt, ↓at57]
      exact e

set_option maxRecDepth 4000 in
/-- **The band, and the least that the order can be paid.** -/
theorem banded_enter {w paid least a C orders : Nat} {source : LegalKernel.ResourceId} {R : Round} (hwb : w < 2 ^ 63) (h64 : 64 ≤ w) (w48 : m.wordAt (w + 128) = least.toU256) (hls : least < 2 ^ 256) (hrf : r < 2 ^ 38) (hr : Four m r R.x R.y R.tx R.ty)
    (bx : R.x < 2 ^ 112) (by' : R.y < 2 ^ 112) (btx : R.tx < 2 ^ 113) (bty : R.ty < 2 ^ 113) (bp : paid < 2 ^ 112)
    (no : ¬ (R.sound ∧ max 1 least ≤ R.least source paid) → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : R.sound → max 1 least ≤ R.least source paid → ∀ M g1 g2, Like m M →
      Enter prog ctx 43 ⟨g1 :: g2 :: yes False :: priced paid a p C r orders ret s, M⟩ Q) :
    Enter prog ctx 42 ⟨yes (source.toNat = 0) :: parked w paid a p C r orders ret s, m⟩ Q := by
  have := source.toNat_lt
  have least_at {M : Memory} (hM : Like m M) : M.wordAt (w + 128) = least.toU256 := (hM.wordAt (by omega) (by omega)).trans w48
  steps_mem [code 42, parked, priced]
  refine sound_enter hr (by omega) bx by' btx bty fun M1 h1 => ?_
  have r1 := hr.like h1 (by omega)
  have wx : @LT.lt Nat _ R.x _ := bx
  have wy : @LT.lt Nat _ R.y _ := by'
  have at56 {M q} : Ends prog ctx t_1876_c241 ⟨q, M⟩ Q ↔ Enter prog ctx 241 ⟨q, M⟩ Q := (code 241).symm
  obtain ⟨a1, a2⟩ := lit_mul (c := 98) (a := R.y) (by omega) (by omega)
  obtain ⟨b1, b2⟩ := lit_mul (c := 100) (a := R.x) (by omega) (by omega)
  obtain ⟨c1, c2⟩ := lit_mul (c := 102) (a := R.y) (by omega) (by omega)
  obtain ⟨T, hT⟩ : ∃ T, T = t_1876_c42 := ⟨_, rfl⟩
  have floor {g : Nat} (hw : g < 2 ^ 256) {M' : Memory} (hM : Like m M')
      (no : ¬ max 1 least ≤ g → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
      (go : max 1 least ≤ g → ∀ M g1 g2, Like m M → Enter prog ctx 43 ⟨g1 :: g2 :: yes False :: priced paid a p C r orders ret s, M⟩ Q) :
      Ends prog ctx T ⟨g.toU256 :: w.toU256 :: priced paid a p C r orders ret s, M'⟩ Q ∧
        Enter prog ctx 241 ⟨g.toU256 :: w.toU256 :: priced paid a p C r orders ret s, M'⟩ Q := by
    rw [hT]; exact floor_enter hwb (least_at hM) hls hw hM no go
  steps_mem [yes_not, yes_eq_zero, not_not, ← hT, r1.one, r1.two, a1, a2, b1, b2, c1, c2, ite_true, payment_enter, ↓at56]
  have z {a : Nat} : a.toU256 - a.toU256 = 0 := U256.sub_self _
  have hz : source = 0 ↔ source.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  split
  swap
  · next h =>
    steps_mem [code 45]
    exact no (fun e => h e.1) M1 h1
  next h =>
  split
  · next h' =>
    rw [ite_eq_left z, ite_eq_left z]
    refine (floor (payment_lt (a := paid) (num := 98 * R.y) bp (by omega) |>.trans (by omega)) h1.extend.extend (fun hc M hM => no (fun e => hc ?_) M hM) fun hc M g1 g2 hM => go h ?_ M g1 g2 hM).1
    · have := e.2; rwa [Round.least, ite_eq_left (hz.2 h')] at this
    · rwa [Round.least, ite_eq_left (hz.2 h')]
  · next h' =>
    rw [ite_eq_left z, ite_eq_left z]
    refine (floor (payment_lt (a := paid) (num := 100 * R.x) bp (by omega) |>.trans (by omega)) h1.extend.extend (fun hc M hM => no (fun e => hc ?_) M hM) fun hc M g1 g2 hM => go h ?_ M g1 g2 hM).2
    · have := e.2; rwa [Round.least, ite_eq_right (mt hz.1 h')] at this
    · rwa [Round.least, ite_eq_right (mt hz.1 h')]

end Knomosis.StepLaws
