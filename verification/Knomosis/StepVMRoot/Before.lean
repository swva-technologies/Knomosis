-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Payments

/-!
Knomosis.StepVMRoot.Before: the balances before the step, as `StepPlan.planStep`
reads them from the opened cells, from the deployed bytes (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence LegalKernel.Encoding

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {f p q : Nat}

/-- The balance that a cell's value holds, where it is one. -/
def amountOf (v : List UInt8) : Option Nat :=
  match decodeAmount v with
  | .ok (n, []) => some n
  | _ => none

/-- A balance's cell value: 33 bytes, the first of them 6. -/
def IsAmount (v : List UInt8) : Prop := v.length = 33 ∧ v.getD 0 0 = 6

/-- Its other bytes, from the other end, are the balance. -/
theorem amountOf_some {v : List UInt8} {w : U256} (h : IsAmount v)
    (hw : ∀ i < 32, w.toBytes.getD i 0 = v.getD (i + 1) 0) :
    amountOf v = some (reverse w).toNat := by
  obtain ⟨h1, h2⟩ := h
  match v, h1, h2 with
  | b :: xs, h1, h2 =>
    have hb : b = cbeTagAmount := h2
    have := natFromBytesLE_eq (xs := xs) (k := 32) (n := (reverse w).toNat) (by simpa using h1)
      (lt_of_lt_of_eq (reverse w).toNat_lt (by norm_num)) fun i hi => by
        rw [getD_reverse _ hi, hw i hi]; rfl
    simp only [amountOf, decodeAmount, cborAmountHeadDecode, hb, bne_self_eq_false,
      Bool.false_eq_true, ite_false, this]

/-- Nothing else is a balance. -/
theorem amountOf_none {v : List UInt8} (h : ¬ IsAmount v) : amountOf v = none := by
  unfold amountOf
  split
  · next n e =>
    exfalso
    match v, e with
    | [], e => simp [decodeAmount, cborAmountHeadDecode] at e
    | b :: xs, e =>
      simp only [decodeAmount, cborAmountHeadDecode] at e
      split at e
      · cases e
      · next hb =>
        have hl := natFromBytesLE_length 32 e
        have hb' : b = 6 := by simpa [cbeTagAmount] using hb
        exact h ⟨by simpa using hl, hb'⟩
  · rfl

/-- A cell is found in one place. -/
theorem first_same {o k x y : U256} {n i j : Nat} (hi : First ctx o n k x y i) (hj : First ctx o n k x y j) :
    i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd hi.2.1 (hj.2.2 i h)
  · exact h
  · exact absurd hj.2.1 (hi.2.2 j h)

/-- Nothing has changed yet. -/
theorem Grown.refl (h : Free m f) : Grown m m f f := ⟨h, Nat.le_refl _, fun _ _ _ => rfl⟩

/-- It is enough that memory has grown. -/
theorem enter_grown {j : Nat} {M : Memory} {st : List U256} {P : Res → Prop} (h : Grown m M f f)
    (hk : ∀ M, Grown m M f f → Enter prog ctx j ⟨st, M⟩ P) : Enter prog ctx j ⟨st, M⟩ P := hk M h

/-- An opened balance. -/
def HeldBalance (ctx : CallContext) (o : U256) (n : Nat) (x y : U256) (v : Nat) : Prop :=
  ∃ j, First ctx o n 0 x y j ∧ amountOf (valueAt ctx o j) = some v

/-- What the balance cell in place `i + 1` of the write set held before the step. -/
def BalanceIs (ctx : CallContext) (o : U256) (n : Nat) (cells : List Raw) (i v : Nat) : Prop :=
  match cells[i + 1]? with
  | some (k, x, y) => if k = 0 then HeldBalance ctx o n x y v else v = 0
  | none => v = 0

/-- What the loop keeps: everything in use except the balances of the plan, at `g`. -/
structure BesideFour (m M : Memory) (f f' g : Nat) : Prop where
  /-- Free memory. -/
  free : Free M f'
  /-- No less is in use. -/
  le : f ≤ f'
  /-- The rest. -/
  same : ∀ a k, 96 ≤ a → a + k ≤ f → a + k ≤ g ∨ g + 128 ≤ a → Same m M a k

/-- Memory in use after them stays too. -/
theorem BesideFour.grown {M M' : Memory} {f' f'' g : Nat} (h : BesideFour m M f f' g) (g' : Grown M M' f' f'') : BesideFour m M' f f'' g :=
  ⟨g'.free, Nat.le_trans h.le g'.le, fun a k h1 h2 h3 =>
    (h.same a k h1 h2 h3).trans (g'.same.part h1 (by have := h.le; omega))⟩

/-- Growing memory is no change. -/
theorem BesideFour.extend {M : Memory} {f' g a k : Nat} (h : BesideFour m M f f' g) : BesideFour m (M.extend a k) f f' g :=
  h.grown h.free.extend

/-- A word of theirs is written. -/
theorem BesideFour.word {M : Memory} {f' g a : Nat} {w : U256} (h : BesideFour m M f f' g) (h0 : 128 ≤ g)
    (ha : g ≤ a) (ha' : a + 32 ≤ g + 128) : BesideFour m (M.write a w.toBytes) f f' g := by
  have := h.le
  refine ⟨⟨?_, h.free.low, h.free.top, ?_⟩, h.le, fun a k h1 h2 h3 => (h.same a k h1 h2 h3).trans ?_⟩
  · rw [wordAt_other (by omega), h.free.ptr]
  · rw [wordAt_other (by omega), h.free.zero]
  · exact Same.word (by omega)

/-- What follows the value. -/
def Read (ctx : Env) (q : St) (Q : Res → Prop) : Prop := Ends prog ctx t_2391_c46 q Q

/-- **The value of a balance cell**, read: its value is copied, its form is checked. -/
theorem balance_read {o x y y1 y2 y3 y4 y5 y8 y9 ret y11 : U256} {n i : Nat} {M : Memory} (hf : Free M f)
    (hf' : f + 2 ^ 33 < 2 ^ 64) (hn : n < 2 ^ 63) (hcd : ctx.calldata.length < 2 ^ 32)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (hz : (∀ v, ¬ HeldBalance ctx o n x y v) → ∀ z, Q (.reverted z))
    (h : ∀ m' f' v, Grown M m' f f' → f' ≤ f + 2 ^ 32 + 64 → v < 2 ^ 256 → HeldBalance ctx o n x y v →
      Ends prog ctx t_2391_c46 ⟨y11 :: i.toU256 :: Nat.toU256 0x2397 :: v.toU256 :: i.toU256 :: Nat.toU256 1 ::
        y1 :: y2 :: y3 :: y4 :: y5 :: n.toU256 :: o :: y8 :: y9 :: ret :: y11 :: s, m'⟩ Q) :
    Enter prog ctx findFn ⟨o :: n.toU256 :: Nat.toU256 0 :: x :: y :: Nat.toU256 0x2342 :: i.toU256 ::
        y1 :: y2 :: y3 :: y4 :: y5 :: n.toU256 :: o :: y8 :: y9 :: ret :: y11 :: s, M⟩
      (Then prog ctx t_2342_c46 Q) := by
  have h160 := hf.low
  refine find_enter (by omega) (by decide +kernel) (fun h z => ?_) (fun j hj his hb => ?_) (fun h => ?_)
  · steps [hr h z]
  swap
  · steps [U256.eqCheck_eq_zero_iff, ne_eq, not_true_eq_false, ite_false]
    exact hz (fun v ⟨j, hj, _⟩ => h j hj.1 hj.2.1) _
  have hi : First ctx o n (Nat.toU256 0) x y j := ⟨hj, his, hb⟩
  have hne : ¬ Nat.toU256 j = ~~~ Nat.toU256 0 := fun h => by
    have := congrArg U256.toNat h
    rw [toNat_word (by omega), show (~~~ Nat.toU256 0).toNat = 2 ^ 256 - 1 by decide +kernel] at this
    omega
  steps_mem [U256.eqCheck_eq_zero_iff, ne_eq, hne, not_false_eq_true, ite_true]
  refine cell_enter (by omega) hj (fun h z => ?_) ?_
  · steps [hr (fun hf => h (hf j hj)) z]
  steps []
  refine value_enter (fun h z => ?_) fun hd => ?_
  · steps [hr (fun hf => h (hf j hj)) z]
  obtain ⟨hl1, hl2⟩ := hd.value_le hcd
  steps []
  refine copy_enter (p := f) hf hcd (by omega) hl1 hl2 (fun hc z => ?_) fun m1 f1 g1 hf1 hv => ?_
  · steps [hr (fun hf => hc (hf j hj).inside) z]
  have g1 : Grown M m1 f f1 := g1
  have hv' : Held m1 f1 f (valueAt ctx o j) := hv
  have hlen : (valueAt ctx o j).length < 2 ^ 32 := (List.takeD_length _ _ _).trans_lt hl2
  have hno (hx : ¬ IsAmount (valueAt ctx o j)) : ∀ z, Q (.reverted z) := hz fun v ⟨j', hj, hv⟩ => by
    rw [first_same hj hi, amountOf_none hx] at hv; cases hv
  have hyes (v : Nat) (hv : amountOf (valueAt ctx o j) = some v) : HeldBalance ctx o n x y v := ⟨j, hi, hv⟩
  generalize valueAt ctx o j = xs at hv' hlen hno hyes
  steps_mem [hv'.str.1]
  by_cases h33 : xs.length = 33
  swap
  · have : ¬ xs.length.toU256 - Nat.toU256 33 = 0 := by
      rw [sub_eq_zero_iff]; intro e
      have := congrArg U256.toNat e
      rw [toNat_word (by omega), toNat_word (by omega)] at this
      exact h33 this
    rw [ite_eq_right this]
    exact hno (fun h => h33 h.1) _
  have hb (i : Nat) (hi : i < 33) := hv'.str.2 i (by omega)
  have top : m1.wordAt (f + 32) >>> 248 = (xs.getD 0 0).toNat.toU256 := eq_word (by
    rw [U256.toNat_shiftRight, word_top, wordAt_getD _ _ (by omega), hb 0 (by omega)])
  have z33 : Nat.toU256 33 - Nat.toU256 33 = 0 := by decide +kernel
  have n33 : (Nat.toU256 33).eqCheck 0 = 0 := by decide +kernel
  rw [h33, ite_eq_left z33, ite_eq_left n33, top]
  by_cases h6 : xs.getD 0 0 = 6
  swap
  · have : ¬ (xs.getD 0 0).toNat.toU256 - Nat.toU256 6 = 0 := by
      rw [sub_eq_zero_iff]; intro e
      have := congrArg U256.toNat e
      rw [toNat_word (lt_trans (UInt8.toNat_lt _) (by omega)), toNat_word (by omega)] at this
      exact h6 (UInt8.toNat_inj.1 this)
    rw [ite_eq_right this]
    exact hno (fun h => h6 h.2) _
  rw [h6, ite_eq_left (show Nat.toU256 (6 : UInt8).toNat - Nat.toU256 6 = 0 by decide +kernel)]
  have at_z {q' : St} : Ends prog ctx t_2391_c46 q' Q ↔ Read ctx q' Q := Iff.rfl
  steps [reverse_enter, ↓at_z]
  have hamt := amountOf_some (w := m1.wordAt (f + 33)) ⟨h33, h6⟩ fun i hi => by
    rw [wordAt_getD _ _ hi, show f + 33 + i = f + 32 + (i + 1) by omega, hb _ (by omega)]
  rw [Read, show reverse (m1.wordAt (f + 33)) = (reverse (m1.wordAt (f + 33))).toNat.toU256 from eq_word rfl]
  exact h _ f1 _ (g1.trans hf g1.free.extend.extend.extend.extend) (by omega) (U256.toNat_lt _) (hyes _ hamt)

/-- The memory that `i + 1` turns take. -/
theorem turn_far {a b c i : Nat} (h : b ≤ a + i * (2 ^ 32 + 64)) (h' : c ≤ b + 2 ^ 32 + 64) :
    c ≤ a + (i + 1) * (2 ^ 32 + 64) := by omega

/-- What the balances' loop starts from: the write set's cells, the plan at `p`. -/
structure Drawn (ctx : Env) (m : Memory) (f p g q n : Nat) (cells : List Raw) : Prop where
  /-- The write set's cells, from before the plan. -/
  cells : ∃ m₀ f₀, ListAt m₀ f₀ q cells ∧ Same m₀ m 160 (f₀ - 160) ∧ f₀ ≤ p
  /-- The place of the balances. -/
  place : m.wordAt p = g.toU256
  /-- The plan is before them. -/
  after : p + 32 ≤ g
  /-- They are in use. -/
  room : g + 128 ≤ f
  /-- There is room. -/
  top : f + 2 ^ 35 < 2 ^ 64
  /-- Few cells. -/
  few : n < 2 ^ 63
  /-- Little call data. -/
  small : ctx.calldata.length < 2 ^ 32

/-- The balances of the first `i` cells after the first. -/
def BalancesTo (ctx : CallContext) (M : Memory) (g : Nat) (o : U256) (n : Nat) (cells : List Raw) (i : Nat)
    (v : Nat → Nat) : Prop :=
  ∀ j < i, M.wordAt (g + 32 * j) = (v j).toU256 ∧ v j < 2 ^ 256 ∧ BalanceIs ctx o n cells j (v j)

/-- The place of a balance is looked up by a function in one branch, and by the same code in the other. -/
theorem place_same {a b r : U256} {M : Memory} : Enter prog ctx 193 ⟨a :: b :: r :: s, M⟩ (Then prog ctx t_2397_c46 Q) ↔
    Ends prog ctx t_2391_c46 ⟨a :: b :: r :: s, M⟩ Q := by steps [code 193]

/-- A balance is stored, and the loop goes on. -/
theorem balance_store {o y1 y3 y4 y5 y8 y9 ret : U256} {p g n i f' w : Nat} {cells : List Raw} {v : Nat → Nat} {M : Memory}
    (hR : Drawn ctx m f p g q n cells) (hi : i < 4) (hK : BesideFour m M f f' g) (hv : BalancesTo ctx M g o n cells i v)
    (hw : w < 2 ^ 256) (hb : BalanceIs ctx o n cells i w)
    (h : ∀ M, BesideFour m M f f' g → BalancesTo ctx M g o n cells (i + 1) (Function.update v i w) →
      Enter prog ctx 192 ⟨(i + 1).toU256 :: y1 :: q.toU256 :: y3 :: y4 :: y5 :: n.toU256 :: o :: y8 :: y9 :: ret :: p.toU256 :: s, M⟩ Q) :
    Ends prog ctx t_2391_c46 ⟨p.toU256 :: i.toU256 :: Nat.toU256 0x2397 :: w.toU256 :: i.toU256 :: Nat.toU256 1 :: y1 :: q.toU256 :: y3 :: y4 :: y5 :: n.toU256 :: o :: y8 :: y9 :: ret :: p.toU256 :: s, M⟩ Q := by
  obtain ⟨m₀, f₀, hL, -, h₀⟩ := hR.cells
  have h1 := hL.array.low
  have h2 := hL.array.high
  have h3 := hR.after
  have h4 := hR.room
  have h5 := hR.top
  have h6 := hK.free.top
  have e : M.wordAt p = g.toU256 := ((hK.same p 32 (by omega) (by omega) (.inl h3)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans hR.place
  steps_mem [e, place4_enter hi]
  refine h _ ?_ fun j hj => ?_
  · exact hK.extend.word (by omega) (by omega) (by omega)
  · by_cases hj' : j = i
    · subst hj'
      rw [Function.update_self]
      exact ⟨wordAt_same rfl, hw, hb⟩
    · rw [Function.update_of_ne hj', wordAt_other (by omega), wordAt_extend]
      exact hv j (by omega)

set_option maxRecDepth 4000 in
/-- **The balances before the step**: nothing where the write set has no such balance. -/
theorem balances_loop {o y1 y3 y4 y5 y8 y9 ret : U256} {p g n : Nat} {cells : List Raw}
    (hR : Drawn ctx m f p g q n cells)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (hz : ∀ i < 4, (∀ v, ¬ BalanceIs ctx o n cells i v) → ∀ z, Q (.reverted z))
    (hQ : ∀ M f' v, BesideFour m M f f' g → f' ≤ f + 2 ^ 34 + 2 ^ 9 → BalancesTo ctx M g o n cells 4 v →
      Enter prog ctx 180 ⟨y3 :: Nat.toU256 0x2239 :: p.toU256 :: y1 :: q.toU256 :: y3 :: y4 :: y5 :: n.toU256 :: o :: y8 :: y9 :: ret :: p.toU256 :: s, M⟩
        (Then prog ctx t_2239_c192 Q)) :
    ∀ (k i : Nat) (M : Memory) (f' : Nat) (v : Nat → Nat), i + k = 4 → BesideFour m M f f' g → f' ≤ f + i * (2 ^ 32 + 64) →
      BalancesTo ctx M g o n cells i v →
      Enter prog ctx 192 ⟨i.toU256 :: y1 :: q.toU256 :: y3 :: y4 :: y5 :: n.toU256 :: o :: y8 :: y9 :: ret :: p.toU256 :: s, M⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro i M f' v hi hK hf' hv
    obtain rfl : i = 4 := by omega
    rw [code 192]
    steps_lit []
    exact hQ M f' v hK (by omega) hv
  | succ k ih =>
    intro i M f' v hi hK hf' hv
    have hi4 : i < 4 := by omega
    obtain ⟨m₀, f₀, hL, hS, h₀⟩ := hR.cells
    have h1 := hL.array.low
    have h2 := hL.array.high
    have h3 := hR.after
    have h4 := hR.room
    have h5 := hR.top
    have h6 := hR.few
    have hlen := hL.array.len
    rw [List.length_map] at h2 hlen
    have w {a : Nat} (ha : 160 ≤ a) (ha' : a + 32 ≤ f₀) : M.wordAt a = m₀.wordAt a :=
      ((hK.same a 32 (by omega) (by omega) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans
        (hS.wordAt ha (by omega))
    have w' {a : Nat} (ha : 96 ≤ a) (ha' : a + 32 ≤ 160) : M.wordAt a = m.wordAt a :=
      (hK.same a 32 (by omega) (by omega) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)
    have wq : M.wordAt q = cells.length.toU256 := (w h1 (by omega)).trans hlen
    have it {M : Memory} {j : Nat} {r : U256} {s' : List U256} {Q' : Res → Prop} (hM : M.wordAt q = cells.length.toU256)
        (hj : j < cells.length) :=
      item_enter (ctx := ctx) (ret := r) (s := s') (Q := Q') (show q + 32 + 32 * cells.length < 2 ^ 64 by omega) hj hM
    have at_x {q' : St} : Ends prog ctx t_2312_c46 q' Q ↔ Enter prog ctx 46 q' Q :=
      (Enter.of (show prog[46]? = some t_2312_c46 from rfl)).symm
    have next {M : Memory} {f' w : Nat} (hK : BesideFour m M f f' g) (hf' : f' ≤ f + (i + 1) * (2 ^ 32 + 64))
        (hv : BalancesTo ctx M g o n cells i v) (hw : w < 2 ^ 256) (hb : BalanceIs ctx o n cells i w) :=
      balance_store (y1 := y1) (y3 := y3) (y4 := y4) (y5 := y5) (y8 := y8) (y9 := y9) (ret := ret) (s := s) (Q := Q) hR hi4 hK hv hw hb
        fun M' hK' hv' => ih (i + 1) M' f' _ (by omega) hK' hf' hv'
    have keep {M' : Memory} {f'' : Nat} (hG : Grown M M' f' f'') : BalancesTo ctx M' g o n cells i v := fun j hj =>
      ⟨(hG.same.wordAt (by omega) (by have := hK.le; omega)).trans (hv j hj).1, (hv j hj).2⟩
    have far : f' ≤ f + (i + 1) * (2 ^ 32 + 64) :=
      Nat.le_trans hf' (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) f)
    have pos : 0 < 2 ^ 256 := Nat.two_pow_pos _
    rw [code 192]
    steps_mem [yes_lt, yes_eq_zero, hi4, not_true_eq_false, next_enter, wq, yes_gt, ↓at_x]
    by_cases hc : i + 1 < cells.length
    swap
    · rw [ite_eq_left hc]
      steps_mem [code 46, yes_not, yes_eq_zero, hc, not_true_eq_false, ite_false, not_false_eq_true]
      have hG := hK.free.extend (a := q) (n := 32)
      refine place_same.2 (next (hK.grown hG) far (keep hG) pos ?_)
      simp only [BalanceIs, List.getElem?_eq_none (Nat.not_lt.mp hc)]
    rw [ite_eq_right (not_not.2 hc)]
    obtain ⟨c, h7, h8, h9, e1, e2, e3⟩ := hL.array.cells (i + 1) (by rw [List.length_map]; exact hc) cells[i + 1]
      (by rw [List.getElem?_map, List.getElem?_eq_getElem]; rfl)
    rw [List.length_map] at h8
    have hs := low_byte (hL.small _ (List.getElem_mem hc))
    have hs' := (word_and_comm ..).trans hs
    rw [it (by rw [wordAt_extend, wq]) hc]
    steps_mem [w, h7, e1, hs, hs', ↓at_x]
    by_cases h0 : cells[i + 1].1 = 0
    swap
    · have e0 : (cells[i + 1].1.eqCheck 0).eqCheck 0 ≠ 0 := by
        rw [U256.eqCheck_eq_zero_iff.2 h0]; decide +kernel
      steps [code 46, ite_eq_right e0]
      refine enter_grown (m := M) (f := f') (by repeat first | with_reducible refine Grown.extend ?_ | exact Grown.refl hK.free) fun M' hG => ?_
      refine place_same.2 (next (hK.grown hG) far (keep hG) pos ?_)
      simp only [BalanceIs, List.getElem?_eq_getElem hc]
      rw [ite_eq_right h0]; trivial
    have e0 : ((0 : U256).eqCheck 0).eqCheck 0 = 0 := by decide +kernel
    steps [code 46, h0, e0, ite_true]
    rw [it (by simp only [wordAt_extend, wq]) hc]
    steps_mem [w, h7, e2]
    rw [it (by simp only [wordAt_extend, wq]) hc]
    steps_mem [w, h7, e3]
    have hb : ∀ {v}, BalanceIs ctx o n cells i v ↔ HeldBalance ctx o n cells[i + 1].2.1 cells[i + 1].2.2 v := by
      intro v
      simp only [BalanceIs, List.getElem?_eq_getElem hc]
      rw [ite_eq_left h0]
    refine enter_grown (m := M) (f := f') (by repeat first | with_reducible refine Grown.extend ?_ | exact Grown.refl hK.free) fun M' hG => ?_
    have hle := hK.le
    refine balance_read hG.free (by omega) h6 hR.small hr (fun hv => hz i hi4 fun v hv' => hv v (hb.1 hv'))
      fun m'' f'' v g' hf'' hv' hv'' => ?_
    have hG := hG.trans hK.free g'
    exact next (hK.grown hG) (turn_far hf' hf'') (keep hG) hv' (hb.2 hv'')

end Knomosis.StepVMRoot
