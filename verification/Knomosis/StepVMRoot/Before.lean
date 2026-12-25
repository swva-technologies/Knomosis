-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Balances

/-!
Knomosis.StepVMRoot.Before: the balances before the step, as `StepPlan.planStep`
reads them from the opened cells, from the deployed bytes (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence LegalKernel.Encoding

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {f p q : Nat}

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
theorem enter_grown {j : Nat} {M : Memory} {st : List U256} (h : Grown m M f f)
    (hk : ∀ M, Grown m M f f → Enter prog ctx j ⟨st, M⟩ Q) : Enter prog ctx j ⟨st, M⟩ Q := hk M h

/-- An opened balance. -/
def HeldBalance (ctx : CallContext) (o : U256) (n : Nat) (x y : U256) (v : Nat) : Prop :=
  ∃ j, First ctx o n 0 x y j ∧ amountOf (valueAt ctx o j) = some v

/-- What the balance cell in place `i + 1` of the write set held before the step. -/
def BalanceIs (ctx : CallContext) (o : U256) (n : Nat) (cells : List Raw) (i v : Nat) : Prop :=
  match cells[i + 1]? with
  | some (k, x, y) => if k = 0 then HeldBalance ctx o n x y v else v = 0
  | none => v = 0

set_option hygiene false in
/-- A balance, once its cell is known: its value is copied, its form is checked, and it is read. -/
local macro "read_balance" name:ident "(" vs:ident* ")" cont:ident ret:num "from " before:term " to " next:num body:ident after:term :
    command => `(
  /-- The value of a balance cell, read. -/
  theorem $name {o x y $vs* : U256} {n : Nat} {M : Memory} (hf : Free m f) (g0 : Grown m M f f)
      (hf' : f + 2 ^ 33 < 2 ^ 64) (hn : n < 2 ^ 63) (hcd : ctx.calldata.length < 2 ^ 32)
      (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
      (hz : (∀ v, ¬ HeldBalance ctx o n x y v) → ∀ z, Q (.reverted z))
      (h : ∀ m' f' v, Grown m m' f f' → f' ≤ f + 2 ^ 32 + 64 → v < 2 ^ 256 → HeldBalance ctx o n x y v →
        Enter prog ctx $next ⟨$after, m'⟩ Q) :
      Enter prog ctx 181 ⟨o :: n.toU256 :: x :: y :: Nat.toU256 5869 :: Nat.toU256 $ret :: $before, M⟩
        (Then prog ctx $cont Q) := by
    have hlow := g0.free.low
    refine balance_enter hn (fun h z => ?_) (fun h z => ?_) fun i hi hd => ?_
    · steps [hr h z]
    · steps [hz (fun v ⟨j, hj, _⟩ => h j hj.1 hj.2.1) z]
    obtain ⟨hl1, hl2⟩ := hd.value_le hcd
    steps []
    refine copy_enter (p := f) g0.free hcd (by omega) hl1 hl2 (fun hc z => ?_) fun m1 f1 g1 hf1 hv => ?_
    · steps [hr (fun hf => hc (hf i hi.1).inside) z]
    have hv' : Held m1 f1 f (valueAt ctx o i) := hv
    have hg := g0.trans hf g1
    have hlen : (valueAt ctx o i).length < 2 ^ 32 := (List.takeD_length _ _ _).trans_lt hl2
    have hno (hx : ¬ IsAmount (valueAt ctx o i)) : ∀ z, Q (.reverted z) := hz fun v ⟨j, hj, hv⟩ => by
      rw [first_same hj hi, amountOf_none hx] at hv; cases hv
    have hyes (v : Nat) (hv : amountOf (valueAt ctx o i) = some v) : HeldBalance ctx o n x y v := ⟨i, hi, hv⟩
    generalize valueAt ctx o i = xs at hv' hlen hno hyes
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
    have at_z {q' : St} : Ends prog ctx $body q' Q ↔ Enter prog ctx $next q' Q :=
      (Enter.of (show prog[$next]? = some $body from rfl)).symm
    steps [reverse_enter, ↓at_z]
    have hamt := amountOf_some (w := m1.wordAt (f + 33)) ⟨h33, h6⟩ fun i hi => by
      rw [wordAt_getD _ _ hi, show f + 33 + i = f + 32 + (i + 1) by omega, hb _ (by omega)]
    rw [show reverse (m1.wordAt (f + 33)) = (reverse (m1.wordAt (f + 33))).toNat.toU256 from eq_word rfl]
    exact h _ f1 _ (hg.trans hf hg.free.extend.extend.extend.extend) (by omega) (U256.toNat_lt _) (hyes _ hamt))

read_balance value_first (w) t_16ed_c49 10156 from (w :: s) to 50 t_27da_c50 (w :: v.toU256 :: s)
read_balance value_second (w v0 t) t_16ed_c51 10258 from (w :: v0 :: t :: s) to 52 t_2840_c52
  (t :: w :: v0 :: v.toU256 :: s)
read_balance value_third (w v0 v1 d l) t_16ed_c53 10363 from (w :: v0 :: v1 :: d :: l :: s) to 54 t_28ad_c54
  (d :: l :: w :: v0 :: v1 :: v.toU256 :: Nat.toU256 0x28b3 :: s)

set_option hygiene false in
/-- A balance before the step: nothing where the write set has no such balance. -/
local macro "balance_before" name:ident "(" vs:ident* ")" i:num j:num value:ident "from " start:term:max before:term:max
    known:term:max " at " block:num here:ident " to " next:num after:term:max : command => `(
  /-- **A balance** before the step. -/
  theorem $name {o a d l k laws pos ret f0 $vs* : U256} {n : Nat} {cells : List Raw}
      (hl : ListAt m f q cells) (hf' : f + 2 ^ 34 < 2 ^ 64) (hn : n < 2 ^ 63)
      (hcd : ctx.calldata.length < 2 ^ 32)
      (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
      (hz : (∀ v, ¬ BalanceIs ctx o n cells $i v) → ∀ z, Q (.reverted z))
      (h : ∀ m' f' v, Grown m m' f f' → f' ≤ f + 2 ^ 32 + 64 → v < 2 ^ 256 → BalanceIs ctx o n cells $i v →
        Enter prog ctx $next ⟨$after, m'⟩ Q) :
      $start ⟨$before, m⟩ Q := by
    have ht := hl.free.top
    have hh := hl.array.high
    have hlen := hl.array.len
    rw [List.length_map] at hh hlen
    have h31 : f + 2 ^ 33 < 2 ^ 64 := by omega
    have hlt : (cells.length.toU256).gtCheck (Nat.toU256 $j) = yes ($j < cells.length) :=
      yes_gt (by omega) (by omega)
    have at_x {q' : St} : Ends prog ctx $here q' Q ↔ Enter prog ctx $block q' Q :=
      (Enter.of (show prog[$block]? = some $here from rfl)).symm
    steps_mem [$known:term, hlen, hlt, yes_eq_zero, ↓at_x]
    by_cases hi : $j < cells.length
    swap
    · rw [ite_eq_left hi]
      steps_mem [code $block, yes_not, yes_eq_zero, hi, not_true_eq_false, ite_false, not_false_eq_true]
      refine h _ f 0 (Grown.refl hl.free).extend (by omega)
        (by omega) ?_
      simp only [BalanceIs, List.getElem?_eq_none (Nat.not_lt.mp hi)]
    rw [ite_eq_right (not_not.2 hi)]
    obtain ⟨c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hl.item (i := $j) hi
    have hs := kind_word (hl.small _ (List.getElem_mem hi))
    have hs' := (word_and_comm ..).trans hs
    steps [h10, implies_true, h2, wordAt_extend, h3, h4, h7, hs, hs', ↓at_x]
    by_cases h0 : cells[$j].1 = 0
    swap
    · have e0 : (cells[$j].1.eqCheck 0).eqCheck 0 ≠ 0 := by
        rw [U256.eqCheck_eq_zero_iff.2 h0]; decide +kernel
      steps [code $block, ite_eq_right e0]
      refine h _ f 0 (Grown.refl hl.free).extend.extend.extend.extend (by omega) (by omega) ?_
      simp only [BalanceIs, Nat.zero_add, List.getElem?_eq_getElem hi]
      rw [ite_eq_right h0]; trivial
    have e0 : ((0 : U256).eqCheck 0).eqCheck 0 = 0 := by decide +kernel
    steps [code $block, h0, e0, ite_true, h10, implies_true, h2, wordAt_extend, h3, h4,
      Nat.toU256_add_toU256, h5, h6, h8, h9]
    have hb : ∀ {v}, BalanceIs ctx o n cells $i v ↔ HeldBalance ctx o n cells[$j].2.1 cells[$j].2.2 v := by
      intro v
      simp only [BalanceIs, Nat.zero_add, List.getElem?_eq_getElem hi]
      rw [ite_eq_left h0]
    refine enter_grown (m := m) (f := f)
      (by repeat first | with_reducible refine Grown.extend ?_ | exact Grown.refl hl.free) fun M g0 => ?_
    exact $value hl.free g0 (by omega) hn hcd hr (fun hv => hz fun v hv' => hv v (hb.1 hv'))
      fun m' f' v g hf' hv hv' => h m' f' v g hf' hv (hb.2 hv'))

balance_before before_first (w) 0 1 value_first from (Ends prog ctx t_276b_c48)
  (w :: q.toU256 :: d :: l :: k :: laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: f0 :: s)
  hlen at 49 t_277a_c49 to 50
  (w :: v.toU256 :: q.toU256 :: d :: l :: k :: laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: f0 :: s)
balance_before before_second (w v0) 1 2 value_second from (Enter prog ctx 50)
  (w :: v0 :: q.toU256 :: d :: l :: k :: laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: f0 :: s)
  (code 50) at 51 t_27e9_c51 to 52
  (q.toU256 :: w :: v0 :: v.toU256 :: d :: l :: k :: laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: f0 :: s)
balance_before before_third (w v0 v1) 2 3 value_third from (Enter prog ctx 52)
  (q.toU256 :: w :: v0 :: v1 :: d :: l :: k :: laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: f0 :: s)
  (code 52) at 53 t_2852_c53 to 54
  (d :: l :: w :: v0 :: v1 :: v.toU256 :: Nat.toU256 0x28b3 :: k :: laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: f0 :: s)

end Knomosis.StepVMRoot
