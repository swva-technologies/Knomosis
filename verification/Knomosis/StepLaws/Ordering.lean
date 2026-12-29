-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Pricing

/-! # An order's new values -/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open LegalKernel.Swaps

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f p r : Nat} {xs : Bytes}

/-- A string by its bytes is one by its letters. -/
theorem text_of {L : Nat} {cs : List UInt8} (h : Str m L cs) : Text m L cs :=
  ⟨h.1, fun i hi => by rw [← h.2 i hi]; congr 1; omega⟩

/-- A string by its letters is one by its bytes. -/
theorem str_of {L : Nat} {cs : List UInt8} (h : Text m L cs) : Str m L cs :=
  ⟨h.len, fun i hi => by rw [← h.byte i hi]; congr 1; omega⟩

set_option maxRecDepth 4000 in
/-- **The three new values of an order.** -/
theorem store_enter {t C : Nat} {orders : UInt64} {q : Pool} {P : Nat → Nat} {v : Nat → List UInt8}
    (h : Table m f C P v) (hff : f < 2 ^ 38) (hq : PoolAt m f p r q) (hb : Pool.fieldsBounded q) (ht : t < 2 ^ 112) (ho : orders.toNat + 1 < 2 ^ 64)
    (hC : C + 384 ≤ p) (h6 : (v 6).length < 2 ^ 32)
    (go : ∀ M f' P', f' < 2 ^ 39 →
      Table M f' C P' (upd (upd (upd v 4 (Encodable.encode q)) 5 (Encodable.encode (⟨q.round, if (v 6).length = 0 then orders + 1 else orders⟩ : RoundRecord)))
        6 (Encodable.encode (⟨t⟩ : Order))) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 146 ⟨yes False :: r.toU256 :: p.toU256 :: (C + 128).toU256 :: C.toU256 :: t.toU256 :: orders.toNat.toU256 :: Nat.toU256 0 :: ret :: s, m⟩ Q := by
  have := h.low; have := h.free.low; have := hq.low; have := hq.after; have := hq.high
  obtain ⟨hb1, hb2, hb3⟩ := hb
  steps_mem [code 146, yes_eq_zero, not_false_eq_true, ite_true]
  refine pool_enter h.free (by omega) hq hb1 hb2 hb3 fun M1 f1 v1 e1 l1 l1' k1 => ?_
  have := e1.le
  have t1 := h.set (i := 4) (by omega) e1 k1 (.inl l1')
  have r1 := (hq.last.same (e1.same.part (by omega) (by omega))).same (m' := M1.write (C + 128) v1.toU256.toBytes) (by unwritten)
  have p6 := t1.ptr 6 (by omega)
  have s6 := (t1.held 6 (by omega)).str.1
  have q6 := (t1.held 6 (by omega)).high
  simp only [upd, show ¬ (6 = 4) by omega, ite_false] at p6 s6 q6
  steps_mem [p6, s6]
  have tail (o : UInt64) {M : Memory} (hM : Same (M1.write (C + 128) v1.toU256.toBytes) M 0 (2 ^ 64))
      (go : ∀ M f' P', f' < 2 ^ 39 → Table M f' C P' (upd (upd (upd v 4 (Encodable.encode q)) 5 (Encodable.encode (⟨q.round, o⟩ : RoundRecord)))
        6 (Encodable.encode (⟨t⟩ : Order))) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
      Enter prog ctx 284 ⟨r.toU256 :: Nat.toU256 14961 :: (Nat.toU256 1 <<< 64 - Nat.toU256 1) :: Nat.toU256 14253 :: o.toNat.toU256 :: Nat.toU256 14968 ::
        Nat.toU256 160 :: C.toU256 :: t.toU256 :: Nat.toU256 8740 :: (C + 192).toU256 :: ret :: s, M⟩ (Then prog ctx t_3a71_c146 Q) := by
    have := o.toNat_lt
    have t2 := t1.grown (Like.grown hM t1.free)
    have r2 := r1.like hM (by omega)
    refine amounts_enter (f := f1) t2.free (by omega) r2 (by omega) (by omega) hb1 fun M2 f2 v2 e2 l2 l2' k2 => ?_
    have t3 := t2.grown e2
    steps_mem [low64 this, low64' this]
    refine made_enter (f := f2) t3.free (by omega) (by omega) fun M3 e3 k3 => ?_
    have t4 := t3.grown e3
    have := e2.le
    have k2' := k2.grown e3
    steps_mem []
    refine concat_enter (p := f2 + 64) (a := Encodable.encode q.round) (b := num o.toNat) t4.free (by rw [round_length, num_length]; omega) (text_of k2'.str) (text_of k3.str) (by omega) (by omega)
      (by rw [round_length]; have := k2'.high; rw [round_length] at this; omega) (by rw [num_length]; omega) fun M4 f4 e4 l4 l4' k4 => ?_
    rw [round_length, num_length] at l4 l4'
    have t5 := t4.set (i := 5) (by omega) e4 ⟨str_of k4, by omega, by rw [List.length_append, round_length, num_length]; omega⟩ (.inl (Nat.le_refl _))
    steps_mem []
    refine amount_enter (f := f4) t5.free (by omega) (by omega) fun M5 e5 k5 => ?_
    have t6 := t5.set (i := 6) (by omega) e5 k5 (.inl (Nat.le_refl _))
    steps_mem []
    exact go _ _ _ (by omega) t6
  split
  · next h0 =>
    have h6' := h0
    rw [← word_zero, word_inj (by omega) (by omega)] at h6'
    rw [succ_enter (by omega)]
    have e : orders.toNat + 1 = (orders + 1).toNat := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt ho]
    steps_mem []
    rw [e]
    exact tail (orders + 1) (fun _ _ _ => rfl) (by simpa only [h6', ite_true] using go)
  · next h0 =>
    have h6' := h0
    rw [← word_zero, word_inj (by omega) (by omega)] at h6'
    exact tail orders (fun _ _ _ => rfl) (by simpa only [h6', ite_false] using go)

set_option maxRecDepth 4000 in
/-- **The new values of an order**, or no room for it. -/
theorem ordered_enter {paid a C : Nat} {orders : UInt64} {q : Pool} {P : Nat → Nat} {v : Nat → List UInt8} {g1 g2 g3 g4 : U256}
    (t : Table m f C P v) (hff : f < 2 ^ 38) (hq : PoolAt m f p r q) (hb : Pool.fieldsBounded q) (ha : a < 2 ^ 112) (hpd : paid < 2 ^ 112)
    (hC : C + 384 ≤ p) (h6 : (v 6).length < 2 ^ 32)
    (no : ¬ (orders.toNat + 1 < 2 ^ 64 ∧ a + paid < sizeLimit) → ∀ M, Free M f → Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : orders.toNat + 1 < 2 ^ 64 → a + paid < sizeLimit → ∀ M f' P', f' < 2 ^ 39 →
      Table M f' C P' (upd (upd (upd v 4 (Encodable.encode q)) 5 (Encodable.encode (⟨q.round, if (v 6).length = 0 then orders + 1 else orders⟩ : RoundRecord)))
        6 (Encodable.encode (⟨a + paid⟩ : Order))) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 145 ⟨g1 :: g2 :: g3 :: g4 :: yes False :: priced paid a p C r orders.toNat ret s, m⟩ Q := by
  have := orders.toNat_lt
  have hw : Nat.toU256 1 <<< 112 = Nat.toU256 (2 ^ 112) := by decide +kernel
  have hw' : Nat.toU256 1 <<< 64 - Nat.toU256 1 = Nat.toU256 (2 ^ 64 - 1) := by decide +kernel
  have hlo : orders.toNat.toU256.and (Nat.toU256 (2 ^ 64 - 1)) = orders.toNat.toU256 := by rw [← hw']; exact low64 this
  have at58 {M q} : Ends prog ctx t_3a2d_c146 ⟨q, M⟩ Q ↔ Enter prog ctx 146 ⟨q, M⟩ Q := (code 146).symm
  steps_mem [code 145, priced, yes_eq_zero, not_false_eq_true, ite_true, sum_enter, hw, hw', hlo, yes_eq, yes_lt, yes_not, not_not, ↓at58]
  have last (c : Prop) [Decidable c] (hc : c → ¬ (orders.toNat + 1 < 2 ^ 64 ∧ a + paid < 2 ^ 112)) (hc' : ¬ c → orders.toNat + 1 < 2 ^ 64 ∧ a + paid < 2 ^ 112) :
      Enter prog ctx 146 ⟨yes c :: r.toU256 :: p.toU256 :: (C + 128).toU256 :: C.toU256 :: (a + paid).toU256 :: orders.toNat.toU256 :: Nat.toU256 0 :: ret :: s, m⟩ Q := by
    by_cases h : c
    · steps_mem [code 146, h, yes_eq_zero, not_true, ite_false]
      exact no (hc h) m t.free fun _ _ _ => rfl
    · rw [yes_iff (iff_false_intro h)]
      exact store_enter t hff hq hb (hc' h).2 (hc' h).1 hC h6 (go (hc' h).1 (hc' h).2)
  split
  · next h => exact last _ (fun _ => by omega) (fun e => absurd h e)
  · next h => exact last _ (fun h1 h2 => h1 h2.2) (fun e => ⟨by omega, not_not.1 e⟩)

end Knomosis.StepLaws
