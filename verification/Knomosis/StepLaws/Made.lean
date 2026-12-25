-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Closing

/-!
Knomosis.StepLaws.Made: the values that `KnomosisStepLaws` writes for the
pool, a round and an order (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws
open Knomosis.StepVMRoot hiding prog code
open LegalKernel LegalKernel.Encoding LegalKernel.Swaps

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f p r : Nat} {q : Pool}

/-- Twice turned round is as it was. -/
theorem reverse_reverse (w : U256) : reverse (reverse w) = w := by
  refine U256.toNat_inj _ _ (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < 256
  · rw [testBit_reverse _ i hi, testBit_reverse _ _ (by omega)]
    congr 1; omega
  · have hp : 2 ^ 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt _) hp), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt _) hp)]

/-- An amount's bytes made at `p`, as the compiler writes them. -/
theorem amount_made {v : Nat} (hf : Free m p) (hp : p + 96 < 2 ^ 64) (hv : v < 2 ^ 256) :
    ∃ M, M = ((((m.extend 64 32).write (p + 32) (Nat.toU256 3 <<< 249).toBytes).write (p + 33) (reverse v.toU256).toBytes).write p
      (Nat.toU256 33).toBytes).write 64 (p + 96).toU256.toBytes ∧ Grown m M p (p + 96) ∧ Held M (p + 96) p (encodeAmount v) := by
  have h := encoded (k := 32) (p' := p + 96) (t := Nat.toU256 3 <<< 249) (w := reverse v.toU256) (tag := 6) (xs := natToBytesLE v 32) (s := [])
    (Q := fun r => ∃ M, r = .returned ⟨[p.toU256], M⟩ ∧ Grown m M p (p + 96) ∧ Held M (p + 96) p (encodeAmount v))
    hf (natToBytesLE_length ..) (by omega) (by decide +kernel)
    (fun i hi => by rw [natToBytesLE_getD _ _ _ hi, ← getD_reverse _ hi, reverse_reverse, toNat_word hv]) (by omega) hp
    (fun M h1 h2 => ⟨M, rfl, h1, h2⟩)
  obtain ⟨M, h, h'⟩ := h
  injection h with h
  injection h with _ h
  exact ⟨M, h.symm, h'⟩

/-- **An amount's value**, made in free memory. -/
theorem amount_enter {v : Nat} (hf : Free m f) (hp : f + 128 < 2 ^ 64) (hv : v < 2 ^ 256)
    (hQ : ∀ M, Grown m M f (f + 96) → Held M (f + 96) f (encodeAmount v) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 124 ⟨v.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨M, e, g, h⟩ := amount_made hf (by omega) hv
  have r65 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 65) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [code 124, reverse_enter, hf.ptr, r65]
  exact e ▸ hQ M g h

/-- **`bytes.concat` of four strings.** -/
theorem four_text {a b c d : List UInt8} {A B C D : Nat} (hf : Free m f) (hp : f + (a.length + b.length + c.length + d.length) + 128 < 2 ^ 64)
    (ha : Held m f A a) (hb : Held m f B b) (hc : Held m f C c) (hd : Held m f D d)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + (a.length + b.length + c.length + d.length) + 63 → Held M f' f (a ++ (b ++ (c ++ d))) →
      Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 141 ⟨A.toU256 :: B.toU256 :: C.toU256 :: D.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have := ha.high; have := hb.high; have := hc.high; have := hd.high
  have r1 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M)
    (n := 32 + (a.length + b.length + c.length + d.length)) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  have e1 : (f + a.length + b.length + 32 + c.length + d.length).toU256 - f.toU256 = (32 + (a.length + b.length + c.length + d.length)).toU256 :=
    eq_word (by rw [U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]; omega)
  have e2 : (32 + (a.length + b.length + c.length + d.length)).toU256 + ~~~ Nat.toU256 31 = (a.length + b.length + c.length + d.length).toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add, toNat_word (by omega), toNat_word (by omega),
      Nat.lowBits_eq]; omega
  steps_mem [code 141, hf.ptr, ha.str.1, hb.str.1, hc.str.1, hd.str.1, wordAt_below, read_below, read_extend, e1, e2, r1, ha.read, hb.read, hc.read, hd.read]
  refine hQ _ (f + (32 + (a.length + b.length + c.length + d.length) + 31) / 32 * 32) (hf.grow (by omega) (by omega) ?_ ?_) (by omega) (Laid.held ?_ ?_ (by omega) (by simp only [List.length_append]; omega))
  · simp (disch := omega) only [wordAt_same]
  · unwritten
  · refine .append (b := f + a.length + 32) ?_ (.append (b := f + a.length + b.length + 32) ?_
      (.append (b := f + a.length + b.length + 32 + c.length) ?_ ?_ (by omega)) (by omega)) (by omega) <;> still_laid
  · simp (disch := omega) only [wordAt_other, wordAt_same, List.length_append, Nat.add_assoc]

/-- **`_amounts`**: a round's value. -/
theorem amounts_enter {x : Round} (hf : Free m f) (hp : f + 2 ^ 12 < 2 ^ 64) (hr : Four m r x.x x.y x.tx x.ty) (h1 : 128 ≤ r) (h2 : r + 128 ≤ f)
    (hx : Round.fieldsBounded x)
    (hQ : ∀ M f' p, Grown m M f f' → f' ≤ f + 2 ^ 10 → f ≤ p → Held M f' p (Encodable.encode x) → Q (.returned ⟨p.toU256 :: s, M⟩)) :
    Enter prog ctx 118 ⟨r.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨x, y, tx, ty⟩ := x
  obtain ⟨bx, by', btx, bty⟩ := hx
  have big {n : Nat} (h : n < 2 ^ 112) : n < 2 ^ 256 := by omega
  steps_mem [code 118, hr.one]
  refine amount_enter (f := f) hf.extend.free (by omega) (big bx) fun M1 g1 k1 => ?_
  have e1 := hf.extend.trans hf g1
  have hr1 := hr.same (e1.same.part (by omega) (by omega))
  steps_mem [hr1.two]
  refine amount_enter (f := f + 96) g1.free.extend.free (by omega) (big by') fun M2 g2 k2 => ?_
  have e2 := e1.trans hf (g1.free.extend.trans g1.free g2)
  have hr2 := hr.same (e2.same.part (by omega) (by omega))
  steps_mem [hr2.three]
  refine amount_enter (f := f + 96 + 96) g2.free.extend.free (by omega) (big btx) fun M3 g3 k3 => ?_
  have e3 := e2.trans hf (g2.free.extend.trans g2.free g3)
  have hr3 := hr.same (e3.same.part (by omega) (by omega))
  steps_mem [hr3.four]
  refine amount_enter (f := f + 96 + 96 + 96) g3.free.extend.free (by omega) (big bty) fun M4 g4 k4 => ?_
  have e4 := e3.trans hf (g3.free.extend.trans g3.free g4)
  have q1 := ((k1.grown (g1.free.extend.trans g1.free g2)).grown (g2.free.extend.trans g2.free g3)).grown (g3.free.extend.trans g3.free g4)
  have q2 := (k2.grown (g2.free.extend.trans g2.free g3)).grown (g3.free.extend.trans g3.free g4)
  have q3 := k3.grown (g3.free.extend.trans g3.free g4)
  steps_mem []
  refine four_text e4.free (by simp only [amount_length]; omega) q1 q2 q3 k4 fun M f' g' h' k => ?_
  steps_mem []
  simp only [amount_length] at h'
  exact hQ _ _ _ (e4.trans hf g') (by omega) (by omega) k

/-- **`_poolValue`**. -/
theorem pool_enter {p r : Nat} {q : Pool} (hf : Free m f) (hp : f + 2 ^ 13 < 2 ^ 64) (h : PoolAt m f p r q) (hx : Round.fieldsBounded q.round)
    (bx : q.owedX < 2 ^ 256) (by' : q.owedY < 2 ^ 256)
    (hQ : ∀ M f' v, Grown m M f f' → f' ≤ f + 2 ^ 11 → f ≤ v → Held M f' v (Encodable.encode q) → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 117 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have := h.low; have := h.after; have := h.high; have := q.number.toNat_lt
  steps_mem [code 117, h.pool.one, low64]
  refine made_enter (f := f) hf.extend.free (by omega) (by omega) fun M1 g1 k1 => ?_
  have e1 := hf.extend.trans hf g1
  have hr1 := h.same (e1.same.part (by omega) (by omega))
  steps_mem [hr1.pool.two]
  refine amounts_enter (f := f + 64) (r := r) g1.free.extend.free (by omega) (hr1.last.same Same.extend) (by omega) (by omega) hx fun M2 f2 v2 g2 l2 l2' k2 => ?_
  have e2 := e1.trans hf (g1.free.extend.trans g1.free g2)
  have := g2.le
  have hr2 := h.same (e2.same.part (by omega) (by omega))
  steps_mem [hr2.pool.three]
  refine amount_enter (f := f2) g2.free.extend.free (by omega) bx fun M3 g3 k3 => ?_
  have e3 := e2.trans hf (g2.free.extend.trans g2.free g3)
  have hr3 := h.same (e3.same.part (by omega) (by omega))
  steps_mem [hr3.pool.four]
  refine amount_enter (f := f2 + 96) g3.free.extend.free (by omega) by' fun M4 g4 k4 => ?_
  have e4 := e3.trans hf (g3.free.extend.trans g3.free g4)
  have q1 := ((k1.grown (g1.free.extend.trans g1.free g2)).grown (g2.free.extend.trans g2.free g3)).grown (g3.free.extend.trans g3.free g4)
  have q2 := (k2.grown (g2.free.extend.trans g2.free g3)).grown (g3.free.extend.trans g3.free g4)
  have q3 := k3.grown (g3.free.extend.trans g3.free g4)
  steps_mem []
  refine four_text e4.free (by simp only [amount_length, num_length, round_length]; omega) q1 q2 q3 k4 fun M f' g' h' k => ?_
  steps_mem []
  simp only [amount_length, num_length, round_length] at h'
  exact hQ _ _ _ (e4.trans hf g') (by omega) (by omega) k

end Knomosis.StepLaws
