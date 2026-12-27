-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Amounts
import Knomosis.StepLaws.Closing

/-!
Knomosis.StepLaws.Made: the values that `KnomosisStepLaws` writes for the
pool, a round and an order (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws
open Knomosis.StepVMRoot hiding prog code
open LegalKernel LegalKernel.Encoding LegalKernel.Swaps

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f p r : Nat} {q : Pool}

/-- **`bytes.concat` of four strings.** -/
theorem four_text {a b c d : List UInt8} {A B C D : Nat} (hf : Free m f) (hp : f + (a.length + b.length + c.length + d.length) + 128 < 2 ^ 64)
    (ha : Held m f A a) (hb : Held m f B b) (hc : Held m f C c) (hd : Held m f D d)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + (a.length + b.length + c.length + d.length) + 63 → Held M f' f (a ++ (b ++ (c ++ d))) →
      Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 324 ⟨A.toU256 :: B.toU256 :: C.toU256 :: D.toU256 :: ret :: s, m⟩ Q := by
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
  steps_mem [code 324, hf.ptr, ha.str.1, hb.str.1, hc.str.1, hd.str.1, wordAt_below, read_below, read_extend, e1, e2, r1, ha.read, hb.read, hc.read, hd.read]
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
    Enter prog ctx 281 ⟨r.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨x, y, tx, ty⟩ := x
  obtain ⟨bx, by', btx, bty⟩ := hx
  have big {n : Nat} (h : n < 2 ^ 112) : n < 2 ^ 256 := by omega
  steps_mem [code 281, hr.one]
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
    Enter prog ctx 280 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have := h.low; have := h.after; have := h.high; have := q.number.toNat_lt
  steps_mem [code 280, h.pool.one, low64]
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
