-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Reserve

/-! # The round that runs -/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open LegalKernel.Swaps LegalKernel.FaultProof.StepVMCoherence

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f k n signer pos p r : Nat} {xs : Bytes}
  {cs : Nat → Raw × Bytes} {room : Prop} [Decidable room]

/-- The stack while an order is priced. -/
def pricing (l a p C source orders : Nat) (ret : U256) (s : List U256) : List U256 :=
  l.toU256 :: a.toU256 :: p.toU256 :: (C + 128).toU256 :: C.toU256 :: source.toU256 :: orders.toU256 :: Nat.toU256 420 :: ret :: s

/-- The pool once an order of round `now` runs: its last round is closed if it is over. -/
def Running (St : Prop) (now : UInt64) (X Y : Nat) (q q' : Pool) : Prop :=
  St ∧ q.close.fits ∧ q' = { q.close with number := now, round := ⟨X - q.close.owedX, Y - q.close.owedY, 0, 0⟩ } ∨
    ¬ St ∧ q.number = now ∧ q' = q

/-- **A new round** of `x` and `y`. -/
theorem fresh_enter {l a u rx ox oy x y C source orders : Nat} (hf : Free m f) (hff : f + 128 < 2 ^ 64) (hq : Four m p u rx ox oy) (hp : 128 ≤ p) (hpf : p + 128 ≤ f)
    (go : ∀ M, Free M (f + 128) → Four M p u f ox oy → Four M f x y 0 0 → Same m M 96 (p - 96) → Enter prog ctx 138 ⟨pricing l a p C source orders ret s, M⟩ Q) :
    Enter prog ctx 284 ⟨y.toU256 :: x.toU256 :: pricing l a p C source orders ret s, m⟩ Q := by
  have := hf.low
  have at52 {M q} : Ends prog ctx t_38af_c138 ⟨q, M⟩ Q ↔ Enter prog ctx 138 ⟨q, M⟩ Q := (code 138).symm
  steps_mem [code 284, pricing, ↓at52, hf.ptr, four_enter hff]
  refine go _ ⟨?_, by omega, hff, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ?_
  rotate_right
  · unwritten
  all_goals simp (disch := omega) only [wordAt_other, wordAt_same, wordAt_extend, hf.zero, hq.one, hq.three, hq.four]

/-- **The rest of a new round**, once what is left of resource 0 is known. -/
theorem started_enter {l a u rx ox oy x Y : Nat} {C source orders : Nat} (h : Question ctx k xs signer pos cs n room) (hl : l = xs.length) (hn : n ≤ 64)
    (hj : ∀ i < n, (cs i).1.1.toNat < 256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25) (hY : Owns cs n 1 Y) (hYb : Y < 2 ^ 256) (hoy : oy < 2 ^ 256)
    (hf : Free m f) (hff : f < 2 ^ 36 + 2 ^ 26) (hq : Four m p u rx ox oy) (hp : 128 ≤ p) (hpf : p + 128 ≤ f)
    (go : ∀ M f' r', Free M f' → f' < 2 ^ 37 → p + 128 ≤ r' → r' + 128 ≤ f' → Four M p u r' ox oy → Four M r' x (Y - oy) 0 0 → Same m M 96 (p - 96) →
      Enter prog ctx 138 ⟨pricing l a p C source orders ret s, M⟩ Q) :
    Enter prog ctx 137 ⟨n.toU256 :: (cellsAt l).toU256 :: x.toU256 :: pricing l a p C source orders ret s, m⟩ Q := by
  subst hl
  have := hf.low
  steps_mem [code 137, pricing]
  refine owned_enter h rfl hn hj hY fun j hjn hx => ?_
  have hne : j.toU256.eqCheck (~~~ Nat.toU256 0) = 0 := U256.eqCheck_eq_zero_iff.2 fun e => by
    rw [show ~~~ Nat.toU256 0 = Nat.toU256 (2 ^ 256 - 1) by decide +kernel, word_inj (by omega) (by omega)] at e; omega
  have := h.high j hjn; have := h.short; have := hlen j hjn
  steps_mem [hne, h.opened hjn, h.string hjn]
  refine copy_enter hf (by omega) (by omega) (by omega) (by omega) fun M2 k2 e2 => ?_
  steps_mem []
  rw [slice_bytes (h.held j hjn) (by omega)] at e2
  refine decode_enter e2 (by omega) (by omega) (fun hz => absurd (hz.symm.trans hx) (by simp)) fun Y' M3 hx' s3 => ?_
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  have k3 := grown_after hf k2 s3
  have num3 := hq.same (k3.same.part (by omega) (by omega))
  have at122 {M q} : Ends prog ctx t_3889_c137 ⟨q, M⟩ Q ↔ Enter prog ctx 284 ⟨q, M⟩ Q := (code 284).symm
  steps_mem [num3.four, yes_gt, yes_not, yes_eq_zero, not_not]
  have k4 := k3.free.extend (a := p + 96) (n := 32)
  have done (y : Nat) (e : Y - oy = y) :
      Enter prog ctx 284 ⟨y.toU256 :: x.toU256 :: pricing xs.length a p C source orders ret s, M3.extend (p + 96) 32⟩ Q :=
    fresh_enter k4.free (by omega) (num3.same Same.extend) hp (by omega) fun M h1 h2 h3 h4 =>
      go M _ _ h1 (by omega) (by omega) (Nat.le_refl _) h2 (e ▸ h3) ((k3.same.part (by omega) (by omega)).trans (Same.extend.trans h4))
  split
  · rw [less_words (by omega) (by omega) (by omega)]
    steps [↓at122]
    exact done _ rfl
  · exact done 0 (by omega)

/-- **The round that runs.** -/
theorem run_enter {St : Prop} [Decidable St] {now : UInt64} {l a C source orders X Y : Nat} {q : Pool}
    (h : Question ctx k xs signer pos cs n room) (hl : l = xs.length) (hn : n ≤ 64) (hj : ∀ i < n, (cs i).1.1.toNat < 256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (hX : Owns cs n 0 X) (hY : Owns cs n 1 Y) (hXb : X < 2 ^ 256) (hYb : Y < 2 ^ 256)
    (hf : Free m f) (hff : f < 2 ^ 36) (hq : PoolAt m f p r q) (hb : Pool.fieldsBounded q)
    (no : (∀ q', ¬ Running St now X Y q q') → ∀ M, Free M f → Same m M 96 (p - 96) → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : ∀ q', Running St now X Y q q' → ∀ M f' r', Free M f' → f' < 2 ^ 37 → PoolAt M f' p r' q' → Same m M 96 (p - 96) →
      Enter prog ctx 138 ⟨pricing l a p C source orders ret s, M⟩ Q) :
    Enter prog ctx 136 ⟨yes St :: now.toNat.toU256 :: (cellsAt l).toU256 :: n.toU256 :: pricing l a p C source orders ret s, m⟩ Q := by
  subst hl
  have := now.toNat_lt; have := q.number.toNat_lt
  have := hf.low
  have := hq.low; have := hq.after; have := hq.high
  by_cases hS : St
  swap
  · steps_mem [code 136, pricing, hS, yes_false, hq.pool.one, low64, sub_zero]
    refine check (p := ¬ q.number = now) (by rw [U256.eqCheck_eq_zero_iff, ne_eq]; exact not_congr ((sub_zero (by omega) (by omega)).trans UInt64.toNat_inj)) (fun hc => ?_) fun hc => ?_
    · exact go q (.inr ⟨hS, not_not.1 hc, rfl⟩) _ f r hf.extend.free (by omega) (hq.same Same.extend) Same.extend
    · exact no (fun q' h' => h'.elim (fun e => hS e.1) fun e => hc e.2.1) _ hf.extend.free Same.extend
  steps_mem [code 136, pricing, hS, yes_true]
  refine shut_enter hf (by omega) hq hb (fun hno M hM => ?_) fun hfit M g1 g2 g3 g4 => ?_
  · steps_mem []
    exact no (fun q' h' => h'.elim (fun e => hno e.2.1) fun e => e.1 hS) M ⟨(hM.wordAt (by omega) (by omega)).trans hf.ptr, hf.low, hf.top, (hM.wordAt (by omega) (by omega)).trans hf.zero⟩
      (hM.part (by omega) (by omega))
  steps_mem []
  obtain ⟨num, l1, l2⟩ : Four (M.write p now.toNat.toU256.toBytes) p now.toNat f q.close.owedX q.close.owedY ∧ Free (M.write p now.toNat.toU256.toBytes) (f + 128) ∧
      Same m (M.write p now.toNat.toU256.toBytes) 96 (p - 96) := by
    refine ⟨⟨wordAt_same rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [wordAt_other (by omega)]; exact g2.pool.two
    · rw [wordAt_other (by omega)]; exact g2.pool.three
    · rw [wordAt_other (by omega)]; exact g2.pool.four
    · exact ⟨by rw [wordAt_other (by omega)]; exact g1.ptr, g1.low, g1.top, by rw [wordAt_other (by omega)]; exact g1.zero⟩
    · exact g3.trans (by untouched)
  generalize M.write p now.toNat.toU256.toBytes = M1 at *
  refine owned_enter h rfl hn hj hX fun j hjn hx => ?_
  have hne : j.toU256.eqCheck (~~~ Nat.toU256 0) = 0 := U256.eqCheck_eq_zero_iff.2 fun e => by
    rw [show ~~~ Nat.toU256 0 = Nat.toU256 (2 ^ 256 - 1) by decide +kernel, word_inj (by omega) (by omega)] at e; omega
  have := h.high j hjn; have := h.short; have := hlen j hjn
  steps_mem [hne, h.opened hjn, h.string hjn]
  refine copy_enter l1 (by omega) (by omega) (by omega) (by omega) fun M2 k2 e2 => ?_
  steps_mem []
  rw [slice_bytes (h.held j hjn) (by omega)] at e2
  refine decode_enter e2 (by omega) (by omega) (fun hz => absurd (hz.symm.trans hx) (by simp)) fun X' M3 hx' s3 => ?_
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  have k3 := grown_after l1 k2 s3
  have num3 := num.same (k3.same.part (by omega) (by omega))
  have at51 {M q} : Ends prog ctx t_384a_c137 ⟨q, M⟩ Q ↔ Enter prog ctx 137 ⟨q, M⟩ Q := (code 137).symm
  steps_mem [num3.three, yes_gt hXb hfit.1, yes_not, yes_eq_zero, not_not]
  have k4 := k3.free.extend (a := p + 64) (n := 32)
  have done (x : Nat) (e : X - q.close.owedX = x) :
      Enter prog ctx 137 ⟨n.toU256 :: (cellsAt xs.length).toU256 :: x.toU256 :: pricing xs.length a p C source orders ret s, M3.extend (p + 64) 32⟩ Q :=
    started_enter h rfl hn hj hlen hY hYb hfit.2 k4.free (by omega) (num3.same Same.extend) (by omega) (by omega) fun M f' r' h1 h2 h3 h4 h5 h6 h7 =>
      go _ (.inl ⟨hS, hfit, rfl⟩) M f' r' h1 h2 ⟨h5, e ▸ h6, by omega, h3, h4⟩ (l2.trans ((k3.same.part (by omega) (by omega)).trans (Same.extend.trans h7)))
  split
  · rw [less_words (by omega) hfit.1 (by omega)]
    steps [↓at51]
    exact done _ rfl
  · exact done 0 (by omega)

end Knomosis.StepLaws
