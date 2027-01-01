-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.OrderLaw

/-! # A settlement -/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open LegalKernel.Swaps LegalKernel.FaultProof.StepVMCoherence

variable {e2 e3 e4 : U256}

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f p r : Nat} {xs : Bytes}

/-- **The fields of a settlement.** -/
structure SettleFields (xs : Bytes) (number source account out : Nat) : Prop where
  /-- The round. -/
  number : Has xs 0 (uint64BE number).data.toList
  /-- What the order paid in. -/
  source : Has xs 8 (uint64BE source).data.toList
  /-- Whose it is. -/
  account : Has xs 16 (uint64BE account).data.toList
  /-- What it is paid. -/
  out : Has xs 24 (uint256BE out).data.toList
  /-- There is no more. -/
  size : xs.length = 56

/-- The stack while a settlement is paid. -/
def paying (l a p t C orders : Nat) (ret : U256) (s : List U256) : List U256 :=
  l.toU256 :: Nat.toU256 420 :: Nat.toU256 0 :: p.toU256 :: a.toU256 :: orders.toU256 :: t.toU256 :: C.toU256 :: ret :: s

/-- The stack while a settlement is tested. -/
def settling (l a p t C orders number : Nat) (ret : U256) (s : List U256) : List U256 := number.toU256 :: paying l a p t C orders ret s

/-- The contract asks whether one of the values is empty. -/
local macro "asks" name:ident fn:num next:num tree:ident i:num : command => `(
  /-- **Whether this value is empty**, if nothing refused before. -/
  theorem $name {l a t C orders number : Nat} {P : Nat → Nat} {v : Nat → List UInt8} (T : Table m f C P v) (hff : f < 2 ^ 37)
      (hv : ∀ i < 12, (v i).length < 2 ^ 32) {c : Prop} [Decidable c]
      (go : ∀ M, Like m M → Enter prog ctx $next ⟨yes (c ∨ (v $i).length = 0) :: settling l a p t C orders number ret s, M⟩ Q) :
      Enter prog ctx $fn ⟨yes c :: settling l a p t C orders number ret s, m⟩ Q := by
    have := T.high
    have hp := T.ptr $i (by omega)
    have hl := (T.held $i (by omega)).str.1
    have := (T.held $i (by omega)).high; have := hv $i (by omega)
    have next {M q} : Ends prog ctx $tree ⟨q, M⟩ Q ↔ Enter prog ctx $next ⟨q, M⟩ Q := (code $next).symm
    simp only [Nat.reduceMul] at hp
    by_cases h : c
    · steps_mem [code $fn, settling, paying, h, yes_not, yes_eq_zero, not_true, not_false_eq_true, ite_true, ite_false, ↓next]
      have := go m fun _ _ _ => rfl
      rwa [yes_iff (iff_true_intro (.inl h))] at this
    · have go' (M : Memory) (hM : Like m M) := go M hM
      simp only [yes_iff (show (c ∨ (v $i).length = 0) ↔ (v $i).length = 0 by simp only [h, false_or])] at go'
      steps_mem [code $fn, settling, paying, h, yes_not, yes_eq_zero, not_true, not_false_eq_true, ite_true, ite_false, hp, hl, zero_test, ↓next]
      exact go' _ fun _ _ _ => rfl)

asks first_empty 130 131 t_1568_c29 4
asks second_empty 131 132 t_156f_c30 5
asks third_empty 132 133 t_1576_c31 6

set_option maxRecDepth 4000 in
/-- **A settlement's first tests.** -/
theorem test_enter {number source account out C a t orders : Nat} {now : UInt64} {P : Nat → Nat} {v : Nat → List UInt8}
    (hx : BytesIn ctx (Nat.toU256 420) xs) (F : SettleFields xs number source account out) (hn : number < 2 ^ 64) (hac : account < 2 ^ 64)
    (T : Table m f C P v) (hff : f < 2 ^ 37) (hv : ∀ i < 12, (v i).length < 2 ^ 32)
    (no : ¬ (number < now.toNat ∧ account ≠ 3 ∧ (v 4).length ≠ 0 ∧ (v 5).length ≠ 0 ∧ (v 6).length ≠ 0) → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : number < now.toNat → account ≠ 3 → (v 4).length ≠ 0 → (v 5).length ≠ 0 → (v 6).length ≠ 0 → ∀ M, Like m M →
      Enter prog ctx 31 ⟨yes False :: settling xs.length a p t C orders number ret s, M⟩ Q) :
    Enter prog ctx 212 ⟨C.toU256 :: p.toU256 :: t.toU256 :: orders.toU256 :: a.toU256 :: Nat.toU256 420 :: xs.length.toU256 :: now.toNat.toU256 ::
      ret :: s, m⟩ Q := by
  have := now.toNat_lt
  have hl := F.size
  have w16 := top_field hx F.account hac
  rw [toNat_word (by omega)] at w16
  have at42 {M q} : Ends prog ctx t_1561_c28 ⟨q, M⟩ Q ↔ Enter prog ctx 28 ⟨q, M⟩ Q := (code 28).symm
  have ff {ret : U256} {s : List U256} {Q : Res → Prop} : Enter prog ctx 301 ⟨Nat.toU256 420 :: Nat.toU256 56 :: e2 :: e3 :: e4 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨number.toU256 :: s, m⟩) :=
    hl ▸ first_field hx F.number hn
  have last (c : Prop) [Decidable c] (hc : c ↔ ¬ (number < now.toNat ∧ account ≠ 3)) :
      Enter prog ctx 28 ⟨yes c :: settling xs.length a p t C orders number ret s, m⟩ Q := by
    refine first_empty T hff hv fun M1 h1 => second_empty (T.grown (h1.grown T.free)) hff hv fun M2 h2 =>
      third_empty ((T.grown (h1.grown T.free)).grown (h2.grown (h1.free T.free))) hff hv fun M3 h3 => ?_
    have h4 := h1.trans (h2.trans h3)
    by_cases h : ((c ∨ (v 4).length = 0) ∨ (v 5).length = 0) ∨ (v 6).length = 0
    · rw [yes_iff (iff_true_intro h)]
      steps_mem [code 31, settling, paying, yes_eq_zero, not_true, ite_false]
      exact no (by rw [hc] at h; tauto) M3 h4
    · rw [yes_iff (iff_false_intro h)]
      rw [hc] at h
      exact go (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) M3 h4
  simp only [settling, paying, hl] at last
  steps_mem [code 212, ff, low64, low64', yes_lt, yes_gt, yes_not, yes_eq, yes_eq_zero, hl, w16, not_not, not_false_eq_true, ite_true, ↓at42]
  split
  · next h => exact last _ ⟨fun h1 h2 => h1 h2.1, fun _ => h⟩
  · next h => exact last _ ⟨fun h1 h2 => h2.2 h1.symm, fun h1 => by_contra fun h2 => h1 ⟨not_not.1 h, fun e => h2 e.symm⟩⟩

/-- The pool as a settlement of round `number` finds it: closed, if the round was its last. -/
def Pool.over (q : Pool) (number : Nat) : Pool := if q.number.toNat = number then q.close else q

set_option maxRecDepth 4000 in
/-- **The round's end**, if a settlement is the first to see it. -/
theorem over_enter {l a t C orders number : Nat} {q : Pool} (hn : number < 2 ^ 64) (hf : Free m f) (hff : f < 2 ^ 37) (hq : PoolAt m f p r q) (hb : Pool.fieldsBounded q)
    (no : ¬ (Pool.over q number).fits → ∀ M, Free M f → Same m M 96 (p - 96) → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : (Pool.over q number).fits → ∀ M f' r', Free M f' → f ≤ f' → f' < 2 ^ 38 → PoolAt M f' p r' (Pool.over q number) → Same m M 96 (p - 96) →
      Same m M (p + 128) (f - (p + 128)) → Enter prog ctx 32 ⟨yes False :: paying l a p t C orders ret s, M⟩ Q) :
    Enter prog ctx 31 ⟨yes False :: settling l a p t C orders number ret s, m⟩ Q := by
  have := q.number.toNat_lt
  have := hf.low; have := hq.low; have := hq.after; have := hq.high
  have at46 {M q} : Ends prog ctx t_158c_c32 ⟨q, M⟩ Q ↔ Enter prog ctx 32 ⟨q, M⟩ Q := (code 32).symm
  steps_mem [code 31, settling, paying, yes_eq_zero, not_false_eq_true, ite_true, hq.pool.one, low64, yes_eq, yes_not, ↓at46]
  split
  · next h =>
    rw [yes_iff (iff_false_intro h)]
    have e : Pool.over q number = q := ite_eq_right h
    rw [e] at no go
    exact go hb.2 _ f r hf.extend.free (Nat.le_refl _) (by omega) (hq.same Same.extend) Same.extend Same.extend
  · next h =>
    have e : Pool.over q number = q.close := ite_eq_left (not_not.1 h)
    rw [e] at no go
    refine shut_enter hf.extend.free (by omega) (hq.same Same.extend) hb (fun hc M hM => ?_) fun hc M h1 h2 h3 h4 => ?_
    · steps_mem [↓at46, code 32]
      refine no hc _ ⟨(hM.wordAt (by omega) (by omega)).trans hf.extend.free.ptr, hf.low, hf.top, (hM.wordAt (by omega) (by omega)).trans hf.extend.free.zero⟩ ?_
      exact Same.extend.trans (hM.part (by omega) (by omega))
    · steps_mem [↓at46]
      exact go hc _ _ _ h1 (by omega) (by omega) h2 (Same.extend.trans h3) (Same.extend.trans h4)

set_option maxRecDepth 8000 in
/-- **What the order gets.** -/
theorem due_enter {number account out a t C orders : Nat} {source : LegalKernel.ResourceId} {R : Round}
    (hx : BytesIn ctx (Nat.toU256 420) xs) (F : SettleFields xs number source.toNat account out) (hob : out < 2 ^ 256) (hr : Four m t R.x R.y R.tx R.ty)
    (hb : Round.fieldsBounded R) (ha : a < 2 ^ 112) (ht : t < 2 ^ 38)
    (go : ∀ M, Like m M → Enter prog ctx 237 ⟨(R.out source a).toU256 :: yes (source.toNat = 0) :: p.toU256 :: out.toU256 :: orders.toU256 :: t.toU256 ::
      C.toU256 :: ret :: s, M⟩ Q) :
    Enter prog ctx 32 ⟨yes False :: paying xs.length a p t C orders ret s, m⟩ Q := by
  have := source.toNat_lt
  have hl := F.size
  have w24 := word_field hx F.out hob
  rw [toNat_word (by omega)] at w24
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have ff {ret : U256} {s : List U256} {Q : Res → Prop} : Enter prog ctx 280 ⟨Nat.toU256 420 :: Nat.toU256 56 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨source.toNat.toU256 :: s, m⟩) :=
    hl ▸ second_field hx F.source source.toNat_lt
  steps_mem [code 32, paying, yes_eq_zero, not_false_eq_true, ite_true, hl, ff, w24, yes_gt, zero_test]
  have at120 {M q} : Ends prog ctx t_15b7_c32 ⟨q, M⟩ Q ↔ Enter prog ctx 237 ⟨q, M⟩ Q := (code 237).symm
  have wx : @LT.lt Nat _ R.x _ := b1
  have wy : @LT.lt Nat _ R.y _ := b2
  have wtx : @LT.lt Nat _ R.tx _ := b3
  have wty : @LT.lt Nat _ R.ty _ := b4
  simp only [sizeLimit] at wx wy wtx wty
  refine price_enter hr (by omega) (Nat.lt_trans b1 (by decide)) (Nat.lt_trans b2 (by decide)) (Nat.lt_trans b3 (by decide)) (Nat.lt_trans b4 (by decide)) fun M hM => ?_
  steps_mem [yes_eq_zero, yes_not, zero_test, not_not, payment_enter ha, ↓at120]
  have go := go M hM
  split
  · next h => rwa [Round.out, ite_eq_left (UInt64.toNat_inj.1 h)] at go
  · next h => rwa [Round.out, ite_eq_right fun e => h (congrArg UInt64.toNat e)] at go

/-- **The round's new record**, and no order. -/
theorem order_emptied {f' a C : Nat} {P : Nat → Nat} {v : Nat → List UInt8} {x : List UInt8} (h : Table m f C P v) (g : Grown m m' f f')
    (hx : Held m' f' a x) (ha : f ≤ a) (hf' : f' < 2 ^ 40)
    (go : ∀ M P', Table M (f' + 32) C P' (upd (upd v 5 x) 6 []) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 33 ⟨a.toU256 :: C.toU256 :: ret :: s, m'⟩ Q := by
  have := h.low; have := h.high; have := g.le
  have t := h.set (i := 5) (by omega) g hx (.inl ha)
  have r32 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 32) (ret := r) (s := s') (Q := Q') (p := f') (by omega)
  steps_mem [code 33, t.free.ptr, r32]
  exact go _ _ (t.clear (i := 6) (by omega) (by omega))

set_option maxRecDepth 8000 in
/-- **The three new values of a settlement.** -/
theorem settled_enter {t C : Nat} {R : Round} {orders : UInt64} {q : Pool} {P : Nat → Nat} {v : Nat → List UInt8}
    (h : Table m f C P v) (hff : f < 2 ^ 38) (hq : PoolAt m f p r q) (hb : Pool.fieldsBounded q) (hr : Four m t R.x R.y R.tx R.ty)
    (hR : Round.fieldsBounded R)
    (ht : p ≤ t) (ht' : t + 128 ≤ f) (hC : C + 384 ≤ p)
    (go : ∀ M f' P', f' < 2 ^ 39 →
      Table M f' C P' (upd (upd (upd v 4 (Encodable.encode q)) 5 (if orders = 1 then [] else Encodable.encode (⟨R, orders - 1⟩ : RoundRecord))) 6 []) →
        Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 234 ⟨p.toU256 :: Nat.toU256 5603 :: orders.toNat.toU256 :: t.toU256 :: C.toU256 :: ret :: s, m⟩ (Then prog ctx t_15e3_c237 Q) := by
  have := h.low; have := h.free.low; have := hq.low; have := hq.after; have := hq.high; have := orders.toNat_lt
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine pool_enter h.free (by omega) hq hb1 hb2 hb3 fun M1 f1 v1 e1 l1 l1' k1 => ?_
  have := e1.le
  have t1 := h.set (i := 4) (by omega) e1 k1 (.inl l1')
  have r1 := (hr.same (e1.same.part (by omega) (by omega))).same (m' := M1.write (C + 128) v1.toU256.toBytes) (by unwritten)
  steps_mem [low64]
  have hw : Nat.toU256 1 - orders.toNat.toU256 = 0 ↔ orders = 1 := by
    rw [sub_zero (by omega) (by omega)]; exact ⟨fun h => UInt64.toNat_inj.1 h.symm, fun h => h ▸ rfl⟩
  have at47 {M q} : Ends prog ctx t_160d_c33 ⟨q, M⟩ Q ↔ Enter prog ctx 33 ⟨q, M⟩ Q := (code 33).symm
  split
  · next h1 =>
    rw [e1.free.ptr]
    have r32 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      room_enter (ctx := ctx) (m := M) (n := 32) (ret := r) (s := s') (Q := Q') (p := f1) (by omega)
    steps_mem [r32, ↓at47]
    refine order_emptied (f' := f1 + 32) (x := []) t1 ⟨⟨?_, by omega, by omega, ?_⟩, Nat.le_add_right _ _, ?_⟩ ((show Laid _ (f1 + 32) [] from fun i hi => absurd hi (Nat.not_lt_zero i)).held ?_ (by omega) (Nat.le_refl _)) (Nat.le_refl _) (by omega) fun M P' hM => ?_
    · simp (disch := omega) only [wordAt_other, wordAt_same]
    · simp (disch := omega) only [wordAt_other, wordAt_extend, e1.free.zero]
    · unwritten
    · exact wordAt_same rfl
    · exact go M (f1 + 32 + 32) P' (by omega) (by rwa [ite_eq_left (hw.1 h1)])
  · next h1 =>
    have := (orders - 1).toNat_lt
    have e : (~~~ Nat.toU256 0 + orders.toNat.toU256).and (Nat.toU256 1 <<< 64 - Nat.toU256 1) = (orders - 1).toNat.toU256 := by
      rw [and_mask, U256.toNat_add, show (~~~ Nat.toU256 0).toNat = 2 ^ 256 - 1 by decide +kernel, toNat_word (by omega), Nat.lowBits_eq, UInt64.toNat_sub,
        show (1 : UInt64).toNat = 1 from rfl]
      congr 1; omega
    refine amounts_enter t1.free (by omega) r1 (by omega) (by omega) hR fun M2 f2 v2 e2 l2 l2' k2 => ?_
    have t2 := t1.grown e2
    have := e2.le
    steps_mem [e]
    refine made_enter (f := f2) t2.free (by omega) (by omega) fun M3 e3 k3 => ?_
    have t3 := t2.grown e3
    have k2' := k2.grown e3
    steps_mem []
    refine concat_enter (p := f2 + 64) (a := Encodable.encode R) (b := num (orders - 1).toNat) t3.free (by rw [round_length, num_length]; omega) (text_of k2'.str) (text_of k3.str) (by omega) (by omega)
      (by rw [round_length]; have := k2'.high; rw [round_length] at this; omega) (by rw [num_length]; omega) fun M4 f4 e4 l4 l4' k4 => ?_
    rw [round_length, num_length] at l4 l4'
    steps_mem [↓at47]
    refine order_emptied t3 e4 ⟨str_of k4, by omega, by rw [List.length_append, round_length, num_length]; omega⟩ (Nat.le_refl _) (by omega) fun M P' hM => ?_
    exact go M (f4 + 32) P' (by omega) (by rw [ite_eq_right fun e => h1 (hw.2 e)]; exact hM)

set_option maxRecDepth 8000 in
/-- **What the pool still owes**, and the new values. -/
theorem owed_enter {f1 due out t C : Nat} {source : LegalKernel.ResourceId} {R : Round} {orders : UInt64} {q : Pool} {P : Nat → Nat} {v : Nat → List UInt8}
    (h : Table m' f1 C P v) (hs : Same m' m 96 (p - 96)) (hf1 : f1 ≤ p) (hf : Free m f) (hff : f < 2 ^ 38) (hq : PoolAt m f p r q) (hb : Pool.fieldsBounded q) (hfit : q.fits)
    (hr : Four m t R.x R.y R.tx R.ty) (hR : Round.fieldsBounded R) (ht : p + 128 ≤ t) (ht' : t + 128 ≤ f) (hd : due < 2 ^ 256) (ho : out < 2 ^ 256)
    (no : ¬ (out = due ∧ (q.pay source out).isSome) → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : out = due → ∀ q', q.pay source out = some q' → ∀ M f' P', f' < 2 ^ 39 →
      Table M f' C P' (upd (upd (upd v 4 (Encodable.encode q')) 5 (if orders = 1 then [] else Encodable.encode (⟨R, orders - 1⟩ : RoundRecord))) 6 []) →
        Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 237 ⟨due.toU256 :: yes (source.toNat = 0) :: p.toU256 :: out.toU256 :: orders.toNat.toU256 :: t.toU256 :: C.toU256 :: ret :: s, m⟩ Q := by
  have := h.low; have := h.high; have := h.free.low; have := hq.low; have := hq.after; have := hq.high; have := orders.toNat_lt
  obtain ⟨hb1, hb2, hb3⟩ := hb
  have wx : @LT.lt Nat _ q.owedX _ := hfit.1
  have wy : @LT.lt Nat _ q.owedY _ := hfit.2
  simp only [LegalKernel.Laws.maxAmount] at wx wy
  have h0 : source.toNat = 0 ↔ source = 0 := ⟨fun h => UInt64.toNat_inj.1 h, fun h => h ▸ rfl⟩
  -- One of the debts is made smaller.
  have tail {k x : Nat} {q' : Pool} (hk : k = 64 ∨ k = 96) (hp : q.pay source out = some q') (hq' : PoolAt ((m.extend (p + k) 32).write (p + k) x.toU256.toBytes) f p r q')
      (hb' : Pool.fieldsBounded q') (hdue : out = due) :
      Enter prog ctx 234 ⟨p.toU256 :: Nat.toU256 5603 :: orders.toNat.toU256 :: t.toU256 :: C.toU256 :: ret :: s, (m.extend (p + k) 32).write (p + k) x.toU256.toBytes⟩
        (Then prog ctx t_15e3_c237 Q) := by
    have hs : Same m' ((m.extend (p + k) 32).write (p + k) x.toU256.toBytes) 96 (p - 96) := hs.trans (by unwritten)
    refine settled_enter (h.grown ⟨⟨?_, by omega, hf.top, ?_⟩, by omega, hs.part (by omega) (by omega)⟩) hff hq' hb' (hr.same (by unwritten)) hR (by omega) ht' (by omega)
      (go hdue q' hp)
    · simp (disch := omega) only [wordAt_other, wordAt_extend, hf.ptr]
    · simp (disch := omega) only [wordAt_other, wordAt_extend, hf.zero]
  have hs0 : (yes (source.toNat = 0)).eqCheck 0 = 0 ↔ source.toNat = 0 := by rw [U256.eqCheck_eq_zero_iff, ne_eq, yes_eq_zero, not_not]
  steps_mem [code 237, hs0, yes_eq_zero, not_not, hq.pool.three, hq.pool.four, sub_zero ho hd, gt_zero ho hb2, gt_zero ho hb3]
  split
  · next e =>
    split
    · next hs =>
      split
      · next hle =>
        steps_mem [less_words hb3 ho hle]
        refine tail (q' := { q with owedY := q.owedY - out }) (.inr rfl) (by rw [Pool.pay, ite_eq_left (h0.1 hs), ite_eq_left hle]) ⟨⟨?_, ?_, ?_, ?_⟩, hq.last.same (by unwritten), hq.low, hq.after, hq.high⟩
          ⟨hb1, hb2, Nat.lt_of_le_of_lt (Nat.sub_le ..) hb3⟩ e
        all_goals simp (disch := omega) only [wordAt_other, wordAt_same, wordAt_extend, hq.pool.one, hq.pool.two, hq.pool.three]
      · next hle =>
        steps_mem [code 21]
        exact no (by rw [Pool.pay, ite_eq_left (h0.1 hs), ite_eq_right hle]; simp) _ fun _ _ _ => rfl
    · next hs =>
      split
      · next hle =>
        steps_mem [less_words hb2 ho hle]
        refine tail (q' := { q with owedX := q.owedX - out }) (.inl rfl) (by rw [Pool.pay, ite_eq_right (fun e => hs (h0.2 e)), ite_eq_left hle]) ⟨⟨?_, ?_, ?_, ?_⟩, hq.last.same (by unwritten), hq.low, hq.after, hq.high⟩
          ⟨hb1, Nat.lt_of_le_of_lt (Nat.sub_le ..) hb2, hb3⟩ e
        all_goals simp (disch := omega) only [wordAt_other, wordAt_same, wordAt_extend, hq.pool.one, hq.pool.two, hq.pool.four]
      · next hle =>
        steps_mem [code 21]
        exact no (by rw [Pool.pay, ite_eq_right (fun e => hs (h0.2 e)), ite_eq_right hle]; simp) _ fun _ _ _ => rfl
  · next e =>
    steps_mem [code 34]
    exact no (fun h => e h.1) _ fun _ _ _ => rfl

/-- **A settlement applies**, and `q'` is the pool after it. -/
structure Settles (v : Nat → List UInt8) (now : UInt64) (number : Nat) (source : LegalKernel.ResourceId) (account out : Nat)
    (q : Pool) (R : Round) (a : Nat) (q' : Pool) : Prop where
  /-- The round is over. -/
  early : number < now.toNat
  /-- The reserve is not paid. -/
  trader : account ≠ 3
  /-- There is a pool. -/
  pool : (v 4).length ≠ 0
  /-- There is a round. -/
  round : (v 5).length ≠ 0
  /-- There is an order. -/
  order : (v 6).length ≠ 0
  /-- What the round owes can be written down. -/
  fits : (Pool.over q number).fits
  /-- It is what the round pays the order. -/
  due : out = R.out source a
  /-- It is owed. -/
  pays : (Pool.over q number).pay source out = some q'

/-- A round pays an amount that fits a word. -/
theorem out_lt {R : Round} (hR : Round.fieldsBounded R) (source : LegalKernel.ResourceId) {a : Nat} (ha : a < 2 ^ 112) : R.out source a < 2 ^ 256 := by
  obtain ⟨b1, b2, b3, b4⟩ := hR
  have wx : @LT.lt Nat _ R.x _ := b1
  have wy : @LT.lt Nat _ R.y _ := b2
  have wtx : @LT.lt Nat _ R.tx _ := b3
  have wty : @LT.lt Nat _ R.ty _ := b4
  simp only [sizeLimit] at wx wy wtx wty
  have key {n : Nat} (d : Nat) (hn : n < 2 ^ 128) : a * n * paidBps / d < 2 ^ 256 := by
    have : a * n < 2 ^ 240 := by rw [show 2 ^ 240 = 2 ^ 112 * 2 ^ 128 from rfl]; exact Nat.mul_lt_mul'' ha hn
    refine Nat.lt_of_le_of_lt (Nat.div_le_self ..) ?_
    simp only [paidBps]; omega
  unfold Round.out
  split
  · exact key _ (show R.num < 2 ^ 128 by unfold Round.num; simp only [LegalKernel.Amount] at *; omega)
  · exact key _ (show R.den < 2 ^ 128 by unfold Round.den; simp only [LegalKernel.Amount] at *; omega)

/-- The pool a settlement finds fits its record. -/
theorem Pool.over_bounded {q : Pool} {number : Nat} (hb : Pool.fieldsBounded q) (hf : (Pool.over q number).fits) : Pool.fieldsBounded (Pool.over q number) := by
  refine ⟨?_, hf.1, hf.2⟩
  unfold Pool.over
  split
  · exact ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  · exact hb.1

set_option maxRecDepth 4000 in
/-- **`_settle`.** -/
theorem settle_run {number account out C a f1 : Nat} {source : LegalKernel.ResourceId} {now orders : UInt64} {q : Pool} {R : Round} {P : Nat → Nat} {v : Nat → List UInt8}
    (hx : BytesIn ctx (Nat.toU256 420) xs) (F : SettleFields xs number source.toNat account out) (hnb : number < 2 ^ 64) (hac : account < 2 ^ 64) (hob : out < 2 ^ 256)
    (t : Table m' f1 C P v) (hs : Same m' m 96 (p - 96)) (hf1 : f1 ≤ p) (hv : ∀ i < 12, (v i).length < 2 ^ 32) (hf : Free m f) (hff : f < 2 ^ 36) (hq : PoolAt m f p (p + 128) q)
    (hb : Pool.fieldsBounded q) (hr : Four m (p + 256) R.x R.y R.tx R.ty) (hR : Round.fieldsBounded R) (hpf : p + 384 ≤ f) (ha : a < 2 ^ 112)
    (no : (∀ q', ¬ Settles v now number source account out q R a q') → ∀ M f' P', f' < 2 ^ 39 → Table M f' C P' v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : ∀ q', Settles v now number source account out q R a q' → ∀ M f' P', f' < 2 ^ 39 →
      Table M f' C P' (upd (upd (upd v 4 (Encodable.encode q')) 5 (if orders = 1 then [] else Encodable.encode (⟨R, orders - 1⟩ : RoundRecord))) 6 []) →
        Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 212 ⟨C.toU256 :: p.toU256 :: (p + 256).toU256 :: orders.toNat.toU256 :: a.toU256 :: Nat.toU256 420 :: xs.length.toU256 :: now.toNat.toU256 ::
      ret :: s, m⟩ Q := by
  have := t.low; have := t.high; have := t.free.low
  have := hq.low; have := hq.after; have := hq.high
  have hs0 := hs
  -- A refusal leaves the values as they were.
  have out' {M : Memory} {f' : Nat} (hM : Free M f') (hle : f1 ≤ f') (hf' : f' < 2 ^ 39) (hs : Same m M 96 (p - 96))
      (hno : ∀ q', ¬ Settles v now number source account out q R a q') : Q (.returned ⟨Nat.toU256 0 :: s, M⟩) :=
    no hno M f' P hf' (t.grown ⟨hM, hle, (hs0.trans hs).part (by omega) (by omega)⟩)
  refine test_enter hx F hnb hac (t.grown ⟨hf, by omega, hs.part (by omega) (by omega)⟩ : Table m f C P v) (by omega) hv
    (fun hc M hM => out' (hM.free hf) (by omega) (by omega) (hM.part (by omega) (by omega)) fun q' o => hc ⟨o.early, o.trader, o.pool, o.round, o.order⟩)
    fun h1 h2 h3 h4 h5 M1 l1 => ?_
  have s1 : Same m M1 96 (p - 96) := l1.part (by omega) (by omega)
  refine over_enter hnb (l1.free hf) (by omega) ⟨hq.pool.like l1 (by omega), hq.last.like l1 (by omega), hq.low, hq.after, hq.high⟩ hb
    (fun hc M hM hs => out' hM (by omega) (by omega) (s1.trans hs) fun q' o => hc o.fits) fun c1 M2 f2 r2 fr2 b2 b2' hq2 s2 s2' => ?_
  have := hq2.after; have := hq2.high
  have s3 := s1.trans s2
  have hr2 := (hr.like l1 (by omega)).same (s2'.part (by omega) (by omega))
  refine due_enter hx F hob hr2 hR ha (by omega) fun M3 l3 => ?_
  have s4 := s3.trans (l3.part (by omega) (by omega))
  refine owed_enter t (hs0.trans s4) hf1 (l3.free fr2) b2' ⟨hq2.pool.like l3 (by omega), hq2.last.like l3 (by omega), hq2.low, hq2.after, hq2.high⟩
    (Pool.over_bounded hb c1) c1 (hr2.like l3 (by omega)) hR (by omega) (by omega) (out_lt hR source ha) hob
    (fun hc M hM => out' (hM.free (l3.free fr2)) (by omega) (by omega) (s4.trans (hM.part (by omega) (by omega))) fun q' o => hc ⟨o.due, by rw [o.pays]; rfl⟩)
    fun d1 q' d2 => go q' ⟨h1, h2, h3, h4, h5, c1, d1, d2⟩

end Knomosis.StepLaws
