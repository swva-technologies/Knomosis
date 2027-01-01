-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Rounds
import Knomosis.StepLaws.Rules
import Knomosis.StepLaws.Tally

/-!
Knomosis.StepLaws.EffectValid: `_effectValid` says what `Effect.valid` does
(MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}

gather_of 32 351 gather351 a b
gather_on 8 350 gather350
gather_of 32 335 gather335
gather_of 8 333 gather333

/-- The loop that reads an allowance's period. -/
theorem gather334 {w r : U256} (k : Nat) : ∀ i, i + k = 8 →
    (Enter prog ctx 334 ⟨i.toU256 :: gather w i :: r :: w :: s, m⟩ Q ↔ Enter prog ctx 334 ⟨Nat.toU256 8 :: gather w 8 :: r :: w :: s, m⟩ Q) := by
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = 8 := by omega
    exact Iff.rfl
  | succ k ih =>
    intro i hi
    rw [← ih (i + 1) (by omega), gather, code 334]
    generalize gather w i = g
    have hlt : ¬ i.toU256.ltCheck (Nat.toU256 8) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
      rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
    steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)]

/-- The word that holds `each * count`, if one does. -/
theorem product_word {each count : Nat} (b4 : each < 2 ^ 256) (b5 : count < 2 ^ 64) (h0 : count ≠ 0) :
    (((each * count).toU256 / count.toU256).eqCheck each.toU256 = StepVMRoot.yes (each * count < 2 ^ 256)) := by
  have e1 : (each * count).toU256 = (each * count % 2 ^ 256).toU256 := eq_word (by
    rw [U256.toNat_toU256, Nat.lowBits_eq])
  have hm : each * count % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hd := Nat.lt_of_le_of_lt (Nat.div_le_self (each * count % 2 ^ 256) count) hm
  rw [e1, word_div hm (by omega) h0, yes_eq hd b4]
  refine yes_congr ⟨fun hq => ?_, fun hq => ?_⟩
  · have := Nat.div_mul_le_self (each * count % 2 ^ 256) count
    rw [hq] at this; exact Nat.lt_of_le_of_lt this hm
  · rw [Nat.mod_eq_of_lt hq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h0)]

set_option maxRecDepth 4000 in
/-- **`paidAmount`** of shares: the sum, or 0 where a word does not hold it. -/
theorem sharesPaid_enter {each count : Nat} (h : BytesIn ctx d xs) (h2 : Tagged xs 18 0 8 6) (h4 : Tagged xs 36 6 32 each)
    (h5 : Tagged xs 69 0 8 count) (hQ : Q (.returned ⟨(if each * count < 2 ^ 256 then each * count else 0).toU256 :: s, m⟩)) :
    Enter prog ctx 332 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have b4 := h4.1
  have b5 := h5.1
  simp only [Nat.reduceMul] at b4 b5
  have loop1 {q : St} : Ends prog ctx t_52c5_c332 q Q ↔ Enter prog ctx 351 q Q :=
    (Enter.of (show prog[351]? = some t_52c5_c332 from rfl)).symm
  have loop2 {q : St} : Ends prog ctx t_52fe_c351 q Q ↔ Enter prog ctx 350 q Q :=
    (Enter.of (show prog[350]? = some t_52fe_c351 from rfl)).symm
  obtain ⟨p1, p2, p3, p4, p5⟩ := h4.seen h (by omega)
  obtain ⟨q1, q2, q3, q4, q5⟩ := h5.seen h (by omega)
  simp only [Nat.reduceAdd] at p2 p4 p5 q2 q4 q5
  have z6 : Nat.toU256 6 - Nat.toU256 6 = 0 := by decide +kernel
  have hlt : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  steps [code 332, readUint18_at h h2, low64 (show 6 < 2 ^ 64 by omega), p1, p2, p3, z6, ↓loop1]
  refine (gather351 32 0 rfl).2 ?_
  steps_mem [code 351, hlt, p5, q1, q2, q3, ↓loop2]
  refine (gather350 8 0 rfl).2 ?_
  steps_mem [code 350, last_turn, q5, low64 b5, low64' b5, yes_zero (show count < 2 ^ 256 by omega), yes_not, yes_eq_zero, not_not]
  rw [show gather (Bytes.toU256 (List.sliceD ctx.calldata (d + Nat.toU256 37).toNat 32 0)) 32 = each.toU256 from p4, Nat.toU256_mul_toU256]
  by_cases h0 : count = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rwa [Nat.mul_zero, ite_eq_left (by decide)] at hQ
  rw [ite_eq_right h0]
  steps_mem [code 330, code 187, yes_zero (show count < 2 ^ 256 by omega), yes_not, yes_eq_zero, h0, product_word b4 b5 h0, not_not,
    not_false_eq_true]
  by_cases hq : each * count < 2 ^ 256
  · rw [ite_eq_left hq] at hQ ⊢; exact hQ
  · rw [ite_eq_right hq] at hQ ⊢; exact hQ

/-- What the fields of a proposed allowance are. -/
theorem allowance_fields {room number n : UInt64} {t : Agents.AllowanceTerms} (ht : t.perPeriod < 2 ^ 256)
    (hx : xs = Encoding.Codec.roomAction.encodeFields (.propose room number (.allowance n t))) :
    Tagged xs 87 6 32 t.perPeriod ∧ Tagged xs 120 0 8 t.period.toNat := by
  have e : xs = num room.toNat ++ (num number.toNat ++ (num 5 ++ (num n.toNat ++ (num t.resource.toNat ++ (num t.recipient.toNat ++
    (encodeAmount t.perPayment ++ (encodeAmount t.perPeriod ++ (num t.period.toNat ++ num t.last.toNat)))))))) := hx
  rw [has_all] at e
  simp only [has_both, num_length, amount_length, Nat.zero_add, Nat.reduceAdd] at e
  obtain ⟨⟨-, -, -, -, -, -, -, h1, h2, -⟩, -⟩ := e
  exact ⟨⟨ht, h1⟩, ⟨t.period.toNat_lt, h2⟩⟩

/-- What those of a proposed payment to all members are. -/
theorem shares_fields {room number r count w : UInt64} {each : Nat} (he : each < 2 ^ 256)
    (hx : xs = Encoding.Codec.roomAction.encodeFields (.propose room number (.shares r each count w))) :
    Tagged xs 18 0 8 6 ∧ Tagged xs 36 6 32 each ∧ Tagged xs 69 0 8 count.toNat := by
  have e : xs = num room.toNat ++ (num number.toNat ++ (num 6 ++ (num r.toNat ++ (encodeAmount each ++ (num count.toNat ++ num w.toNat))))) := hx
  rw [has_all] at e
  simp only [has_both, num_length, amount_length, Nat.zero_add, Nat.reduceAdd] at e
  obtain ⟨⟨-, -, h1, -, h2, h3, -⟩, -⟩ := e
  exact ⟨⟨by decide, h1⟩, ⟨he, h2⟩, ⟨count.toNat_lt, h3⟩⟩

set_option maxRecDepth 4000 in
/-- **`_effectValid`** is `Effect.valid`. -/
theorem effectValid_enter {room number members : UInt64} {effect : Effect} (h : BytesIn ctx d xs) (he : Effect.fieldsBounded effect)
    (hx : xs = Encoding.Codec.roomAction.encodeFields (.propose room number effect))
    (hQ : Q (.returned ⟨StepVMRoot.yes (effect.valid members = true) :: s, m⟩)) :
    Enter prog ctx 248 ⟨(effectTag effect).toU256 :: d :: xs.length.toU256 :: members.toNat.toU256 :: ret :: s, m⟩ Q := by
  have bm := members.toNat_lt
  cases effect with
  | officers | payout | deal | agent =>
    simp only [effectTag]
    steps_mem [code 248, code 154, low64, low64']
    exact hQ
  | charter hash exit rule rule' =>
    have hs : hash.size = 32 := he
    have key : Has xs 97 (Encodable.encode rule ++ (Encodable.encode rule' ++ [])) := by
      rw [show xs = (num room.toNat ++ (num number.toNat ++ (num 0 ++ (Encodable.encode hash ++ Encodable.encode exit)))) ++
        (Encodable.encode rule ++ (Encodable.encode rule' ++ [])) by rw [hx]; simp only [List.append_assoc, List.append_nil]; rfl]
      exact has_after (by simp only [List.length_append, num_length, bytes_length, address_length, hs])
    obtain ⟨r1, h2⟩ := rule_of key
    have r2 := (rule_of h2).1
    simp only [effectTag]
    steps_mem [code 248, low64, low64', rule97_enter h r1, rule151_enter h r2, yes_eq_zero]
    by_cases g3 : rule.valid = true
    · simp only [g3, not_true_eq_false, ite_false]
      rwa [yes_congr (p := rule'.valid = true) (show _ ↔ (rule.valid && rule'.valid) = true by rw [g3, Bool.true_and])]
    · rw [ite_eq_left g3]
      rwa [yes_congr (q := Effect.valid members (.charter hash exit rule rule') = true) (by simp only [Effect.valid, g3, Bool.false_and])]
  | allowance n t =>
    obtain ⟨t1, t2⟩ := allowance_fields he.2 hx
    have b1 := t1.1
    have b2 := t2.1
    simp only [Nat.reduceMul] at b1 b2
    have z6 : Nat.toU256 6 - Nat.toU256 6 = 0 := by decide +kernel
    have hlt : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
    have loop1 {q : St} : Ends prog ctx t_43fa_c248 q Q ↔ Enter prog ctx 335 q Q :=
      (Enter.of (show prog[335]? = some t_43fa_c248 from rfl)).symm
    have loop2 {q : St} : Ends prog ctx t_4443_c335 q Q ↔ Enter prog ctx 334 q Q :=
      (Enter.of (show prog[334]? = some t_4443_c335 from rfl)).symm
    obtain ⟨p1, p2, p3, p4, p5⟩ := t1.seen h (by omega)
    obtain ⟨q1, q2, q3, q4, q5⟩ := t2.seen h (by omega)
    simp only [Nat.reduceAdd] at p2 p4 p5 q2 q4 q5
    simp only [effectTag]
    steps [code 248, low64 (show 5 < 2 ^ 64 by omega), low64' (show 5 < 2 ^ 64 by omega), p1, p2, p3, z6, ↓loop1]
    refine (gather335 32 0 rfl).2 ?_
    steps_mem [code 335, hlt, p4, p5, yes_zero b1, yes_not, yes_eq_zero, not_not]
    have ht : Effect.valid members (.allowance n t) = true ↔ t.perPeriod = 0 ∨ ¬ t.period.toNat = 0 := by
      simp only [Effect.valid, Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
      rw [show (0 : UInt64).toNat = 0 from rfl, Nat.pos_iff_ne_zero]
    by_cases g : t.perPeriod = 0
    · rw [ite_eq_left g]
      rwa [yes_congr (iff_of_true g (ht.2 (.inl g)))]
    · rw [ite_eq_right g]
      have z0 : Nat.toU256 (UInt8.toNat 0) = 0 := by decide +kernel
      steps_mem [q1, q2, q3, z0, ↓loop2]
      refine (gather334 7 1 rfl).2 ?_
      steps_mem [code 334, last_turn, q4, q5, low64 b2, low64' b2, yes_zero (show t.period.toNat < 2 ^ 256 by omega), yes_not]
      rwa [yes_congr (q := Effect.valid members (.allowance n t) = true) (by rw [ht]; simp only [g, false_or])]
  | shares r each count w =>
    obtain ⟨t1, t2, t3⟩ := shares_fields he hx
    have b1 : each < 2 ^ 256 := t2.1
    have b3 := t3.1
    simp only [Nat.reduceMul] at b3
    have loop1 {q : St} : Ends prog ctx t_4372_c248 q Q ↔ Enter prog ctx 333 q Q :=
      (Enter.of (show prog[333]? = some t_4372_c248 from rfl)).symm
    obtain ⟨p1, p2, p3, p4, p5⟩ := t3.seen h (by omega)
    simp only [Nat.reduceAdd] at p2 p4 p5
    simp only [effectTag]
    steps [code 248, low64 (show 6 < 2 ^ 64 by omega), low64' (show 6 < 2 ^ 64 by omega), p1, p2, p3, ↓loop1]
    refine (gather333 8 0 rfl).2 ?_
    steps_mem [code 333, last_turn, p4, p5, low64 b3, low64' b3, low64 bm, low64' bm, yes_eq (show members.toNat < 2 ^ 256 by omega) (show count.toNat < 2 ^ 256 by omega),
      yes_eq (show count.toNat < 2 ^ 256 by omega) (show members.toNat < 2 ^ 256 by omega), yes_eq_zero, not_not]
    have ht : Effect.valid members (.shares r each count w) = true ↔
        count.toNat = members.toNat ∧ ¬ count.toNat = 0 ∧ ¬ each = 0 ∧ each * count.toNat < 2 ^ 256 := by
      simp only [Effect.valid, Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_inj, and_assoc,
        show Laws.maxAmount = 2 ^ 256 by decide +kernel]
      rw [show (0 : UInt64).toNat = 0 from rfl, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero]
    by_cases g : count.toNat = members.toNat
    · have gp : 0 < each * count.toNat ↔ ¬ count.toNat = 0 ∧ ¬ each = 0 := by
        rw [Nat.pos_iff_ne_zero, ne_eq, Nat.mul_eq_zero, not_or, and_comm]
      have hp : (if each * count.toNat < 2 ^ 256 then each * count.toNat else 0) < 2 ^ 256 := by split <;> first | assumption | decide
      have hv : ¬ (if each * count.toNat < 2 ^ 256 then each * count.toNat else 0) = 0 ↔ Effect.valid members (.shares r each count w) = true := by
        rw [ht]
        split <;> rename_i hq
        · rw [show (¬ each * count.toNat = 0) ↔ _ from Nat.pos_iff_ne_zero.symm.trans gp]; exact ⟨fun h => ⟨g, h.1, h.2, hq⟩, fun h => ⟨h.2.1, h.2.2.1⟩⟩
        · simp_all
      first | rw [ite_eq_right (not_not.2 g)] | rw [ite_eq_right (not_not.2 g.symm)]
      refine sharesPaid_enter h t1 t2 t3 ?_
      steps_mem [code 155, code 154, yes_zero hp, yes_not]
      rwa [yes_congr hv]
    · first | rw [ite_eq_left g] | rw [ite_eq_left (Ne.symm g)]
      steps_mem [code 154]
      first | rwa [yes_congr (q := Effect.valid members (.shares r each count w) = true) (by rw [ht]; omega)] | trace_state

end Knomosis.StepLaws
