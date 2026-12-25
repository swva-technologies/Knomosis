-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Copies
import Knomosis.StepLaws.Tally

/-!
Knomosis.StepLaws.Enacting: the law that enacts a proposal, from the deployed
bytes (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}
  {f C : Nat} {P : Nat → Nat} {now : Turn} {signer : ActorId} {c : RoomCells}

/-- One flag or the other. -/
theorem yes_or {p q : Prop} [Decidable p] [Decidable q] : (StepVMRoot.yes p).or (StepVMRoot.yes q) = StepVMRoot.yes (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [StepVMRoot.yes, hp, hq, or_true, or_false, ite_true, ite_false] <;> decide +kernel

/-- A quotient. -/
theorem word_div {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h0 : b ≠ 0) : a.toU256 / b.toU256 = (a / b).toU256 := by
  have : b.toU256 ≠ 0 := fun h => h0 ((word_inj hb (by omega)).1 (h.trans word_zero.symm))
  have hd := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  refine eq_word ?_
  rw [U256.toNat_div this, toNat_word ha, toNat_word hb]

/-- A test that two words are equal. -/
theorem flag_eq (a b : U256) : a.eqCheck b = StepVMRoot.yes (a = b) := by
  by_cases h : a = b <;> simp only [U256.eqCheck, StepVMRoot.yes, h, ite_true, ite_false] <;> decide +kernel

/-- **A product**, checked. -/
theorem mul_enter {x y : Nat} {ret : U256} (h : x * y < 2 ^ 256) (hx : x < 2 ^ 256) :
    Enter prog ctx 111 ⟨x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(x * y).toU256 :: s, m⟩) := by
  steps_mem [code 111, Nat.toU256_mul_toU256]
  refine iff_of_eq (ite_eq_left ?_)
  rw [zero_test hx, flag_eq (_ / _), yes_or, yes_not, yes_eq_zero, not_not]
  by_cases h0 : x = 0
  · exact .inr h0
  · exact .inl (by rw [word_div h hx h0, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h0)])

/-- One of a proposal's numbers, read. -/
theorem tally_word {p : Proposal} {v : Nat → List UInt8} (t : Table m f C P v) (hv : v 2 = cellBytes (some p)) {e k : Nat}
    (hE : (Encodable.encode p.effect).length = e) (i : Nat) (hi : i < 12) (hk : k = P 2 + (18 + e) + 15 + 9 * i) :
    (reverse (m.wordAt k)).toNat % 2 ^ 64 = (tally p)[i]'(by rw [tally_length]; exact hi) := by
  have h := num_word (t.held 2 (by omega)).str (hv ▸ tally_at p i hi)
  rwa [hE, show P 2 + 33 + (e + 9 * i) = k by omega] at h

/-- One flag for one fact. -/
theorem yes_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : StepVMRoot.yes p = StepVMRoot.yes q := by
  simp only [StepVMRoot.yes, h]

/-- Reading changes no string. -/
macro "still_table " t:term : tactic => `(tactic| ((repeat with_reducible apply Table.extend); exact $t))

/-- When a proposal passes, over its numbers. -/
theorem passes_iff {p : Proposal} : p.passes = true ↔ (tally p)[0]'(by rw [tally_length]; decide) * (tally p)[7]'(by rw [tally_length]; decide) ≤
      10000 * ((tally p)[8]'(by rw [tally_length]; decide) + (tally p)[9]'(by rw [tally_length]; decide) + (tally p)[10]'(by rw [tally_length]; decide)) ∧
    (tally p)[1]'(by rw [tally_length]; decide) * ((tally p)[8]'(by rw [tally_length]; decide) + (tally p)[9]'(by rw [tally_length]; decide)) <
      10000 * (tally p)[8]'(by rw [tally_length]; decide) ∧ (tally p)[2]'(by rw [tally_length]; decide) ≤ (tally p)[8]'(by rw [tally_length]; decide) := by
  unfold Proposal.passes
  refine Iff.trans (Bool.and_eq_true_iff) (Iff.trans (and_congr Bool.and_eq_true_iff Iff.rfl) ?_)
  rw [and_assoc]
  exact and_congr decide_eq_true_iff (and_congr decide_eq_true_iff decide_eq_true_iff)

set_option maxRecDepth 4000 in
/-- The least number of approvals. -/
theorem least_enter {A n2 n8 l e : Nat} {q : Prop} [Decidable q] {x w y z : U256} (hA : A + 65 < 2 ^ 64) (hl : l = 18 + e) (he : e ≤ 187)
    (a2 : (reverse (m.wordAt (A + 33))).toNat % 2 ^ 64 = n2) (b8 : n8 < 2 ^ 64) :
    Enter prog ctx 39 ⟨x :: n8.toU256 :: StepVMRoot.yes q :: w :: A.toU256 :: y :: z :: l.toU256 :: e.toU256 :: s, m⟩ Q ↔
      Enter prog ctx 33 ⟨A.toU256 :: w :: StepVMRoot.yes (¬ (q ∧ n2 ≤ n8)) :: y :: z :: l.toU256 :: e.toU256 :: s, if q then m.extend (A + 33) 32 else m⟩ Q := by
  have at40 {q : St} : Ends prog ctx t_1436_c40 q Q ↔ Enter prog ctx 40 q Q := (code 40).symm
  steps_mem [code 39, ↓at40, sum_enter, Nat.toU256_mul_toU256, yes_gt, yes_lt, yes_eq_zero, yes_not, reverse_enter, and_mask, and_mask', a2, lit_sub']
  have at33 {q : St} : Ends prog ctx t_1202_c33 q Q ↔ Enter prog ctx 33 q Q := (code 33).symm
  by_cases h : q <;> simp only [h, show ¬ l < e by omega, not_true_eq_false, not_false_eq_true, ite_true, ite_false, true_and, false_and] <;>
    steps_mem [code 40, ↓at33, yes_not, Nat.not_lt]
  simp only [StepVMRoot.yes, not_false_eq_true]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- **`_passes`**: whether enough voted, and enough of them for it. -/
theorem passes_enter {p : Proposal} {v : Nat → List UInt8} {e : Nat} {w y z b : U256} (t : Table m f C P v) (hv : v 2 = cellBytes (some p))
    (hE : (Encodable.encode p.effect).length = e) (he : e ≤ 187) (hf : f + 2 ^ 16 < 2 ^ 64)
    (next : ∀ m', Table m' f C P v → Enter prog ctx 33 ⟨(P 2 + (18 + e)).toU256 :: w :: StepVMRoot.yes (¬ p.passes = true) :: (P 2).toU256 :: y ::
      (18 + e).toU256 :: e.toU256 :: z :: b :: s, m'⟩ Q) :
    Enter prog ctx 32 ⟨(P 2 + (18 + e)).toU256 :: w :: Nat.toU256 0 :: (P 2).toU256 :: y :: (18 + e).toU256 :: e.toU256 :: z :: b :: s, m⟩ Q := by
  obtain ⟨-, hlen, hh, hlo⟩ := t.length (i := 2) (by omega)
  rw [hv, proposal_length, hE] at hh
  have a0 := tally_word t hv hE 0 (by omega) (k := P 2 + (18 + e) + 15) (by omega)
  have a1 := tally_word t hv hE 1 (by omega) (k := P 2 + (18 + e) + 24) (by omega)
  have a2 := tally_word t hv hE 2 (by omega) (k := P 2 + (18 + e) + 33) (by omega)
  have a7 := tally_word t hv hE 7 (by omega) (k := P 2 + (18 + e) + 78) (by omega)
  have a8 := tally_word t hv hE 8 (by omega) (k := P 2 + (18 + e) + 87) (by omega)
  have a9 := tally_word t hv hE 9 (by omega) (k := P 2 + (18 + e) + 96) (by omega)
  have a10 := tally_word t hv hE 10 (by omega) (k := P 2 + (18 + e) + 105) (by omega)
  have hl := tally_length p
  have hpass : p.passes = true ↔ (tally p)[0] * (tally p)[7] ≤ 10000 * ((tally p)[8] + (tally p)[9] + (tally p)[10]) ∧
      (tally p)[1] * ((tally p)[8] + (tally p)[9]) < 10000 * (tally p)[8] ∧ (tally p)[2] ≤ (tally p)[8] := by
    exact passes_iff
  simp only [hpass] at next
  have hb (i : Nat) (h : i < (tally p).length) : (tally p)[i] < 2 ^ 64 := tally_lt p _ (List.getElem_mem _)
  have b0 := hb 0 (by rw [tally_length]; omega)
  have b1 := hb 1 (by rw [tally_length]; omega)
  have b2 := hb 2 (by rw [tally_length]; omega)
  have b7 := hb 7 (by rw [tally_length]; omega)
  have b8 := hb 8 (by rw [tally_length]; omega)
  have b9 := hb 9 (by rw [tally_length]; omega)
  have b10 := hb 10 (by rw [tally_length]; omega)
  clear hb hpass
  generalize (tally p)[0] = n0 at *
  generalize (tally p)[1] = n1 at *
  generalize (tally p)[2] = n2 at *
  generalize (tally p)[7] = n7 at *
  generalize (tally p)[8] = n8 at *
  generalize (tally p)[9] = n9 at *
  generalize (tally p)[10] = n10 at *
  have c1 : n0 * n7 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' b0 b7
  have c2 : n1 * (n8 + n9) < 2 ^ 64 * 2 ^ 65 := Nat.mul_lt_mul'' b1 (by omega)
  have at39 {q : St} : Ends prog ctx t_142f_c39 q Q ↔ Enter prog ctx 39 q Q := (code 39).symm
  steps_mem [code 32, ↓at39, yes_gt, yes_lt, sub_lit, yes_eq_zero, yes_not, reverse_enter, and_mask, and_mask', a0, a1, a2, a7, a8, a9, a10, sum_enter, mul_enter,
    Nat.toU256_mul_toU256, word_div, Nat.mul_div_cancel_left, word_sub, Nat.sub_self]
  simp only [show ¬18 + e + 54 < e by omega, show ¬18 + e + 63 < e by omega, show ¬18 + e + 45 < e by omega, show ¬18 + e + 72 < e by omega,
    show ¬18 + e - 9 < e by omega, not_false_eq_true, ite_true]
  have hA : P 2 + (18 + e) + 65 < 2 ^ 64 := by omega
  by_cases g : n0 * n7 ≤ 10000 * (n8 + n9 + n10)
  · simp only [Nat.not_lt.2 g, not_false_eq_true, not_true_eq_false, ite_false]
    refine (least_enter hA rfl he (by simpa only [wordAt_extend] using a2) b8).2 ?_
    refine Table.enter (P := P) (v := v) (C := C) (f := f) (by split <;> still_table t) fun M t1 => ?_
    rw [yes_iff (show _ ↔ ¬ (n0 * n7 ≤ 10000 * (n8 + n9 + n10) ∧ n1 * (n8 + n9) < 10000 * n8 ∧ n2 ≤ n8) by simp only [g, true_and])]
    exact next M t1
  · simp only [Nat.not_le.1 g, not_false_eq_true, not_true_eq_false, ite_true]
    refine (least_enter hA rfl he (by simpa only [wordAt_extend] using a2) b8).2 ?_
    refine Table.enter (P := P) (v := v) (C := C) (f := f) (by split <;> still_table t) fun M t1 => ?_
    rw [yes_iff (show _ ↔ ¬ (n0 * n7 ≤ 10000 * (n8 + n9 + n10) ∧ n1 * (n8 + n9) < 10000 * n8 ∧ n2 ≤ n8) by simp only [g, false_and])]
    exact next M t1

/-- When a proposal may be enacted, over its numbers. -/
theorem enactable_iff {p : Proposal} : p.enactable now = true ↔ (tally p)[6]'(by rw [tally_length]; decide) + (tally p)[3]'(by rw [tally_length]; decide) +
      (tally p)[4]'(by rw [tally_length]; decide) ≤ now.toNat ∧ now.toNat < (tally p)[6]'(by rw [tally_length]; decide) +
      (tally p)[3]'(by rw [tally_length]; decide) + (tally p)[4]'(by rw [tally_length]; decide) + (tally p)[5]'(by rw [tally_length]; decide) := by
  unfold Proposal.enactable
  exact Iff.trans Bool.and_eq_true_iff (and_congr decide_eq_true_iff decide_eq_true_iff)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- **`_enactable`**: whether the notice is over and the last turn is not. -/
theorem enactable_enter {p : Proposal} {v : Nat → List UInt8} {e : Nat} {y z b : U256} {bad : Prop} [Decidable bad] (t : Table m f C P v)
    (hv : v 2 = cellBytes (some p)) (hE : (Encodable.encode p.effect).length = e) (he : e ≤ 187) (hf : f + 2 ^ 16 < 2 ^ 64)
    (next : ∀ m' x x', Table m' f C P v → Enter prog ctx 34 ⟨x :: x' :: StepVMRoot.yes (¬ (¬ bad ∧ p.enactable now = true)) :: (P 2).toU256 :: y ::
      (18 + e).toU256 :: e.toU256 :: z :: b :: s, m'⟩ Q) :
    Enter prog ctx 33 ⟨(P 2 + (18 + e)).toU256 :: now.toNat.toU256 :: StepVMRoot.yes bad :: (P 2).toU256 :: y :: (18 + e).toU256 :: e.toU256 :: z :: b :: s, m⟩ Q := by
  obtain ⟨-, hlen, hh, hlo⟩ := t.length (i := 2) (by omega)
  rw [hv, proposal_length, hE] at hh
  have a3 := tally_word t hv hE 3 (by omega) (k := P 2 + (18 + e) + 42) (by omega)
  have a4 := tally_word t hv hE 4 (by omega) (k := P 2 + (18 + e) + 51) (by omega)
  have a5 := tally_word t hv hE 5 (by omega) (k := P 2 + (18 + e) + 60) (by omega)
  have a6 := tally_word t hv hE 6 (by omega) (k := P 2 + (18 + e) + 69) (by omega)
  have hl := tally_length p
  have ln := now.toNat_lt
  simp only [enactable_iff] at next
  have hb (i : Nat) (h : i < (tally p).length) : (tally p)[i] < 2 ^ 64 := tally_lt p _ (List.getElem_mem _)
  have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega)
  have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega)
  clear hb
  generalize (tally p)[3] = n3 at *
  generalize (tally p)[4] = n4 at *
  generalize (tally p)[5] = n5 at *
  generalize (tally p)[6] = n6 at *
  generalize now.toNat = T at *
  have at34 {q : St} : Ends prog ctx t_1209_c34 q Q ↔ Enter prog ctx 34 q Q := (code 34).symm
  have at38 {q : St} : Ends prog ctx t_1326_c38 q Q ↔ Enter prog ctx 38 q Q := (code 38).symm
  steps_mem [code 33, code 38, ↓at34, ↓at38, yes_gt, yes_lt, yes_eq_zero, yes_not, reverse_enter, and_mask, and_mask', a3, a4, a5, a6, sum_enter,
    Nat.mod_eq_of_lt ln]
  by_cases g : bad
  · simp only [g, not_true_eq_false, not_false_eq_true, ite_true]
    refine Table.enter t fun M t1 => ?_
    rw [yes_iff (show _ ↔ ¬ (¬ bad ∧ n6 + n3 + n4 ≤ T ∧ T < n6 + n3 + n4 + n5) by simp only [g, not_true_eq_false, false_and, not_false_eq_true])]
    exact next M _ _ t1
  simp only [g, not_false_eq_true, not_true_eq_false, ite_false, show ¬18 + e + 36 < e by omega, show ¬18 + e + 9 < e by omega,
    show ¬18 + e + 18 < e by omega, show ¬18 + e + 27 < e by omega, ite_true]
  by_cases k : T < n6 + n3 + n4
  · simp only [k, not_true_eq_false, not_false_eq_true, ite_true]
    refine Table.enter (P := P) (v := v) (C := C) (f := f) (by still_table t) fun M t1 => ?_
    rw [yes_iff (show _ ↔ ¬ (¬ bad ∧ n6 + n3 + n4 ≤ T ∧ T < n6 + n3 + n4 + n5) by simp only [Nat.not_le.2 k, false_and, and_false, not_false_eq_true])]
    exact next M _ _ t1
  · simp only [k, not_true_eq_false, not_false_eq_true, ite_false]
    refine Table.enter (P := P) (v := v) (C := C) (f := f) (by still_table t) fun M t1 => ?_
    rw [yes_iff (show _ ↔ ¬ (¬ bad ∧ n6 + n3 + n4 ≤ T ∧ T < n6 + n3 + n4 + n5) by
      simp only [Nat.not_lt.1 k, g, not_false_eq_true, true_and])]
    exact next M _ _ t1

/-- A word that ends before a write. -/
theorem word_before {a k : Nat} {ys : Bytes} (h : k + 32 ≤ a) : (m.write a ys).wordAt k = m.wordAt k :=
  (Same.write (.inl h) : Same m (m.write a ys) k 32).wordAt (Nat.le_refl _) (Nat.le_refl _)

/-- A byte beside a write. -/
theorem byte_beside {a k : Nat} {ys : Bytes} (h : k < a ∨ a + ys.length ≤ k) : (m.write a ys).byteAt k = m.byteAt k :=
  (Same.write (by omega) : Same m (m.write a ys) k 1) k (Nat.le_refl _) (by omega)

/-- **A part of a string written over** by as many bytes. -/
theorem str_patch {p : Nat} {a x y b : List UInt8} (h : Str m p (a ++ (x ++ b))) (hy : y.length = x.length) :
    Str (m.write (p + 32 + a.length) y) p (a ++ (y ++ b)) := by
  have hl : (a ++ (y ++ b)).length = (a ++ (x ++ b)).length := by simp only [List.length_append, hy]
  refine ⟨by rw [hl, word_before (by omega), h.1], fun t ht => ?_⟩
  rw [hl] at ht
  have ho := h.2 t ht
  simp only [List.length_append] at ht
  rcases Nat.lt_or_ge t a.length with t1 | t1
  · rw [byte_beside (by omega), ho, List.getD_append _ _ _ _ t1, List.getD_append _ _ _ _ t1]
  · rw [List.getD_append_right _ _ _ _ t1] at ho ⊢
    rcases Nat.lt_or_ge (t - a.length) y.length with t2 | t2
    · rw [Memory.byteAt_write_in (by omega) (by omega), List.getD_append _ _ _ _ t2]
      congr 1; omega
    · rw [List.getD_append_right _ _ _ _ (by omega)] at ho ⊢
      rw [byte_beside (by omega), ho, hy]

/-- **A part of one string written over**: the others stay. -/
theorem Table.patch {i q : Nat} {v : Nat → List UInt8} {a x y b : List UInt8} (h : Table m f C P v)
    (hi : i < 7) (hv : v i = a ++ (x ++ b)) (hy : y.length = x.length) (h0 : 0 < x.length) (hq : q = P i + 32 + a.length) :
    Table (m.write q y) f C P (upd v i (a ++ (y ++ b))) := by
  subst hq
  have hl : (a ++ (y ++ b)).length = (v i).length := by simp only [hv, List.length_append, hy]
  have hh := h.held i hi
  have hlv : (v i).length = a.length + (x.length + b.length) := by simp only [hv, List.length_append]
  have hPi : C + 224 ≤ P i := (h.place i hi).resolve_left fun e => by rw [e.2] at hlv; simp at hlv; omega
  have h1 := hh.high
  have h2 := h.low
  have hlu : ∀ j, (upd v i (a ++ (y ++ b)) j).length = (v j).length := fun j => by
    unfold upd; split
    · next e => rw [e, hl]
    · rfl
  refine ⟨⟨?_, h.free.low, h.free.top, ?_⟩, h.low, h.high, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj l hl' hjl => ?_⟩
  · rw [word_before (by omega)]; exact h.free.ptr
  · rw [word_before (by omega)]; exact h.free.zero
  · rw [word_before (by omega)]; exact h.ptr j hj
  · refine ⟨?_, (h.held j hj).low, by rw [hlu]; exact (h.held j hj).high⟩
    by_cases e : j = i
    · subst e
      simp only [upd, ite_true]
      have hs := hh.str
      rw [hv] at hs
      exact str_patch hs hy
    · have := h.apart j hj i hi e
      have hs : Same m (m.write (P i + 32 + a.length) y) (P j) (32 + (v j).length) := .write (by
        rcases h.place j hj with ⟨e, e'⟩ | this
        · rw [e, e']; exact .inl (by simp; omega)
        · omega)
      simp only [upd, ite_eq_right e]
      exact (h.held j hj).str.same hs
  · have := h.place j hj
    by_cases e : j = i
    · subst e; exact .inr hPi
    · simpa only [upd, ite_eq_right e] using this
  · rw [hlu, hlu]; exact h.apart j hj l hl' hjl

/-- **The mark** that a proposal was enacted. -/
theorem mark_enter {p : Proposal} {v : Nat → List UInt8} {e : Nat} {w1 w2 w3 w4 w5 w6 : U256} (t : Table m f C P v) (hv : v 2 = cellBytes (some p))
    (hE : (Encodable.encode p.effect).length = e) (hf : f + 2 ^ 16 < 2 ^ 64)
    (next : ∀ M, Table M f C P (upd v 2 (cellBytes (some { p with outcome := .enacted }))) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 35 ⟨w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: (P 2 + (18 + e) + 114).toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨-, hlen, hh, hlo⟩ := t.length (i := 2) (by omega)
  rw [hv, proposal_length, hE] at hh
  steps_mem [code 35, reverse_enter]
  refine next _ ?_
  rw [show cellBytes (some ({ p with outcome := .enacted } : Proposal)) = Encodable.encode p.effect ++ nums ((tally p).set 11 1) from proposal_bytes _]
  exact t.tally (j := 2) (by omega) (by rw [hv, proposal_bytes]) (by rw [tally_length]; omega) (by omega) (by omega) (putWord_comm ..)

/-- What an officers effect does to a room's bytes. -/
theorem officers_split (r : Room) (reg st : ActorId) : ∃ x y b : List UInt8, x.length = 18 ∧ y.length = 18 ∧ cellBytes (some r) = x ++ b ∧
    cellBytes (some (r.enact (.officers reg st))) = y ++ b ∧ Encodable.encode (Effect.officers reg st) = num 1 ++ y := by
  refine ⟨num r.registrar.toNat ++ num r.steward.toNat, num reg.toNat ++ num st.toNat, Encodable.encode r.charterHash ++ (Encodable.encode r.exitAddress ++
    (Encodable.encode r.members ++ (Encodable.encode r.charterRule ++ Encodable.encode r.payoutRule))), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, num_length]
  · simp only [List.length_append, num_length]
  · simp only [cellBytes, List.append_assoc]; rfl
  · simp only [cellBytes, List.append_assoc]; rfl
  · rfl

/-- What a charter effect does to them. -/
theorem charter_split (r : Room) (h : ByteArray) (a : Bridge.EthAddress) (r1 r2 : VoteRule) (hr : r.charterHash.size = 32) (hs : h.size = 32) :
    ∃ A x y b u w : List UInt8, A.length = 18 ∧ x.length = 70 ∧ y.length = 70 ∧ b.length = 9 ∧ u.length = 108 ∧ w.length = 108 ∧
      cellBytes (some r) = A ++ (x ++ (b ++ u)) ∧ cellBytes (some (r.enact (.charter h a r1 r2))) = A ++ (y ++ (b ++ w)) ∧
      Encodable.encode (Effect.charter h a r1 r2) = num 0 ++ (y ++ w) := by
  refine ⟨num r.registrar.toNat ++ num r.steward.toNat, Encodable.encode r.charterHash ++ Encodable.encode r.exitAddress, Encodable.encode h ++ Encodable.encode a,
    num r.members.toNat, Encodable.encode r.charterRule ++ Encodable.encode r.payoutRule, Encodable.encode r1 ++ Encodable.encode r2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, num_length]
  · simp only [List.length_append, bytes_length, address_length, hr]
  · simp only [List.length_append, bytes_length, address_length, hs]
  · exact num_length _
  · simp only [List.length_append, rule_length]
  · simp only [List.length_append, rule_length]
  · simp only [cellBytes, List.append_assoc]; rfl
  · simp only [cellBytes, List.append_assoc]; rfl
  · simp only [List.append_assoc]; rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- **The effect of a proposal** that may be enacted, and its mark. -/
theorem settle_enter {f0 : Nat} {room number : UInt64} {effect : Effect} {p : Proposal} {e : Nat} {x x' : U256} {bad : Prop} [Decidable bad] (t : Table m f C P c.values)
    (hprop : c.proposal = some p) (hr : ∀ r, c.room = some r → r.charterHash.size = 32) (he : Effect.fieldsBounded effect) (h : BytesIn ctx d xs)
    (h18 : Has xs 18 (Encodable.encode effect)) (hE : (Encodable.encode effect).length = e) (hxl : xs.length = 18 + e) (hf : f + 2 ^ 17 < 2 ^ 64) (hff : f ≤ f0 + 4096)
    (hQ : Lawful Q s f0 C c (roomLaw now signer c (.enact room number effect)))
    (hbad : ¬ bad ↔ (p.effect = effect ∧ p.outcome = .pending ∧ p.passes ∧ p.enactable now)) :
    Enter prog ctx 34 ⟨x :: x' :: StepVMRoot.yes bad :: (P 2).toU256 :: C.toU256 :: (18 + e).toU256 :: e.toU256 :: d :: Nat.toU256 0 ::
      (P 2 + (18 + e) + 114).toU256 :: ret :: s, m⟩ Q := by
  have hlow := t.low
  have hhigh := t.high
  obtain ⟨e1, e2⟩ := effect_length he
  rw [hE] at e1 e2
  obtain ⟨hp0, hlen0, hhi0, hlo0⟩ := t.length (i := 0) (by omega)
  obtain ⟨hp2, hlen2, hhi2, hlo2⟩ := t.length (i := 2) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at hp0
  have hl0 : (c.values 0).length < 2 ^ 256 := by have := t.free.top; omega
  have hsh := h.short
  have hhi := h.high
  obtain ⟨D, hD⟩ : ∃ D, d.toNat = D := ⟨_, rfl⟩
  obtain rfl : d = D.toU256 := eq_word hD
  rw [hD, hxl] at hhi
  have at35 {q : St} : Ends prog ctx t_122e_c35 q Q ↔ Enter prog ctx 35 q Q := (code 35).symm
  have at36 {q : St} : Ends prog ctx t_1264_c36 q Q ↔ Enter prog ctx 36 q Q := (code 36).symm
  by_cases g : bad
  · steps_mem [code 34, code 37, yes_eq_zero, yes_not, not_not]
    simp only [g, not_true_eq_false, ite_false]
    refine hQ.no ?_ t (by omega)
    simp only [roomLaw, hprop, Option.bind_eq_bind, Option.bind_some, mt hbad.2 (not_not.2 g), guard, ite_false]; rfl
  have ok := hbad.1 g
  have hv2 : c.values 2 = cellBytes (some p) := congrArg cellBytes hprop
  have wt := num_word (t.held 2 (by omega)).str (hv2 ▸ proposal_bytes p ▸ num_front (effect_tag p.effect))
  rw [Nat.add_zero, ok.1] at wt
  have lt := effectTag_lt effect
  have law : roomLaw now signer c (.enact room number effect) = (match effect with
      | .payout _ _ _ => some { c with proposal := some { p with outcome := .enacted } }
      | _ => c.room.bind fun r => some { c with proposal := some { p with outcome := .enacted }, room := some (r.enact effect) }) := by
    simp only [roomLaw, hprop, Option.bind_eq_bind, Option.bind_some, ok, and_self, guard, ite_true]; cases effect <;> rfl
  cases effect with
  | payout rs am rc =>
    steps_mem [code 34, ↓at35, yes_eq_zero, yes_not, reverse_enter, and_mask, and_mask', wt, lit_sub', sub_lit, effectTag]
    simp only [g, not_false_eq_true, ite_true]
    refine mark_enter t.extend hv2 (by rw [ok.1, hE]) (by omega) fun M t1 => hQ.yes (P := P) law ?_ hff
    refine Eq.mp (congrArg (Table _ _ _ _) (funext fun i => ?_)) t1
    match i with
    | 2 | 0 | 1 | 3 | _ + 4 => rfl
  | officers rg st =>
    cases hroom : c.room with
    | none =>
      have hz : (c.values 0).length = 0 := room_empty.2 hroom
      steps_mem [code 34, code 37, yes_eq_zero, yes_not, reverse_enter, and_mask, and_mask', wt, lit_sub', sub_lit, effectTag, hp0, hlen0, hz, g]
      refine hQ.no ?_ t.extend.extend.extend (by omega)
      rw [law, hroom]; rfl
    | some r =>
      obtain ⟨X, Y, B, lX, lY, v0, v1, he0⟩ := officers_split r rg st
      have hv0 : c.values 0 = [] ++ (X ++ B) := by rw [List.nil_append, ← v0, ← hroom]; rfl
      have hz : (c.values 0).length ≠ 0 := by rw [hv0, List.nil_append, List.length_append, lX]; omega
      have hY : Has xs 27 Y := by rw [he0] at h18; exact h18.right
      have hs := slice h (o := 27) (n := 18) (a := D + 27) (by omega) (by rw [hD])
      rw [← lY, hY, lY] at hs
      have h27 : e = 27 := by rw [← hE, he0, List.length_append, num_length, lY]
      subst h27
      steps_mem [code 34, ↓at35, ↓at36, code 36, yes_eq_zero, yes_not, reverse_enter, and_mask, and_mask', wt, lit_sub', sub_lit, effectTag, hp0, hlen0, hz, g, zero_test,
        yes_gt, Nat.add_comm 27 D, Nat.add_comm 32 (P 0), hs]
      simp only [not_false_eq_true, ite_true]
      have t1 : Table (m.extend (P 2 + 33) 32 |>.extend C 32 |>.extend (P 0) 32 |>.extend C 32) f C P c.values := t.extend.extend.extend.extend
      have t2 := t1.patch (i := 0) (by omega) hv0 (lY.trans lX.symm) (by omega) (q := P 0 + 32) rfl
      refine mark_enter (e := 27) t2 hv2 (by rw [ok.1, hE]) (by omega) fun M t3 => hQ.yes (P := P) (law.trans (by rw [hroom]; rfl)) ?_ hff
      refine Eq.mp (congrArg (Table _ _ _ _) (funext fun i => ?_)) t3
      match i with
      | 0 => exact v1.symm
      | 2 | 1 | 3 | _ + 4 => rfl
  | charter hs ad r1 r2 =>
    cases hroom : c.room with
    | none =>
      have hz : (c.values 0).length = 0 := room_empty.2 hroom
      steps_mem [code 34, code 37, yes_eq_zero, yes_not, reverse_enter, and_mask, and_mask', wt, lit_sub', sub_lit, effectTag, hp0, hlen0, hz, g]
      refine hQ.no ?_ t.extend.extend.extend (by omega)
      rw [law, hroom]; rfl
    | some r =>
      obtain ⟨A, X, Y, B, U, W, lA, lX, lY, lB, lU, lW, v0, v1, he0⟩ := charter_split r hs ad r1 r2 (hr r hroom) he
      have hv0 : c.values 0 = A ++ (X ++ (B ++ U)) := by rw [← v0, ← hroom]; rfl
      have hz : (c.values 0).length ≠ 0 := by rw [hv0, List.length_append, lA]; omega
      rw [he0] at h18
      have h187 : e = 187 := by rw [← hE, he0, List.length_append, List.length_append, num_length, lY, lW]
      subst h187
      have s1 := slice h (o := 27) (n := 70) (a := D + 27) (by omega) (by rw [hD])
      have s2 := slice h (o := 97) (n := 108) (a := D + 97) (by omega) (by rw [hD])
      rw [show (xs.drop 27).take 70 = Y from lY ▸ h18.right.left] at s1
      rw [show (xs.drop 97).take 108 = W from lW ▸ (by have := h18.right.right; rwa [lY] at this)] at s2
      have hPC : C + 224 ≤ P 0 := (t.place 0 (by omega)).resolve_left fun h => hz (by rw [h.2]; rfl)
      have hlv : (c.values 0).length = 205 := by simp only [hv0, List.length_append, lA, lX, lB, lU]
      steps_mem [code 34, ↓at35, ↓at36, code 36, yes_eq_zero, yes_not, reverse_enter, and_mask, and_mask', wt, lit_sub', sub_lit, effectTag, hp0, hlen0, hz, g, zero_test,
        yes_gt, word_before, s1, s2]
      simp only [not_false_eq_true, ite_true]
      have t1 : Table (m.extend (P 2 + 33) 32 |>.extend C 32 |>.extend (P 0) 32 |>.extend C 32) f C P c.values := t.extend.extend.extend.extend
      have t2 := (t1.patch (i := 0) (by omega) hv0 (lY.trans lX.symm) (by omega) (q := P 0 + 50) (by omega)).extend (a := C) (n := 32)
      have t3 := t2.patch (i := 0) (a := A ++ (Y ++ B)) (x := U) (y := W) (b := []) (by omega)
        (by simp only [upd, ite_true, List.append_assoc, List.append_nil]) (lW.trans lU.symm) (by omega) (q := P 0 + 129)
        (by simp only [List.length_append, lA, lY, lB])
      refine mark_enter (e := 187) t3 hv2 (by rw [ok.1, hE]) (by omega) fun M t4 => hQ.yes (P := P) (law.trans (by rw [hroom]; rfl)) ?_ hff
      refine Eq.mp (congrArg (Table _ _ _ _) (funext fun i => ?_)) t4
      match i with
      | 0 =>
        refine Eq.trans ?_ v1.symm
        simp only [upd, List.append_assoc, List.append_nil]; rfl
      | 2 | 1 | 3 | _ + 4 => rfl

/-- The first part of a string. -/
theorem str_front {p e : Nat} {a b : List UInt8} (h : Str m p (a ++ b)) (ha : a.length = e) : (m.read (p + 32) e).1 = a := by
  subst ha
  rw [Memory.read_eq_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, h.2 i (by rw [List.length_append]; omega), List.getD_append _ _ _ _ h2, List.getD_eq_getElem]

/-- An effect's bytes are its own. -/
theorem effect_injective {x y : Effect} (hx : Effect.fieldsBounded x) (hy : Effect.fieldsBounded y) (h : Encodable.encode x = Encodable.encode y) : x = y := by
  have a := effect_roundtrip x [] hx
  rw [h, effect_roundtrip y [] hy] at a
  injection a with a
  exact (congrArg Prod.fst a).symm

set_option maxRecDepth 4000 in
/-- **`_enact`** is the law. -/
theorem enact_enter {room number : UInt64} {effect : Effect} (t : Table m f C P c.values)
    (hx : xs = Encoding.RoomAction.encodeFields (.enact room number effect)) (he : Effect.fieldsBounded effect)
    (hr : ∀ r, c.room = some r → r.charterHash.size = 32) (hp : ∀ p, c.proposal = some p → Effect.fieldsBounded p.effect) (h : BytesIn ctx d xs)
    (hK : ∀ p, c.proposal = some p → keccakBytes (Encodable.encode p.effect) = keccakBytes (Encodable.encode effect) →
      Encodable.encode p.effect = Encodable.encode effect)
    (hf : f + 2 ^ 20 < 2 ^ 64) (hQ : Lawful Q s f C c (roomLaw now signer c (.enact room number effect))) :
    Enter prog ctx 127 ⟨C.toU256 :: d :: xs.length.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hlow := t.low
  have hhigh := t.high
  have hxe : xs = num room.toNat ++ (num number.toNat ++ Encodable.encode effect) := hx
  obtain ⟨e1, e2⟩ := effect_length he
  have h18 : Has xs 18 (Encodable.encode effect) := by
    have := (num_of (num_of (n := room) (has_start (hx.trans (List.append_nil _).symm))).2).2
    exact this
  have hxl : xs.length = 18 + (Encodable.encode effect).length := by
    rw [hxe]
    simp only [List.length_append, num_length]; omega
  obtain ⟨hp2, hlen2, hhi2, hlo2⟩ := t.length (i := 2) (by omega)
  have ln := now.toNat_lt
  have l2 : (c.values 2).length < 2 ^ 256 := by have := t.free.top; omega
  generalize hE : (Encodable.encode effect).length = e at *
  cases hprop : c.proposal with
  | none =>
    have hz : (c.values 2).length = 0 := proposal_empty.2 hprop
    steps_mem [code 127, code 37, hp2, hlen2, hxl, sub_lit, yes_gt, yes_eq_zero, sub_zero, hz]
    simp only [show ¬ 18 + e < 18 by omega, show ¬ 18 + e + 90 < 18 + e - 18 by omega, not_false_eq_true, ite_true]
    refine hQ.no ?_ t.extend.extend (by omega)
    simp only [roomLaw, hprop]; rfl
  | some p =>
  have hv2 : c.values 2 = cellBytes (some p) := congrArg cellBytes hprop
  obtain ⟨e3, e4⟩ := effect_length (hp p hprop)
  have hz2 : (c.values 2).length = (Encodable.encode p.effect).length + 108 := by rw [hv2, proposal_length]
  have no (g : ¬ (p.effect = effect ∧ p.outcome = .pending ∧ p.passes ∧ p.enactable now)) :
      roomLaw now signer c (.enact room number effect) = none := by
    simp only [roomLaw, hprop, Option.bind_eq_bind, Option.bind_some, g, guard, ite_false]; rfl
  have key := hK p hprop
  by_cases g0 : (Encodable.encode p.effect).length = e
  on_goal 2 =>
    steps_mem [code 127, code 37, hp2, hlen2, hxl, sub_lit, yes_gt, yes_eq_zero, sub_zero, hz2]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    exact hQ.no (no fun g => g0 (by rw [g.1, hE])) t.extend.extend (by omega)
  have wo := num_word (t.held 2 (by omega)).str (hv2 ▸ tally_at p 11 (by omega))
  rw [g0, show P 2 + 33 + (e + 9 * 11) = P 2 + (18 + e) + 114 by omega] at wo
  have wo : _ = p.outcome.ctorIdx := wo
  have lo := outcome_lt p.outcome
  have at32 {q : St} : Ends prog ctx t_11fb_c32 q Q ↔ Enter prog ctx 32 q Q := (code 32).symm
  steps_mem [code 127, ↓at32, hp2, hlen2, hxl, sub_lit, yes_gt, yes_eq_zero, sub_zero, hz2, g0, reverse_enter, and_mask, and_mask', wo, yes_not, zero_test]
  simp only [show ¬18 + e < 18 by omega, show e + 18 = 18 + e by omega,
    not_false_eq_true, ite_true, show 18 + e - 18 = e by omega]
  have fin {bad : Prop} [Decidable bad] {M : Memory} {f' : Nat} {x x' : U256} (hff : f' ≤ f + 4096) (t1 : Table M f' C P c.values)
      (hb : ¬ bad ↔ (p.effect = effect ∧ p.outcome = .pending ∧ p.passes ∧ p.enactable now)) :=
    settle_enter (x := x) (x' := x') (ret := ret) t1 hprop hr he h h18 hE hxl (by omega) hff hQ hb
  simp only [show ¬18 + e + 90 < e by omega, show ¬18 + e + 81 < e by omega, not_false_eq_true, ite_true]
  have pass {bad : Prop} [Decidable bad] {M : Memory} {f' : Nat} (hff : f' ≤ f + 4096) (t1 : Table M f' C P c.values) (hb : ¬ bad ↔ (p.effect = effect ∧ p.outcome = .pending)) :
      Enter prog ctx 33 ⟨(P 2 + (18 + e)).toU256 :: now.toNat.toU256 :: StepVMRoot.yes (¬ (¬ bad ∧ p.passes = true)) :: (P 2).toU256 :: C.toU256 ::
        (18 + e).toU256 :: e.toU256 :: d :: Nat.toU256 0 :: (P 2 + (18 + e) + 114).toU256 :: ret :: s, M⟩ Q := by
    refine enactable_enter t1 hv2 g0 e2 (by omega) fun M' x x' t2 => fin hff t2 ?_
    rw [not_not, not_not, hb, and_assoc, and_assoc]
  by_cases g1 : p.outcome.ctorIdx = 0
  on_goal 2 =>
    simp only [g1, not_false_eq_true, ite_true]
    have skip := pass (bad := True) (Nat.le_add_right _ _) (t.extend (a := C + 64) (n := 32) |>.extend (a := P 2) (n := 32) |>.extend (a := P 2 + (18 + e) + 114) (n := 32))
      (iff_of_false (fun h => h trivial) fun h => g1 (outcome_zero.2 h.2))
    have at33 {q : St} : Ends prog ctx t_1202_c33 q Q ↔ Enter prog ctx 33 q Q := (code 33).symm
    rw [yes_iff (show _ ↔ True by simp only [not_true_eq_false, false_and, not_false_eq_true])] at skip
    steps_mem [code 32, ↓at33, yes_true]
    exact skip
  simp only [g1, not_true_eq_false, ite_false]
  have hsh := h.short
  have hhi := h.high
  obtain ⟨D, hD⟩ : ∃ D, d.toNat = D := ⟨_, rfl⟩
  obtain rfl : d = D.toU256 := eq_word hD
  rw [hD, hxl] at hhi
  have sE := slice h (o := 18) (n := e) (a := D + 18) (by omega) (by rw [hD])
  rw [show (xs.drop 18).take e = Encodable.encode effect from hE ▸ h18] at sE
  rw [Nat.toU256_add_toU256]
  refine copy_enter (t.extend (a := C + 64) (n := 32) |>.extend (a := P 2) (n := 32) |>.extend (a := P 2 + (18 + e) + 114) (n := 32) |>.extend (a := P 2 + 32) (n := e)).free
    (by omega) (by omega) (by omega) (by omega) fun M gr hh => ?_
  rw [sE] at hh
  have t1 := (t.extend (a := C + 64) (n := 32) |>.extend (a := P 2) (n := 32) |>.extend (a := P 2 + (18 + e) + 114) (n := 32) |>.extend (a := P 2 + 32) (n := e)).grown gr
  have rP : ((((m.extend (C + 64) 32).extend (P 2) 32).extend (P 2 + (18 + e) + 114) 32).read (P 2 + 32) e).1 = Encodable.encode p.effect :=
    str_front (b := nums (tally p)) (proposal_bytes p ▸ hv2 ▸ (t.extend.extend.extend.held 2 (by omega)).str) g0
  have rE : ((M.extend f 32).read (f + 32) e).1 = Encodable.encode effect := by
    have := (hh.grown (t1.free.extend (a := f) (n := 32))).read
    rwa [hE] at this
  have same : keccakBytes (Encodable.encode effect) = keccakBytes (Encodable.encode p.effect) ↔ p.effect = effect :=
    ⟨fun h => effect_injective (hp p hprop) he (key h.symm), fun h => by rw [h]⟩
  steps_mem [↓at32, hh.str.1, hE, rP, rE, flag_eq (keccakBytes _), yes_not]
  have t2 := t1.extend (a := f) (n := 32) |>.extend (a := f + 32) (n := e)
  rw [yes_iff (not_congr same)]
  by_cases g2 : p.effect = effect
  · rw [yes_iff (show _ ↔ False by simp only [g2, not_true_eq_false])]
    refine passes_enter t2 hv2 g0 e2 (by omega) fun M' t3 => ?_
    have := pass (bad := False) (by omega) t3 (iff_of_true not_false ⟨g2, outcome_zero.1 g1⟩)
    rwa [yes_iff (show _ ↔ ¬ p.passes = true by simp only [not_false_eq_true, true_and])] at this
  · have skip := pass (bad := True) (by omega) t2 (iff_of_false (fun h => h trivial) fun h => g2 h.1)
    have at33 {q : St} : Ends prog ctx t_1202_c33 q Q ↔ Enter prog ctx 33 q Q := (code 33).symm
    rw [yes_iff (show _ ↔ True by simp only [not_true_eq_false, false_and, not_false_eq_true])] at skip
    rw [yes_iff (show _ ↔ True by simp only [g2, not_false_eq_true])]
    steps_mem [code 32, ↓at33, yes_true]
    exact skip

end Knomosis.StepLaws
