-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.LawGate.Pause

/-!
Knomosis.LawGate.Spend: a payment by a room's agent out of a budget, in `KnomosisLawGate` (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel LegalKernel.Encoding LegalKernel.Authority LegalKernel.Agents LegalKernel.Governance LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret d n : U256} {f W q : Nat}
  {P R : Nat → Nat} {v : Nat → Bytes} {gs : Nat → List Field}

/-- What a budget allows. -/
def Allows (a : Allowance) (resource : ResourceId) (recipient : ActorId) (amount : Nat) (now : Turn) : Prop :=
  now ≤ a.terms.last ∧ resource = a.terms.resource ∧ (a.terms.recipient = 0 ∨ recipient = a.terms.recipient) ∧
    amount ≤ a.terms.perPayment ∧ a.spentIn now + amount ≤ a.terms.perPeriod

set_option maxRecDepth 8000 in
/-- What is left to check once the payee is known, and the two numbers that are written. -/
theorem due_enter {room : RoomId} {number : ProposalId} {resource : ResourceId} {recipient : ActorId} {amount : Nat} {now : UInt64} (T : Table m f 128 P v)
    (ha : amount < 256 ^ 32) (hf : f ≤ 2 ^ 34) (hW : W ≤ f) (hW' : 640 ≤ W)
    {a : Allowance} {r : Nat} (w : Words m (W + 512) f r (allowanceFields a)) (v13 : v 13 = recordBytes (k := .law (.allowance room number)) (some a))
    (bo : AllowanceTerms.fieldsBounded a.terms ∧ a.spent < 256 ^ 32)
    {most limit spent : Nat} (e1 : a.terms.perPayment = most) (e2 : a.terms.perPeriod = limit) (e3 : a.spentIn now = spent)
    {c : Prop} [Decidable c] {z : U256} (hz : z = yes c) (hc : Allows a resource recipient amount now ↔ ¬ c ∧ amount ≤ most ∧ spent + amount ≤ limit)
    (no : ¬ Allows a resource recipient amount now → ∀ M, Table M f 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : Allows a resource recipient amount now → ∀ M, Table M f 128 P (upd v 13 (recordBytes (k := .law (.allowance room number))
        (some { a with number := a.periodOf now, spent := a.spentIn now + amount }))) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 42 ⟨d :: r.toU256 :: limit.toU256 :: spent.toU256 :: z :: Nat.toU256 128 :: (a.periodOf now).toNat.toU256 :: amount.toU256 ::
      spent.toU256 :: ret :: s, m⟩ Q := by
  subst hz
  have er := w.end_ (by omega)
  have hP' : 640 ≤ P 13 := (T.place 13 (by decide)).resolve_left fun h => (RecordKey.codec_ne_nil (.law (.allowance room number)) a) (v13.symm.trans h.2)
  have hP := (T.held 13 (by decide)).high
  have t13 : m.wordAt 544 = (P 13).toU256 := T.ptr 13 (by decide)
  obtain ⟨⟨b1, b2⟩, b3⟩ := bo
  have cr : m.wordAt r = Nat.toU256 9 := w.count
  have er : r + 32 + 32 * 9 ≤ f := er
  have g2 : m.wordAt (96 + r) = _ := w.word (k := 2) rfl rfl (by omega)
  rw [e1] at g2
  have b7 : most < 2 ^ 256 := e1 ▸ b1
  have b6 : limit < 2 ^ 256 := e2 ▸ b2
  have b4 : spent < 2 ^ 256 := by subst e3; unfold Allowance.spentIn; split; exacts [b3, (by decide : 0 < 2 ^ 256)]
  have b5 := (a.periodOf now).toNat_lt
  have end_ {M : Memory} {x y z : U256} (T : Table M f 128 P v) (h : ¬ Allows a resource recipient amount now) :
      Enter prog ctx 46 ⟨x :: y :: z :: spent.toU256 :: ret :: s, M⟩ Q := by
    steps [code 46]; exact no h _ T
  have over {x y z : Nat} (h : x + z ≤ y) : ¬ (y < x ∨ y - x < z) := by omega
  by_cases h3 : c
  · answer [code 42, h3]
    exact end_ (by simpa only [table_extend] using T) fun h => (hc.1 h).1 h3
  answer [code 42, h3, code 83, cr, g2]
  by_cases h4 : most < amount
  · answer [code 43, h4]
    exact end_ (by simpa only [table_extend] using T) fun h => absurd (hc.1 h).2.1 (Nat.not_le.2 h4)
  answer [code 43, h4]
  by_cases h5 : limit < spent
  · answer [code 44, h5]
    exact end_ (by simpa only [table_extend] using T) fun h => over (hc.1 h).2.2 (.inl h5)
  answer [code 44, h5, minus_enter]
  by_cases h6 : limit - spent < amount
  · answer [code 45, h6]
    exact end_ (by simpa only [table_extend] using T) fun h => over (hc.1 h).2.2 (.inr h6)
  answer [code 45, h6, t13, reverse_bytes, low64 b5, sum_enter]
  have hl : (((allowanceFields a).take 7).flatMap Field.bytes).length = 111 := rfl
  have e (N S : Nat) (g : Allowance) (h1 : g.terms = a.terms) (h2 : g.since = a.since) (h3 : g.number.toNat = N) (h4 : g.spent = S) : recordBytes (k := .law (.allowance room number)) (some g) =
      ((allowanceFields a).take 7).flatMap Field.bytes ++ (num N ++ cbeTagAmount :: natToBytesLE S 32) := by
    subst h3 h4
    rw [allowance_bytes]
    unfold allowanceFields
    rw [h1, h2]
    simp only [List.take, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  have T1 := number_stored (k := (a.periodOf now).toNat) (x := P 13 + 144) (show Table ((((m.extend r 32).extend (96 + r) 32).extend 544 32).extend (P 13 + 144) 32) f 128 P v by simpa only [table_extend] using T)
    (by decide) b5 (v13.trans (e _ _ a rfl rfl rfl rfl)) (by rw [hl]) rfl
  simp only [wordAt_extend] at T1
  have T2 := amount_stored (k := spent + amount) (x := P 13 + 153) (m := (Memory.write _ _ _).extend 544 32) (table_extend.2 T1) (show 13 < 16 by decide) (by omega)
    (A := ((allowanceFields a).take 7).flatMap Field.bytes ++ (num (a.periodOf now).toNat ++ [cbeTagAmount])) (B := []) (n := a.spent)
    (by simp only [upd, ite_true, List.append_assoc, List.append_nil, List.cons_append, List.nil_append])
    (by simp only [List.length_append, hl, num_length, List.length_cons, List.length_nil])
  refine yes_ (hc.2 ⟨h3, by omega, by omega⟩) _ ?_
  rw [e (a.periodOf now).toNat (spent + amount) { a with number := a.periodOf now, spent := a.spentIn now + amount } rfl rfl rfl (by rw [e3])]
  simp only [upd_upd, List.append_assoc, List.append_nil, List.cons_append, List.nil_append] at T2
  exact T2

set_option maxRecDepth 8000 in
/-- What is left to check once the period is known, and the two numbers that are written. -/
theorem spent_enter {room : RoomId} {number : ProposalId} {resource : ResourceId} {recipient : ActorId} {amount : Nat} {now : UInt64} (T : Table m f 128 P v)
    (D : Words m 640 W q [.num room.toNat, .num number.toNat, .num resource.toNat, .num recipient.toNat, .amount amount]) (ha : amount < 256 ^ 32) (hf : f ≤ 2 ^ 34) (hW : W ≤ f) (hW' : 640 ≤ W)
    {a : Allowance} {r : Nat} (w : Words m (W + 512) f r (allowanceFields a)) (v13 : v 13 = recordBytes (k := .law (.allowance room number)) (some a))
    (bo : AllowanceTerms.fieldsBounded a.terms ∧ a.spent < 256 ^ 32)
    (no : ¬ Allows a resource recipient amount now → ∀ M, Table M f 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : Allows a resource recipient amount now → ∀ M, Table M f 128 P (upd v 13 (recordBytes (k := .law (.allowance room number))
        (some { a with number := a.periodOf now, spent := a.spentIn now + amount }))) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 40 ⟨r.toU256 :: now.toNat.toU256 :: (a.spentIn now).toU256 :: q.toU256 :: Nat.toU256 128 :: (a.periodOf now).toNat.toU256 :: amount.toU256 ::
      (a.spentIn now).toU256 :: ret :: s, m⟩ Q := by
  have er := w.end_ (by omega)
  have ed := D.end_ (by omega)
  have cq : m.wordAt q = Nat.toU256 5 := D.count
  have hP := (T.held 13 (by decide)).high
  have t13 : m.wordAt 544 = (P 13).toU256 := T.ptr 13 (by decide)
  obtain ⟨⟨b1, b2⟩, b3⟩ := bo
  have cr : m.wordAt r = Nat.toU256 9 := w.count
  have er : r + 32 + 32 * 9 ≤ f := er
  simp only [List.length_cons, List.length_nil] at ed
  have f2 : m.wordAt (96 + q) = _ := D.word (k := 2) rfl rfl (by omega)
  have f3 : m.wordAt (128 + q) = _ := D.word (k := 3) rfl rfl (by omega)
  have g0 : m.wordAt (32 + r) = _ := w.word (k := 0) rfl rfl (by omega)
  have g1 : m.wordAt (64 + r) = _ := w.word (k := 1) rfl rfl (by omega)
  have g2 : m.wordAt (96 + r) = _ := w.word (k := 2) rfl rfl (by omega)
  have g3 : m.wordAt (128 + r) = _ := w.word (k := 3) rfl rfl (by omega)
  have g5 : m.wordAt (192 + r) = _ := w.word (k := 5) rfl rfl (by omega)
  have l1 := a.terms.last.toNat_lt
  have l3 := now.toNat_lt
  have l4 := a.terms.resource.toNat_lt
  have l5 := resource.toNat_lt
  have l6 := recipient.toNat_lt
  have l7 := a.terms.recipient.toNat_lt
  have end_ {M : Memory} {x y z : U256} (T : Table M f 128 P v) (h : ¬ Allows a resource recipient amount now) :
      Enter prog ctx 46 ⟨x :: y :: z :: (a.spentIn now).toU256 :: ret :: s, M⟩ Q := by
    steps [code 46]; exact no h _ T
  answer [code 40, code 87, code 86, cr, g3, g5, low64 l3, low64' l3]
  by_cases h1 : a.terms.last.toNat < now.toNat
  · answer [h1]
    exact end_ (by simpa only [table_extend] using T) fun h => absurd (UInt64.le_iff_toNat_le.1 h.1) (by omega)
  answer [h1, code 41, code 83, code 85, code 77, cq, cr, f2, g0, g1, g2]
  by_cases h2 : a.terms.resource.toNat = resource.toNat
  swap
  · answer [h2]
    exact end_ (by simpa only [table_extend] using T) fun h => h2 (by rw [h.2.1])
  have e2 := UInt64.toNat_inj.1 h2.symm
  answer [h2]
  have le {x y : Turn} : x ≤ y ↔ ¬ y.toNat < x.toNat := UInt64.le_iff_toNat_le.trans Nat.not_lt.symm
  by_cases h3 : a.terms.recipient.toNat = 0
  · answer [h3]
    refine due_enter (c := False) ?_ ha hf hW hW' (w := ?_) v13 ⟨⟨b1, b2⟩, b3⟩ rfl rfl rfl rfl
      ⟨fun h => ⟨not_false, h.2.2.2⟩, fun h => ⟨le.2 h1, e2, .inl (UInt64.toNat_inj.1 h3), h.2⟩⟩ no yes_
    · simpa only [table_extend] using T
    · simpa only [words_extend] using w
  · answer [h3, code 47, code 87, code 77, cq, cr, f3, g1]
    refine due_enter (c := ¬ a.terms.recipient.toNat = recipient.toNat) ?_ ha hf hW hW' (w := ?_) v13 ⟨⟨b1, b2⟩, b3⟩ rfl rfl rfl rfl
      ⟨fun h => ⟨not_not.2 ?_, h.2.2.2⟩, fun h => ⟨le.2 h1, e2, .inr (UInt64.toNat_inj.1 (not_not.1 h.1).symm), h.2⟩⟩ no yes_
    · simpa only [table_extend] using T
    · simpa only [words_extend] using w
    · rcases h.2.2.1 with e | e
      · exact absurd (congrArg UInt64.toNat e) h3
      · rw [e]

set_option maxRecDepth 8000 in
/-- **`AgentSteps._spend`.** -/
theorem spend_enter {room : RoomId} {number : ProposalId} {resource : ResourceId} {recipient : ActorId} {amount : Nat} {now : UInt64} (T : Table m f 128 P v)
    (D : Words m 640 W q [.num room.toNat, .num number.toNat, .num resource.toNat, .num recipient.toNat, .amount amount]) (ha : amount < 256 ^ 32) (hf : f ≤ 2 ^ 34) (hW : W ≤ f) (hW' : 640 ≤ W)
    {o : Option Allowance} {r : Nat} (w : Words m (W + 512) f r (o.elim [] allowanceFields)) (v13 : v 13 = recordBytes (k := .law (.allowance room number)) o)
    (bo : ∀ a, o = some a → AllowanceTerms.fieldsBounded a.terms ∧ a.spent < 256 ^ 32)
    (no : (∀ a, o = some a → ¬ Allows a resource recipient amount now) → ∀ M, Table M f 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : ∀ a, o = some a → Allows a resource recipient amount now → ∀ M, Table M f 128 P (upd v 13 (recordBytes (k := .law (.allowance room number))
        (some { a with number := a.periodOf now, spent := a.spentIn now + amount }))) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 75 ⟨Nat.toU256 128 :: r.toU256 :: q.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have er := w.end_ (by omega)
  have ed := D.end_ (by omega)
  have cq : m.wordAt q = Nat.toU256 5 := D.count
  have hP := (T.held 13 (by decide)).high
  have t13 : m.wordAt 544 = (P 13).toU256 := T.ptr 13 (by decide)
  cases o with
  | none =>
    have cr : m.wordAt r = Nat.toU256 0 := w.count
    steps_mem [code 75, code 46, cr]
    exact no nofun _ (by simpa only [table_extend] using T)
  | some a =>
  obtain ⟨⟨b1, b2⟩, b3⟩ := bo a rfl
  replace w : Words m (W + 512) f r (allowanceFields a) := w
  have cr : m.wordAt r = Nat.toU256 9 := w.count
  have er : r + 32 + 32 * 9 ≤ f := er
  simp only [List.length_cons, List.length_nil] at ed
  have f2 : m.wordAt (96 + q) = _ := D.word (k := 2) rfl rfl (by omega)
  have f3 : m.wordAt (128 + q) = _ := D.word (k := 3) rfl rfl (by omega)
  have f4 : m.wordAt (160 + q) = _ := D.word (k := 4) rfl rfl (by omega)
  have g0 : m.wordAt (32 + r) = _ := w.word (k := 0) rfl rfl (by omega)
  have g1 : m.wordAt (64 + r) = _ := w.word (k := 1) rfl rfl (by omega)
  have g2 : m.wordAt (96 + r) = _ := w.word (k := 2) rfl rfl (by omega)
  have g3 : m.wordAt (128 + r) = _ := w.word (k := 3) rfl rfl (by omega)
  have g4 : m.wordAt (160 + r) = _ := w.word (k := 4) rfl rfl (by omega)
  have g5 : m.wordAt (192 + r) = _ := w.word (k := 5) rfl rfl (by omega)
  have g6 : m.wordAt (224 + r) = _ := w.word (k := 6) rfl rfl (by omega)
  have g7 : m.wordAt (256 + r) = _ := w.word (k := 7) rfl rfl (by omega)
  have g8 : m.wordAt (288 + r) = _ := w.word (k := 8) rfl rfl (by omega)
  have l1 := a.terms.period.toNat_lt
  have l2 := a.since.toNat_lt
  have l3 := now.toNat_lt
  have l4 := a.number.toNat_lt
  have l5 := (a.periodOf now).toNat_lt
  have at40 {s' : St} : Ends prog ctx t_16ca_c40 s' Q ↔ Enter prog ctx 40 s' Q := (code 40).symm
  have tail {M : Memory} {S : Nat} (T : Table M f 128 P v) (D : Words M 640 W q [.num room.toNat, .num number.toNat, .num resource.toNat, .num recipient.toNat, .amount amount])
      (w : Words M (W + 512) f r (allowanceFields a)) (e : a.spentIn now = S) :
      Enter prog ctx 40 ⟨r.toU256 :: now.toNat.toU256 :: S.toU256 :: q.toU256 :: Nat.toU256 128 :: (a.periodOf now).toNat.toU256 :: amount.toU256 ::
        S.toU256 :: ret :: s, M⟩ Q := e ▸ spent_enter T D ha hf hW hW' w v13 ⟨⟨b1, b2⟩, b3⟩ (fun h => no fun _ e => by cases e; exact h) (yes_ a rfl)
  steps_mem [code 75, code 46, code 84, code 91, cr, cq, f4, g6, g4, low64 l1]
  by_cases hp : a.terms.period.toNat = 0
  · have e0 : a.periodOf now = 0 := by
      unfold Allowance.periodOf; rw [show a.terms.period = 0 from UInt64.toNat_inj.1 hp]; exact UInt64.div_zero
    rw [hp]
    have z : (Nat.toU256 0).and (Nat.toU256 1 <<< 64 - Nat.toU256 1) = (a.periodOf now).toNat.toU256 := by rw [e0]; exact low64 (by decide)
    steps_mem [code 90, cr, g7, ↓at40, z, StepLaws.sub_zero, show r + 288 = 288 + r from Nat.add_comm .., g8]
    refine check Iff.rfl (fun h => ?_) fun h => ?_ <;> refine tail (by simpa only [table_extend] using T) (by simpa only [words_extend] using D) (by simpa only [words_extend] using w) ?_
    · exact ite_eq_right fun e => h (by rw [e])
    · exact ite_eq_left (UInt64.toNat_inj.1 h.symm)
  · have hne : a.terms.period.toNat.toU256 ≠ 0 := fun e => hp (by rw [← toNat_word (show a.terms.period.toNat < 2 ^ 256 by omega), e]; rfl)
    have z : (Nat.toU256 1 <<< 64 - Nat.toU256 1).and (now.toNat.toU256 - a.since.toNat.toU256) / a.terms.period.toNat.toU256 = (a.periodOf now).toNat.toU256 := eq_word (by
      rw [U256.toNat_div hne, and_mask', U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), toNat_word (by omega), toNat_word (by omega), Allowance.periodOf, UInt64.toNat_div, UInt64.toNat_sub]
      congr 1
      rw [Nat.lowBits_eq]; omega)
    rw [ite_eq_right hne, low64 l2, z]
    steps_mem [code 39, code 90, cr, g7, ↓at40, low64 l5, StepLaws.sub_zero, show r + 288 = 288 + r from Nat.add_comm .., g8]
    refine check Iff.rfl (fun h => ?_) fun h => ?_ <;> refine tail (by simpa only [table_extend] using T) (by simpa only [words_extend] using D) (by simpa only [words_extend] using w) ?_
    · exact ite_eq_right fun e => h (by rw [e])
    · exact ite_eq_left (UInt64.toNat_inj.1 h.symm)

end Knomosis.LawGate
