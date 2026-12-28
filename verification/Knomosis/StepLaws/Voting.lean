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
Knomosis.StepLaws.Voting: the law that counts a vote, from the deployed bytes
(MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}
  {f C : Nat} {P : Nat → Nat} {now : Turn} {signer : ActorId} {c : RoomCells}

set_option maxRecDepth 4000 in
/-- **`_castVote`** is the law. -/
theorem castVote_enter {room proposal : UInt64} {choice : Choice} (t : Table m f C P c.values)
    (hx : xs = Encoding.Codec.roomAction.encodeFields (.castVote room proposal choice))
    (hp : ∀ p, c.proposal = some p → Effect.fieldsBounded p.effect) (h : BytesIn ctx d xs)
    (hf : f + 2 ^ 20 < 2 ^ 64) (hQ : Lawful Q s f C c (roomLaw now signer c (.castVote room proposal choice))) :
    Enter prog ctx 306 ⟨C.toU256 :: d :: xs.length.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hlow := t.low
  have hhigh := t.high
  have lc := choice_lt choice
  have hb : Num xs 18 choice.ctorIdx := by
    have := (num_of (num_of (n := room) (has_start (hx.trans (List.append_nil _).symm))).2).2
    exact ⟨by omega, this⟩
  have hxl : xs.length = 27 := by
    rw [hx]
    change (num _ ++ (num _ ++ num _)).length = 27
    simp only [List.length_append, num_length]
  obtain ⟨hp1, hlen1, hhi1, hlo1⟩ := t.length (i := 1) (by omega)
  obtain ⟨hp2, hlen2, hhi2, hlo2⟩ := t.length (i := 2) (by omega)
  obtain ⟨hp3, hlen3, hhi3, hlo3⟩ := t.length (i := 3) (by omega)
  have ln := now.toNat_lt
  have hl1 : (c.values 1).length < 2 ^ 256 := by have := t.free.top; omega
  have hl2 : (c.values 2).length < 2 ^ 256 := by have := t.free.top; omega
  have hl3 : (c.values 3).length < 2 ^ 256 := by have := t.free.top; omega
  have e18 {st : List U256} {M' : Memory} {r : U256} {Q' : Res → Prop} := readUint18_at (Q := Q') (m := M') (s := st) (ret := r) h hb
  cases hrole : c.role with
  | none =>
    have hz : (c.values 1).length = 0 := role_empty.2 hrole
    steps_mem [code 306, code 37, code 38, code 35, hp1, hp2, hlen1, hz]
    refine hQ.no ?_ t.extend.extend.extend (by omega)
    simp only [roomLaw, RoomAction.rule, hrole]; rfl
  | some joined =>
  have hv1 : c.values 1 = num joined.toNat := congrArg cellBytes hrole
  have hz1 : (c.values 1).length = 9 := by rw [hv1, num_length]
  cases hprop : c.proposal with
  | none =>
    have hz2 : (c.values 2).length = 0 := proposal_empty.2 hprop
    steps_mem [code 306, code 37, code 38, code 35, hp1, hp2, hlen1, hlen2, hz1, hz2]
    refine hQ.no ?_ t.extend.extend.extend.extend (by omega)
    simp only [roomLaw, RoomAction.rule, hrole, hprop]; rfl
  | some p =>
  have hv2 : c.values 2 = cellBytes (some p) := congrArg cellBytes hprop
  obtain ⟨e1, e2⟩ := effect_length (hp p hprop)
  have hz2 : (c.values 2).length = (Encodable.encode p.effect).length + 108 := by rw [hv2, proposal_length]
  generalize hE : (Encodable.encode p.effect).length = e at *
  have hz : e + 108 ≠ 0 := by omega
  by_cases hvote : c.vote = none
  on_goal 2 =>
    have hz3 : (c.values 3).length ≠ 0 := mt vote_empty.1 hvote
    steps_mem [code 306, code 37, code 38, code 35, hp1, hp2, hp3, hlen1, hlen2, hlen3, hz1, hz2, hz, hz3, zero_test hl3, yes_eq_zero, yes_not]
    simp only [not_false_eq_true, not_true_eq_false, ite_false]
    refine hQ.no ?_ t.extend.extend.extend.extend.extend.extend (by omega)
    simp only [roomLaw, RoomAction.rule, hrole, hprop, Option.bind_eq_bind, Option.bind_some, hvote, false_and, and_false, guard, ite_false]; rfl
  have hz3 : (c.values 3).length = 0 := vote_empty.2 hvote
  have at25 {q : St} : Ends prog ctx t_17b2_c38 q Q ↔ Enter prog ctx 38 q Q := (code 38).symm
  steps_mem [code 306, code 37, ↓at25, hp1, hp2, hp3, hlen1, hlen2, hlen3, hz1, hz2, hz, hz3, zero_test, yes_eq_zero, yes_not,
    not_true_eq_false, not_false_eq_true, yes_false]
  refine Table.enter t.extend.extend.extend.extend.extend.extend fun M t1 => ?_
  have s2 := (t1.held 2 (by omega)).str
  have wo := num_word s2 (hv2 ▸ tally_at p 11 (by omega))
  have wp := num_word s2 (hv2 ▸ tally_at p 6 (by omega))
  have wc := num_word s2 (hv2 ▸ tally_at p (8 + choice.ctorIdx) (by omega))
  have w1 := num_word (t1.held 1 (by omega)).str (hv1 ▸ (⟨joined.toNat_lt, has_start (List.append_nil _).symm⟩ : Num (num joined.toNat) 0 joined.toNat))
  rw [hE] at wo wp wc
  obtain ⟨hp1', hlen1', -, -⟩ := t1.length (i := 1) (by omega)
  obtain ⟨-, hlen2', -, -⟩ := t1.length (i := 2) (by omega)
  have m9 : Nat.toU256 9 * choice.ctorIdx.toU256 = (9 * choice.ctorIdx).toU256 := Nat.toU256_mul_toU256 ..
  have m9' : (9 * choice.ctorIdx).toU256 - (9 * choice.ctorIdx).toU256 = 0 := by rw [word_sub (Nat.le_refl _) (by omega), Nat.sub_self]; rfl
  rw [show P 2 + 33 + (e + 9 * 6) = P 2 + (e + 108) - 21 by omega] at wp
  rw [show P 2 + 33 + (e + 9 * 11) = P 2 + (e + 108) + 24 by omega] at wo
  rw [show P 2 + 33 + (e + 9 * (8 + choice.ctorIdx)) = P 2 + (e + 108 - 36 + 9 * choice.ctorIdx) + 33 by omega, tally_count] at wc
  have wp : _ = p.opened.toNat := wp
  have wo : _ = p.outcome.ctorIdx := wo
  have lp := p.opened.toNat_lt
  have lw := p.rule.window.toNat_lt
  have lj := joined.toNat_lt
  have lo := outcome_lt p.outcome
  have lv : p.count choice < 2 ^ 64 := by rw [← wc]; omega
  have no (g : ¬ (joined < p.opened ∧ p.outcome = .pending ∧ now.toNat < p.closes ∧ c.vote = none ∧ p.count choice + 1 < 2 ^ 64)) :
      roomLaw now signer c (.castVote room proposal choice) = none := by
    simp only [roomLaw, RoomAction.rule, hrole, hprop, Option.bind_eq_bind, Option.bind_some, g, guard, ite_false]; rfl
  have at26 {q : St} : Ends prog ctx t_185d_c39 q Q ↔ Enter prog ctx 39 q Q := (code 39).symm
  steps_mem [code 38, ↓at26, hp1', hlen2', hz2, sub_lit, yes_gt, yes_lt, yes_eq_zero, yes_not, reverse_enter, and_mask, and_mask', e18, low64 (show choice.ctorIdx < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 9 * choice.ctorIdx < 2 ^ 64 by omega), m9, m9', wp, w1, wo, wc, sum_enter, zero_test,
    show ¬ e + 108 < e + 108 - 108 by omega, show ¬ e + 108 - 54 < e + 108 - 108 by omega, show ¬ e + 108 - 36 < e + 108 - 108 by omega,
    show ¬ e + 108 - 9 < e + 108 - 108 by omega, not_false_eq_true]
  by_cases g1 : joined.toNat < p.opened.toNat
  on_goal 2 =>
    simp only [g1, not_false_eq_true, ite_true, yes_true]
    steps_mem [code 39, code 40, code 41, code 35]
    exact hQ.no (no fun g => g1 (UInt64.lt_iff_toNat_lt.1 g.1)) t1.extend.extend.extend.extend.extend (by omega)
  simp only [g1, not_true_eq_false, ite_false]
  refine Table.enter t1.extend.extend.extend.extend.extend.extend fun M2 t2 => ?_
  by_cases g2 : p.outcome.ctorIdx = 0
  on_goal 2 =>
    simp only [g2, not_false_eq_true, yes_true]
    steps_mem [code 39, code 40, code 41, code 35]
    exact hQ.no (no fun g => g2 (outcome_zero.2 g.2.1)) t2 (by omega)
  simp only [g2, not_true_eq_false, yes_false]
  have ww := num_word (t2.held 2 (by omega)).str (hv2 ▸ tally_at p 3 (by omega))
  rw [hE, show P 2 + 33 + (e + 9 * 3) = P 2 + (e + 108) - 48 by omega] at ww
  have ww : _ = p.rule.window.toNat := ww
  have at27 {q : St} : Ends prog ctx t_1864_c40 q Q ↔ Enter prog ctx 40 q Q := (code 40).symm
  steps_mem [code 39, ↓at27, sub_lit, lit_sub', yes_gt, yes_lt, yes_eq_zero, yes_not, reverse_enter, and_mask, and_mask', ww, sum_enter, Nat.mod_eq_of_lt ln,
    show ¬ e + 108 - 81 < e + 108 - 108 by omega, not_false_eq_true]
  by_cases g3 : now.toNat < p.opened.toNat + p.rule.window.toNat
  on_goal 2 =>
    simp only [g3, not_false_eq_true, yes_true]
    steps_mem [code 40, code 41, code 35]
    exact hQ.no (no fun g => g3 g.2.2.1) t2.extend (by omega)
  simp only [g3, not_true_eq_false, yes_false]
  by_cases g4 : p.count choice = 2 ^ 64 - 1
  · steps_mem [code 40, code 41, code 35, top_test lv, g4, yes_true]
    exact hQ.no (no fun g => by omega) t2.extend (by omega)
  have lc' : p.count choice + 1 < 2 ^ 64 := by omega
  steps_mem [code 40, code 41, top_test lv, g4, yes_false, succ_enter lc']
  refine put_enter (by omega) lc' fun M3 h3 => ?_
  have t3 := t2.extend.tallied (j := 2) (i := 8 + choice.ctorIdx) (E := Encodable.encode p.effect) (l := tally p) (by omega)
    (by rw [hv2, proposal_bytes]) (by rw [tally_length]; omega) (by rw [hE, show e + 9 * (8 + choice.ctorIdx) = e + 108 - 36 + 9 * choice.ctorIdx by omega]; exact h3)
  have hdl := h.high
  have hds := h.short
  obtain ⟨D, hD, rfl⟩ : ∃ D : Nat, (Nat.toU256 D).toNat = D ∧ d = D.toU256 := ⟨d.toNat, toNat_word d.toNat_lt, eq_word rfl⟩
  rw [hD] at hdl
  have sv := slice h (o := 18) (n := 9) (a := 18 + D) (by omega) (by rw [hD]; omega)
  rw [show (xs.drop 18).take 9 = num choice.ctorIdx from hb.2] at sv
  steps_mem [hxl, lit_sub']
  refine copy_enter t3.free (by omega) (by omega) (by omega) (by omega) fun M4 gr hm => ?_
  rw [sv] at hm
  have t4 := t3.set (i := 3) (by omega) gr hm (.inl (Nat.le_refl _))
  steps_mem []
  refine hQ.yes (c' := { c with proposal := some (p.addVote choice), vote := some choice }) (P := fun j => if j = 3 then f else P j)
    (f' := f + 32 + (9 + 31) / 32 * 32) ?_ ?_ (by omega)
  · simp only [roomLaw, RoomAction.rule, hrole, hprop, Option.bind_eq_bind, Option.bind_some, UInt64.lt_iff_toNat_lt.2 g1, outcome_zero.1 g2,
      show now.toNat < p.closes from g3, hvote, lc', and_self, guard, ite_true]; rfl
  refine Eq.mp (congrArg (Table _ _ _ _) (funext fun i => ?_)) t4
  match i with
  | 2 => exact (vote_bytes lc').symm
  | 0 | 1 | 3 | _ + 4 => rfl

end Knomosis.StepLaws
