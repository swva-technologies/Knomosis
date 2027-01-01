-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.RoomLaw

/-!
Knomosis.StepLaws.Opening: the law that opens a room, from the deployed bytes
(MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}
  {f C : Nat} {P : Nat → Nat} {now : Turn} {signer : ActorId} {c : RoomCells}

/-- The record that the compiler concatenates: what the fields hold before the members, none, and the rest. -/
theorem Table.record {g : Nat} {v : Nat → List UInt8} {A B : List UInt8} (t : Table m g C P v) (hA : A.length = 88)
    (hB : B.length = 108) (hg : g + 1024 < 2 ^ 64) :
    Table ((((((((((((m.extend 64 32).write (g + 32) A).write (g + 120) (Nat.toU256 0).toBytes).extend (g - 64) 32).extend
      (g - 64 + 32) 9).write (g + 120) (num 0)).write (g + 9 + 120) (Nat.toU256 0).toBytes).write (g + 9 + 120) B).write
      (g + 9 + 205 - 97 + 120) (Nat.toU256 0).toBytes).write g (Nat.toU256 (237 - 32)).toBytes).write 64
      (g + (237 + 31) / 32 * 32).toU256.toBytes).write C g.toU256.toBytes) (g + (237 + 31) / 32 * 32) C
      (fun j => if j = 0 then g else P j) (upd v 0 (A ++ (num 0 ++ B))) := by
  have n0 := num_length 0
  have h1 := t.low
  have h2 := t.high
  refine t.make (i := 0) (by omega) ?_ ?_ ?_ ?_ ?_ (by omega)
  · unwritten
  · refine Laid.append (b := g + 120) ?_ (Laid.append (b := g + 9 + 120) ?_ ?_ (by omega)) (by omega)
    · still_laid
    · still_laid
    · still_laid
  · simp (disch := omega) only [wordAt_other, wordAt_same, List.length_append, hA, hB, num_length]
  · simp (disch := omega) only [wordAt_same]
  · simp only [List.length_append, hA, hB, num_length]; omega

gather_of 8 346 gather346

set_option maxRecDepth 4000 in
/-- **`_open`** is the law. -/
theorem open_enter {room registrar steward : UInt64} {hash : ByteArray} {exit : LegalKernel.Bridge.EthAddress}
    {rule rule' : VoteRule} (t : Table m f C P c.values)
    (hx : xs = Encoding.Codec.roomAction.encodeFields (.openRoom room registrar steward hash exit rule rule'))
    (hs : hash.size = 32) (h : BytesIn ctx d xs) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : Lawful Q s f C c (roomLaw now signer c (.openRoom room registrar steward hash exit rule rule'))) :
    Enter prog ctx 319 ⟨C.toU256 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have hlow := t.low
  have hhigh := t.high
  let A : List UInt8 := Encodable.encode registrar ++ (Encodable.encode steward ++ (Encodable.encode hash ++ Encodable.encode exit))
  let B : List UInt8 := Encodable.encode rule ++ Encodable.encode rule'
  have hA : A.length = 88 := by
    change (num _ ++ (num _ ++ (Encodable.encode hash ++ Encodable.encode exit))).length = 88
    simp only [List.length_append, num_length, bytes_length, address_length, hs]
  have hB : B.length = 108 := by simp only [B, List.length_append, rule_length]
  have hx' : xs = num room.toNat ++ (A ++ B) := by rw [hx]; simp only [A, B, List.append_assoc]; rfl
  have hxl : xs.length = 97 + 108 := by rw [hx', List.length_append, List.length_append, num_length, hA, hB]
  obtain ⟨h0, h9⟩ : Num xs 0 room.toNat ∧ Has xs 9 (A ++ B) := num_of (by rw [hx']; exact List.take_length ..)
  have h97 : Has xs 97 B := by have := h9.right; rwa [hA] at this
  obtain ⟨h97, h151⟩ := rule_of h97
  have hv : cellBytes (some ({ registrar, steward, charterHash := hash, exitAddress := exit, members := 0, charterRule := rule, payoutRule := rule' } : Room)) =
      A ++ (num 0 ++ B) := by simp only [cellBytes, A, B, List.append_assoc]; rfl
  have h151 := (rule_of (b := []) (by rwa [List.append_nil])).1
  clear_value A B
  have l0 := h0.1
  simp only [Nat.reduceMul] at l0
  obtain ⟨hp, hlen, hhi, hlo⟩ := t.length (i := 0) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at hp
  have at12 {q : St} : Ends prog ctx t_1a7c_c47 q Q ↔ Enter prog ctx 47 q Q := (code 47).symm
  have hl : (c.values 0).length < 2 ^ 256 := by have := t.free.top; omega
  have fail (M : Memory) (tM : Table M f C P c.values)
      (hc : ¬ (room < roomLimit ∧ c.room = none ∧ rule.valid ∧ rule'.valid)) :
      Enter prog ctx 47 ⟨Nat.toU256 1 :: xs.length.toU256 :: C.toU256 :: d :: ret :: s, M⟩ Q := by
    steps_mem [code 47, code 48]
    refine hQ.no ?_ tM (by omega)
    simp only [roomLaw, guard, hc, ite_false]; rfl
  have first : room < roomLimit ↔ room.toNat < 4611686018427387904 := UInt64.lt_iff_toNat_lt
  have e62 : (Nat.toU256 room.toNat).ltCheck (Nat.toU256 4611686018427387904) = yes (room.toNat < 4611686018427387904) :=
    yes_lt (by omega) (by decide)
  have at_loop {q : St} : Ends prog ctx t_1a4f_c319 q Q ↔ Enter prog ctx 346 q Q := (Enter.of (show prog[346]? = some t_1a4f_c319 from rfl)).symm
  obtain ⟨r1, r2, r3, r4, -⟩ := h0.seen_first h (by omega)
  replace r3 : _ = (0 : U256) := r3
  steps_mem [code 319, ↓at_loop, r1, r2, r3]
  refine (gather346 8 0 rfl).2 ?_
  steps_mem [code 346, r4, last_turn, code 46, code 49, code 48, rule97_enter h h97, rule151_enter h h151, hp, hlen,
    low64 l0, low64' l0, e62, yes_not, yes_eq_zero,
    ↓at12, zero_test hl, not_not]
  by_cases hr : room.toNat < 4611686018427387904
  on_goal 2 =>
    simp only [hr, not_false_eq_true, ite_true, yes_true]
    exact fail _ t fun h => hr (first.1 h.1)
  by_cases g2 : (c.values 0).length = 0
  on_goal 2 =>
    simp only [hr, g2, not_false_eq_true, not_true_eq_false, ite_true, ite_false, yes_true]
    exact fail _ t.extend.extend fun h => g2 (room_empty.2 h.2.1)
  by_cases g3 : rule.valid = true
  on_goal 2 =>
    simp only [hr, g2, g3, not_true_eq_false, ite_false]
    exact fail _ t.extend.extend fun h => g3 h.2.2.1
  by_cases g4 : rule'.valid = true
  on_goal 2 =>
    simp only [hr, g2, g3, g4, not_true_eq_false, ite_false]
    exact fail _ t.extend.extend fun h => g4 h.2.2.2
  simp only [hr, g2, g3, g4, not_true_eq_false, ite_false, yes_false]
  have t1 := (t.extend (a := C) (n := 32)).extend (a := P 0) (n := 32)
  revert t1
  generalize (m.extend C 32).extend (P 0) 32 = M
  intro t1
  have hdl := h.high
  have hds := h.short
  obtain ⟨D, hD, rfl⟩ : ∃ D : Nat, (Nat.toU256 D).toNat = D ∧ d = D.toU256 := ⟨d.toNat, toNat_word d.toNat_lt, eq_word rfl⟩
  rw [hD] at hdl
  have sA := slice h (o := 9) (n := 88) (a := D + 9) (by omega) (by rw [hD])
  have sB := slice h (o := 97) (n := 108) (a := D + 97) (by omega) (by rw [hD])
  rw [show (xs.drop 9).take 88 = A by
    rw [hx', List.drop_left' (num_length _), List.take_left' hA]] at sA
  rw [show (xs.drop 97).take 108 = B by
    rw [hx', ← List.append_assoc, List.drop_left' (by rw [List.length_append, num_length, hA]), ← hB, List.take_length]] at sB
  have r41 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 41) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  have g97 : (Nat.toU256 97).gtCheck (Nat.toU256 205) = 0 := by decide +kernel
  have hw : (reverse (Nat.toU256 0)).and (~~~ (Nat.toU256 1 <<< 192 - Nat.toU256 1)) = headWord (Nat.toU256 0) := rfl
  steps_mem [code 47, reverse_enter, hxl, t1.free.ptr, r41, g97, hw]
  obtain ⟨M1, e1, g1, hz⟩ := num_made (v := 0) t1.free (by omega) (by omega)
  rw [← e1]
  clear e1
  have t2 := t1.grown g1
  have hrd := hz.read
  rw [num_length] at hrd
  have h2 := t2.free.low
  have r237 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 237) (ret := r) (s := s') (Q := Q') (p := f + 64) (by omega)
  steps_mem [t2.free.ptr, hz.str.1, num_length, hrd, sub_lit, word_sub, wordAt_below, read_below, read_extend, sA, sB,
    show f + 64 + 9 + 205 - 97 + 120 - (f + 64) = 237 by omega, r237]
  refine hQ.yes (c' := { c with room := some { registrar, steward, charterHash := hash, exitAddress := exit, members := 0, charterRule := rule, payoutRule := rule' } })
    ?_ (P := fun j => if j = 0 then f + 64 else P j) (f' := f + 64 + (237 + 31) / 32 * 32) ?_ (by omega)
  · simp only [roomLaw, guard, show room < roomLimit ∧ c.room = none ∧ rule.valid = true ∧ rule'.valid = true from
      ⟨first.2 hr, room_empty.1 g2, g3, g4⟩]
    simp
  have hc : (RoomCells.values { c with room := some { registrar, steward, charterHash := hash, exitAddress := exit, members := 0, charterRule := rule, payoutRule := rule' } }) =
      upd c.values 0 (A ++ (num 0 ++ B)) := by
    funext i
    match i with
    | 0 => exact hv
    | 1 | 2 | 3 | _ + 4 => rfl
  rw [hc]
  exact t2.record hA hB (by omega)

end Knomosis.StepLaws
