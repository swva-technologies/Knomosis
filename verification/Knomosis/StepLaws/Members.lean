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
Knomosis.StepLaws.Members: the law that admits and removes members, from the
deployed bytes (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}
  {f C : Nat} {P : Nat → Nat} {now : Turn} {signer : ActorId} {c : RoomCells}

set_option maxRecDepth 4000 in
/-- **`_setRole`** is the law. -/
theorem setRole_enter {room actor : UInt64} {member : Bool} (t : Table m f C P c.values)
    (hx : xs = Encoding.Codec.roomAction.encodeFields (.setRole room actor member))
    (hr : ∀ r, c.room = some r → r.charterHash.size = 32) (h : BytesIn ctx d xs) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : Lawful Q s f C c (roomLaw now signer c (.setRole room actor member))) :
    Enter prog ctx 308 ⟨C.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hlow := t.low
  have hhigh := t.high
  have hb : Num xs 18 (if member then 1 else 0) := by
    have := (num_of (num_of (n := room) (has_start (hx.trans (List.append_nil _).symm))).2).2
    exact ⟨by split <;> omega, this⟩
  obtain ⟨hp, hlen, hhi, hlo⟩ := t.length (i := 0) (by omega)
  obtain ⟨hp1, hlen1, hhi1, hlo1⟩ := t.length (i := 1) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at hp
  have ls := signer.toNat_lt
  have hl : (c.values 0).length < 2 ^ 256 := by have := t.free.top; omega
  have hl1 : (c.values 1).length < 2 ^ 256 := by have := t.free.top; omega
  have at15 {q : St} : Ends prog ctx t_14cb_c27 q Q ↔ Enter prog ctx 27 q Q := (code 27).symm
  cases hroom : c.room with
  | none =>
    have hz : (c.values 0).length = 0 := room_empty.2 hroom
    steps_mem [code 308, code 27, code 30, hp, hlen, hz]
    refine hQ.no ?_ t.extend.extend (by omega)
    cases member <;> simp only [roomLaw, RoomAction.rule, hroom] <;> rfl
  | some r =>
    obtain ⟨A, B, hA, hB, h1, -, hv⟩ := room_split r (hr r hroom)
    have hv0 : c.values 0 = A ++ (num r.members.toNat ++ B) := by
      change cellBytes c.room = _
      rw [hroom, ← hv]
    have hz : (c.values 0).length = 205 := by rw [hv0]; simp only [List.length_append, num_length, hA, hB]
    have w1 := num_word (t.held 0 (by omega)).str (hv0 ▸ num_front h1)
    have w2 := num_word (t.held 0 (by omega)).str (hv0 ▸ num_after hA r.members.toNat_lt)
    have lr := r.registrar.toNat_lt
    have lm := r.members.toNat_lt
    steps_mem [code 308, ↓at15, hp, hlen, hz, reverse_enter, and_mask, and_mask', w1, low64' ls, low64 ls,
      yes_eq (show signer.toNat < 2 ^ 256 by omega) (show r.registrar.toNat < 2 ^ 256 by omega), yes_not]
    by_cases g1 : signer.toNat = r.registrar.toNat
    on_goal 2 =>
      simp only [g1, not_false_eq_true, yes_true]
      steps_mem [code 27, code 30]
      refine hQ.no ?_ t.extend.extend.extend (by omega)
      have g1 : signer ≠ r.registrar := fun e => g1 (by rw [e])
      cases member <;> simp only [roomLaw, RoomAction.rule, hroom, Option.bind_eq_bind, Option.bind_some, g1, false_and, guard, ite_false] <;> rfl
    simp only [g1, not_true_eq_false, yes_false]
    have t1 := ((t.extend (a := C) (n := 32)).extend (a := P 0) (n := 32)).extend (a := P 0 + 33) (n := 32)
    revert t1
    generalize ((m.extend C 32).extend (P 0) 32).extend (P 0 + 33) 32 = M
    intro t1
    have w2 := num_word (t1.held 0 (by omega)).str (hv0 ▸ num_after hA r.members.toNat_lt)
    obtain ⟨hp1, hlen1, hhi1, hlo1⟩ := t1.length (i := 1) (by omega)
    have e18 {st : List U256} {M' : Memory} {r : U256} {Q' : Res → Prop} := readUint18_at (Q := Q') (m := M') (s := st) (ret := r) h hb
    rw [show C + 32 * 1 = 32 + C by omega] at hp1
    have hp1' : M.wordAt (C + 32) = (P 1).toU256 := by rw [Nat.add_comm]; exact hp1
    have role : (c.values 1).length = 0 ↔ c.role = none := role_empty
    have t2 := ((t1.extend (a := P 0 + 121) (n := 32)).extend (a := 32 + C) (n := 32)).extend (a := P 1) (n := 32)
    have t2' := ((t1.extend (a := P 0 + 121) (n := 32)).extend (a := C + 32) (n := 32)).extend (a := P 1) (n := 32)
    have ln := now.toNat_lt
    cases member with
    | true =>
      steps_mem [code 27, reverse_enter, e18, and_mask, and_mask', w2, hp1, hp1', hlen1, zero_test hl1, ite_true, Nat.sub_self, top_test lm]
      by_cases g2 : (c.values 1).length = 0
      on_goal 2 =>
        simp only [g2, show 1 % 2 ^ 64 = 1 by omega, yes_false, ite_true, ite_false]
        steps_mem [code 29]
        refine hQ.no ?_ t2 (by omega)
        simp only [roomLaw, RoomAction.rule, hroom, Option.bind_eq_bind, Option.bind_some, mt role.2 g2, false_and, and_false, guard, ite_false]; rfl
      have one : ¬ Nat.toU256 1 = 0 := by decide +kernel
      simp only [g2, show 1 % 2 ^ 64 = 1 by omega, yes_true, one, ite_true, ite_false]
      by_cases g3 : r.members.toNat = 2 ^ 64 - 1
      · simp only [g3, yes_true]
        steps_mem [code 28, code 29]
        refine hQ.no ?_ t2 (by omega)
        simp only [roomLaw, RoomAction.rule, hroom, Option.bind_eq_bind, Option.bind_some, show ¬ r.members.toNat + 1 < 2 ^ 64 by omega, and_false, guard, ite_false]; rfl
      simp only [g3, yes_false]
      steps_mem [code 28, low64 ln]
      refine made_enter t2.free (by omega) ln fun M2 gr hm => ?_
      steps_mem [succ_enter (show r.members.toNat + 1 < 2 ^ 64 by omega), reverse_enter, and_mask, and_mask']
      have t3 := t2.set (i := 1) (by omega) gr hm (.inl (Nat.le_refl _))
      have t4 := t3.count (i := 0) (a := A) (b := B) (q := P 0 + 121) (n := r.members.toNat) (k := r.members.toNat + 1) (by omega)
        (by simp only [upd, hv0]; rfl) (by rw [hA]; rfl) (by omega) (putWord_comm _ _)
      rw [show C + 32 * 1 = 32 + C by omega] at t4
      rw [Nat.mod_eq_of_lt (show r.members.toNat + 1 < 2 ^ 64 by omega)]
      refine hQ.yes (c' := { c with room := some { r with members := r.members + 1 }, role := some now })
        (P := fun j => if j = 1 then f else P j) (f' := f + 64) ?_ (Eq.mp ?_ t4) (by omega)
      · have g1 := UInt64.toNat_inj.1 g1
        simp only [roomLaw, RoomAction.rule, hroom, Option.bind_eq_bind, Option.bind_some, g1, role.1 g2, show r.members.toNat + 1 < 2 ^ 64 by omega,
          and_self, guard, ite_true]; rfl
      · congr 1
        funext i
        match i with
        | 0 => exact (by rw [show r.members.toNat + 1 = (r.members + 1).toNat by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by change _ + 1 < _; omega)]; rfl]; exact (hv _).symm)
        | 1 | 2 | 3 | _ + 4 => rfl
    | false =>
      steps_mem [code 27, reverse_enter, e18, and_mask, and_mask', w2, hp1, hp1', hlen1, zero_test hl1, Bool.false_eq_true, ite_false]
      by_cases g2 : (c.values 1).length = 0
      · simp only [g2, ite_true, yes_true]
        steps_mem [code 25]
        refine hQ.no ?_ t2' (by omega)
        simp only [roomLaw, RoomAction.rule, hroom, Option.bind_eq_bind, Option.bind_some, role.1 g2, ne_eq, not_true_eq_false, and_false, guard, ite_false]; rfl
      simp only [g2, show ¬ 0 % 2 ^ 64 = 1 by omega, yes_false, ite_true, ite_false]
      have r32 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
        room_enter (ctx := ctx) (m := M) (n := 32) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
      steps_mem [t1.free.ptr, wordAt_extend, r32, reverse_enter, and_mask, and_mask']
      have t4 := (t2'.clear (i := 1) (by omega) (by omega)).count (i := 0) (a := A) (b := B) (q := P 0 + 121) (n := r.members.toNat)
        (k := (r.members - 1).toNat) (by omega) (by simp only [upd, hv0]; rfl) (by rw [hA]; rfl) (UInt64.toNat_lt _)
        (putWord_comm _ _)
      have hk : (~~~Nat.toU256 0 + Nat.toU256 r.members.toNat).toNat % 2 ^ 64 = (r.members - 1).toNat := by
        rw [U256.toNat_add, U256.toNat_complement, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq, UInt64.toNat_sub]
        change _ = (2 ^ 64 - 1 + _) % 2 ^ 64
        omega
      rw [hk]
      refine hQ.yes (c' := { c with room := some { r with members := r.members - 1 }, role := none })
        (P := fun j => if j = 1 then f else P j) (f' := f + 32) ?_ (Eq.mp ?_ t4) (by omega)
      · have g1 := UInt64.toNat_inj.1 g1
        simp only [roomLaw, RoomAction.rule, hroom, Option.bind_eq_bind, Option.bind_some, g1, ne_eq, mt role.2 g2, not_false_eq_true,
          and_self, guard, ite_true]; rfl
      · congr 1
        funext i
        match i with
        | 0 => exact (hv _).symm
        | 1 | 2 | 3 | _ + 4 => rfl

end Knomosis.StepLaws
