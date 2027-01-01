-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Letters
import Knomosis.StepLaws.Reads

/-!
Knomosis.StepLaws.Fields: `RoomFields._words` reads a cell's value as exactly
the fields that a list names, or reverts (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256}

/-- One string after the other. -/
theorem has_append {xs a b : List UInt8} {o : Nat} (h : Has xs o a) (h' : Has xs (o + a.length) b) :
    Has xs o (a ++ b) := by
  unfold Has at *
  rw [List.length_append, List.take_add, h, List.drop_drop, h']

/-- Bytes that are there. -/
theorem has_slice {xs : List UInt8} {o k : Nat} (h : o + k ≤ xs.length) :
    ((xs.drop o).take k).length = k ∧ Has xs o ((xs.drop o).take k) := by
  have : ((xs.drop o).take k).length = k := by rw [List.length_take, List.length_drop]; omega
  exact ⟨this, by unfold Has; rw [this]⟩

variable {off N i j w L p : Nat} {d ret : U256} {xs : List UInt8} {c : UInt8}

/-- What a turn leaves. -/
def Turned (ctx : Env) (m : Memory) (p L w i off : Nat) (ret d : U256)
    (len : U256) (s : List U256) (Q : Res → Prop) : Prop :=
  ∀ m' p' j', Free m' p' → p ≤ p' → p' ≤ p + 64 → Same m m' 96 (w - 64) → j' ≤ i + 1 →
    Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: len :: (i + 1).toU256 ::
      w.toU256 :: ret :: j'.toU256 :: s, m'⟩ Q

/-- The field of a letter that stands at `off`. -/
def FieldAt (xs : List UInt8) (off : Nat) (c : UInt8) (fld : Field) : Prop :=
  fld.letter = c ∧ fld.Ok ∧ Has xs off fld.bytes

set_option hygiene false in
/-- The start of a turn. -/
local macro "turn_start" h:ident c:term : tactic => `(tactic| (
  have hlow := ($h).low
  have hlist := ($h).list
  have hhigh := ($h).high
  have hroom := ($h).room
  have hi := ($h).turn
  have hj := ($h).count
  have hh := ($h).fields.high
  have hs := ($h).fields.short
  have hlt : (yes (i < N)).eqCheck 0 = 0 := by rw [yes_not, yes_eq_zero, not_not]; exact hi
  have hne {x : Nat} (hx : x < 256) (hxc : x ≠ $c) :
      ¬ (Nat.toU256 $c <<< 248 - Nat.toU256 x <<< 248 = 0) := by
    revert x; decide +kernel
  have hne2 {x : Nat} (hx : x < 256) (hxc : x ≠ $c) :
      ¬ (Nat.toU256 x <<< 248 - Nat.toU256 $c <<< 248 = 0) := by
    revert x; decide +kernel
  have hne' {x : Nat} (hx : x < 256) (hxc : x ≠ $c) :
      (Nat.toU256 $c <<< 248).eqCheck (Nat.toU256 x <<< 248) = Nat.toU256 0 := by
    revert x; decide +kernel
  have hself' : (Nat.toU256 $c <<< 248).eqCheck (Nat.toU256 $c <<< 248) = Nat.toU256 1 := by
    decide +kernel
  have l1 : Nat.toU256 13 <<< 251 = Nat.toU256 104 <<< 248 := by decide +kernel
  have l2 : Nat.toU256 49 <<< 249 = Nat.toU256 98 <<< 248 := by decide +kernel
  have l3 : Nat.toU256 29 <<< 250 = Nat.toU256 116 <<< 248 := by decide +kernel
  have hself : Nat.toU256 $c <<< 248 - Nat.toU256 $c <<< 248 = 0 := by decide +kernel
  have hc : (m.byteAt (32 + (i + L))).toU256 = Nat.toU256 $c := by rw [($h).letter]; rfl
  have at_loop {q : St} : Ends prog ctx t_0e0b_c223 q Q ↔ Enter prog ctx 223 q Q := (code 223).symm
  have l4 : Nat.toU256 27 <<< 250 = Nat.toU256 108 <<< 248 := by decide +kernel
  rw [Enter.of (show prog[223]? = some t_0e0b_c223 from rfl)]
  steps_mem [h.len, yes_lt (show i < 2 ^ 256 by omega) (show N < 2 ^ 256 by omega), hlt, first_byte, hc,
    hself, hself', hne', l1, l4, hne, code 14]))

set_option hygiene false in
/-- The end of a turn: a word is written. -/
local macro "turn_word" e:term : tactic => `(tactic| (
  rw [item_enter (n := N) (by omega) (by omega)
    (by simp (disch := omega) only [wordAt_other, wordAt_extend, h.words])]
  steps_mem [code 220, code 18, code 23, next_enter]
  refine hQ _ $e (j + 1) ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ (by omega)
  · simp (disch := omega) only [wordAt_other, wordAt_same, wordAt_extend, h.free.ptr]
  · omega
  · omega
  · simp (disch := omega) only [wordAt_other, wordAt_extend, h.free.zero]
  · omega
  · omega
  · same_mem))

set_option maxRecDepth 4000 in
/-- A turn that reads an amount. -/
theorem turn_amount (h : AtTurn ctx m p L w N i j d xs 0x6d) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x6d fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x6d fld →
      Turned ctx m p L w i (off + fld.bytes.length) ret d xs.length.toU256 s Q) :
    Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: xs.length.toU256 :: i.toU256 ::
      w.toU256 :: ret :: j.toU256 :: s, m⟩ Q := by
  turn_start h 0x6d
  refine readAmount_enter h.fields hx (fun hc => ?_) fun n hn => ?_
  · steps []
    refine no fun ⟨fld, h1, h2, h3⟩ => hc ?_
    cases fld <;> first | exact ⟨_, h2, h3⟩ | simp [Field.letter] at h1
  have hQ := yes_ (.amount n) ⟨rfl, hn.1, hn.2⟩
  steps_mem [next_enter]
  turn_word p

set_option maxRecDepth 4000 in
/-- A turn that reads an amount of a deal. -/
theorem turn_small (h : AtTurn ctx m p L w N i j d xs 0x6c) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x6c fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x6c fld →
      Turned ctx m p L w i (off + fld.bytes.length) ret d xs.length.toU256 s Q) :
    Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: xs.length.toU256 :: i.toU256 ::
      w.toU256 :: ret :: j.toU256 :: s, m⟩ Q := by
  turn_start h 0x6c
  refine readAmount_enter h.fields hx (fun hc => ?_) fun n hn => ?_
  · steps []
    refine no fun ⟨fld, h1, h2, h3⟩ => hc ?_
    cases fld <;> first | exact ⟨_, h2, h3⟩ | simp [Field.letter] at h1
  have hQ := yes_ (.small n) ⟨rfl, hn.1, hn.2⟩
  steps_mem [next_enter]
  turn_word p

set_option hygiene false in
/-- The end of a turn that writes no word. -/
local macro "turn_skip" : tactic => `(tactic| (
  refine hQ _ p j ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ (by omega)
  · simp (disch := omega) only [wordAt_extend, h.free.ptr]
  · omega
  · omega
  · simp (disch := omega) only [wordAt_extend, h.free.zero]
  · omega
  · omega
  · same_mem))

set_option hygiene false in
/-- The number that a turn reads. -/
local macro "number_turn" : tactic => `(tactic| (
  refine readUint_enter h.fields hx (fun hc => ?_) fun n hn => ?_
  · steps []
    refine no fun ⟨fld, h1, h2, h3⟩ => hc ?_
    cases fld <;> first
      | exact ⟨_, h2, h3⟩
      | exact ⟨_, Nat.lt_trans h2 (by decide), h3⟩
      | (simp [Field.letter] at h1; done)
  have hlow : n < 2 ^ 64 := hn.1
  steps_mem [low64 hlow, low64' hlow, l2, l3, hne, hne2, hne', hself, hself', code 147, code 148, code 23, code 220,
    next_enter, yes_gt (show n < 2 ^ 256 by omega) (show 1 < 2 ^ 256 by omega),
    yes_gt (show n < 2 ^ 256 by omega) (show 2 < 2 ^ 256 by omega), yes_eq_zero]))

set_option maxRecDepth 4000 in
/-- A turn that reads a number. -/
theorem turn_num (h : AtTurn ctx m p L w N i j d xs 0x75) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x75 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x75 fld →
      Turned ctx m p L w i (off + fld.bytes.length) ret d xs.length.toU256 s Q) :
    Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: xs.length.toU256 :: i.toU256 ::
      w.toU256 :: ret :: j.toU256 :: s, m⟩ Q := by
  turn_start h 0x75
  number_turn
  have hQ := yes_ (.num n) ⟨rfl, hn.1, hn.2⟩
  turn_word p

set_option maxRecDepth 4000 in
/-- A turn that reads an effect's tag. -/
theorem turn_tag (h : AtTurn ctx m p L w N i j d xs 0x74) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x74 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x74 fld →
      Turned ctx m p L w i (off + fld.bytes.length) ret d xs.length.toU256 s Q) :
    Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: xs.length.toU256 :: i.toU256 ::
      w.toU256 :: ret :: j.toU256 :: s, m⟩ Q := by
  turn_start h 0x74
  number_turn
  have hQ := yes_ (.tag n) ⟨rfl, hn.1, hn.2⟩
  turn_skip

set_option maxRecDepth 4000 in
/-- A turn that reads one of three. -/
theorem turn_third (h : AtTurn ctx m p L w N i j d xs 0x63) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x63 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x63 fld →
      Turned ctx m p L w i (off + fld.bytes.length) ret d xs.length.toU256 s Q) :
    Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: xs.length.toU256 :: i.toU256 ::
      w.toU256 :: ret :: j.toU256 :: s, m⟩ Q := by
  turn_start h 0x63
  number_turn
  have hroom' {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  refine check Iff.rfl (fun hc => no (fun ⟨fld, h1, h2, h3⟩ => hc ?_) _) fun h2 => ?_
  · cases fld <;> first
      | (simp [Field.letter] at h1; done)
      | (have : n = _ := hn.inj ⟨Nat.lt_trans h2 (by decide), h3⟩
         have h2 : _ < 3 := h2
         omega)
  have hQ := yes_ (.third n) ⟨rfl, show n < 3 by omega, hn.2⟩
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  all_goals
    steps_mem [h.free.ptr, hroom', code 148, code 18, next_enter]
    turn_word (p + 64)

set_option maxRecDepth 4000 in
/-- A turn that reads a side of a deal. -/
theorem turn_side (h : AtTurn ctx m p L w N i j d xs 0x73) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x73 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x73 fld →
      Turned ctx m p L w i (off + fld.bytes.length) ret d xs.length.toU256 s Q) :
    Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: xs.length.toU256 :: i.toU256 ::
      w.toU256 :: ret :: j.toU256 :: s, m⟩ Q := by
  turn_start h 0x73
  number_turn
  have hroom' {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  refine check Iff.rfl (fun hc => no (fun ⟨fld, h1, h2, h3⟩ => hc ?_) _) fun h2 => ?_
  · cases fld <;> first
      | (simp [Field.letter] at h1; done)
      | (have : n = _ := hn.inj ⟨Nat.lt_trans h2 (by decide), h3⟩
         have h2 : _ < 2 := h2
         omega)
  have hQ := yes_ (.side n) ⟨rfl, show n < 2 by omega, hn.2⟩
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  all_goals
    steps_mem [h.free.ptr, hroom', code 18, next_enter]
    turn_word (p + 64)

set_option maxRecDepth 4000 in
/-- A turn that reads false or true. -/
theorem turn_flag (h : AtTurn ctx m p L w N i j d xs 0x62) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x62 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x62 fld →
      Turned ctx m p L w i (off + fld.bytes.length) ret d xs.length.toU256 s Q) :
    Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: xs.length.toU256 :: i.toU256 ::
      w.toU256 :: ret :: j.toU256 :: s, m⟩ Q := by
  turn_start h 0x62
  number_turn
  refine check Iff.rfl (fun hc => no (fun ⟨fld, h1, h2, h3⟩ => hc ?_) _) fun h2 => ?_
  · cases fld <;> first
      | (simp [Field.letter] at h1; done)
      | (have : n = _ := hn.inj ⟨Nat.lt_trans h2 (by decide), h3⟩
         have h2 : _ < 2 := h2
         omega)
  have hQ := yes_ (.flag n) ⟨rfl, show n < 2 by omega, hn.2⟩
  turn_word p

/-- What a turn needs of a head. -/
theorem head_field {n k : Nat} (hk : k < 2 ^ 64) (hn : Tagged xs off 2 8 n)
    (h : n = k ∧ off + 9 + k ≤ xs.length) :
    ((xs.drop (off + 9)).take k).length = k ∧ Has xs off (head k ++ (xs.drop (off + 9)).take k) := by
  obtain ⟨rfl, hl⟩ := h
  exact ⟨(has_slice hl).1, has_append hn.2 (has_slice hl).2⟩

/-- A field with a head has one. -/
theorem head_of {k : Nat} {ys : List UInt8} (hk : k < 2 ^ 64) (hy : ys.length = k)
    (h : Has xs off (head k ++ ys)) : Tagged xs off 2 8 k ∧ off + 9 + k ≤ xs.length := by
  refine ⟨⟨hk, h.left⟩, ?_⟩
  have := h.length (by simp [head])
  rw [List.length_append, hy, show (head k).length = 9 from rfl] at this
  omega

set_option maxRecDepth 4000 in
/-- A turn that reads a hash. -/
theorem turn_hash (h : AtTurn ctx m p L w N i j d xs 0x68) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x68 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x68 fld →
      Turned ctx m p L w i (off + fld.bytes.length) ret d xs.length.toU256 s Q) :
    Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: xs.length.toU256 :: i.toU256 ::
      w.toU256 :: ret :: j.toU256 :: s, m⟩ Q := by
  turn_start h 0x68
  have hroom' {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  have bad : (¬ (Tagged xs off 2 8 32 ∧ off + 9 + 32 ≤ xs.length)) → ∀ z, Q (.reverted z) := fun hc =>
    no fun ⟨fld, h1, h2, h3⟩ => hc (by
      cases fld <;> first
        | (simp [Field.letter] at h1; done)
        | exact head_of (by decide) h2 h3)
  refine readHead_enter h.fields hx (fun hc => ?_) fun n hn => ?_
  · steps []
    exact bad fun h => hc ⟨_, h.1⟩
  have hlow : n < 2 ^ 64 := hn.1
  have hle := hn.le
  steps_mem [low64 hlow, low64' hlow, sum_enter]
  refine check (gt_zero (by omega) (by omega)) (fun hc => bad (fun h => hc (hn.inj h.1 ▸ h.2)) _) fun h1 => ?_
  refine check (sub_zero (b := 32) (by omega) (by omega)) (fun hc => bad (fun h => hc (hn.inj h.1)) _) fun h2 => ?_
  subst h2
  obtain ⟨h3, h4⟩ := head_field (by decide) hn ⟨rfl, h1⟩
  have hQ := yes_ (.hash _) ⟨rfl, h3, h4⟩
  rw [show (Field.hash ((xs.drop (off + 9)).take 32)).bytes.length = 41 by
    simp only [Field.bytes, List.length_append, h3]; rfl] at hQ
  rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
  steps_mem [h.free.ptr, hroom', next_enter]
  turn_word (p + 64)

set_option maxRecDepth 4000 in
/-- A turn that reads an address. -/
theorem turn_address (h : AtTurn ctx m p L w N i j d xs 0x61) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x61 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x61 fld →
      Turned ctx m p L w i (off + fld.bytes.length) ret d xs.length.toU256 s Q) :
    Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: xs.length.toU256 :: i.toU256 ::
      w.toU256 :: ret :: j.toU256 :: s, m⟩ Q := by
  turn_start h 0x61
  have bad : (¬ (Tagged xs off 2 8 20 ∧ off + 9 + 20 ≤ xs.length)) → ∀ z, Q (.reverted z) := fun hc =>
    no fun ⟨fld, h1, h2, h3⟩ => hc (by
      cases fld <;> first
        | (simp [Field.letter] at h1; done)
        | exact head_of (by decide) h2 h3)
  have at_loop {q : St} : Ends prog ctx t_0f6b_c222 q Q ↔ Enter prog ctx 222 q Q := (code 222).symm
  have ht := (tagged_iff (o := off) (t := 2) (k := 8) h.fields (by omega)).1.mt
  have ht' := (tagged_iff (o := off) (t := 2) (k := 8) h.fields (by omega)).2
  obtain ⟨p1, p2, p3⟩ := place h.fields (o := off) (by omega)
  steps_mem [code 303, Nat.toU256_add_toU256, p1, p2, p3]
  refine check (inside_check (by omega) (by omega)) (fun hc => bad (fun h => hc (by omega)) _) fun h1 => ?_
  rw [ite_eq_left ((inside_check (by omega) (by omega)).2 h1), tag_word h.fields h1]
  refine check (tag_sub (t := 2)) (fun hc => bad (fun h => ht (fun hx => hc hx.2) ⟨_, h.1⟩) _) fun h2 => ?_
  rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega)),
    ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
  refine check (gt_zero (by omega) (by omega)) (fun hc => bad (fun h => by omega) _) fun h3 => ?_
  obtain ⟨n, hn⟩ := ht' ⟨by omega, h2⟩
  have hg := hn.gather h.fields (by omega)
  have hlow : n < 2 ^ 64 := hn.1
  rw [show (Nat.toU256 off + d + Nat.toU256 1).toNat = d.toNat + off + 1 by
    rw [U256.toNat_add, p2, toNat_word (by omega), Nat.lowBits_eq]; omega]
  refine (gather221 7 1 rfl).2 ?_
  rw [show wordOf ctx (d.toNat + off + 1) = _ from rfl] at hg
  steps_mem [code 222, show (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 by decide +kernel, hg, low64 hlow, low64' hlow, sum_enter]
  refine check (gt_zero (by omega) (by omega)) (fun hc => bad (fun h => hc (hn.inj h.1 ▸ h.2)) _) fun h4 => ?_
  refine check (sub_zero (b := 20) (by omega) (by omega)) (fun hc => bad (fun h => hc (hn.inj h.1)) _) fun h5 => ?_
  subst h5
  obtain ⟨h6, h7⟩ := head_field (by decide) hn ⟨rfl, h4⟩
  have hQ := yes_ (.address _) ⟨rfl, h6, h7⟩
  rw [show (Field.address ((xs.drop (off + 9)).take 20)).bytes.length = 29 by
    simp only [Field.bytes, List.length_append, h6]; rfl, Nat.add_comm off] at hQ
  rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
  steps_mem [next_enter]
  turn_word p

end Knomosis.StepLaws
