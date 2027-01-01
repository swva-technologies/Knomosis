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

variable {off p : Nat} {d ret : U256} {xs : List UInt8} {c : UInt8}

/-- The field of a letter that stands at `off`. -/
def FieldAt (xs : List UInt8) (off : Nat) (c : UInt8) (fld : Field) : Prop :=
  fld.letter = c ∧ fld.Ok ∧ Has xs off fld.bytes

/-- The number that a field is, if it is one. -/
def _root_.Knomosis.StepLaws.Field.value : Field → Option Nat
  | .num n | .amount n | .small n | .flag n => some n
  | _ => none

/-- What is left once the field `fld` has been read: its word is the number that it is. -/
def Worded (m : Memory) (p off : Nat) (s : List U256) (Q : Res → Prop) (fld : Field) : Prop :=
  ∀ m' p' w, Grown m m' p p' → p' ≤ p + 64 → (∀ n, fld.value = some n → w = n.toU256) → Q (.returned ⟨(off + fld.bytes.length).toU256 :: w :: s, m'⟩)

set_option hygiene false in
/-- The letter is known, so the tests on it are. -/
local macro "word_start" c:term : tactic => `(tactic| (
  have hlow := hf.low
  have hh := h.high
  have hs := h.short
  have hm : (Nat.toU256 $c <<< 248).and (~~~ (Nat.toU256 1 <<< 248 - Nat.toU256 1)) = Nat.toU256 $c <<< 248 := by
    decide +kernel
  have hm' : (~~~ (Nat.toU256 1 <<< 248 - Nat.toU256 1)).and (Nat.toU256 $c <<< 248) = Nat.toU256 $c <<< 248 := by
    decide +kernel
  have hne {x : Nat} (hx : x < 256) (hxc : x ≠ $c) :
      ¬ (Nat.toU256 $c <<< 248 - Nat.toU256 x <<< 248 = 0) := by
    revert x; decide +kernel
  have hne' {x : Nat} (hx : x < 256) (hxc : x ≠ $c) :
      (Nat.toU256 $c <<< 248).eqCheck (Nat.toU256 x <<< 248) = Nat.toU256 0 := by
    revert x; decide +kernel
  have hself : Nat.toU256 $c <<< 248 - Nat.toU256 $c <<< 248 = 0 := by decide +kernel
  have hself' : (Nat.toU256 $c <<< 248).eqCheck (Nat.toU256 $c <<< 248) = Nat.toU256 1 := by
    decide +kernel
  have l1 : Nat.toU256 13 <<< 251 = Nat.toU256 104 <<< 248 := by decide +kernel
  have l2 : Nat.toU256 49 <<< 249 = Nat.toU256 98 <<< 248 := by decide +kernel
  have l4 : Nat.toU256 27 <<< 250 = Nat.toU256 108 <<< 248 := by decide +kernel
  have hroom' {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  steps_mem [code 325, code 146, hm, hm', hself, hself', hne', l1, l4, hne]))

/-- Nothing was written. -/
theorem grown_same (hf : Free m p) : Grown m m p p := ⟨hf, by omega, Same.refl⟩

set_option hygiene false in
/-- A hashed word takes two words of memory. -/
local macro "word_hashed" : tactic => `(tactic| (
  refine hQ _ (p + 64) _ ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ (by omega) nofun
  · simp (disch := omega) only [wordAt_other, wordAt_same, wordAt_extend]
  · omega
  · omega
  · simp (disch := omega) only [wordAt_other, wordAt_extend, hf.zero]
  · omega
  · same_mem))

/-- **`RoomFields._word`** of the letter 0x6d: the field is there, or no answer. -/
theorem word_amount (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x6d fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x6d fld → Worded m p off s Q fld) :
    Enter prog ctx 325 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x6d <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x6d
  refine readAmount_enter h hx (fun hc => ?_) fun n hn => ?_
  · steps []
    refine no fun ⟨fld, h1, h2, h3⟩ => hc ?_
    cases fld <;> first | exact ⟨_, h2, h3⟩ | simp [Field.letter] at h1
  steps_mem []
  exact yes_ (.amount n) ⟨rfl, hn.1, hn.2⟩ _ p _ (grown_same hf) (by omega) (by rintro _ ⟨⟩; rfl)

/-- **`RoomFields._word`** of the letter 0x6c: the field is there, or no answer. -/
theorem word_small (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x6c fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x6c fld → Worded m p off s Q fld) :
    Enter prog ctx 325 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x6c <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x6c
  refine readAmount_enter h hx (fun hc => ?_) fun n hn => ?_
  · steps []
    refine no fun ⟨fld, h1, h2, h3⟩ => hc ?_
    cases fld <;> first | exact ⟨_, h2, h3⟩ | simp [Field.letter] at h1
  steps_mem []
  exact yes_ (.small n) ⟨rfl, hn.1, hn.2⟩ _ p _ (grown_same hf) (by omega) (by rintro _ ⟨⟩; rfl)

set_option hygiene false in
/-- The number that is read. -/
local macro "number_word" : tactic => `(tactic| (
  refine readUint_enter h hx (fun hc => ?_) fun n hn => ?_
  · steps []
    refine no fun ⟨fld, h1, h2, h3⟩ => hc ?_
    cases fld <;> first
      | exact ⟨_, h2, h3⟩
      | exact ⟨_, Nat.lt_trans h2 (by decide), h3⟩
      | (simp [Field.letter] at h1; done)
  have hlow : n < 2 ^ 64 := hn.1
  steps_mem [low64 hlow, low64' hlow, l2, hne, hne', hself, hself', code 147, code 148, code 149,
    yes_gt (show n < 2 ^ 256 by omega) (show 1 < 2 ^ 256 by omega),
    yes_gt (show n < 2 ^ 256 by omega) (show 2 < 2 ^ 256 by omega), yes_eq_zero]))

/-- **`RoomFields._word`** of the letter 0x75: the field is there, or no answer. -/
theorem word_num (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x75 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x75 fld → Worded m p off s Q fld) :
    Enter prog ctx 325 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x75 <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x75
  number_word
  exact yes_ (.num n) ⟨rfl, hn.1, hn.2⟩ _ p _ (grown_same hf) (by omega) (by rintro _ ⟨⟩; rfl)

/-- **`RoomFields._word`** of the letter 0x74: the field is there, or no answer. -/
theorem word_tag (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x74 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x74 fld → Worded m p off s Q fld) :
    Enter prog ctx 325 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x74 <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x74
  number_word
  exact yes_ (.tag n) ⟨rfl, hn.1, hn.2⟩ _ p _ (grown_same hf) (by omega) nofun

/-- **`RoomFields._word`** of the letter 0x63: the field is there, or no answer. -/
theorem word_third (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x63 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x63 fld → Worded m p off s Q fld) :
    Enter prog ctx 325 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x63 <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x63
  number_word
  refine check Iff.rfl (fun hc => no (fun ⟨fld, h1, h2, h3⟩ => hc ?_) _) fun h2 => ?_
  · cases fld <;> first
      | (simp [Field.letter] at h1; done)
      | (have : n = _ := hn.inj ⟨Nat.lt_trans h2 (by decide), h3⟩
         have h2 : _ < 3 := h2
         omega)
  have hQ := yes_ (.third n) ⟨rfl, show n < 3 by omega, hn.2⟩
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  all_goals
    steps_mem [hf.ptr, hroom', code 148, code 149]
    word_hashed

/-- **`RoomFields._word`** of the letter 0x73: the field is there, or no answer. -/
theorem word_side (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x73 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x73 fld → Worded m p off s Q fld) :
    Enter prog ctx 325 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x73 <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x73
  number_word
  refine check Iff.rfl (fun hc => no (fun ⟨fld, h1, h2, h3⟩ => hc ?_) _) fun h2 => ?_
  · cases fld <;> first
      | (simp [Field.letter] at h1; done)
      | (have : n = _ := hn.inj ⟨Nat.lt_trans h2 (by decide), h3⟩
         have h2 : _ < 2 := h2
         omega)
  have hQ := yes_ (.side n) ⟨rfl, show n < 2 by omega, hn.2⟩
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  all_goals
    steps_mem [hf.ptr, hroom', code 149]
    word_hashed

/-- **`RoomFields._word`** of the letter 0x62: the field is there, or no answer. -/
theorem word_flag (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x62 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x62 fld → Worded m p off s Q fld) :
    Enter prog ctx 325 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x62 <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x62
  number_word
  refine check Iff.rfl (fun hc => no (fun ⟨fld, h1, h2, h3⟩ => hc ?_) _) fun h2 => ?_
  · cases fld <;> first
      | (simp [Field.letter] at h1; done)
      | (have : n = _ := hn.inj ⟨Nat.lt_trans h2 (by decide), h3⟩
         have h2 : _ < 2 := h2
         omega)
  exact yes_ (.flag n) ⟨rfl, show n < 2 by omega, hn.2⟩ _ p _ (grown_same hf) (by omega) (by rintro _ ⟨⟩; rfl)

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

/-- **`RoomFields._word`** of the letter 0x68: the field is there, or no answer. -/
theorem word_hash (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x68 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x68 fld → Worded m p off s Q fld) :
    Enter prog ctx 325 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x68 <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x68
  have bad : (¬ (Tagged xs off 2 8 32 ∧ off + 9 + 32 ≤ xs.length)) → ∀ z, Q (.reverted z) := fun hc =>
    no fun ⟨fld, h1, h2, h3⟩ => hc (by
      cases fld <;> first
        | (simp [Field.letter] at h1; done)
        | exact head_of (by decide) h2 h3)
  refine readHead_enter h hx (fun hc => ?_) fun n hn => ?_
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
  rw [Worded, show (Field.hash ((xs.drop (off + 9)).take 32)).bytes.length = 41 by
    simp only [Field.bytes, List.length_append, h3]; rfl] at hQ
  rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
  steps_mem [hf.ptr, hroom']
  word_hashed

/-- **`RoomFields._word`** of the letter 0x61: the field is there, or no answer. -/
theorem word_address (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x61 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x61 fld → Worded m p off s Q fld) :
    Enter prog ctx 325 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x61 <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x61
  have bad : (¬ (Tagged xs off 2 8 20 ∧ off + 9 + 20 ≤ xs.length)) → ∀ z, Q (.reverted z) := fun hc =>
    no fun ⟨fld, h1, h2, h3⟩ => hc (by
      cases fld <;> first
        | (simp [Field.letter] at h1; done)
        | exact head_of (by decide) h2 h3)
  refine readHead_enter h hx (fun hc => ?_) fun n hn => ?_
  · steps []
    exact bad fun h => hc ⟨_, h.1⟩
  have hlow : n < 2 ^ 64 := hn.1
  have hle := hn.le
  steps_mem [low64 hlow, low64' hlow, sum_enter]
  refine check (gt_zero (by omega) (by omega)) (fun hc => bad (fun h => hc (hn.inj h.1 ▸ h.2)) _) fun h1 => ?_
  refine check (sub_zero (b := 20) (by omega) (by omega)) (fun hc => bad (fun h => hc (hn.inj h.1)) _) fun h2 => ?_
  subst h2
  obtain ⟨h3, h4⟩ := head_field (by decide) hn ⟨rfl, h1⟩
  have hQ := yes_ (.address _) ⟨rfl, h3, h4⟩
  rw [Worded, show (Field.address ((xs.drop (off + 9)).take 20)).bytes.length = 29 by
    simp only [Field.bytes, List.length_append, h3]; rfl] at hQ
  rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
  exact hQ _ p _ (grown_same hf) (by omega) nofun

end Knomosis.StepLaws
