-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.LawGate.Reads

/-!
Knomosis.LawGate.Fields: `RoomFields._words` reads a cell's value as exactly
the fields that a list names, or reverts (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256}

variable {off p : Nat} {d ret : U256} {xs : List UInt8} {c : UInt8}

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
  steps_mem [code 102, code 48, hm, hm', hself, hself', hne', l1, l4, hne]))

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

set_option hygiene false in
/-- The amount that is read, in place. -/
local macro "amount_word" c:term : tactic => `(tactic| (
  have at_loop {q : St} : Ends prog ctx t_1c91_c48 q Q ↔ Enter prog ctx 95 q Q := (code 95).symm
  have ht := (tagged_iff (o := off) (t := 6) (k := 32) h (by omega)).1.mt
  have ht' := (tagged_iff (o := off) (t := 6) (k := 32) h (by omega)).2
  have bad : (¬ ∃ n, Tagged xs off 6 32 n) → ∀ z, Q (.reverted z) := fun hc =>
    no fun ⟨fld, h1, h2, h3⟩ => hc (by cases fld <;> first | exact ⟨_, h2, h3⟩ | simp [Field.letter] at h1)
  obtain ⟨p1, p2, p3⟩ := place h (o := off) (by omega)
  word_start $c
  steps [code 94, ↓at_loop, Nat.toU256_add_toU256, p1, p2, p3]
  refine check (inside_check (by omega) (by omega)) (fun hc => bad (ht (by omega)) _) fun h1 => ?_
  rw [ite_eq_left ((inside_check (by omega) (by omega)).2 h1), tag_word h h1]
  refine check (tag_sub (t := 6)) (fun hc => bad (ht (fun hx => hc hx.2)) _) fun h2 => ?_
  rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega)),
    ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
  refine check (gt_zero (by omega) (by omega)) (fun hc => bad (ht (by omega)) _) fun h3 => ?_
  obtain ⟨n, hn⟩ := ht' ⟨by omega, h2⟩
  have hlast : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  refine (gather_word 32 0 rfl).2 ?_
  have hg := hn.gather h (by omega)
  rw [show wordOf ctx (d.toNat + off + 1) = _ from rfl] at hg
  steps [code 95, hlast, ↓reduceIte, hg]))

/-- **`RoomFields._word`** of the letter 0x6d: the field is there, or no answer. -/
theorem word_amount (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x6d fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x6d fld → Worded m p off s Q fld) :
    Enter prog ctx 102 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x6d <<< 248 :: ret :: s, m⟩ Q := by
  amount_word 0x6d
  exact yes_ (.amount n) ⟨rfl, hn.1, hn.2⟩ _ p _ (grown_same hf) (by omega) (by rintro _ ⟨⟩; rfl)

/-- **`RoomFields._word`** of the letter 0x6c: the field is there, or no answer. -/
theorem word_small (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x6c fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x6c fld → Worded m p off s Q fld) :
    Enter prog ctx 102 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x6c <<< 248 :: ret :: s, m⟩ Q := by
  amount_word 0x6c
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
  steps_mem [low64 hlow, low64' hlow, l2, hne, hne', hself, hself', code 49, code 50, code 51,
    yes_gt (show n < 2 ^ 256 by omega) (show 1 < 2 ^ 256 by omega),
    yes_gt (show n < 2 ^ 256 by omega) (show 2 < 2 ^ 256 by omega), yes_eq_zero]))

/-- **`RoomFields._word`** of the letter 0x75: the field is there, or no answer. -/
theorem word_num (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x75 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x75 fld → Worded m p off s Q fld) :
    Enter prog ctx 102 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x75 <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x75
  number_word
  exact yes_ (.num n) ⟨rfl, hn.1, hn.2⟩ _ p _ (grown_same hf) (by omega) (by rintro _ ⟨⟩; rfl)

/-- **`RoomFields._word`** of the letter 0x74: the field is there, or no answer. -/
theorem word_tag (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x74 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x74 fld → Worded m p off s Q fld) :
    Enter prog ctx 102 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x74 <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x74
  number_word
  exact yes_ (.tag n) ⟨rfl, hn.1, hn.2⟩ _ p _ (grown_same hf) (by omega) nofun

/-- **`RoomFields._word`** of the letter 0x63: the field is there, or no answer. -/
theorem word_third (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x63 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x63 fld → Worded m p off s Q fld) :
    Enter prog ctx 102 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x63 <<< 248 :: ret :: s, m⟩ Q := by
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
    steps_mem [hf.ptr, hroom', code 50, code 51]
    word_hashed

/-- **`RoomFields._word`** of the letter 0x73: the field is there, or no answer. -/
theorem word_side (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x73 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x73 fld → Worded m p off s Q fld) :
    Enter prog ctx 102 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x73 <<< 248 :: ret :: s, m⟩ Q := by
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
    steps_mem [hf.ptr, hroom', code 51]
    word_hashed

/-- **`RoomFields._word`** of the letter 0x62: the field is there, or no answer. -/
theorem word_flag (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x62 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x62 fld → Worded m p off s Q fld) :
    Enter prog ctx 102 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x62 <<< 248 :: ret :: s, m⟩ Q := by
  word_start 0x62
  number_word
  refine check Iff.rfl (fun hc => no (fun ⟨fld, h1, h2, h3⟩ => hc ?_) _) fun h2 => ?_
  · cases fld <;> first
      | (simp [Field.letter] at h1; done)
      | (have : n = _ := hn.inj ⟨Nat.lt_trans h2 (by decide), h3⟩
         have h2 : _ < 2 := h2
         omega)
  exact yes_ (.flag n) ⟨rfl, show n < 2 by omega, hn.2⟩ _ p _ (grown_same hf) (by omega) (by rintro _ ⟨⟩; rfl)

/-- **`RoomFields._word`** of the letter 0x68: the field is there, or no answer. -/
theorem word_hash (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off 0x68 fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off 0x68 fld → Worded m p off s Q fld) :
    Enter prog ctx 102 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x68 <<< 248 :: ret :: s, m⟩ Q := by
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
  refine check (gt_zero (by omega) (by omega)) (fun hc => by steps [code 23]; exact bad (fun h => hc (hn.inj h.1 ▸ h.2)) _) fun h1 => ?_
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
    Enter prog ctx 102 ⟨d :: xs.length.toU256 :: off.toU256 :: Nat.toU256 0x61 <<< 248 :: ret :: s, m⟩ Q := by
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
  refine check (gt_zero (by omega) (by omega)) (fun hc => by steps [code 23]; exact bad (fun h => hc (hn.inj h.1 ▸ h.2)) _) fun h1 => ?_
  refine check (sub_zero (b := 20) (by omega) (by omega)) (fun hc => bad (fun h => hc (hn.inj h.1)) _) fun h2 => ?_
  subst h2
  obtain ⟨h3, h4⟩ := head_field (by decide) hn ⟨rfl, h1⟩
  have hQ := yes_ (.address _) ⟨rfl, h3, h4⟩
  rw [Worded, show (Field.address ((xs.drop (off + 9)).take 20)).bytes.length = 29 by
    simp only [Field.bytes, List.length_append, h3]; rfl] at hQ
  rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
  exact hQ _ p _ (grown_same hf) (by omega) nofun

end Knomosis.LawGate
