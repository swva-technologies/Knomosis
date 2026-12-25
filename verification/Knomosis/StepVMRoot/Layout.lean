-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Fits

/-!
Knomosis.StepVMRoot.Layout: `RoomFields._words`, from the deployed bytes: the
fields of a room action that is an encoding are read to their end (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.Encoding

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-- Its first part. -/
theorem Has.left {xs a b : List UInt8} {o : Nat} (h : Has xs o (a ++ b)) : Has xs o a := by
  have h := congrArg (List.take a.length) h
  rw [List.take_take, List.length_append, Nat.min_eq_left (by omega), List.take_left] at h
  exact h

/-- Its second part. -/
theorem Has.right {xs a b : List UInt8} {o : Nat} (h : Has xs o (a ++ b)) :
    Has xs (o + a.length) b := by
  have h := congrArg (List.drop a.length) h
  rw [List.drop_take, List.length_append, List.drop_drop, List.drop_left,
    Nat.add_sub_cancel_left] at h
  exact h

/-- What an encoded byte string starts with. -/
def head (n : Nat) : List UInt8 := 2 :: LegalKernel.Encoding.natToBytesLE n 8

/-- The loop over the bytes of a number, in the loop over the fields. -/
theorem gather202 {w : U256} {s : List U256} (k : Nat) : ∀ i, i + k = 8 →
    (Enter prog ctx 202 ⟨w :: gather w i :: i.toU256 :: s, m⟩ Q ↔
      Enter prog ctx 202 ⟨w :: gather w 8 :: Nat.toU256 8 :: s, m⟩ Q) := by
  induction k with
  | zero =>
    intro i hi
    have h8 : i = 8 := by omega
    subst h8
    exact Iff.rfl
  | succ k ih =>
    intro i hi
    rw [← ih (i + 1) (by omega), gather, Enter.of (show prog[202]? = some t_30c7_c202 from rfl)]
    generalize gather w i = g
    have hlt : ¬ i.toU256.ltCheck (Nat.toU256 8) = 0 :=
      U256.ltCheck_ne_zero_of_toNat_lt (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
      rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
    steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)]

/-- The loop over the bytes of a number, before an effect. -/
theorem gather198 {w : U256} {s : List U256} (k : Nat) : ∀ i, i + k = 8 →
    (Enter prog ctx 198 ⟨w :: gather w i :: i.toU256 :: s, m⟩ Q ↔
      Enter prog ctx 198 ⟨w :: gather w 8 :: Nat.toU256 8 :: s, m⟩ Q) := by
  induction k with
  | zero =>
    intro i hi
    have h8 : i = 8 := by omega
    subst h8
    exact Iff.rfl
  | succ k ih =>
    intro i hi
    rw [← ih (i + 1) (by omega), gather, Enter.of (show prog[198]? = some t_3268_c198 from rfl)]
    generalize gather w i = g
    have hlt : ¬ i.toU256.ltCheck (Nat.toU256 8) = 0 :=
      U256.ltCheck_ne_zero_of_toNat_lt (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
      rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
    steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)]

/-- The loop over the bytes of a length. -/
theorem gather247 {w c : U256} {s : List U256} (k : Nat) : ∀ i, i + k = 8 →
    (Enter prog ctx 247 ⟨w :: i.toU256 :: c :: gather w i :: s, m⟩ Q ↔
      Enter prog ctx 247 ⟨w :: Nat.toU256 8 :: c :: gather w 8 :: s, m⟩ Q) := by
  induction k with
  | zero =>
    intro i hi
    have h8 : i = 8 := by omega
    subst h8
    exact Iff.rfl
  | succ k ih =>
    intro i hi
    rw [← ih (i + 1) (by omega), gather, Enter.of (show prog[247]? = some t_4a83_c247 from rfl)]
    generalize gather w i = g
    have hlt : ¬ i.toU256.ltCheck (Nat.toU256 8) = 0 :=
      U256.ltCheck_ne_zero_of_toNat_lt (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
      rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
    steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)]

/-- **`readHeadAt`** of an encoded byte string reads its length. -/
theorem readHead_enter {d ret : U256} {xs : List UInt8} {n o : Nat} (h : BytesIn ctx d xs)
    (hx : Has xs o (head n)) (hn : n < 2 ^ 64) :
    Enter prog ctx 201 ⟨d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(o + 9).toU256 :: n.toU256 :: s, m⟩) := by
  have hxl : (head n).length = 9 := rfl
  have hl := hx.length (fun e => by rw [e] at hxl; cases hxl)
  rw [hxl] at hl
  have hh := h.high
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h.fits (o := o) (k := 8) hl
  have hg := gather_eq (w := wordOf ctx (d.toNat + o + 1)) (n := n) (by omega) (fun i hi => by
    rw [wordOf_getD (by omega), show d.toNat + o + 1 + i = d.toNat + (o + (i + 1)) by omega,
      h.bytes _ (by omega), hx.getD (by omega), ← natToBytesLE_getD n 8 i hi]
    rfl) 8 (Nat.le_refl _)
  rw [Nat.mod_eq_of_lt (by simpa using hn)] at hg
  have h2 : wordOf ctx (d.toNat + o) >>> 248 = Nat.toU256 2 := by
    refine U256.toNat_inj _ _ ?_
    rw [U256.toNat_shiftRight, word_top, wordOf_getD (by omega), Nat.add_assoc,
      h.bytes _ (by omega), hx.getD (by omega)]
    rfl
  have at_loop {q : St} : Ends prog ctx t_4a83_c201 q Q ↔ Enter prog ctx 247 q Q :=
    (Enter.of (show prog[247]? = some t_4a83_c201 from rfl)).symm
  have hz : Nat.toU256 2 - Nat.toU256 2 = 0 := by decide +kernel
  simp only [Nat.reduceAdd] at r3 r4
  steps [code 201, code 161, r1, r2, r3, r4, r5, r6, h2, hz, ↓at_loop, ite_true,
    Nat.toU256_add_toU256]
  refine (gather247 8 0 rfl).trans ?_
  rw [at_loop.symm]
  steps [last_turn, ↓reduceIte]
  exact Iff.of_eq (congrArg (fun w => Q (.returned ⟨(o + 9).toU256 :: w :: s, m⟩))
    ((congrArg (U256.and · _) (eq_word hg)).trans (low64 hn)))

/-! ### The fields -/

/-- A field of a room action, and its letter in the contract's lists. -/
inductive Field where
  /-- A number. -/
  | num (n : Nat)
  /-- False or true. -/
  | flag (n : Nat)
  /-- One of three. -/
  | third (n : Nat)
  /-- An effect's tag. -/
  | tag (n : Nat)
  /-- An amount. -/
  | amount (n : Nat)
  /-- A hash. -/
  | hash (ys : List UInt8)
  /-- An address on L1. -/
  | address (ys : List UInt8)

/-- Its letter. -/
def Field.letter : Field → UInt8
  | .num _ => 0x75
  | .flag _ => 0x62
  | .third _ => 0x63
  | .tag _ => 0x74
  | .amount _ => 0x6d
  | .hash _ => 0x68
  | .address _ => 0x61

/-- Its encoding. -/
def Field.bytes : Field → List UInt8
  | .num n | .flag n | .third n | .tag n => Encodable.encode (T := Nat) n
  | .amount n => encodeAmount n
  | .hash ys => head 32 ++ ys
  | .address ys => head 20 ++ ys

/-- Whether it has a value of its type. -/
def Field.Ok : Field → Prop
  | .num n | .tag n => n < 2 ^ 64
  | .flag n => n < 2
  | .third n => n < 3
  | .amount n => n < 2 ^ 256
  | .hash ys => ys.length = 32
  | .address ys => ys.length = 20

/-- The first byte of a word, alone. -/
theorem first_byte (m : Memory) (a : Nat) :
    (~~~ (Nat.toU256 1 <<< 248 - Nat.toU256 1)).and (m.wordAt a) = (m.byteAt a).toU256 <<< 248 := by
  have hb : (m.byteAt a).toNat = (m.wordAt a).toNat >>> 248 := by
    rw [word_top, wordAt_getD m a (by omega), Nat.add_zero]
  have hw := (m.wordAt a).toNat_lt
  refine U256.toNat_inj _ _ ?_
  rw [U256.toNat_and, U256.toNat_shiftLeft, UInt8.toNat_toU256, hb,
    show (~~~ (Nat.toU256 1 <<< 248 - Nat.toU256 1)).toNat = (2 ^ 8 - 1) <<< 248 by decide +kernel]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  generalize (m.wordAt a).toNat = v at hw
  rw [Nat.mod_eq_of_lt (by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have := Nat.div_mul_le_self v (2 ^ 248)
    omega), Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h1 : j ≥ 248
  · by_cases h2 : j - 248 < 8
    · simp [h1, h2, show 248 + (j - 248) = j by omega]
    · have : v.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw
        (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h1, h2, show 248 + (j - 248) = j by omega, this]
  · simp [h1]

section

variable {off N i j w L p : Nat} {d ret k : U256} {xs : List UInt8}

/-- What is known at a turn of the loop over the fields: the list at `L`, the words at `w`, and
free memory at `p`. -/
structure Turn (ctx : CallContext) (m : Memory) (p L w N i j : Nat) (d : U256) (xs : List UInt8)
    (letter : UInt8) : Prop where
  /-- The fields are in the call data. -/
  fields : BytesIn ctx d xs
  /-- Free memory. -/
  free : Free m p
  /-- There is room. -/
  room : p + 128 < 2 ^ 64
  /-- The words are in memory in use. -/
  low : 128 ≤ L
  /-- They end before free memory. -/
  high : w + 32 + 32 * N ≤ p
  /-- One word for each letter. -/
  words : m.wordAt w = N.toU256
  /-- The list's length. -/
  len : m.wordAt L = N.toU256
  /-- The list ends before the words. -/
  list : L + 32 + N ≤ w
  /-- The turn. -/
  turn : i < N
  /-- The words written. -/
  count : j ≤ i
  /-- This turn's letter. -/
  letter : m.byteAt (32 + (i + L)) = letter

/-- What a turn leaves. -/
def Turned (ctx : CallContext) (m : Memory) (p L w i off : Nat) (ret d k : U256)
    (len : U256) (s : List U256) (Q : Res → Prop) : Prop :=
  ∀ m' p' j', Free m' p' → p ≤ p' → p' ≤ p + 64 → Same m m' 96 (w - 64) → j' ≤ i + 1 →
    Enter prog ctx 203 ⟨off.toU256 :: ret :: L.toU256 :: d :: len :: j'.toU256 :: w.toU256 :: k ::
      (i + 1).toU256 :: s, m'⟩ Q

set_option hygiene false in
/-- The start of a turn. -/
local macro "turn_start" h:ident c:term : tactic => `(tactic| (
  have hlow := ($h).low
  have hlist := ($h).list
  have hhigh := ($h).high
  have hroom := ($h).room
  have hi := ($h).turn
  have hj := ($h).count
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
  have at_loop {q : St} : Ends prog ctx t_2efc_c203 q Q ↔ Enter prog ctx 203 q Q :=
    (Enter.of (show prog[203]? = some t_2efc_c203 from rfl)).symm
  rw [Enter.of (show prog[203]? = some t_2efc_c203 from rfl)]))

set_option hygiene false in
/-- The end of a turn: a word is written. -/
local macro "turn_word" e:term : tactic => `(tactic| (
  rw [item_enter (n := N) (by omega) (by omega)
    (by simp (disch := omega) only [wordAt_other, wordAt_extend, h.words])]
  steps_mem [code 66, code 69]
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
theorem turn_amount {n : Nat} (h : Turn ctx m p L w N i j d xs 0x6d) (hx : Has xs off (encodeAmount n))
    (hn : n < 2 ^ 256) (hQ : Turned ctx m p L w i (off + 33) ret d k xs.length.toU256 s Q) :
    Enter prog ctx 203 ⟨off.toU256 :: ret :: L.toU256 :: d :: xs.length.toU256 :: j.toU256 ::
      w.toU256 :: k :: i.toU256 :: s, m⟩ Q := by
  turn_start h 0x6d
  steps_mem [h.len, yes_lt (show i < 2 ^ 256 by omega) (show N < 2 ^ 256 by omega), hlt, first_byte, hc,
    hself, readAmount_enter h.fields hx hn, next_enter]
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
  obtain ⟨h1, h2, h3⟩ := gather_uint h.fields hx (by omega)
  have hh := h.fields.high
  have hs := h.fields.short
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h.fields.fits (o := off) (k := 8) h3
  have r7 : (d + off.toU256 + Nat.toU256 1).toNat = d.toNat + off + 1 := by
    rw [U256.toNat_add, r5, toNat_word (by omega), Nat.lowBits_eq]; omega
  simp only [Nat.reduceAdd] at r3 r4
  unfold wordOf at h1
  have at_gather {q : St} : Ends prog ctx t_30c7_c203 q Q ↔ Enter prog ctx 202 q Q :=
    (Enter.of (show prog[202]? = some t_30c7_c203 from rfl)).symm
  steps_mem [h.len, yes_lt (show i < 2 ^ 256 by omega) (show N < 2 ^ 256 by omega), hlt, first_byte,
    hc, l1, hself, hne, code 161, r1, r2, r3, r4, r5, r6, h2, ↓at_gather]
  refine (gather202 8 0 rfl).2 ?_
  rw [at_gather.symm]
  steps_mem [last_turn, r7, h1, l2, l3, hne, hne2, hne', hself, hself', code 67, code 66, code 68, code 69,
    next_enter, yes_gt (show n < 2 ^ 256 by omega) (show 1 < 2 ^ 256 by omega),
    yes_gt (show n < 2 ^ 256 by omega) (show 2 < 2 ^ 256 by omega), yes_eq_zero]))

set_option maxRecDepth 4000 in
/-- A turn that reads a number. -/
theorem turn_num {n : Nat} (h : Turn ctx m p L w N i j d xs 0x75)
    (hx : Has xs off (Encodable.encode (T := Nat) n))
    (hn : n < 2 ^ 64) (hQ : Turned ctx m p L w i (off + 9) ret d k xs.length.toU256 s Q) :
    Enter prog ctx 203 ⟨off.toU256 :: ret :: L.toU256 :: d :: xs.length.toU256 :: j.toU256 ::
      w.toU256 :: k :: i.toU256 :: s, m⟩ Q := by
  turn_start h 0x75
  number_turn
  turn_word p

set_option maxRecDepth 4000 in
/-- A turn that reads false or true. -/
theorem turn_flag {n : Nat} (h : Turn ctx m p L w N i j d xs 0x62)
    (hx : Has xs off (Encodable.encode (T := Nat) n))
    (hn : n < 2) (hQ : Turned ctx m p L w i (off + 9) ret d k xs.length.toU256 s Q) :
    Enter prog ctx 203 ⟨off.toU256 :: ret :: L.toU256 :: d :: xs.length.toU256 :: j.toU256 ::
      w.toU256 :: k :: i.toU256 :: s, m⟩ Q := by
  turn_start h 0x62
  number_turn
  rw [ite_eq_left (show ¬ 1 < n by omega)]
  turn_word p

set_option maxRecDepth 4000 in
/-- A turn that reads an effect's tag. -/
theorem turn_tag {n : Nat} (h : Turn ctx m p L w N i j d xs 0x74)
    (hx : Has xs off (Encodable.encode (T := Nat) n))
    (hn : n < 2 ^ 64) (hQ : Turned ctx m p L w i (off + 9) ret d k xs.length.toU256 s Q) :
    Enter prog ctx 203 ⟨off.toU256 :: ret :: L.toU256 :: d :: xs.length.toU256 :: j.toU256 ::
      w.toU256 :: k :: i.toU256 :: s, m⟩ Q := by
  turn_start h 0x74
  number_turn
  turn_skip

set_option maxRecDepth 4000 in
/-- A turn that reads one of three. -/
theorem turn_third {n : Nat} (h : Turn ctx m p L w N i j d xs 0x63)
    (hx : Has xs off (Encodable.encode (T := Nat) n))
    (hn : n < 3) (hQ : Turned ctx m p L w i (off + 9) ret d k xs.length.toU256 s Q) :
    Enter prog ctx 203 ⟨off.toU256 :: ret :: L.toU256 :: d :: xs.length.toU256 :: j.toU256 ::
      w.toU256 :: k :: i.toU256 :: s, m⟩ Q := by
  turn_start h 0x63
  number_turn
  have hroom' {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  rw [ite_eq_left (show ¬ 2 < n by omega)]
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  all_goals
    steps_mem [h.free.ptr, hroom', code 68, next_enter]
    turn_word (p + 64)

set_option maxRecDepth 4000 in
/-- A turn that reads a hash. -/
theorem turn_hash (h : Turn ctx m p L w N i j d xs 0x68)
    (hx : Has xs off (head 32)) (hl : off + 41 ≤ xs.length)
    (hQ : Turned ctx m p L w i (off + 41) ret d k xs.length.toU256 s Q) :
    Enter prog ctx 203 ⟨off.toU256 :: ret :: L.toU256 :: d :: xs.length.toU256 :: j.toU256 ::
      w.toU256 :: k :: i.toU256 :: s, m⟩ Q := by
  have hroom' {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p)
      (by have := h.room; omega)
  turn_start h 0x68
  have hh := h.fields.high
  have hs := h.fields.short
  have hg {a b : Nat} (ha : a ≤ b) (hb : b < 2 ^ 32) : a.toU256.gtCheck b.toU256 = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by rwa [toNat_word (by omega), toNat_word (by omega)])
  steps_mem [l1, h.len, yes_lt (show i < 2 ^ 256 by omega) (show N < 2 ^ 256 by omega), hlt, first_byte, hc,
    hself, hne, readHead_enter h.fields hx, low64' (show 32 < 2 ^ 64 by omega), low64' (show 20 < 2 ^ 64 by omega), sum_enter, hg, h.free.ptr, hroom',
    next_enter]
  turn_word (p + 64)

set_option maxRecDepth 4000 in
/-- A turn that reads an address. -/
theorem turn_address (h : Turn ctx m p L w N i j d xs 0x61)
    (hx : Has xs off (head 20)) (hl : off + 29 ≤ xs.length)
    (hQ : Turned ctx m p L w i (off + 29) ret d k xs.length.toU256 s Q) :
    Enter prog ctx 203 ⟨off.toU256 :: ret :: L.toU256 :: d :: xs.length.toU256 :: j.toU256 ::
      w.toU256 :: k :: i.toU256 :: s, m⟩ Q := by
  turn_start h 0x61
  have hh := h.fields.high
  have hs := h.fields.short
  have hg {a b : Nat} (ha : a ≤ b) (hb : b < 2 ^ 32) : a.toU256.gtCheck b.toU256 = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by rwa [toNat_word (by omega), toNat_word (by omega)])
  steps_mem [l1, h.len, yes_lt (show i < 2 ^ 256 by omega) (show N < 2 ^ 256 by omega), hlt, first_byte, hc,
    hself, hne, readHead_enter h.fields hx, low64' (show 32 < 2 ^ 64 by omega), low64' (show 20 < 2 ^ 64 by omega), sum_enter, hg, next_enter]
  turn_word p

end

end Knomosis.StepVMRoot
