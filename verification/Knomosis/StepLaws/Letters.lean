-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Contract

/-!
Knomosis.StepLaws.Letters: the fields of a room cell, a room action and a deal
action, and the letters that name them in `RoomFields` (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm LegalKernel.FaultProof LegalKernel.Encoding
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-- Its first part. -/
theorem _root_.Knomosis.StepVMRoot.Has.left {xs a b : List UInt8} {o : Nat} (h : Has xs o (a ++ b)) : Has xs o a := by
  have h := congrArg (List.take a.length) h
  rw [List.take_take, List.length_append, Nat.min_eq_left (by omega), List.take_left] at h
  exact h

/-- Its second part. -/
theorem _root_.Knomosis.StepVMRoot.Has.right {xs a b : List UInt8} {o : Nat} (h : Has xs o (a ++ b)) :
    Has xs (o + a.length) b := by
  have h := congrArg (List.drop a.length) h
  rw [List.drop_take, List.length_append, List.drop_drop, List.drop_left,
    Nat.add_sub_cancel_left] at h
  exact h

/-- What an encoded byte string starts with. -/
def head (n : Nat) : List UInt8 := 2 :: LegalKernel.Encoding.natToBytesLE n 8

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
  /-- An amount whose size is checked later. -/
  | small (n : Nat)
  /-- A side of a deal. -/
  | side (n : Nat)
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
  | .small _ => 0x6c
  | .side _ => 0x73
  | .hash _ => 0x68
  | .address _ => 0x61

/-- Its encoding. -/
def Field.bytes : Field → List UInt8
  | .num n | .flag n | .third n | .tag n | .side n => Encodable.encode (T := Nat) n
  | .amount n | .small n => encodeAmount n
  | .hash ys => head 32 ++ ys
  | .address ys => head 20 ++ ys

/-- Whether it has a value of its type. -/
def Field.Ok : Field → Prop
  | .num n | .tag n => n < 2 ^ 64
  | .flag n | .side n => n < 2
  | .third n => n < 3
  | .amount n | .small n => n < 2 ^ 256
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

variable {off N i j w L p : Nat} {d ret k : U256} {xs : List UInt8}

/-- What is known at a turn of the loop over the fields: the list at `L`, the words at `w`, and
free memory at `p`. -/
structure AtTurn (ctx : CallContext) (m : Memory) (p L w N i j : Nat) (d : U256) (xs : List UInt8)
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

/-- A short text, as the compiler writes it. -/
theorem Text.lit {cs : List UInt8} {n : Nat} {w : U256} (hf : Free m p) (hp : p + 64 < 2 ^ 64)
    (hn : cs.length = n) (h32 : n ≤ 32) (hw : ∀ t < n, w.toBytes.getD t 0 = cs.getD t 0) :
    Grown m ((((m.extend 64 32).write 64 (p + 64).toU256.toBytes).write p n.toU256.toBytes).write
      (p + 32) w.toBytes) p (p + 64) ∧
    Text ((((m.extend 64 32).write 64 (p + 64).toU256.toBytes).write p n.toU256.toBytes).write
      (p + 32) w.toBytes) p cs := by
  have h0 := hf.low
  subst hn
  refine ⟨hf.grow (by omega) (by omega) ?_ ?_, ?_, fun t ht => ?_⟩
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · same_mem
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · rw [← hw t ht, show 32 + (t + p) = p + 32 + t by omega, ← wordAt_getD _ _ (by omega)]
    rw [wordAt_same rfl]

/-- The letters of an action's fields, up to an effect where it has one. -/
def actionText : Nat → List UInt8
  | 26 => [0x75, 0x75, 0x75, 0x68, 0x61, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75,
      0x75, 0x75]
  | 27 => [0x75, 0x75, 0x62]
  | 29 => [0x75, 0x75, 0x63]
  | 35 => [0x75, 0x6c, 0x6c]
  | 36 | 38 => [0x75, 0x75, 0x75]
  | 37 => [0x75, 0x68, 0x75, 0x75, 0x75, 0x75, 0x75, 0x6c, 0x6c, 0x75, 0x6c]
  | 39 => [0x75, 0x75, 0x75, 0x6d, 0x68, 0x75, 0x6d]
  | 40 => [0x75, 0x75, 0x75, 0x62, 0x75, 0x75, 0x75, 0x75, 0x73, 0x75, 0x6d]
  | 41 => [0x75, 0x75, 0x75, 0x75, 0x6d]
  | 42 => [0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x6d, 0x6d, 0x6d]
  | _ => [0x75, 0x75]

/-- The letters of an effect. -/
def effectText : Nat → List UInt8
  | 0 => [0x74, 0x68, 0x61, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75]
  | 1 => [0x74, 0x75, 0x75]
  | 2 => [0x74, 0x75, 0x75, 0x6d]
  | _ => [0x74, 0x68, 0x75, 0x75, 0x75, 0x75, 0x75, 0x6c, 0x6c, 0x75, 0x6c]

end Knomosis.StepLaws
