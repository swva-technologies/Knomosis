-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Arrays
import LegalKernel.FaultProof.StepVMCoherence

/-!
Knomosis.StepVMRoot.Fields: the fields of an action in the call data, as the
deployed bytes read them (MV.1c).

`actionFieldsForL1` says where each field of an action stands.  Each function
here reads one place, 8 or 32 bytes wide.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot
open LegalKernel.FaultProof.StepVMCoherence

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-- The bytes `xs` stand in the call data from `d` on. -/
structure BytesIn (ctx : CallContext) (d : U256) (xs : List UInt8) : Prop where
  /-- They end inside it. -/
  high : d.toNat + xs.length ≤ ctx.calldata.length
  /-- It is short. -/
  short : ctx.calldata.length < 2 ^ 32
  /-- Each byte. -/
  bytes : ∀ i < xs.length, ctx.calldata.getD (d.toNat + i) 0 = xs.getD i 0

/-- The bytes `mid` stand in `xs` from `o` on. -/
def Has (xs : List UInt8) (o : Nat) (mid : List UInt8) : Prop :=
  (xs.drop o).take mid.length = mid

/-- They end inside it. -/
theorem Has.length {xs mid : List UInt8} {o : Nat} (h : Has xs o mid) (h0 : mid ≠ []) :
    o + mid.length ≤ xs.length := by
  have := congrArg List.length h
  rw [List.length_take, List.length_drop] at this
  have := List.length_pos_iff.2 h0
  omega

/-- Each byte. -/
theorem Has.getD {xs mid : List UInt8} {o i : Nat} (h : Has xs o mid) (hi : i < mid.length) :
    xs.getD (o + i) 0 = mid.getD i 0 := by
  have h1 : ((xs.drop o).take mid.length)[i]? = mid[i]? := by rw [h]
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop] at h1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1]

/-- A byte of a word of call data. -/
theorem wordOf_getD {b i : Nat} (hi : i < 32) :
    (wordOf ctx b).toBytes.getD i 0 = ctx.calldata.getD (b + i) 0 := by
  rw [wordOf, Blanc.Lift.Bytes.toBytes_toU256 _ (by simp [sliceD_eq_map]), sliceD_eq_map]
  simp [hi]

/-- A number's 32 bytes, highest first. -/
theorem uint256BE_getD (n : Nat) {i : Nat} (hi : i < 32) :
    (uint256BE n).data.toList.getD i 0 = UInt8.ofNat (n >>> (248 - 8 * i)) := by
  have h (x : Nat) : (x &&& 0xFF).toUInt8 = UInt8.ofNat x := by
    apply UInt8.toNat_inj.1
    rw [show 0xFF = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp [Nat.toUInt8]
  iterate 32
    rcases i with _ | i
    · exact h _
  omega

/-- A number's 8 bytes, highest first. -/
theorem uint64BE_getD (n : Nat) {i : Nat} (hi : i < 8) :
    (uint64BE n).data.toList.getD i 0 = UInt8.ofNat (n >>> (56 - 8 * i)) := by
  have h (x : Nat) : (x &&& 0xFF).toUInt8 = UInt8.ofNat x := by
    apply UInt8.toNat_inj.1
    rw [show 0xFF = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp [Nat.toUInt8]
  iterate 8
    rcases i with _ | i
    · exact h _
  omega

/-- Bits of equal bytes. -/
theorem ofNat_bits {a b : Nat} (h : UInt8.ofNat a = UInt8.ofNat b) {j : Nat} (hj : j < 8) :
    a.testBit j = b.testBit j := by
  have := congrArg UInt8.toNat h
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at this
  have := congrArg (Nat.testBit · j) this
  simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] using this

/-- **A 32-byte field** is the word there. -/
theorem word_field {d : U256} {xs : List UInt8} {o n : Nat} (h : BytesIn ctx d xs)
    (hx : Has xs o (uint256BE n).data.toList) (hn : n < 2 ^ 256) :
    wordOf ctx (d.toNat + o) = n.toU256 := by
  have hl := hx.length (by simp [uint256BE])
  rw [show (uint256BE n).data.toList.length = 32 from rfl] at hl
  refine eq_word (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj : j < 256
  · have hb := wordOf_getD (ctx := ctx) (b := d.toNat + o) (i := 31 - j / 8) (by omega)
    rw [Nat.add_assoc, h.bytes _ (by omega), hx.getD (by change _ < 32; omega),
      uint256BE_getD _ (by omega), toBytes_getD _ (by omega)] at hb
    have := ofNat_bits hb (j := j % 8) (by omega)
    rwa [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      show 248 - 8 * (31 - j / 8) + j % 8 = j by omega] at this
  · have hp : 2 ^ 256 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt _) hp),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn hp)]

/-- **An 8-byte field** is the top of the word there. -/
theorem top_field {d : U256} {xs : List UInt8} {o n : Nat} (h : BytesIn ctx d xs)
    (hx : Has xs o (uint64BE n).data.toList) (hn : n < 2 ^ 64) :
    wordOf ctx (d.toNat + o) >>> 192 = n.toU256 := by
  have hl := hx.length (by simp [uint64BE])
  rw [show (uint64BE n).data.toList.length = 8 from rfl] at hl
  refine eq_word (Nat.eq_of_testBit_eq fun j => ?_)
  rw [U256.toNat_shiftRight, Nat.testBit_shiftRight]
  by_cases hj : j < 64
  · have hb := wordOf_getD (ctx := ctx) (b := d.toNat + o) (i := 7 - j / 8) (by omega)
    rw [Nat.add_assoc, h.bytes _ (by omega), hx.getD (by change _ < 8; omega),
      uint64BE_getD _ (by omega), toBytes_getD _ (by omega)] at hb
    have := ofNat_bits hb (j := j % 8) (by omega)
    rwa [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      show 248 - 8 * (7 - j / 8) + j % 8 = 192 + j by omega,
      show 56 - 8 * (7 - j / 8) + j % 8 = j by omega] at this
  · have hp : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    have hp' : 2 ^ 256 ≤ 2 ^ (192 + j) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt _) hp'),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn hp)]

/-- The compiler's `uint64` of a small number. -/
theorem low64 {n : Nat} (hn : n < 2 ^ 64) :
    (Nat.toU256 n).and (Nat.toU256 1 <<< 64 - Nat.toU256 1) = n.toU256 :=
  eq_word (by
    rw [mask64, U256.toNat_and, toNat_word (by omega), toNat_word (by omega),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn])

/-- It in the other order. -/
theorem low64' {n : Nat} (hn : n < 2 ^ 64) :
    (Nat.toU256 1 <<< 64 - Nat.toU256 1).and (Nat.toU256 n) = n.toU256 :=
  (U256.toNat_inj _ _ (by rw [U256.toNat_and, U256.toNat_and, Nat.and_comm])).trans (low64 hn)

/-- The compiler reads one field of 8 bytes. -/
local macro "field8" name:ident fn:num o:num : command => `(
  /-- **The 8-byte field** at this place. -/
  theorem $name {d ret : U256} {xs : List UInt8} {n : Nat} (h : BytesIn ctx d xs)
      (hx : Has xs $o (uint64BE n).data.toList) (hn : n < 2 ^ 64) :
      Enter prog ctx $fn ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
        Q (.returned ⟨n.toU256 :: s, m⟩) := by
    have h1 := h.high
    have h2 := h.short
    have hl := hx.length (by simp [uint64BE])
    rw [show (uint64BE n).data.toList.length = 8 from rfl] at hl
    have hg : (Nat.toU256 ($o + 8)).gtCheck (Nat.toU256 xs.length) = 0 :=
      U256.gtCheck_eq_zero_of_toNat_le (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    have hw := top_field h hx hn
    have ha : (Nat.toU256 $o + d).toNat = d.toNat + $o := by
      rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
    simp only [Nat.reduceAdd] at hg
    steps [code $fn, hg, ite_true, ha, hw])

/-- The compiler reads one field of 32 bytes. -/
local macro "field32" name:ident fn:num o:num : command => `(
  /-- **The 32-byte field** at this place. -/
  theorem $name {d ret : U256} {xs : List UInt8} {n : Nat} (h : BytesIn ctx d xs)
      (hx : Has xs $o (uint256BE n).data.toList) (hn : n < 2 ^ 256) :
      Enter prog ctx $fn ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
        Q (.returned ⟨n.toU256 :: s, m⟩) := by
    have h1 := h.high
    have h2 := h.short
    have hl := hx.length (by simp [uint256BE])
    rw [show (uint256BE n).data.toList.length = 32 from rfl] at hl
    have hg : (Nat.toU256 ($o + 32)).gtCheck (Nat.toU256 xs.length) = 0 :=
      U256.gtCheck_eq_zero_of_toNat_le (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    have hw := word_field h hx hn
    have ha : (Nat.toU256 $o + d).toNat = d.toNat + $o := by
      rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
    simp only [Nat.reduceAdd] at hg
    steps [code $fn, hg, ite_true, ha, hw])

field8 field8_8 117 8
field8 field8_16 120 16
field8 field8_48 137 48
field8 field8_72 143 72
field32 field32_8 194 8
field32 field32_16 215 16
field32 field32_24 217 24
field32 field32_40 195 40
field32 field32_80 244 80

/-- **The 8-byte field** at the start. -/
theorem field8_0 {d ret : U256} {xs : List UInt8} {n : Nat} (h : BytesIn ctx d xs)
    (hx : Has xs 0 (uint64BE n).data.toList) (hn : n < 2 ^ 64) :
    Enter prog ctx 116 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨n.toU256 :: s, m⟩) := by
  have h1 := h.high
  have h2 := h.short
  have hl := hx.length (by simp [uint64BE])
  rw [show (uint64BE n).data.toList.length = 8 from rfl] at hl
  have hg : (Nat.toU256 8).gtCheck (Nat.toU256 xs.length) = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by
      rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have hw := top_field h hx hn
  rw [Nat.add_zero] at hw
  steps [code 116, hg, ite_true, hw]

end Knomosis.StepVMRoot
