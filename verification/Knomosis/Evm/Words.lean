-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Blanc.Lift.MemFacts
import Jaune.WordBits
import LegalKernel.FaultProof.Smt

/-!
Knomosis.Evm.Words: the EVM's words as the byte strings of the specification
(MV.1a).

The state tree of `LegalKernel.FaultProof.Smt` is over byte strings and an
arbitrary hash.  Here the byte strings are the big-endian bytes of 256-bit
words, and the hash is the EVM's keccak-256.
-/

namespace Knomosis.Evm

open Jaune Blanc.Lift LegalKernel.FaultProof

/-- The 32 bytes of a word. -/
def wordBytes (w : U256) : ByteArray := ⟨w.toBytes.toArray⟩

/-- Keccak-256, as the EVM computes it. -/
def keccak (x : ByteArray) : ByteArray := wordBytes (keccakBytes x.data.toList)

/-- A word is 32 bytes. -/
theorem wordBytes_size (w : U256) : (wordBytes w).size = 32 := by
  simp [wordBytes, ByteArray.size, U256.length_toBytes]

/-- Different words have different bytes. -/
theorem wordBytes_inj {v w : U256} : wordBytes v = wordBytes w ↔ v = w := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' : v.toBytes = w.toBytes := by
    simpa [wordBytes] using congrArg (fun b => b.data.toList) h
  rw [← U256.toU256_toBytes v, h', U256.toU256_toBytes]

/-- The word 0 is the hash of an empty subtree. -/
theorem wordBytes_zero : wordBytes 0 = emptyHash := by decide +kernel

/-- The hash of two words' bytes, as one string. -/
theorem keccakBytes_pair (a b : U256) :
    keccakBytes (wordBytes a ++ wordBytes b).data.toList = keccakTwoWords a b := by
  simp [wordBytes, keccakTwoWords]

/-- Byte `i` of a word. -/
theorem toBytes_getElem? (w : U256) {i : Nat} (hi : i < 32) :
    w.toBytes[i]? = some (UInt8.ofNat (w.toNat >>> (248 - 8 * i))) := by
  have hl : i < w.toBytes.length := by rw [U256.length_toBytes]; exact hi
  have h := U256.toNat_getD_toBytes w i
  rw [ite_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl,
    Option.getD_some] at h
  rw [List.getElem?_eq_getElem hl]
  congr 1
  apply UInt8.toNat_inj.1
  rw [h, UInt8.toNat_ofNat']

/-- `(w & ~0xff) | kind`: the first 31 bytes of `w`, then `kind`. -/
def tagWord (kind : Nat) (w : U256) : U256 :=
  U256.or (U256.and w (~~~ Nat.toU256 0xff)) (Nat.toU256 kind)

/-- The bits of a tagged word. -/
theorem testBit_tagWord {kind : Nat} (hk : kind < 256) (w : U256) (j : Nat) :
    (tagWord kind w).toNat.testBit j = if j < 8 then kind.testBit j else w.toNat.testBit j := by
  have hm : 2 ^ 256 - 1 - 255 = 2 ^ 8 * (2 ^ 248 - 1) := by decide
  rw [tagWord, U256.toNat_or, U256.toNat_and, U256.toNat_complement,
    U256.toNat_toU256_of_lt (show 255 < 2 ^ 256 by decide),
    U256.toNat_toU256_of_lt (show kind < 2 ^ 256 from Nat.lt_trans hk (by decide)), hm,
    Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  split
  · simp [show ¬ 8 ≤ j by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (n := 2) (by decide)
      (show 8 ≤ j by omega)))]
    by_cases hj : j < 256
    · simp [show 8 ≤ j by omega, show j - 8 < 248 by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt
        (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp

/-- The bytes of a tagged word. -/
theorem toBytes_tagWord (kind : UInt8) (w : U256) :
    (tagWord kind.toNat w).toBytes = w.toBytes.take 31 ++ [kind] := by
  have hlen : (w.toBytes.take 31).length = 31 := by simp [U256.length_toBytes]
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_trichotomy i 31 with hi | rfl | hi
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi,
      toBytes_getElem? _ (by omega), toBytes_getElem? _ (by omega)]
    refine congrArg some (UInt8.toNat_inj.1 ?_)
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight, testBit_tagWord kind.toNat_lt, ite_eq_right (by omega)]
  · rw [List.getElem?_append_right (by omega), toBytes_getElem? _ (by omega), hlen]
    rw [Nat.sub_self, List.getElem?_cons_zero]
    refine congrArg some (UInt8.toNat_inj.1 ?_)
    rw [UInt8.toNat_ofNat']
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_tagWord kind.toNat_lt]
    by_cases hj : j < 8
    · simp [hj]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le kind.toNat_lt
        (Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ j by omega)))]
      simp [hj]
  · rw [List.getElem?_eq_none (by rw [U256.length_toBytes]; omega),
      List.getElem?_eq_none (by rw [List.length_append, hlen]; simp; omega)]

/-- The specification's tagged hash is the code's masked word. -/
theorem taggedHash_eq (kind : UInt8) (x : ByteArray) :
    taggedHash keccak kind x = wordBytes (tagWord kind.toNat (keccakBytes x.data.toList)) := by
  apply ByteArray.ext
  apply Array.toList_inj.1
  rw [wordBytes, toBytes_tagWord]
  simp [taggedHash, cutHash, keccak, wordBytes]

/-- The last byte of a word. -/
theorem wordBytes_last (w : U256) :
    (wordBytes w).data[31]? = some (UInt8.ofNat (w.toNat % 256)) := by
  rw [wordBytes, List.getElem?_toArray, toBytes_getElem? w (by decide)]
  simp [← UInt8.toNat_inj]

end Knomosis.Evm
