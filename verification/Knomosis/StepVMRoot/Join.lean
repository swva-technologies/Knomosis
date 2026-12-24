-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.Evm.Words
import Knomosis.StepVMRoot.Functions

/-!
Knomosis.StepVMRoot.Join: `SmtMultiVerifier._join`, from the deployed bytes
(MV.1a).

`join` is the hash of an interior node of the state tree over 256-bit words,
with the shortcut past an empty sibling.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm LegalKernel.FaultProof

/-- A leaf or an empty subtree floats past empty siblings; an interior node, whose hash ends in
the byte 2, does not. -/
def Floats (h : U256) : Prop := U256.and h (Nat.toU256 0xff) ≠ Nat.toU256 2

instance (h : U256) : Decidable (Floats h) := inferInstanceAs (Decidable (_ ≠ _))

/-- The hash of the node over `l` and `r`. -/
def join (l r : U256) : U256 :=
  if l = 0 ∧ Floats r then r
  else if r = 0 ∧ Floats l then l
  else tagWord 2 (keccakTwoWords l r)

/-- The test of the last byte is the specification's. -/
theorem floats_wordBytes (h : U256) : floats (wordBytes h) = true ↔ Floats h := by
  have h_iff : h.toNat % 256 = 2 ↔ U256.and h (Nat.toU256 0xff) = Nat.toU256 2 := by
    have h_and : (U256.and h (Nat.toU256 0xff)).toNat = h.toNat % 256 := by
      rw [U256.toNat_and, U256.toNat_toU256_of_lt (show 0xff < 2 ^ 256 by decide),
        show 0xff = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have h_two : (Nat.toU256 2).toNat = 2 := U256.toNat_toU256_of_lt (by decide)
    refine ⟨fun e => U256.toNat_inj _ _ (by rw [h_and, h_two, e]), fun e => ?_⟩
    rw [← h_and, e, h_two]
  rw [floats, wordBytes_last, bne_iff_ne, ne_eq, Option.some_inj, Floats, ne_eq, ← h_iff,
    ← UInt8.toNat_inj, UInt8.toNat_ofNat']
  simp

/-- **`join` is the specification's**, over the words' bytes and keccak-256. -/
theorem joinHash_wordBytes (l r : U256) :
    joinHash keccak (wordBytes l) (wordBytes r) = wordBytes (join l r) := by
  unfold joinHash join
  simp only [← wordBytes_zero, wordBytes_inj, floats_wordBytes]
  split
  · rfl
  split
  · rfl
  rw [nodeHash, taggedHash_eq, ← keccakBytes_pair]
  rfl

/-- What `_join` leaves in memory: the pair it hashed, in the scratch space. -/
def joinMem (l r : U256) (m : Memory) : Memory :=
  if l = 0 ∧ Floats r then m
  else if r = 0 ∧ Floats l then m
  else ((m.write 0 l.toBytes).write 32 r.toBytes).extend 0 64

/-- Hashing the scratch space hashes the pair just written there. -/
theorem keccak_scratch (m : Memory) (l r : U256) :
    keccakBytes (((m.write 0 l.toBytes).write 32 r.toBytes).read 0 64).1 = keccakTwoWords l r := by
  unfold keccakTwoWords
  rw [show (64 : Nat) = 32 + 32 from rfl, Memory.read_append, Memory.read_wordAt_bytes,
    Memory.read_wordAt_bytes, Memory.wordAt_write_self,
    Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
    Memory.wordAt_write_self]

/-- The code's test of the last byte. -/
theorem floats_check (h : U256) :
    ((h.and (Nat.toU256 0xff)).eqCheck (Nat.toU256 2)).eqCheck 0 = 0 ↔ ¬ Floats h := by
  rw [U256.eqCheck_eq_zero_iff, U256.eqCheck_ne_zero_iff, Floats, not_not]

/-- **`_join` returns the node's hash** and touches the scratch space only. -/
theorem join_enter {ctx : CallContext} {l r ret : U256} {s : List U256} {m : Memory}
    {Q : Res → Prop} : Enter prog ctx joinFn ⟨l :: r :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨join l r :: s, joinMem l r m⟩) := by
  steps [code joinFn, code 65, code 66, floats_check, keccak_scratch]
  unfold join joinMem tagWord
  by_cases hl : l = 0 <;> by_cases hr : r = 0 <;> by_cases fl : Floats l <;>
    by_cases fr : Floats r <;> simp_all [U256.eqCheck_eq_zero_iff, evm_step]

end Knomosis.StepVMRoot
