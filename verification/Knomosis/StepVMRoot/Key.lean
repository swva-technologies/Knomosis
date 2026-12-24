-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.WalkSpec

/-!
Knomosis.StepVMRoot.Key: a key's path, `SmtMultiVerifier.pathIndex`, and a
leaf's hash (MV.1b).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm LegalKernel.FaultProof

/-- `SmtMultiVerifier.pathIndex`. -/
abbrev pathFn : Nat := 176

/-- `pathIndex` returns a word whose bits are the key's from the other end. -/
theorem pathIndex_exists (x : U256) : ∃ y : U256,
    (∀ {ctx : CallContext} {ret : U256} {s : List U256} {m : Memory} {Q : Res → Prop},
      Enter prog ctx pathFn ⟨x :: ret :: s, m⟩ Q ↔ Q (.returned ⟨y :: s, m⟩)) ∧
    ∀ i < 256, y.toNat.testBit i = x.toNat.testBit (255 - i) := by
  apply Exists.intro
  apply And.intro
  · intro ctx ret s m Q
    steps [code pathFn, reverse_enter]
    exact Iff.rfl
  · intro i hi
    rw [testBit_reverse _ i hi]
    refine Eq.trans ?_ (congrArg x.toNat.testBit (show 8 * ((8 * (31 - i / 8) + i % 8) / 8) +
      (7 - (8 * (31 - i / 8) + i % 8) % 8) = 255 - i by omega))
    generalize hj : 8 * (31 - i / 8) + i % 8 = j
    have hj' : j < 256 := by omega
    clear hj hi i
    revert j
    apply Src.perm (π := fun i => 8 * (i / 8) + (7 - i % 8))
    · repeat first
        | with_reducible exact Src.var _
        | with_reducible apply Src.or
        | with_reducible apply Src.and
        | with_reducible apply Src.shl
        | with_reducible apply Src.shr
    · decide +kernel

/-- The path of a key: its bits from the other end. -/
noncomputable def pathIndex (x : U256) : U256 := (pathIndex_exists x).choose

/-- **`pathIndex` returns `pathIndex`.** -/
theorem path_enter {x : U256} {ctx : CallContext} {ret : U256} {s : List U256} {m : Memory}
    {Q : Res → Prop} : Enter prog ctx pathFn ⟨x :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨pathIndex x :: s, m⟩) := (pathIndex_exists x).choose_spec.1

/-- **Bit `d` of a key is bit `d` of its path.** -/
theorem keyBit_wordBytes (x : U256) (d : Nat) :
    keyBit (wordBytes x) d = (pathIndex x).toNat.testBit d := by
  unfold keyBit
  split
  · rename_i hs
    have h := hs
    rw [wordBytes_size] at h
    have hb := toBytes_getElem? x h
    have hp : (pathIndex x).toNat.testBit d = x.toNat.testBit (255 - d) :=
      (pathIndex_exists x).choose_spec.2 d (by omega)
    have hb' : (wordBytes x)[d / 8]'hs = UInt8.ofNat (x.toNat >>> (248 - 8 * (d / 8))) := by
      rw [← Option.some_inj, ← hb]
      simp [wordBytes, ByteArray.getElem_eq_getElem_data]
    rw [hp, hb', UInt8.toNat_ofNat', ← Nat.testBit_zero, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [show 7 - d % 8 + 0 < 8 by omega, decide_true, Bool.true_and]
    congr 1; omega
  · rename_i h
    rw [wordBytes_size] at h
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (U256.toNat_lt _)
      (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-- A leaf's hash, from its key and the digest of its value. -/
def leaf (key value : U256) : U256 := tagWord 1 (keccakTwoWords key value)

/-- The specification's leaf is the code's. -/
theorem leafHash_wordBytes (key value : U256) :
    leafHash keccak (wordBytes key) (wordBytes value) = wordBytes (leaf key value) := by
  rw [leafHash, taggedHash_eq, keccakBytes_pair]
  rfl

/-- **A witness and its cell agree.** -/
theorem agree_witness (key value : U256) :
    Agree (wordBytes key, some (wordBytes value)) (pathIndex key) (leaf key value) :=
  ⟨keyBit_wordBytes key, leafHash_wordBytes key value⟩

end Knomosis.StepVMRoot
