-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Jaune.SignedWord
import Knomosis.StepVMRoot.Climb
import Knomosis.StepVMRoot.Gaps

/-!
Knomosis.StepVMRoot.Heads: the three arrays of a proof in the call data, as the
deployed bytes find them (MV.1b).

The proof is a tuple at `pf`.  Each array has a word there that says how far
from `pf` its length stands, and its items follow the length.  The compiler
checks each of these before it reads an array, and reverts where they do not
hold.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof

variable {ctx : CallContext}

/-- A word of call data. -/
abbrev wordOf (ctx : CallContext) (a : Nat) : U256 := Bytes.toU256 (ctx.calldata.sliceD a 32 0)

/-- The place of the length of the array that the word at `a` names. -/
def headOf (ctx : CallContext) (pf a : U256) : U256 := pf + wordOf ctx a.toNat

/-- That length. -/
def lenOf (ctx : CallContext) (pf a : U256) : U256 := wordOf ctx (headOf ctx pf a).toNat

/-- The place of its first item. -/
def dataOf (ctx : CallContext) (pf a : U256) : U256 := Nat.toU256 32 + headOf ctx pf a

/-- **An array of items of `2 ^ k` bytes is in the call data**: the compiler's three checks. -/
def InData (ctx : CallContext) (pf a : U256) (k : Nat) : Prop :=
  (wordOf ctx a.toNat).toInt < (ctx.calldata.length.toU256 - pf + ~~~ Nat.toU256 30).toInt ∧
    (lenOf ctx pf a).toNat < 2 ^ 64 ∧
    (dataOf ctx pf a).toInt ≤ (ctx.calldata.length.toU256 - lenOf ctx pf a <<< k).toInt

noncomputable instance (pf a : U256) (k : Nat) : Decidable (InData ctx pf a k) := Classical.dec _

/-- The three checks, as the code makes them. -/
theorem inData_checks {pf a : U256} {k : Nat} {A B : Prop} :
    (if ((wordOf ctx a.toNat).sltCheck
        (ctx.calldata.length.toU256 - pf + ~~~ Nat.toU256 30)).eqCheck 0 = 0 then
      if (lenOf ctx pf a).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 then
        if (dataOf ctx pf a).sgtCheck
          (ctx.calldata.length.toU256 - lenOf ctx pf a <<< k) = 0 then A else B
      else B
    else B) ↔ if InData ctx pf a k then A else B := by
  have h1 : ((wordOf ctx a.toNat).sltCheck
      (ctx.calldata.length.toU256 - pf + ~~~ Nat.toU256 30)).eqCheck 0 = 0 ↔
      (wordOf ctx a.toNat).toInt < (ctx.calldata.length.toU256 - pf + ~~~ Nat.toU256 30).toInt := by
    rw [U256.eqCheck_eq_zero_iff, ← U256.sltCheck_ne_zero_iff]
  have h2 : (lenOf ctx pf a).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 ↔
      (lenOf ctx pf a).toNat < 2 ^ 64 := by
    rw [show Nat.toU256 1 <<< 64 - Nat.toU256 1 = Nat.toU256 (2 ^ 64 - 1) by decide +kernel,
      U256.gtCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, toNat_word (by omega)]
    omega
  have h3 : (dataOf ctx pf a).sgtCheck (ctx.calldata.length.toU256 - lenOf ctx pf a <<< k) = 0 ↔
      (dataOf ctx pf a).toInt ≤ (ctx.calldata.length.toU256 - lenOf ctx pf a <<< k).toInt := by
    rw [U256.sgtCheck_eq_zero_iff, not_lt]
  by_cases c1 : (wordOf ctx a.toNat).toInt <
      (ctx.calldata.length.toU256 - pf + ~~~ Nat.toU256 30).toInt
  · by_cases c2 : (lenOf ctx pf a).toNat < 2 ^ 64
    · rw [ite_eq_left (h1.2 c1), ite_eq_left (h2.2 c2)]
      by_cases c3 : (dataOf ctx pf a).toInt ≤ (ctx.calldata.length.toU256 - lenOf ctx pf a <<< k).toInt
      · rw [ite_eq_left (h3.2 c3), ite_eq_left ⟨c1, c2, c3⟩]
      · rw [ite_eq_right (fun h => c3 (h3.1 h)), ite_eq_right (fun h => c3 h.2.2)]
    · rw [ite_eq_left (h1.2 c1), ite_eq_right (fun h => c2 (h2.1 h)), ite_eq_right (fun h => c2 h.2.1)]
  · rw [ite_eq_right (fun h => c1 (h1.1 h)), ite_eq_right (fun h => c1 h.1)]

/-- The word past the end of the call data is zero. -/
theorem wordOf_end {a : Nat} (h : ctx.calldata.length ≤ a) : wordOf ctx a = 0 := by
  refine wordBytes_inj.1 ?_
  rw [wordOf, wordBytes_slice, bytesAt, sliceD_eq_map, wordBytes_zero]
  have : ((List.range 32).map fun j => ctx.calldata.getD (a + j) 0) = List.replicate 32 0 := by
    refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    exact List.getD_eq_default _ _ (by omega)
  rw [this]
  decide +kernel

/-- The signed value of a small word. -/
theorem toInt_small {x : U256} (h : x.toNat < 2 ^ 255) : x.toInt = x.toNat := by
  rw [U256.toInt, ite_eq_left h]

/-- **An array that is not empty is inside the call data.** -/
theorem InData.inside {pf a : U256} {k : Nat} (h : InData ctx pf a k) (hk : k ≤ 6)
    (hcd : ctx.calldata.length < 2 ^ 63) (h0 : lenOf ctx pf a ≠ 0) :
    (dataOf ctx pf a).toNat = (headOf ctx pf a).toNat + 32 ∧
      (dataOf ctx pf a).toNat + 2 ^ k * (lenOf ctx pf a).toNat ≤ ctx.calldata.length := by
  obtain ⟨-, h2, h3⟩ := h
  have hp : (headOf ctx pf a).toNat < ctx.calldata.length := by
    by_contra hc
    exact h0 (wordOf_end (by omega))
  have hd : (dataOf ctx pf a).toNat = (headOf ctx pf a).toNat + 32 := by
    rw [dataOf, U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]
    omega
  refine ⟨hd, ?_⟩
  rw [toInt_small (by omega)] at h3
  generalize (lenOf ctx pf a) = n at *
  have hk' : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) hk
  have hmul : 2 ^ k * n.toNat < 2 ^ 70 := by
    calc 2 ^ k * n.toNat ≤ 2 ^ 6 * n.toNat := Nat.mul_le_mul_right _ hk'
      _ < _ := by omega
  have hs : (n <<< k).toNat = 2 ^ k * n.toNat := by
    rw [U256.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  generalize 2 ^ k * n.toNat = w at *
  by_contra hc
  have hz : (ctx.calldata.length.toU256 - n <<< k).toNat =
      if w ≤ ctx.calldata.length then ctx.calldata.length - w
      else 2 ^ 256 + ctx.calldata.length - w := by
    rw [U256.toNat_sub, hs, toNat_word (by omega), Nat.lowBits_eq]
    split <;> omega
  rw [U256.toInt, hz] at h3
  split at h3 <;> split at h3 <;> omega

/-- The place of an array of bytes. -/
theorem bytes_enter {pf a d : U256} {s : List U256} {m : Memory} {Q : Res → Prop} :
    Enter prog ctx 113 ⟨pf :: a :: d :: s, m⟩ Q ↔
      if InData ctx pf a 0 then Q (.returned ⟨lenOf ctx pf a :: dataOf ctx pf a :: s, m⟩)
      else Q (.reverted (m.read 0 0).1) := by
  have h0 (x : U256) : x <<< 0 = x := by
    refine U256.toNat_inj _ _ ?_
    rw [U256.toNat_shiftLeft, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]
  rw [← inData_checks, h0]
  steps [code 113]
  rfl

/-- The place of an array of words. -/
theorem words_enter {pf a d : U256} {s : List U256} {m : Memory} {Q : Res → Prop} :
    Enter prog ctx 168 ⟨pf :: a :: d :: s, m⟩ Q ↔
      if InData ctx pf a 5 then Q (.returned ⟨lenOf ctx pf a :: dataOf ctx pf a :: s, m⟩)
      else Q (.reverted (m.read 0 0).1) := by
  rw [← inData_checks]
  steps [code 168]
  rfl

/-! ### The proof -/

/-- The place after `pf` that names the siblings. -/
abbrev sibsHead (pf : U256) : U256 := pf + Nat.toU256 32

/-- The one that names the witnesses. -/
abbrev witsHead (pf : U256) : U256 := pf + Nat.toU256 64

/-- Word `b` of the gap mask, lowest bit first. -/
noncomputable def maskWord (ctx : CallContext) (pf : U256) (b : Nat) : U256 :=
  reverse (wordOf ctx ((32 * b).toU256 + dataOf ctx pf pf).toNat)

/-- Sibling `i`. -/
def sibling (ctx : CallContext) (pf : U256) (i : Nat) : U256 :=
  wordOf ctx ((32 * i).toU256 + dataOf ctx pf (sibsHead pf)).toNat

/-- **The proof in the call data at `pf`.** -/
def proofAt (ctx : CallContext) (pf : U256) : SmtMultiProof :=
  let at_ := (dataOf ctx pf (witsHead pf)).toNat
  wireAt ctx.calldata
    ((List.range (lenOf ctx pf (witsHead pf)).toNat).map fun j =>
      (bytesAt ctx.calldata (at_ + 64 * j) 32, bytesAt ctx.calldata (at_ + 64 * j + 32) 32))
    (dataOf ctx pf pf).toNat (lenOf ctx pf pf).toNat
    (dataOf ctx pf (sibsHead pf)).toNat (lenOf ctx pf (sibsHead pf)).toNat

/-- Item `i` of an array of words. -/
theorem InData.item {pf a : U256} {k i : Nat} (h : InData ctx pf a k) (hk : k ≤ 6)
    (hcd : ctx.calldata.length < 2 ^ 63) (hi : 32 * i < 2 ^ k * (lenOf ctx pf a).toNat) :
    ((32 * i).toU256 + dataOf ctx pf a).toNat = (dataOf ctx pf a).toNat + 32 * i := by
  have h0 : lenOf ctx pf a ≠ 0 := fun e => by
    rw [e, show (0 : U256).toNat = 0 from rfl, Nat.mul_zero] at hi
    omega
  have := (h.inside hk hcd h0).2
  rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]
  omega

/-- **What the walk reads** is the proof there. -/
noncomputable def readsAt {pf : U256} (hpf : Nat.toU256 4 + wordOf ctx 132 = pf)
    (hm : InData ctx pf pf 0) (hcd : ctx.calldata.length < 2 ^ 63) :
    Reads ctx pf (maskWord ctx pf) (sibling ctx pf) where
  place := hpf
  maskAt := dataOf ctx pf pf
  sibsAt := dataOf ctx pf (sibsHead pf)
  maskLen := lenOf ctx pf pf
  sibsLen := lenOf ctx pf (sibsHead pf)
  maskAt_lt h := by have := hm.inside (by omega) hcd h; omega
  Fits := InData ctx pf (sibsHead pf) 5
  mask := by intros; rw [bytes_enter, ite_eq_left hm]
  sibs h := by rw [words_enter, ite_eq_left h]
  unfit h hq := by rw [words_enter, ite_eq_right h]; exact hq _
  word _ := rfl
  sib _ := rfl

end Knomosis.StepVMRoot
