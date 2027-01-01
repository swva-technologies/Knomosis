-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Values
import Knomosis.StepVMRoot.Key
import LegalKernel.FaultProof.Terminate

/-!
Knomosis.StepVMRoot.Leaves: `StepWrites.cellLeaf`, from the deployed bytes,
is the specification's leaf (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.Encoding
open LegalKernel.FaultProof

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-! ### Tests of small numbers

`steps` decides a branch on literals with these. -/

/-- Equal small words. -/
theorem lit_eq {a b : Nat} (ha : a < 1000000) (hb : b < 1000000) :
    Nat.toU256 a = Nat.toU256 b ↔ a = b :=
  ⟨fun h => by simpa only [toNat_word (Nat.lt_trans ha (by omega)), toNat_word (Nat.lt_trans hb (by omega))] using congrArg U256.toNat h,
    congrArg _⟩

/-- A small word is zero. -/
theorem lit_zero {a : Nat} (ha : a < 1000000) : Nat.toU256 a = 0 ↔ a = 0 := by
  rw [← word_zero, lit_eq ha (by omega)]

/-- Bits of small words. -/
theorem lit_and {a b : Nat} (ha : a < 1000000) (hb : b < 1000000) :
    (Nat.toU256 a).and (Nat.toU256 b) = Nat.toU256 (a &&& b) :=
  eq_word (by rw [U256.toNat_and, toNat_word (Nat.lt_trans ha (by omega)), toNat_word (Nat.lt_trans hb (by omega))])

/-- `EQ` of small words. -/
theorem lit_eqCheck {a b : Nat} (ha : a < 1000000) (hb : b < 1000000) :
    (Nat.toU256 a).eqCheck (Nat.toU256 b) = Nat.toU256 (if a = b then 1 else 0) := by
  simp only [U256.eqCheck, lit_eq ha hb]
  split <;> decide +kernel

/-- `ISZERO` of a small word. -/
theorem lit_isZero {a : Nat} (ha : a < 1000000) :
    (Nat.toU256 a).eqCheck 0 = Nat.toU256 (if a = 0 then 1 else 0) := by
  rw [← word_zero, lit_eqCheck ha (by omega)]

/-- `LT` of small words. -/
theorem lit_lt {a b : Nat} (ha : a < 1000000) (hb : b < 1000000) :
    (Nat.toU256 a).ltCheck (Nat.toU256 b) = Nat.toU256 (if a < b then 1 else 0) := by
  simp only [U256.ltCheck, U256.lt_iff_toNat_lt_toNat, toNat_word (Nat.lt_trans ha (by omega)), toNat_word (Nat.lt_trans hb (by omega))]
  split <;> decide +kernel

/-- `GT` of small words. -/
theorem lit_gt {a b : Nat} (ha : a < 1000000) (hb : b < 1000000) :
    (Nat.toU256 a).gtCheck (Nat.toU256 b) = Nat.toU256 (if b < a then 1 else 0) := by
  simp only [U256.gtCheck, U256.lt_iff_toNat_lt_toNat, toNat_word (Nat.lt_trans ha (by omega)), toNat_word (Nat.lt_trans hb (by omega))]
  split <;> decide +kernel

/-- A difference of small literals is zero only for equal ones. -/
theorem lit_sub {x y : Nat} (hx : x < 1000000) (hy : y < 1000000) :
    (Nat.toU256 x - Nat.toU256 y = 0) = (x = y) := by
  refine propext ⟨fun e => ?_, fun e => by subst e; exact eq_word (by rw [U256.toNat_sub]; simp [Nat.lowBits_eq])⟩
  have e := congrArg U256.toNat e
  rw [U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq] at e
  change _ = 0 at e
  omega

/-- `steps`, deciding every branch on small literals. -/
macro "steps_lit" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [evm_step, lit_eq, lit_zero, lit_and, lit_eqCheck, lit_isZero, lit_lt, lit_gt, lit_sub,
    Nat.reduceLT, Nat.reduceAnd, Nat.reduceEqDiff, reduceIte, OfNat.ofNat_ne_zero, one_ne_zero,
    OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, zero_ne_one, $ls,*])

/-- `StepWrites.canonicalAbsentValue`. -/
abbrev absentFn : Nat := 242

/-- **`canonicalAbsentValue`** is the specification's, for every kind of cell. -/
theorem absent_enter {f : Nat} (t : CellTag) {ret : U256} (hf : Free m f) (hp : f + 160 < 2 ^ 64)
    (h : ∀ m' f' p, Grown m m' f f' → f' ≤ f + 96 →
      Held m' f' p (canonicalAbsentValue t).data.toList → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx absentFn ⟨t.kindIndex.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 32) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  have hempty (hz : ∀ m' f' p, Grown m m' f f' → f' ≤ f + 96 →
      Held m' f' p [] → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
      Enter prog ctx reserveFn ⟨m.wordAt 64 :: Nat.toU256 32 :: Nat.toU256 12232 ::
        m.wordAt 64 :: ret :: s, m.extend 64 32⟩ (Then prog ctx t_2fc8_c117 Q) := by
    steps [hf.ptr, hroom, toNat_word (show f < 2 ^ 256 by omega)]
    refine hz _ (f + 32) _ (hf.grow (by omega) (by omega) (by read_word) ?_) (by omega)
      ⟨⟨by read_word; rfl, by simp⟩, by omega, by simp⟩
    exact Same.extend.trans <| (Same.word (by omega)).trans (Same.word (by omega))
  cases t
  case balance r a =>
    have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      room_enter (ctx := ctx) (m := M) (n := 65) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
    simp only [CellTag.kindIndex]
    steps_lit [code absentFn, reverse_enter, hf.ptr, hroom, Nat.toU256_add_toU256,
      toNat_word (show f < 2 ^ 256 by omega), toNat_word (show f + 32 < 2 ^ 256 by omega),
      toNat_word (show f + 33 < 2 ^ 256 by omega)]
    refine encoded (k := 32) (xs := natToBytesLE 0 32) hf (natToBytesLE_length ..) (by omega)
      (by decide +kernel) (fun i hi => ?_) (by omega) (by omega)
      fun m' h1 h2 => h m' _ _ h1 (by omega) h2
    rw [reverse_getD _ hi, natToBytesLE_getD _ _ _ hi, toNat_word (by omega)]
  case nonce | bridgeNextDeposit | bridgeNextWdId | budget =>
    have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      room_enter (ctx := ctx) (m := M) (n := 41) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
    simp only [CellTag.kindIndex]
    steps_lit [code absentFn, code 112, code 113, code 114]
    refine head_enter (fun h => absurd h (by decide +kernel)) fun hx => ?_
    steps [hf.ptr, hroom, Nat.toU256_add_toU256, toNat_word (show f < 2 ^ 256 by omega),
      toNat_word (show f + 32 < 2 ^ 256 by omega), toNat_word (show f + 33 < 2 ^ 256 by omega),
      headWord_and]
    refine encoded (k := 8) (xs := natToBytesLE 0 8) hf (natToBytesLE_length ..) (by omega)
      (by decide +kernel) (fun i hi => ?_) (by omega) (by omega)
      fun m' h1 h2 => h m' _ _ h1 (by omega) h2
    rw [headWord_getD _ hi, natToBytesLE_getD _ _ _ hi, toNat_word (by omega)]
  all_goals
    simp only [CellTag.kindIndex, LegalKernel.Authority.RecordKey.kind, LegalKernel.Authority.LawKey.kind]
    steps_lit [code absentFn, code 112, code 113, code 114, code 115, code 116, code 117]
    exact hempty h

/-! ### Leaves -/

/-- A string's bytes, read at once. -/
theorem Str.read {p : Nat} {xs : List UInt8} (h : Str m p xs) :
    (m.read (p + 32) xs.length).1 = xs := by
  rw [Memory.read_eq_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, h.2 i h2]
  simp [List.getD_eq_getElem?_getD, h2]

/-- Growing memory changes no bytes. -/
theorem read_extend (m : Memory) (a n i k : Nat) : ((m.extend a n).read i k).1 = (m.read i k).1 :=
  Memory.read_eq_of_agreeOn fun _ _ _ => Memory.byteAt_extend ..

/-- `StepWrites.cellLeaf`. -/
abbrev leafFn : Nat := 163

/-- What `cellLeaf` makes of a cell's key and value: zero where the value's digest is the absent
value's. -/
def leafWord (t : CellTag) (key : U256) (v : List UInt8) : U256 :=
  if keccakBytes v = keccakBytes (canonicalAbsentValue t).data.toList then 0
  else leaf key (keccakBytes v)

/-- **`cellLeaf`** computes it. -/
theorem leaf_enter {f p : Nat} {v : List UInt8} (t : CellTag) {key ret : U256} (hf : Free m f)
    (hv : Held m f p v) (hp : f + 160 < 2 ^ 64)
    (h : ∀ m' f', Grown m m' f f' → f' ≤ f + 96 → Q (.returned ⟨leafWord t key v :: s, m'⟩)) :
    Enter prog ctx leafFn ⟨t.kindIndex.toU256 :: key :: p.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have h1 := hv.high
  have h2 := hv.low
  have h3 := hf.top
  steps [code leafFn, toNat_word (show p < 2 ^ 256 by omega), hv.str.1, Nat.toU256_add_toU256,
    toNat_word (show p + 32 < 2 ^ 256 by omega), toNat_word (show v.length < 2 ^ 256 by omega),
    read_extend, hv.str.read]
  have e1 := hf.extend (a := p) (n := 32)
  have e2 := e1.trans hf (e1.free.extend (a := p + 32) (n := v.length))
  refine absent_enter t e2.free hp fun m3 f3 q h3 hle hq => ?_
  have e3 := e2.trans hf h3
  have hv3 := hv.grown e3
  have h4 := hq.low
  have h5 := hq.high
  have h6 := h3.free.top
  steps [toNat_word (show q < 2 ^ 256 by omega), hq.str.1, Nat.toU256_add_toU256,
    toNat_word (show q + 32 < 2 ^ 256 by omega), read_extend, hq.str.read,
    toNat_word (show (canonicalAbsentValue t).data.toList.length < 2 ^ 256 by omega),
    U256.eqCheck_eq_zero_iff, code 243, toNat_word (show p < 2 ^ 256 by omega), hv3.str.1,
    toNat_word (show p + 32 < 2 ^ 256 by omega), toNat_word (show v.length < 2 ^ 256 by omega),
    hv3.str.read, keccak_scratch]
  by_cases he : keccakBytes v = keccakBytes (canonicalAbsentValue t).data.toList
  · have hw : leafWord t key v = 0 := ite_eq_left he
    rw [ite_eq_right (by rw [he]; simp)]
    steps [code 62, word_zero]
    rw [← hw]
    exact h _ f3 (e3.trans hf ((h3.free.extend).trans h3.free (Free.extend h3.free.extend.free))) hle
  · have hw : leafWord t key v = leaf key (keccakBytes v) := ite_eq_right he
    rw [ite_eq_left (fun h => he h.symm)]
    change Q (.returned ⟨leaf key (keccakBytes v) :: s, _⟩)
    rw [← hw]
    refine h _ f3 (e3.trans hf ⟨⟨?_, h3.free.low, h3.free.top, ?_⟩, Nat.le_refl _, ?_⟩) hle
    · read_word; exact h3.free.ptr
    · read_word; exact h3.free.zero
    · exact Same.extend.trans <| Same.extend.trans <| Same.extend.trans <| Same.extend.trans <|
        (Same.word (by omega)).trans <| (Same.word (by omega)).trans Same.extend

/-- Two different values with one digest would be a collision of keccak-256; here is where the
contract, which compares digests, and the specification, which compares values, could part. -/
def Distinct (t : CellTag) (v : List UInt8) : Prop :=
  keccakBytes v = keccakBytes (canonicalAbsentValue t).data.toList →
    v = (canonicalAbsentValue t).data.toList

/-- **A leaf is what the specification opens.** -/
theorem leafWord_agree {t : CellTag} {v : List UInt8} (h : Distinct t v) :
    Agree (openedAt keccak t ⟨v.toArray⟩)
      (pathIndex (keccakBytes (cellKeyPreimage t).data.toList))
      (leafWord t (keccakBytes (cellKeyPreimage t).data.toList) v) := by
  refine ⟨fun d => keyBit_wordBytes _ d, ?_⟩
  rw [leafWord, openedAt, openedHash]
  by_cases he : (⟨v.toArray⟩ : ByteArray) = canonicalAbsentValue t
  · simp only [he, ite_true]
    rw [ite_eq_left (by rw [← he]), wordBytes_zero]
  · rw [ite_eq_right he, ite_eq_right fun hk => he (by rw [h hk])]
    exact leafHash_wordBytes _ _

end Knomosis.StepVMRoot
