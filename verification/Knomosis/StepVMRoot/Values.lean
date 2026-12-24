-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Alloc
import LegalKernel.FaultProof.VerifierWrites

/-!
Knomosis.StepVMRoot.Values: the encoder of cell values, `CBEEncode.uintValue`
and `amountValue`, writes the specification's bytes (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.Encoding
open LegalKernel.FaultProof

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-! ### Byte strings in memory -/

/-- A `bytes` at `p`: its length, then its bytes. -/
def Str (m : Memory) (p : Nat) (xs : List UInt8) : Prop :=
  m.wordAt p = xs.length.toU256 ∧ ∀ i < xs.length, m.byteAt (p + 32 + i) = xs.getD i 0

/-- It stays when its bytes do. -/
theorem Str.same {p : Nat} {xs : List UInt8} (h : Str m p xs)
    (hs : Same m m' p (32 + xs.length)) : Str m' p xs :=
  ⟨(hs.wordAt (by omega) (by omega)).trans h.1, fun i hi =>
    (hs _ (by omega) (by omega)).trans (h.2 i hi)⟩

/-- Free memory begins at `p`, and the zero slot is zero. -/
structure Free (m : Memory) (p : Nat) : Prop where
  /-- The free memory pointer. -/
  ptr : m.wordAt 64 = p.toU256
  /-- It is past the reserved words. -/
  low : 128 ≤ p
  /-- Memory is small. -/
  top : p < 2 ^ 64
  /-- The empty `bytes`. -/
  zero : m.wordAt 96 = 0

/-- A `bytes` in use, where free memory begins at `f`. -/
structure Held (m : Memory) (f p : Nat) (xs : List UInt8) : Prop where
  /-- Its bytes. -/
  str : Str m p xs
  /-- It is past the reserved words, or the zero slot. -/
  low : 96 ≤ p
  /-- It ends before free memory. -/
  high : p + 32 + xs.length ≤ f

/-- What a function that allocates leaves: more memory in use, and nothing that was in use
changed. -/
structure Grown (m m' : Memory) (p p' : Nat) : Prop where
  /-- Where free memory begins now. -/
  free : Free m' p'
  /-- No less is in use. -/
  le : p ≤ p'
  /-- What was in use is the same. -/
  same : Same m m' 96 (p - 96)

/-- One function after the other. -/
theorem Grown.trans {m'' : Memory} {p p' p'' : Nat} (hf : Free m p) (h : Grown m m' p p')
    (h' : Grown m' m'' p' p'') : Grown m m'' p p'' :=
  have h0 := hf.low
  have h1 := h.le
  ⟨h'.free, Nat.le_trans h.le h'.le, h.same.trans (h'.same.part (by omega) (by omega))⟩

/-- A string in use stays. -/
theorem Held.grown {a p p' : Nat} {xs : List UInt8} (hs : Held m p a xs) (h : Grown m m' p p') :
    Held m' p' a xs :=
  have h1 := hs.low
  have h2 := hs.high
  ⟨hs.str.same (h.same.part h1 (by omega)), h1, Nat.le_trans h2 h.le⟩

/-- Growing memory by reading it changes nothing. -/
theorem Free.extend {p a n : Nat} (h : Free m p) : Grown m (m.extend a n) p p :=
  ⟨⟨(wordAt_extend ..).trans h.ptr, h.low, h.top, (wordAt_extend ..).trans h.zero⟩, Nat.le_refl _,
    Same.extend⟩

/-- The empty string in the zero slot. -/
theorem Free.empty {p : Nat} (h : Free m p) : Held m p 96 [] :=
  ⟨⟨h.zero, by simp⟩, Nat.le_refl _, by simpa using h.low⟩

/-! ### Little-endian numbers -/

/-- Byte `i` of a little-endian number. -/
theorem natToBytesLE_getD (n : Nat) : ∀ (k i : Nat), i < k →
    (natToBytesLE n k).getD i 0 = UInt8.ofNat (n >>> (8 * i)) := by
  intro k
  induction k generalizing n with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    cases i with
    | zero => exact UInt8.toNat_inj.1 (by simp [natToBytesLE, UInt8.toNat_ofNat'])
    | succ i =>
      rw [natToBytesLE, List.getD_cons_succ, ih _ _ (by omega)]
      congr 1
      rw [show n / 256 = n >>> 8 by rw [Nat.shiftRight_eq_div_pow], ← Nat.shiftRight_add]
      congr 1; omega

/-- Byte `i` of a word. -/
theorem toBytes_getD (w : U256) {i : Nat} (hi : i < 32) :
    w.toBytes.getD i 0 = UInt8.ofNat (w.toNat >>> (248 - 8 * i)) := by
  rw [List.getD_eq_getElem?_getD, toBytes_getElem? w hi, Option.getD_some]

/-- Two bytes with the same bits. -/
theorem ofNat_congr {a b : Nat} (h : ∀ j < 8, a.testBit j = b.testBit j) :
    UInt8.ofNat a = UInt8.ofNat b := by
  apply UInt8.toNat_inj.1
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [show 2 ^ 8 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < 8
  · rw [h j hj]
  · simp [hj]

/-- Byte `i` of a reversed word is byte `i` of the number, lowest first. -/
theorem reverse_getD (x : U256) {i : Nat} (hi : i < 32) :
    (reverse x).toBytes.getD i 0 = UInt8.ofNat (x.toNat >>> (8 * i)) := by
  rw [toBytes_getD _ hi]
  refine ofNat_congr fun j hj => ?_
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, testBit_reverse _ _ (by omega)]
  congr 1; omega

/-! ### The encoders -/

/-- A length byte and what follows it, written over each other as the compiler does. -/
theorem str_head {p k : Nat} {t w : U256} {tag : UInt8} {xs : List UInt8} (hx : xs.length = k)
    (hk : k ≤ 32) (ht : t.toBytes.getD 0 0 = tag)
    (hw : ∀ i < k, w.toBytes.getD i 0 = xs.getD i 0) :
    Str (((m.write (p + 32) t.toBytes).write (p + 33) w.toBytes).write p (k + 1).toU256.toBytes) p
      (tag :: xs) := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Memory.wordAt_write_self, List.length_cons, hx]
  · rw [List.length_cons, hx] at hi
    rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega)]
    cases i with
    | zero =>
      rw [Memory.byteAt_write_of_lt (by omega),
        Memory.byteAt_write_in (by omega) (by rw [U256.length_toBytes]; omega)]
      simpa using ht
    | succ i =>
      rw [Memory.byteAt_write_in (by omega) (by rw [U256.length_toBytes]; omega),
        show p + 32 + (i + 1) - (p + 33) = i by omega, hw i (by omega), List.getD_cons_succ]

/-- `CBEEncode._head`'s payload. -/
abbrev headFn : Nat := 248

/-- The eight bytes of a head, highest first in the word. -/
noncomputable def headWord (x : U256) : U256 :=
  U256.and (reverse x) (~~~ (Nat.toU256 1 <<< 192 - Nat.toU256 1))

/-- Its bytes. -/
theorem headWord_getD (x : U256) {i : Nat} (hi : i < 8) :
    (headWord x).toBytes.getD i 0 = UInt8.ofNat (x.toNat >>> (8 * i)) := by
  rw [← reverse_getD x (show i < 32 by omega), toBytes_getD _ (by omega),
    toBytes_getD _ (by omega)]
  refine ofNat_congr fun j hj => ?_
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, headWord, U256.toNat_and, Nat.testBit_and,
    show ~~~ (Nat.toU256 1 <<< 192 - Nat.toU256 1) = Nat.toU256 (2 ^ 256 - 2 ^ 192) by
      decide +kernel, toNat_word (by omega)]
  have h : (2 ^ 256 - 2 ^ 192).testBit (248 - 8 * i + j) = true := by
    rw [show 2 ^ 256 - 2 ^ 192 = (2 ^ 64 - 1) <<< 192 by decide +kernel, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one]
    simp; omega
  rw [h, Bool.and_true]

/-- The largest number a head carries. -/
theorem mask64 : Nat.toU256 1 <<< 64 - Nat.toU256 1 = Nat.toU256 (2 ^ 64 - 1) := by decide +kernel

/-- The contract's test for a number that a head carries. -/
theorem gt_mask64 (x : U256) :
    x.gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 ↔ x.toNat < 2 ^ 64 := by
  rw [mask64, U256.gtCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, toNat_word (by omega)]
  omega

/-- **`_head`** takes a number below `2 ^ 64`. -/
theorem head_enter {x ret : U256} (hr : 2 ^ 64 ≤ x.toNat → ∀ o, Q (.reverted o))
    (h : x.toNat < 2 ^ 64 → Q (.returned ⟨headWord x :: s, m⟩)) :
    Enter prog ctx headFn ⟨x :: ret :: s, m⟩ Q := by
  steps [code headFn, gt_mask64, reverse_enter]
  split
  · next hx => exact h hx
  · next hx => exact hr (by omega) _

/-- **Room for `n` bytes** at `p`, where free memory began: whole words of it. -/
theorem room_enter {p n : Nat} {ret : U256} (hp : p + n + 31 < 2 ^ 64) :
    Enter prog ctx reserveFn ⟨p.toU256 :: n.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨s, m.write 64 (p + (n + 31) / 32 * 32).toU256.toBytes⟩) := by
  have h : Nat.toU256 p + (Nat.toU256 (n + 31)).and (~~~ Nat.toU256 31) =
      (p + (n + 31) / 32 * 32).toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, word_and_comm,
      U256.toNat_add, U256.toNat_and, toNat_word (by omega), toNat_word (by omega),
      toNat_word (by omega), and_block (by omega) (by omega), Nat.lowBits_eq]
    omega
  have h1 : (Nat.toU256 (p + (n + 31) / 32 * 32)).gtCheck
      (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]
    omega
  have h2 : (Nat.toU256 (p + (n + 31) / 32 * 32)).ltCheck (Nat.toU256 p) = 0 := by
    refine U256.ltCheck_eq_zero_of_toNat_le ?_
    rw [toNat_word (by omega), toNat_word (by omega)]
    omega
  steps [code reserveFn, Nat.toU256_add_toU256, h]
  rw [h1, h2, ite_eq_left (by decide +kernel)]

/-- What writing one string at `p` leaves. -/
theorem Free.grow {p p' : Nat} (hf : Free m p) (hp : p' < 2 ^ 64) (hle : p ≤ p')
    (h1 : m'.wordAt 64 = p'.toU256) (h2 : Same m m' 96 (p - 96)) : Grown m m' p p' :=
  have := hf.low
  ⟨⟨h1, by omega, hp, (h2.wordAt (by omega) (by omega)).trans hf.zero⟩, hle, h2⟩

/-- The word that an encoder writes after its tag, once memory is as the encoder leaves it. -/
theorem encoded {p k p' : Nat} {t w : U256} {tag : UInt8} {xs : List UInt8} (hf : Free m p)
    (hx : xs.length = k) (hk : k ≤ 32) (ht : t.toBytes.getD 0 0 = tag)
    (hw : ∀ i < k, w.toBytes.getD i 0 = xs.getD i 0) (hp : p + k + 33 ≤ p') (hp' : p' < 2 ^ 64)
    (h : ∀ m', Grown m m' p p' → Held m' p' p (tag :: xs) → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Q (.returned ⟨p.toU256 :: s, ((((m.extend 64 32).write (p + 32) t.toBytes).write (p + 33)
      w.toBytes).write p (k + 1).toU256.toBytes).write 64 p'.toU256.toBytes⟩) := by
  have h0 := hf.low
  refine h _ (hf.grow hp' (by omega) (by read_word) ?_)
    ⟨(str_head hx hk ht hw).same (.word (by omega)), by omega, by rw [List.length_cons]; omega⟩
  exact Same.extend.trans <| (Same.word (by omega)).trans <| (Same.word (by omega)).trans <|
    (Same.word (by omega)).trans (Same.word (by omega))

/-- `CBEEncode.uintValue`. -/
abbrev uintFn : Nat := 208

/-- `CBEEncode.uintValue(0)`. -/
abbrev uintZeroFn : Nat := 220

/-- `CBEEncode.amountValue`. -/
abbrev amountFn : Nat := 210

/-- The compiler clears the low bytes twice. -/
theorem headWord_and (x : U256) :
    (headWord x).and (~~~ (Nat.toU256 1 <<< 192 - Nat.toU256 1)) = headWord x :=
  U256.toNat_inj _ _ (by rw [headWord, U256.toNat_and, U256.toNat_and, Nat.and_assoc, Nat.and_self])

/-- A counter's cell value. -/
theorem natCellValue_toList (n : Nat) :
    (natCellValue n).data.toList = 0 :: natToBytesLE n 8 := rfl

/-- **`uintValue`** writes a counter's cell value. -/
theorem uint_enter {p : Nat} {x ret : U256} (hf : Free m p) (hp : p + 128 < 2 ^ 64)
    (hr : 2 ^ 64 ≤ x.toNat → ∀ o, Q (.reverted o))
    (h : ∀ m', x.toNat < 2 ^ 64 → Grown m m' p (p + 64) →
      Held m' (p + 64) p (natCellValue x.toNat).data.toList → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx uintFn ⟨x :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  steps [code uintFn]
  refine head_enter hr fun hx => ?_
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 41) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  steps [hf.ptr, hroom, Nat.toU256_add_toU256, toNat_word (show p < 2 ^ 256 by omega),
    toNat_word (show p + 32 < 2 ^ 256 by omega), toNat_word (show p + 33 < 2 ^ 256 by omega),
    headWord_and]
  refine encoded (k := 8) hf (natToBytesLE_length ..) (by omega) (by decide +kernel)
    (fun i hi => ?_) (by omega) (by omega) fun m' h1 h2 => h m' hx h1 h2
  rw [headWord_getD x hi, natToBytesLE_getD _ _ _ hi]

/-- **`uintValue(0)`** does too. -/
theorem uintZero_enter {p : Nat} {ret : U256} (hf : Free m p) (hp : p + 128 < 2 ^ 64)
    (h : ∀ m', Grown m m' p (p + 64) → Held m' (p + 64) p (natCellValue 0).data.toList →
      Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx uintZeroFn ⟨ret :: s, m⟩ Q := by
  have h0 := hf.low
  steps [code uintZeroFn]
  refine head_enter (fun h => absurd h (by decide +kernel)) fun hx => ?_
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 41) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  steps [hf.ptr, hroom, Nat.toU256_add_toU256, toNat_word (show p < 2 ^ 256 by omega),
    toNat_word (show p + 32 < 2 ^ 256 by omega), toNat_word (show p + 33 < 2 ^ 256 by omega),
    headWord_and]
  refine encoded (k := 8) hf (natToBytesLE_length ..) (by omega) (by decide +kernel)
    (fun i hi => ?_) (by omega) (by omega) fun m' h1 h2 => h m' h1 h2
  rw [headWord_getD _ hi, natToBytesLE_getD _ _ _ hi, toNat_word (by omega)]

/-- **`amountValue`** writes a balance's cell value. -/
theorem amount_enter {p : Nat} {x ret : U256} (hf : Free m p) (hp : p + 160 < 2 ^ 64)
    (h : ∀ m', Grown m m' p (p + 96) → Held m' (p + 96) p (encodeAmount x.toNat) →
      Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx amountFn ⟨x :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 65) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  steps [code amountFn, reverse_enter, hf.ptr, hroom, Nat.toU256_add_toU256,
    toNat_word (show p < 2 ^ 256 by omega),
    toNat_word (show p + 32 < 2 ^ 256 by omega), toNat_word (show p + 33 < 2 ^ 256 by omega)]
  refine encoded (k := 32) hf (natToBytesLE_length ..) (by omega) (by decide +kernel)
    (fun i hi => ?_) (by omega) (by omega) fun m' h1 h2 => h m' h1 h2
  rw [reverse_getD x hi, natToBytesLE_getD _ _ _ hi]

/-! ### Reading a counter's cell value -/

/-- Byte `j` of a word in memory. -/
theorem wordAt_getD (m : Memory) (i : Nat) {j : Nat} (hj : j < 32) :
    (m.wordAt i).toBytes.getD j 0 = m.byteAt (i + j) := by
  rw [← Memory.read_wordAt_bytes, Memory.read_eq_map]
  simp [hj]

/-- A word's first byte. -/
theorem word_top (w : U256) : w.toNat >>> 248 = (w.toBytes.getD 0 0).toNat := by
  rw [toBytes_getD _ (by omega), UInt8.toNat_ofNat']
  have := w.toNat_lt
  rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact this

/-- Reading `k` bytes leaves the rest. -/
theorem natFromBytesLE_length : ∀ (k : Nat) {xs rest : List UInt8} {n : Nat},
    natFromBytesLE xs k = .ok (n, rest) → xs.length = k + rest.length
  | 0, xs, rest, n, h => by
    simp only [natFromBytesLE, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.2]; omega
  | k + 1, [], rest, n, h => by simp [natFromBytesLE] at h
  | k + 1, b :: xs, rest, n, h => by
    simp only [natFromBytesLE] at h
    split at h
    · next high rest' hh =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [List.length_cons, natFromBytesLE_length k hh, h.2]; omega
    · cases h

/-- Reading the bytes of `n` gives `n`. -/
theorem natFromBytesLE_eq {xs : List UInt8} {k n : Nat} (hx : xs.length = k) (hn : n < 256 ^ k)
    (h : ∀ i < k, xs.getD i 0 = UInt8.ofNat (n >>> (8 * i))) :
    natFromBytesLE xs k = .ok (n, []) := by
  rw [← natFromBytesLE_natToBytesLE n k hn]
  congr 1
  refine List.ext_getElem (by rw [hx, natToBytesLE_length]) fun i h1 h2 => ?_
  have := h i (by omega)
  rw [← natToBytesLE_getD n k i (by omega)] at this
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

/-- Whether the bytes are a counter's cell value: `StepWrites.isCounter`. -/
def IsCounter (v : List UInt8) : Prop := v.length = 9 ∧ v.getD 0 0 = 0

/-- Bytes that are not a counter's do not decode. -/
theorem decodeNat_none {v : List UInt8} (h : ¬ IsCounter v) :
    decodeNatCellValue ⟨v.toArray⟩ = none := by
  rw [decodeNatCellValue]
  split
  · next n hn =>
    exfalso
    apply h
    change cborHeadDecode v cbeTagUint = _ at hn
    cases v with
    | nil => simp [cborHeadDecode] at hn
    | cons b xs =>
      simp only [cborHeadDecode] at hn
      split at hn
      · cases hn
      · next hb =>
        refine ⟨by rw [List.length_cons, natFromBytesLE_length 8 hn]; rfl, ?_⟩
        simpa using hb
  · rfl

/-- Bytes that are decode to the number after the tag. -/
theorem decodeNat_some {v : List UInt8} {n : Nat} (h : IsCounter v) (hn : n < 2 ^ 64)
    (hv : ∀ i < 8, v.getD (i + 1) 0 = UInt8.ofNat (n >>> (8 * i))) :
    decodeNatCellValue ⟨v.toArray⟩ = some n := by
  obtain ⟨h1, h2⟩ := h
  cases v with
  | nil => simp at h1
  | cons b xs =>
    have hb : b = cbeTagUint := by simpa using h2
    subst hb
    have hx : natFromBytesLE xs 8 = .ok (n, []) :=
      natFromBytesLE_eq (by simpa using h1) hn fun i hi => by simpa using hv i hi
    have : Encodable.decode (T := Nat) (cbeTagUint :: xs) = .ok (n, []) := by
      change cborHeadDecode (cbeTagUint :: xs) cbeTagUint = _
      simpa [cborHeadDecode] using hx
    rw [decodeNatCellValue]
    change (match Encodable.decode (T := Nat) (cbeTagUint :: xs) with
      | .ok (n, []) => some n | _ => none) = _
    rw [this]

/-- `StepWrites.isCounter`. -/
abbrev isCounterFn : Nat := 204

/-- `StepWrites.decodeCounter`. -/
abbrev decodeFn : Nat := 205

/-- **`isCounter`** looks at the length and the tag. -/
theorem isCounter_enter {f p : Nat} {v : List UInt8} {ret : U256} (hf : Free m f)
    (hv : Held m f p v)
    (h1 : IsCounter v → ∀ m', Grown m m' f f → ∀ w : U256, w ≠ 0 → Q (.returned ⟨w :: s, m'⟩))
    (h0 : ¬ IsCounter v → ∀ m', Grown m m' f f → Q (.returned ⟨0 :: s, m'⟩)) :
    Enter prog ctx isCounterFn ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have h2 := hf.top
  have h3 := hv.high
  steps [code isCounterFn, toNat_word (show p < 2 ^ 256 by omega), hv.str.1, Nat.toU256_add_toU256,
    U256.eqCheck_eq_zero_iff, ne_eq]
  by_cases hn : v.length = 9
  · have hz : ¬ Nat.toU256 9 = 0 := by decide +kernel
    have h2 : (m.wordAt (32 + p)).toNat >>> 248 = (v.getD 0 0).toNat := by
      rw [word_top, wordAt_getD _ _ (by omega), Nat.add_comm 32 p, hv.str.2 0 (by omega)]
    simp only [hn, hz, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
    rw [toNat_word (by omega)]
    by_cases hb : v.getD 0 0 = 0
    · refine h1 ⟨hn, hb⟩ _ (hf.extend.trans hf (Free.extend hf.extend.free)) _ ?_
      rw [U256.eqCheck_ne_zero_iff]
      refine U256.toNat_inj _ _ ?_
      rw [U256.toNat_shiftRight, h2, hb]; rfl
    · rw [show U256.eqCheck _ 0 = 0 from ?_]
      · exact h0 (fun h => hb h.2) _ (hf.extend.trans hf (Free.extend hf.extend.free))
      · rw [U256.eqCheck_eq_zero_iff]
        intro h
        apply hb
        apply UInt8.toNat_inj.1
        rw [← h2, ← U256.toNat_shiftRight, h]; rfl
  · have hne : ¬ v.length.toU256 = Nat.toU256 9 := fun h => hn (by
      have := congrArg U256.toNat h
      rwa [toNat_word (by omega), toNat_word (by omega)] at this)
    rw [ite_eq_left (by simpa using hne), U256.eqCheck_eq_zero_iff.2 hne]
    exact h0 (fun h => hn h.1) _ hf.extend

/-- Byte `i` of a word, from the reversed word. -/
theorem getD_reverse (w : U256) {i : Nat} (hi : i < 32) :
    UInt8.ofNat ((reverse w).toNat >>> (8 * i)) = w.toBytes.getD i 0 := by
  rw [toBytes_getD _ hi]
  refine ofNat_congr fun j hj => ?_
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, testBit_reverse _ _ (by omega)]
  congr 1; omega

/-- **`decodeCounter`** reads the number of a counter's cell value, and refuses other bytes. -/
theorem decode_enter {f p : Nat} {v : List UInt8} {ret : U256} (hf : Free m f)
    (hv : Held m f p v)
    (hr : decodeNatCellValue ⟨v.toArray⟩ = none → ∀ o, Q (.reverted o))
    (h : ∀ m' n, Grown m m' f f → n < 2 ^ 64 → decodeNatCellValue ⟨v.toArray⟩ = some n →
      Q (.returned ⟨n.toU256 :: s, m'⟩)) :
    Enter prog ctx decodeFn ⟨p.toU256 :: ret :: s, m⟩ Q := by
  steps [code decodeFn]
  refine isCounter_enter hf hv (fun hc m1 h1 w hw => ?_) fun hc m1 _ => ?_
  · steps [U256.eqCheck_eq_zero_iff, ne_eq, hw, not_false_eq_true, ite_true, reverse_enter,
      Nat.toU256_add_toU256, mask64]
    have h2 := hf.top
    have h3 := hv.high
    have hv1 := (hv.grown h1).str.2
    obtain ⟨n, hn, hw⟩ : ∃ n < 2 ^ 64, (reverse (m1.wordAt (p + 33))).toNat % 2 ^ 64 = n :=
      ⟨_, Nat.mod_lt _ (Nat.two_pow_pos 64), rfl⟩
    have hx : (reverse (m1.wordAt (p + 33))).and (Nat.toU256 (2 ^ 64 - 1)) = n.toU256 :=
      eq_word (by rw [U256.toNat_and, toNat_word (by omega), Nat.and_two_pow_sub_one_eq_mod, hw])
    rw [toNat_word (by omega), hx]
    refine h _ n (h1.trans hf (Free.extend h1.free)) hn (decodeNat_some hc hn fun i hi => ?_)
    rw [← hv1 (i + 1) (by have := hc.1; omega), show p + 32 + (i + 1) = p + 33 + i by omega,
      ← wordAt_getD _ _ (show i < 32 by omega), ← getD_reverse _ (by omega), ← hw]
    refine ofNat_congr fun j hj => ?_
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    simp only [show 8 * i + j < 64 by omega, decide_true, Bool.true_and]
  · steps [U256.eqCheck_eq_zero_iff, ne_eq, not_true_eq_false, ite_false]
    exact hr (decodeNat_none hc) _

end Knomosis.StepVMRoot
