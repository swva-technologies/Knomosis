-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.State
import LegalKernel.Encoding.Encodable
import LegalKernel.Meta.Attributes

/-!
LegalKernel.Encoding.Codec: encodings built from their parts
(Genesis Plan §8.8).

A `Codec` is a writer, a reader, and the proofs that go with them: what was
written reads back, and it takes no more than so many bytes.  A record's
codec is the codecs of its fields in order (`seq`, `record`), so the proofs
of a type are those of its parts.  Types with several constructors are in
`Encoding/Layout.lean`.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Encoding

open LegalKernel.Bridge (EthAddress)

/-- A way to write the values of a type, with its proofs. -/
structure Codec (α : Type) where
  /-- Write a value. -/
  encode : α → Stream
  /-- Read a value off the front. -/
  decode : Stream → Except DecodeError (α × Stream)
  /-- The values that can be written. -/
  Fits : α → Prop
  /-- No value takes fewer bytes. -/
  minLength : Nat
  /-- No value takes more bytes. -/
  maxLength : Nat
  /-- What was written reads back. -/
  roundtrip : ∀ a rest, Fits a → decode (encode a ++ rest) = .ok (a, rest)
  /-- What was read can be written. -/
  fits : ∀ {s a rest}, decode s = .ok (a, rest) → Fits a
  /-- The bytes a value takes. -/
  le_length : ∀ a, minLength ≤ (encode a).length
  /-- The bytes a value takes. -/
  length_le : ∀ a, Fits a → (encode a).length ≤ maxLength

namespace Codec

variable {α β : Type}

/-- The parts of a reading that succeeded. -/
theorem read_bind {x : Except DecodeError α} {f : α → Except DecodeError β} {y : β}
    (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A codec's writer and reader, as the type's encoding. -/
@[reducible] def toEncodable (c : Codec α) : Encodable α := ⟨c.encode, c.decode⟩

/-- A value's bytes are the value, with nothing after it. -/
theorem decode_encode (c : Codec α) (a : α) (h : c.Fits a) : c.decode (c.encode a) = .ok (a, []) := by
  simpa using c.roundtrip a [] h

/-- One encoding names one value. -/
@[api] theorem injective (c : Codec α) {a b : α} (ha : c.Fits a) (hb : c.Fits b)
    (h : c.encode a = c.encode b) : a = b := by
  have hr := c.decode_encode a ha
  rw [h, c.decode_encode b hb] at hr
  exact (congrArg Prod.fst (Except.ok.inj hr)).symm

/-- Where every value takes some bytes, an empty string is none. -/
theorem ne_nil (c : Codec α) (h : 0 < c.minLength) (a : α) : c.encode a ≠ [] :=
  List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le h (c.le_length a))

/-! ## The parts -/

/-- Nothing at all. -/
def empty : Codec Unit where
  encode _ := []
  decode s := .ok ((), s)
  Fits _ := True
  minLength := 0
  maxLength := 0
  roundtrip _ _ _ := rfl
  fits _ := trivial
  le_length _ := Nat.le_refl _
  length_le _ _ := Nat.le_refl _

/-- The values of `α`, as those of `c` they turn into.  The reader refuses a
    value of `c` that comes from none. -/
def via (c : Codec β) (to : α → β) (of : β → Option α) (error : String) (Fits : α → Prop)
    (h : ∀ a, Fits a → of (to a) = some a ∧ c.Fits (to a))
    (h' : ∀ b a, c.Fits b → of b = some a → Fits a) : Codec α where
  encode a := c.encode (to a)
  decode s := do
    let (b, s) ← c.decode s
    match of b with
    | some a => .ok (a, s)
    | none => .error (.invalidLength error)
  Fits := Fits
  minLength := c.minLength
  maxLength := c.maxLength
  roundtrip a rest ha := by
    obtain ⟨hof, hb⟩ := h a ha
    simp [c.roundtrip _ rest hb, bind, Except.bind, hof]
  fits hs := by
    obtain ⟨b, hb, hs⟩ := read_bind hs
    dsimp only at hs
    split at hs <;> cases hs
    exact h' _ _ (c.fits hb) ‹_›
  le_length _ := c.le_length _
  length_le a ha := c.length_le _ (h a ha).2

/-- The values of `c` that pass a test; the reader refuses any other. -/
def only (c : Codec α) (P : α → Prop) [DecidablePred P] (error : String) (fits : ∀ a, P a → c.Fits a) :
    Codec α :=
  c.via id (fun a => if P a then some a else none) error P
    (fun a h => ⟨ite_eq_left h, fits a h⟩) (fun b a _ h => by
      split at h <;> cases h
      assumption)

/-- A number in 8 bytes. -/
def nat : Codec Nat where
  encode := Encodable.encode
  decode := Encodable.decode
  Fits n := n < 256 ^ 8
  minLength := 9
  maxLength := 9
  roundtrip := nat_roundtrip
  fits {s n rest} h := by
    change cborHeadDecode s cbeTagUint = _ at h
    unfold cborHeadDecode at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact natFromBytesLE_lt 8 _ _ _ h
  le_length _ := Nat.le_of_eq (cborHeadEncode_length _ _).symm
  length_le _ _ := Nat.le_of_eq (cborHeadEncode_length _ _)

/-- A 64-bit number. -/
def word : Codec UInt64 where
  encode := Encodable.encode
  decode := Encodable.decode
  Fits _ := True
  minLength := 9
  maxLength := 9
  roundtrip a rest _ := uInt64_roundtrip a rest
  fits _ := trivial
  le_length _ := Nat.le_of_eq (cborHeadEncode_length _ _).symm
  length_le _ _ := Nat.le_of_eq (cborHeadEncode_length _ _)

/-- Yes or no. -/
def bool : Codec Bool where
  encode := Encodable.encode
  decode := Encodable.decode
  Fits _ := True
  minLength := 9
  maxLength := 9
  roundtrip a rest _ := bool_roundtrip a rest
  fits _ := trivial
  le_length _ := Nat.le_of_eq (cborHeadEncode_length _ _).symm
  length_le _ _ := Nat.le_of_eq (cborHeadEncode_length _ _)

/-- An amount of money. -/
def amount : Codec Amount where
  encode := encodeAmount
  decode := decodeAmount
  Fits a := a < 256 ^ 32
  minLength := 33
  maxLength := 33
  roundtrip := amount_roundtrip
  fits h := by
    unfold decodeAmount cborAmountHeadDecode at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact natFromBytesLE_lt 32 _ _ _ h
  le_length a := Nat.le_of_eq (cborAmountHeadEncode_length a).symm
  length_le a _ := Nat.le_of_eq (cborAmountHeadEncode_length a)

/-- The bytes of a byte string: its head, and itself. -/
theorem bytes_length (b : ByteArray) : (Encodable.encode b).length = 9 + b.size := by
  show (cborHeadEncode _ _ ++ b.data.toList).length = _
  rw [List.length_append, cborHeadEncode_length]; rfl

/-- A byte string of at most `k` bytes. -/
def bytes (k : Nat) (hk : k < 256 ^ 8) : Codec ByteArray where
  encode := Encodable.encode
  decode s := do
    let (bs, s) ← Encodable.decode (T := ByteArray) s
    if bs.size ≤ k then .ok (bs, s) else .error (.invalidLength "the byte string is too long")
  Fits bs := bs.size ≤ k
  minLength := 9
  maxLength := 9 + k
  roundtrip bs rest h := by
    simp [byteArray_roundtrip bs rest (Nat.lt_of_le_of_lt h hk), bind, Except.bind, h]
  fits h := by
    obtain ⟨_, -, h⟩ := read_bind h
    dsimp only at h
    split at h <;> cases h
    assumption
  le_length bs := by rw [bytes_length]; exact Nat.le_add_right _ _
  length_le bs h := by rw [bytes_length]; exact Nat.add_le_add_left h 9

/-- A 32-byte hash, and nothing longer or shorter. -/
def hash : Codec ByteArray :=
  .only (.bytes 32 (by decide)) (·.size = 32) "a hash is 32 bytes" fun _ h => Nat.le_of_eq h

/-- An L1 address, as its 20 bytes. -/
def address : Codec EthAddress :=
  .via (.bytes 20 (by decide)) EthAddress.toBytes EthAddress.ofBytes "an L1 address is 20 bytes"
    (fun _ => True) (fun a _ => ⟨EthAddress.ofBytes_toBytes a, Nat.le_of_eq (EthAddress.toBytes_size a)⟩)
    fun _ _ _ _ => trivial

/-- A choice from a list, as its place in it. -/
def choice (c : Codec Nat) (values : List α) (place : α → Nat)
    (h : ∀ a, values[place a]? = some a ∧ c.Fits (place a)) : Codec α :=
  c.via place (values[·]?) "no such choice" (fun _ => True) (fun a _ => h a) fun _ _ _ _ => trivial

/-! ## Putting them together -/

/-- One after the other. -/
def seq (c : Codec α) (d : Codec β) : Codec (α × β) where
  encode p := c.encode p.1 ++ d.encode p.2
  decode s := do
    let (a, s) ← c.decode s
    let (b, s) ← d.decode s
    .ok ((a, b), s)
  Fits p := c.Fits p.1 ∧ d.Fits p.2
  minLength := c.minLength + d.minLength
  maxLength := c.maxLength + d.maxLength
  roundtrip p rest h := by
    simp [List.append_assoc, c.roundtrip _ _ h.1, d.roundtrip _ _ h.2, bind, Except.bind]
  fits h := by
    obtain ⟨_, h₁, h⟩ := read_bind h
    obtain ⟨_, h₂, h⟩ := read_bind h
    cases h
    exact ⟨c.fits h₁, d.fits h₂⟩
  le_length p := by rw [List.length_append]; exact Nat.add_le_add (c.le_length _) (d.le_length _)
  length_le p h := by
    rw [List.length_append]; exact Nat.add_le_add (c.length_le _ h.1) (d.length_le _ h.2)

@[inherit_doc] scoped infixr:67 " ⊹ " => seq

/-- Something or nothing (a list of at most one). -/
def option {α : Type} (c : Codec α) : Codec (Option α) where
  encode
    | none => cborHeadEncode cbeTagArray 0
    | some a => cborHeadEncode cbeTagArray 1 ++ c.encode a
  decode s := match cborHeadDecode s cbeTagArray with
    | .ok (0, s) => .ok (none, s)
    | .ok (1, s) => match c.decode s with
      | .ok (a, s) => .ok (some a, s)
      | .error e => .error e
    | .ok (n, _) => .error (.invalidConstructorIndex n)
    | .error e => .error e
  Fits o := ∀ a ∈ o, c.Fits a
  minLength := 9
  maxLength := 9 + c.maxLength
  roundtrip
    | none, rest, _ => by simp only [cborHeadRoundtrip_append cbeTagArray 0 rest (by decide)]
    | some a, rest, h => by
      simp only [List.append_assoc, cborHeadRoundtrip_append cbeTagArray 1 _ (by decide),
        c.roundtrip a rest (h a rfl)]
  fits h := by
    split at h
    · cases h; exact nofun
    · split at h <;> cases h
      next hd => rintro _ ⟨⟩; exact c.fits hd
    · cases h
    · cases h
  le_length
    | none => Nat.le_of_eq (cborHeadEncode_length _ _).symm
    | some a => by rw [List.length_append, cborHeadEncode_length]; exact Nat.le_add_right _ _
  length_le
    | none, _ => Nat.le_add_right_of_le (Nat.le_of_eq (cborHeadEncode_length _ _))
    | some a, h => by
      rw [List.length_append]
      exact Nat.add_le_add (Nat.le_of_eq (cborHeadEncode_length _ _)) (c.length_le a (h a rfl))

/-- A record, as its fields in order. -/
def record (c : Codec β) (split : α → β) (join : β → α) (Fits : α → Prop)
    (h : ∀ a, join (split a) = a) (h' : ∀ b, split (join b) = b)
    (fits : ∀ a, Fits a ↔ c.Fits (split a)) : Codec α where
  encode a := c.encode (split a)
  decode s := do
    let (b, s) ← c.decode s
    .ok (join b, s)
  Fits := Fits
  minLength := c.minLength
  maxLength := c.maxLength
  roundtrip a rest ha := by simp [c.roundtrip _ _ ((fits a).mp ha), bind, Except.bind, h]
  fits hs := by
    obtain ⟨b, hb, hs⟩ := read_bind hs
    cases hs
    exact (fits _).mpr ((h' b.1).symm ▸ c.fits hb)
  le_length _ := c.le_length _
  length_le a ha := c.length_le _ ((fits a).mp ha)

end Codec

end Encoding
end LegalKernel
