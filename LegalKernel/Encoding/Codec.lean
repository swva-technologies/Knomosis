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
codec is the codecs of its fields in order (`seq`, `record`), and an
inductive type's codec is one per constructor (`Variants`), so the proofs of
a type are those of its parts.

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
  /-- Every value takes some bytes, so an empty string is none. -/
  ne_nil : ∀ a, encode a ≠ []
  /-- No value takes more bytes. -/
  maxLength : Nat
  /-- What was written reads back. -/
  roundtrip : ∀ a rest, Fits a → decode (encode a ++ rest) = .ok (a, rest)
  /-- What was read can be written. -/
  fits : ∀ {s a rest}, decode s = .ok (a, rest) → Fits a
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

/-! ## The parts -/

/-- A 64-bit number. -/
def word : Codec UInt64 where
  encode := Encodable.encode
  decode := Encodable.decode
  Fits _ := True
  ne_nil _ := by simp [Encodable.encode, cborHeadEncode]
  maxLength := 9
  roundtrip a rest _ := uInt64_roundtrip a rest
  fits _ := trivial
  length_le _ _ := Nat.le_of_eq (cborHeadEncode_length _ _)

/-- Yes or no. -/
def bool : Codec Bool where
  encode := Encodable.encode
  decode := Encodable.decode
  Fits _ := True
  ne_nil _ := by simp [Encodable.encode, cborHeadEncode]
  maxLength := 9
  roundtrip a rest _ := bool_roundtrip a rest
  fits _ := trivial
  length_le _ _ := Nat.le_of_eq (cborHeadEncode_length _ _)

/-- An amount of money. -/
def amount : Codec Amount where
  encode := encodeAmount
  decode := decodeAmount
  Fits a := a < 256 ^ 32
  ne_nil _ := by simp [encodeAmount, cborAmountHeadEncode]
  maxLength := 33
  roundtrip := amount_roundtrip
  fits h := by
    unfold decodeAmount cborAmountHeadDecode at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact natFromBytesLE_lt 32 _ _ _ h
  length_le a _ := Nat.le_of_eq (cborAmountHeadEncode_length a)

/-- The bytes of a byte string: its head, and itself. -/
theorem bytes_length (b : ByteArray) : (Encodable.encode b).length = 9 + b.size := by
  show (cborHeadEncode _ _ ++ b.data.toList).length = _
  rw [List.length_append, cborHeadEncode_length]; rfl

/-- The values of `c` that pass a test; the reader refuses any other. -/
def only (c : Codec α) (P : α → Prop) [DecidablePred P] (error : String) (fits : ∀ a, P a → c.Fits a) :
    Codec α where
  encode := c.encode
  decode s := do
    let (a, s) ← c.decode s
    if P a then .ok (a, s) else .error (.invalidLength error)
  Fits := P
  ne_nil _ := c.ne_nil _
  maxLength := c.maxLength
  roundtrip a rest h := by simp [c.roundtrip a rest (fits a h), bind, Except.bind, h]
  fits h := by
    obtain ⟨_, -, h⟩ := read_bind h
    dsimp only at h
    split at h <;> cases h
    assumption
  length_le a h := c.length_le a (fits a h)

/-- A 32-byte hash, and nothing longer or shorter. -/
def hash : Codec ByteArray where
  encode := Encodable.encode
  decode s := do
    let (bs, s) ← Encodable.decode (T := ByteArray) s
    if bs.size = 32 then .ok (bs, s) else .error (.invalidLength "a hash is 32 bytes")
  Fits h := h.size = 32
  ne_nil _ := by simp [Encodable.encode, encodeBytesList, cborHeadEncode]
  maxLength := 41
  roundtrip h rest hs := by simp [byteArray_roundtrip _ _ (hs ▸ by decide : h.size < 256 ^ 8), bind, Except.bind, hs]
  fits h := by
    obtain ⟨_, -, h⟩ := read_bind h
    dsimp only at h
    split at h <;> cases h
    assumption
  length_le h hs := by rw [bytes_length, hs]; decide

/-- An L1 address, as its 20 bytes. -/
def address : Codec EthAddress where
  encode a := Encodable.encode a.toBytes
  decode s :=
    match Encodable.decode (T := ByteArray) s with
    | .ok (bs, s) =>
      match EthAddress.ofBytes bs with
      | some a => .ok (a, s)
      | none => .error (.invalidLength "an L1 address is 20 bytes")
    | .error e => .error e
  Fits _ := True
  ne_nil _ := by simp [Encodable.encode, encodeBytesList, cborHeadEncode]
  maxLength := 29
  roundtrip a rest _ := by
    rw [byteArray_roundtrip _ _ (by rw [EthAddress.toBytes_size]; decide)]
    simp only [EthAddress.ofBytes_toBytes]
  fits _ := trivial
  length_le a _ := by rw [bytes_length, EthAddress.toBytes_size]; decide

/-- A choice from a list, as its place in it. -/
def choice (values : List α) (place : α → Nat) (h : ∀ a, values[place a]? = some a)
    (small : values.length ≤ 256) : Codec α where
  encode a := Encodable.encode (place a)
  decode s := do
    let (n, s) ← Encodable.decode (T := Nat) s
    match values[n]? with
    | some a => .ok (a, s)
    | none => .error (.invalidConstructorIndex n)
  Fits _ := True
  ne_nil _ := by simp [Encodable.encode, cborHeadEncode]
  maxLength := 9
  roundtrip a rest _ := by
    have : place a < values.length := (List.getElem?_eq_some_iff.mp (h a)).1
    simp [nat_roundtrip _ _ (show place a < 256 ^ 8 by omega), bind, Except.bind, h]
  fits _ := trivial
  length_le _ _ := Nat.le_of_eq (cborHeadEncode_length _ _)

/-! ## Putting them together -/

/-- One after the other. -/
def seq (c : Codec α) (d : Codec β) : Codec (α × β) where
  encode p := c.encode p.1 ++ d.encode p.2
  decode s := do
    let (a, s) ← c.decode s
    let (b, s) ← d.decode s
    .ok ((a, b), s)
  Fits p := c.Fits p.1 ∧ d.Fits p.2
  ne_nil p := by simp [c.ne_nil]
  maxLength := c.maxLength + d.maxLength
  roundtrip p rest h := by
    simp [List.append_assoc, c.roundtrip _ _ h.1, d.roundtrip _ _ h.2, bind, Except.bind]
  fits h := by
    obtain ⟨_, h₁, h⟩ := read_bind h
    obtain ⟨_, h₂, h⟩ := read_bind h
    cases h
    exact ⟨c.fits h₁, d.fits h₂⟩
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
  ne_nil o := by cases o <;> simp [cborHeadEncode]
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
  ne_nil _ := c.ne_nil _
  maxLength := c.maxLength
  roundtrip a rest ha := by simp [c.roundtrip _ _ ((fits a).mp ha), bind, Except.bind, h]
  fits hs := by
    obtain ⟨b, hb, hs⟩ := read_bind hs
    cases hs
    exact (fits _).mpr ((h' b.1).symm ▸ c.fits hb)
  length_le a ha := c.length_le _ ((fits a).mp ha)

end Codec

/-- One constructor of an inductive type whose values that can be written are
    those that `P` holds of. -/
structure Variant {α : Type} (P : α → Prop) where
  /-- Its fields. -/
  Fields : Type
  /-- How they are written. -/
  codec : Codec Fields
  /-- A value's fields, if this constructor made it. -/
  split : α → Option Fields
  /-- The constructor. -/
  join : Fields → α
  /-- Fields that can be written make a value that can. -/
  fits : ∀ f, codec.Fits f → P (join f)

/-- An inductive type, constructor by constructor.  `kind` numbers them, and
    `variant` finds the one with a number. -/
structure Variants (α : Type) where
  /-- A value's number. -/
  kind : α → Nat
  /-- It is small. -/
  kind_lt : ∀ a, kind a < 256
  /-- The values that can be written. -/
  Fits : α → Prop
  /-- The constructor with a number. -/
  variant : Nat → Option (Variant Fits)
  /-- The most bytes the fields of a value take. -/
  maxLength : Nat
  /-- Every value has a number, its constructor's. -/
  covers : ∀ a, Fits a → ∃ v f, variant (kind a) = some v ∧ v.split a = some f ∧
    v.join f = a ∧ v.codec.Fits f ∧ v.codec.maxLength ≤ maxLength

namespace Variants

variable {α : Type}

/-- A value's fields; its number is written apart. -/
def encodeFields (c : Variants α) (a : α) : Stream :=
  match c.variant (c.kind a) with
  | some v => match v.split a with
    | some f => v.codec.encode f
    | none => []
  | none => []

/-- Read the fields of the constructor with this number. -/
def decodeFields (c : Variants α) (kind : Nat) (s : Stream) : Except DecodeError (α × Stream) :=
  match c.variant kind with
  | some v => do
    let (f, s) ← v.codec.decode s
    .ok (v.join f, s)
  | none => .error (.invalidConstructorIndex kind)

/-- The fields read back. -/
theorem roundtrip (c : Variants α) (a : α) (rest : Stream) (h : c.Fits a) :
    c.decodeFields (c.kind a) (c.encodeFields a ++ rest) = .ok (a, rest) := by
  obtain ⟨v, f, hv, hs, hj, hf, _⟩ := c.covers a h
  simp [encodeFields, decodeFields, hv, hs, v.codec.roundtrip f rest hf, bind, Except.bind, hj]

/-- What was read can be written. -/
theorem fits (c : Variants α) {kind : Nat} {s rest : Stream} {a : α}
    (h : c.decodeFields kind s = .ok (a, rest)) : c.Fits a := by
  unfold decodeFields at h
  split at h
  · next v _ =>
    obtain ⟨_, hf, h⟩ := Codec.read_bind h
    cases h
    exact v.fits _ (v.codec.fits hf)
  · cases h

/-- And take no more bytes than the longest constructor's. -/
theorem length_le (c : Variants α) (a : α) (h : c.Fits a) :
    (c.encodeFields a).length ≤ c.maxLength := by
  obtain ⟨v, f, hv, hs, _, hf, hl⟩ := c.covers a h
  simpa [encodeFields, hv, hs] using Nat.le_trans (v.codec.length_le f hf) hl

/-- The number, then the fields. -/
def codec (c : Variants α) : Codec α where
  encode a := Encodable.encode (c.kind a) ++ c.encodeFields a
  decode s := do
    let (kind, s) ← Encodable.decode (T := Nat) s
    c.decodeFields kind s
  Fits := c.Fits
  ne_nil _ := by simp [Encodable.encode, cborHeadEncode]
  maxLength := 9 + c.maxLength
  roundtrip a rest h := by
    have := c.kind_lt a
    simp [List.append_assoc, nat_roundtrip _ _ (show c.kind a < 256 ^ 8 by omega), bind,
      Except.bind, c.roundtrip a rest h]
  fits h := by
    obtain ⟨_, -, h⟩ := Codec.read_bind h
    exact c.fits h
  length_le a h := by
    rw [List.length_append]
    exact Nat.add_le_add (Nat.le_of_eq (cborHeadEncode_length _ _)) (c.length_le a h)

end Variants
end Encoding
end LegalKernel
