-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.Crypto
import LegalKernel.Bridge.Eip712
import LegalKernel.Encoding.Codec

/-!
LegalKernel.Encoding.Layout: the three written forms of an action
(Genesis Plan §8.8).

A node's log holds an action in the long form, with every number at its full
width.  A blob holds the short form, in which a number takes as few bytes as
it needs.  A wallet signs the typed form, EIP-712's: one word for each
member, and the members' names.

A `Layout` is a list of named members that gives all three at once, with
their proofs: both byte forms read back, and equal words are equal members.
`Kinds` numbers the constructors of a type and gives each a layout, so a new
action is one entry of a table.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Encoding

open LegalKernel.Authority (PublicKey compressedKeySize)
open LegalKernel.Bridge

/-! ## Numbers -/

/-- The fewest bytes that hold `n`. -/
def shortWidth (n : Nat) : Nat := if n = 0 then 0 else n.log2 / 8 + 1

/-- Write `n` in as few bytes as it needs: how many, then the bytes,
    lowest first. -/
def encodeShort (n : Nat) : Stream :=
  UInt8.ofNat (shortWidth n) :: natToBytesLE n (shortWidth n)

/-- Read a number of at most `maxWidth` bytes. -/
def readShort (maxWidth : Nat) : Stream → Except DecodeError (Nat × Stream)
  | []         => .error .unexpectedEof
  | w :: rest  =>
    if w.toNat ≤ maxWidth then natFromBytesLE rest w.toNat
    else .error (.invalidLength "a number is too long")

/-- `shortWidth` bytes are enough. -/
theorem lt_pow_shortWidth (n : Nat) : n < 256 ^ shortWidth n := by
  unfold shortWidth
  split
  · omega
  · have h : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have hle : (2 : Nat) ^ (n.log2 + 1) ≤ 2 ^ (8 * (n.log2 / 8 + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : (256 : Nat) ^ (n.log2 / 8 + 1) = 2 ^ (8 * (n.log2 / 8 + 1)) := by
      rw [Nat.pow_mul]
    omega

/-- A number below `256 ^ k` needs at most `k` bytes. -/
theorem shortWidth_le (n k : Nat) (h : n < 256 ^ k) : shortWidth n ≤ k := by
  unfold shortWidth
  split
  · omega
  · rename_i hn
    have hpow : (256 : Nat) ^ k = 2 ^ (8 * k) := by rw [Nat.pow_mul]
    have hlog : n.log2 < 8 * k := (Nat.log2_lt hn).mpr (hpow ▸ h)
    omega

/-- Read back a number, whatever follows it. -/
theorem readShort_encodeShort (n k : Nat) (rest : Stream)
    (hk : k < 256) (h : n < 256 ^ k) :
    readShort k (encodeShort n ++ rest) = .ok (n, rest) := by
  have hw := shortWidth_le n k h
  have hbyte : (UInt8.ofNat (shortWidth n)).toNat = shortWidth n := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hw hk)
  simp only [encodeShort, List.cons_append, readShort, hbyte, ite_eq_left hw,
    natFromBytesLE_append_natToBytesLE n _ rest (lt_pow_shortWidth n)]

/-- A short number's length. -/
theorem encodeShort_length_le (n k : Nat) (h : n < 256 ^ k) :
    (encodeShort n).length ≤ k + 1 := by
  simpa only [encodeShort, List.length_cons, natToBytesLE_length, Nat.add_le_add_iff_right]
    using shortWidth_le n k h

/-- The bytes a short number takes, at least its length. -/
theorem one_le_encodeShort_length (n : Nat) : 1 ≤ (encodeShort n).length := by simp [encodeShort]

namespace Codec

/-! ## The short form's members -/

/-- A number of at most `k` bytes. -/
def short (k : Nat) (hk : k < 256) : Codec Nat where
  encode := encodeShort
  decode := readShort k
  Fits n := n < 256 ^ k
  minLength := 1
  maxLength := k + 1
  roundtrip n rest h := readShort_encodeShort n k rest hk h
  fits {s n rest} h := by
    unfold readShort at h
    split at h
    · cases h
    · split at h
      · next hw => exact Nat.lt_of_lt_of_le (natFromBytesLE_lt _ _ _ _ h) (Nat.pow_le_pow_right (by decide) hw)
      · cases h
  le_length := one_le_encodeShort_length
  length_le n h := encodeShort_length_le n k h

/-- An identifier. -/
def shortWord : Codec UInt64 :=
  .via (.short 8 (by decide)) UInt64.toNat (some ·.toUInt64) "" (fun _ => True)
    (fun x _ => ⟨by simp, x.toNat_lt⟩) fun _ _ _ _ => trivial

/-- Yes or no, as 1 or 0. -/
def shortBool : Codec Bool :=
  .choice (.short 1 (by decide)) [false, true] Bool.toNat (by intro b; cases b <;> exact ⟨rfl, Nat.le_of_ble_eq_true rfl⟩)

/-- Exactly `k` bytes, as they are. -/
def raw (k : Nat) : Codec ByteArray where
  encode b := b.data.toList
  decode s := if k ≤ s.length then .ok (⟨(s.take k).toArray⟩, s.drop k) else .error .unexpectedEof
  Fits b := b.size = k
  minLength := 0
  maxLength := k
  roundtrip b rest h := by
    have h : b.data.toList.length = k := h
    subst h; simp
  fits {s _ _} h := by
    split at h <;> cases h
    show ((s.take k).toArray).size = k
    simp [Nat.min_eq_left ‹k ≤ _›]
  le_length _ := Nat.zero_le _
  length_le _ h := Nat.le_of_eq h

/-- A key: its length, then its bytes.  It may be the empty one. -/
def shortKey : Codec PublicKey where
  encode key := UInt8.ofNat key.size :: key.data.toList
  decode
    | [] => .error .unexpectedEof
    | w :: s =>
      if w.toNat = compressedKeySize ∨ w.toNat = 0 then (raw w.toNat).decode s
      else .error (.invalidLength "no key has this length")
  Fits key := key.size = compressedKeySize ∨ key.size = 0
  minLength := 1
  maxLength := 1 + compressedKeySize
  roundtrip key rest h := by
    have hw : (UInt8.ofNat key.size).toNat = key.size := by
      rw [UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by rcases h with h | h <;> rw [h] <;> decide)
    simp only [List.cons_append, hw, ite_eq_left h]
    exact (raw key.size).roundtrip key rest rfl
  fits h := by
    split at h
    · cases h
    · split at h
      · next hw => rw [(raw _).fits h]; exact hw
      · cases h
  le_length _ := by simp
  length_le key h := by
    have : key.data.toList.length ≤ compressedKeySize := by
      show key.size ≤ _; rcases h with h | h <;> omega
    rw [List.length_cons]; omega

/-- A number below 256 in one byte. -/
def byte : Codec Nat where
  encode n := [UInt8.ofNat n]
  decode
    | [] => .error .unexpectedEof
    | w :: s => .ok (w.toNat, s)
  Fits n := n < 256
  minLength := 1
  maxLength := 1
  roundtrip n rest h := by simp [Nat.mod_eq_of_lt h]
  fits h := by
    split at h <;> cases h
    exact UInt8.toNat_lt _
  le_length _ := Nat.le_refl _
  length_le _ _ := Nat.le_refl _

end Codec

/-! ## Members of an EIP-712 struct -/

/-- One member of an EIP-712 struct. -/
inductive TypedField where
  /-- A `uintN` or an `address`: the number, in 32 big-endian bytes. -/
  | word (n : Nat)
  /-- A `bytes`: the hash of the byte string. -/
  | blob (b : ByteArray)

/-- The 32 bytes a member contributes to the struct's pre-image. -/
def TypedField.encode (H : ByteArray → ByteArray) : TypedField → ByteArray
  | .word n => encodeUint256BE n
  | .blob b => H b

/-- A member is one word. -/
theorem TypedField.encode_size {H : ByteArray → ByteArray} (hH : Hash32 H) (f : TypedField) : (f.encode H).size = 32 := by
  cases f with
  | word n => exact encodeUint256BE_size n
  | blob b => exact hH b

/-- The byte strings an action's `bytes` members hash. -/
def fieldBlobs : List TypedField → List ByteArray
  | [] => []
  | .word _ :: fs => fieldBlobs fs
  | .blob b :: fs => b :: fieldBlobs fs

/-- Of two lists, one after the other. -/
theorem fieldBlobs_append (fs gs : List TypedField) :
    fieldBlobs (fs ++ gs) = fieldBlobs fs ++ fieldBlobs gs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [fieldBlobs, ih]

/-- What tells two lists of members of one type apart. -/
inductive Shape
  /-- There is only one list. -/
  | one
  /-- One after the other. -/
  | pair (s t : Shape)
  /-- The members of the constructor with this number. -/
  | kind (number : Nat) (s : Shape)
  deriving DecidableEq, Repr

/-! ## Layouts -/

/-- Named members that hold a value of `α`, in all three forms. -/
structure Layout (α : Type) where
  /-- The long form. -/
  long : Codec α
  /-- The short form. -/
  short : Codec α
  /-- The signing keys among the members.  The short form takes no key of
      another length than a key has. -/
  keys : α → List PublicKey
  /-- Otherwise the two forms hold the same values. -/
  short_fits : ∀ a, short.Fits a ↔ long.Fits a ∧ ∀ k ∈ keys a, k.size = compressedKeySize ∨ k.size = 0
  /-- Which members the value has. -/
  shape : α → Shape
  /-- All there are. -/
  shapes : List Shape
  /-- There are no others. -/
  shape_mem : ∀ a, shape a ∈ shapes
  /-- What these members add to the name of the type. -/
  title : Shape → String
  /-- Their types and names. -/
  members : Shape → List String
  /-- The members themselves. -/
  words : α → List TypedField
  /-- One for each name. -/
  words_length : ∀ a, (words a).length = (members (shape a)).length
  /-- Values of one shape with equal words are equal. -/
  words_inj : ∀ {H : ByteArray → ByteArray} {a b : α}, long.Fits a → long.Fits b → shape a = shape b →
    (∀ x ∈ fieldBlobs (words a), ∀ y ∈ fieldBlobs (words b), H x = H y → x = y) →
    (words a).map (TypedField.encode H) = (words b).map (TypedField.encode H) → a = b

namespace Layout

variable {α β : Type}

/-- One member, as a number below 2²⁵⁶. -/
def number (type name : String) (long short : Codec α) (word : α → Nat)
    (fits : ∀ a, short.Fits a ↔ long.Fits a) (lt : ∀ a, long.Fits a → word a < 256 ^ 32)
    (inj : ∀ a b, word a = word b → a = b) : Layout α where
  long := long
  short := short
  keys _ := []
  short_fits a := by simp [fits]
  shape _ := .one
  shapes := [.one]
  shape_mem _ := List.mem_singleton_self _
  title _ := ""
  members _ := [type ++ " " ++ name]
  words a := [.word (word a)]
  words_length _ := rfl
  words_inj ha hb _ _ h := inj _ _ (encodeUint256BE_injective _ _ (lt _ ha) (lt _ hb) (List.cons.inj h).1)

/-- One member, as a byte string. -/
def blob (type name : String) (long short : Codec α) (bytes : α → ByteArray)
    (fits : ∀ a, short.Fits a ↔ long.Fits a)
    (inj : ∀ a b, long.Fits a → long.Fits b → bytes a = bytes b → a = b) : Layout α where
  long := long
  short := short
  keys _ := []
  short_fits a := by simp [fits]
  shape _ := .one
  shapes := [.one]
  shape_mem _ := List.mem_singleton_self _
  title _ := ""
  members _ := [type ++ " " ++ name]
  words a := [.blob (bytes a)]
  words_length _ := rfl
  words_inj ha hb _ hcf h := inj _ _ ha hb
    (hcf _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) (List.cons.inj h).1)

/-- An identifier. -/
def id (name : String) : Layout UInt64 :=
  .number "uint64" name .word .shortWord UInt64.toNat (fun _ => Iff.rfl)
    (fun x _ => Nat.lt_trans x.toNat_lt (by decide)) fun _ _ => UInt64.toNat_inj.mp

/-- A number of 8 bytes. -/
def count (name : String) : Layout Nat :=
  .number "uint64" name .nat (.short 8 (by decide)) (·) (fun _ => Iff.rfl)
    (fun _ h => Nat.lt_trans h (by decide)) fun _ _ h => h

/-- An amount. -/
def amount (name : String) : Layout Nat :=
  .number "uint256" name .amount (.short 32 (by decide)) (·) (fun _ => Iff.rfl) (fun _ h => h)
    fun _ _ h => h

/-- Yes or no. -/
def bool (name : String) : Layout Bool :=
  .number "bool" name .bool .shortBool Bool.toNat (fun _ => Iff.rfl)
    (fun b _ => Nat.lt_of_lt_of_le b.toNat_lt (by decide)) (by decide)

/-- An L1 address. -/
def address (name : String) : Layout EthAddress :=
  .number "address" name .address
    (.via (.raw 20) EthAddress.toBytes EthAddress.ofBytes "" (fun _ => True)
      (fun a _ => ⟨EthAddress.ofBytes_toBytes a, EthAddress.toBytes_size a⟩) fun _ _ _ _ => trivial)
    Fin.val (fun _ => Iff.rfl) (fun a _ => Nat.lt_trans a.isLt (by decide)) fun _ _ => Fin.ext

/-- A hash. -/
def hash (name : String) : Layout ByteArray :=
  .blob "bytes" name .hash (.raw 32) (·) (fun _ => Iff.rfl) fun _ _ _ _ h => h

/-- A choice from a list, which the wallet shows as a word. -/
def choice (name : String) (values : List α) (place : α → Nat) (text : α → String)
    (h : ∀ a, values[place a]? = some a ∧ place a < 256) (inj : ∀ a b, text a = text b → a = b) :
    Layout α :=
  .blob "string" name (.choice .nat values place fun a => ⟨(h a).1, Nat.lt_trans (h a).2 (by decide)⟩)
    (.choice (.short 1 (by decide)) values place h) (text · |>.toUTF8) (fun _ => Iff.rfl)
    fun _ _ _ _ h => inj _ _ (String.toByteArray_inj.mp h)

/-- A signing key, which may be the empty one. -/
def key (name : String) : Layout PublicKey :=
  { blob "bytes" name (.bytes (256 ^ 8 - 1) (by decide)) (.bytes (256 ^ 8 - 1) (by decide)) (·)
      (fun _ => Iff.rfl) fun _ _ _ _ h => h with
    short := .shortKey
    keys k := [k]
    short_fits k := by
      simp only [List.mem_singleton, forall_eq]
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      show k.size ≤ _
      rcases h with h | h <;> rw [h] <;> decide }

/-- No members. -/
def none : Layout Unit where
  long := .empty
  short := .empty
  keys _ := []
  short_fits _ := by simp
  shape _ := .one
  shapes := [.one]
  shape_mem _ := List.mem_singleton_self _
  title _ := ""
  members _ := []
  words _ := []
  words_length _ := rfl
  words_inj _ _ _ _ _ := rfl

open scoped Codec in
/-- One after the other. -/
def seq (c : Layout α) (d : Layout β) : Layout (α × β) where
  long := c.long ⊹ d.long
  short := c.short ⊹ d.short
  keys p := c.keys p.1 ++ d.keys p.2
  short_fits p := by
    show c.short.Fits _ ∧ d.short.Fits _ ↔ (c.long.Fits _ ∧ d.long.Fits _) ∧ _
    rw [c.short_fits, d.short_fits, List.forall_mem_append]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
  shape p := .pair (c.shape p.1) (d.shape p.2)
  shapes := c.shapes.flatMap fun s => d.shapes.map (.pair s)
  shape_mem p := List.mem_flatMap.mpr ⟨_, c.shape_mem _, List.mem_map.mpr ⟨_, d.shape_mem _, rfl⟩⟩
  title
    | .pair s t => c.title s ++ d.title t
    | _ => ""
  members
    | .pair s t => c.members s ++ d.members t
    | _ => []
  words p := c.words p.1 ++ d.words p.2
  words_length p := by simp [c.words_length, d.words_length]
  words_inj {H a b} ha hb hs hcf h := by
    obtain ⟨hs, ht⟩ := Shape.pair.inj hs
    rw [fieldBlobs_append, fieldBlobs_append] at hcf
    rw [List.map_append, List.map_append] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [c.words_length, hs])
    exact Prod.ext
      (c.words_inj ha.1 hb.1 hs
        (fun x hx y hy => hcf x (List.mem_append_left _ hx) y (List.mem_append_left _ hy)) h₁)
      (d.words_inj ha.2 hb.2 ht
        (fun x hx y hy => hcf x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)) h₂)

@[inherit_doc] scoped infixr:67 " ⊕ " => seq

/-- A record, as its fields in order. -/
def record (c : Layout β) (split : α → β) (join : β → α) (Fits : α → Prop)
    (h : ∀ a, join (split a) = a) (h' : ∀ b, split (join b) = b)
    (fits : ∀ a, Fits a ↔ c.long.Fits (split a)) : Layout α where
  long := .record c.long split join Fits h h' fits
  short := .record c.short split join (c.short.Fits <| split ·) h h' fun _ => Iff.rfl
  keys a := c.keys (split a)
  short_fits a := (c.short_fits (split a)).trans (and_congr_left' (fits a).symm)
  shape a := c.shape (split a)
  shapes := c.shapes
  shape_mem a := c.shape_mem (split a)
  title := c.title
  members := c.members
  words a := c.words (split a)
  words_length a := c.words_length (split a)
  words_inj ha hb hs hcf hw := by
    have := congrArg join (c.words_inj ((fits _).mp ha) ((fits _).mp hb) hs hcf hw)
    rwa [h, h] at this

/-- The values that pass a test. -/
def only (c : Layout α) (P : α → Prop) [DecidablePred P] (error : String)
    (fits : ∀ a, P a → c.short.Fits a) : Layout α where
  long := c.long.only P error fun a h => ((c.short_fits a).mp (fits a h)).1
  short := c.short.only P error fits
  keys := c.keys
  short_fits a := ⟨fun h => ⟨h, ((c.short_fits a).mp (fits a h)).2⟩, fun h => h.1⟩
  shape := c.shape
  shapes := c.shapes
  shape_mem := c.shape_mem
  title := c.title
  members := c.members
  words := c.words
  words_length := c.words_length
  words_inj ha hb := c.words_inj ((c.short_fits _).mp (fits _ ha)).1 ((c.short_fits _).mp (fits _ hb)).1

/-- The same members, which a blob holds in the long form too. -/
def plain (c : Layout α) : Layout α :=
  { c with short := c.long, keys := fun _ => [], short_fits := by simp }

/-- The EIP-712 type of a struct with these members. -/
def typeString (c : Layout α) (s : Shape) : String :=
  c.title s ++ "(" ++ ",".intercalate (c.members s) ++ ")"

/-! What the long form holds, member by member. -/

@[simp] theorem id_fits (n : String) (x : UInt64) : (id n).long.Fits x ↔ True := Iff.rfl
@[simp] theorem count_fits (n : String) (x : Nat) : (count n).long.Fits x ↔ x < 256 ^ 8 := Iff.rfl
@[simp] theorem amount_fits (n : String) (x : Nat) : (amount n).long.Fits x ↔ x < 256 ^ 32 := Iff.rfl
@[simp] theorem bool_fits (n : String) (b : Bool) : (bool n).long.Fits b ↔ True := Iff.rfl
@[simp] theorem address_fits (n : String) (a : EthAddress) : (address n).long.Fits a ↔ True := Iff.rfl
@[simp] theorem hash_fits (n : String) (h : ByteArray) : (hash n).long.Fits h ↔ h.size = 32 := Iff.rfl
@[simp] theorem key_fits (n : String) (k : PublicKey) : (key n).long.Fits k ↔ k.size < 256 ^ 8 :=
  (Nat.lt_iff_le_pred (by decide)).symm
@[simp] theorem none_fits : none.long.Fits () ↔ True := Iff.rfl
@[simp] theorem choice_fits (n : String) (l : List α) (p t h h') (a : α) :
    (choice n l p t h h').long.Fits a ↔ True := Iff.rfl
@[simp] theorem seq_fits (c : Layout α) (d : Layout β) (p : α × β) :
    (c ⊕ d).long.Fits p ↔ c.long.Fits p.1 ∧ d.long.Fits p.2 := Iff.rfl
@[simp] theorem record_fits (c : Layout β) (s : α → β) (j F h h' f) (a : α) :
    (record c s j F h h' f).long.Fits a ↔ F a := Iff.rfl
@[simp] theorem only_fits (c : Layout α) (P : α → Prop) [DecidablePred P] (e f) (a : α) :
    (c.only P e f).long.Fits a ↔ P a := Iff.rfl
@[simp] theorem plain_fits (c : Layout α) (a : α) : c.plain.long.Fits a ↔ c.long.Fits a := Iff.rfl

end Layout

/-! ## Constructors -/

/-- One constructor of a type whose constructors `tag` numbers. -/
structure Kind {α : Type} (tag : α → Nat) where
  /-- Its number. -/
  number : Nat
  /-- What a wallet calls it. -/
  title : String
  /-- Its fields. -/
  Fields : Type
  /-- How they are written. -/
  layout : Layout Fields
  /-- A value's fields, if this constructor made it. -/
  split : α → Option Fields
  /-- The constructor. -/
  join : Fields → α
  /-- The two go together. -/
  split_join : ∀ f, split (join f) = some f := by intro _; rfl
  /-- The number is the one `tag` gives. -/
  tag_join : ∀ f, tag (join f) = number := by intro _; rfl

/-- A constructor of a type whose values are some of `α`'s. -/
def Kind.lift {α β : Type} {tag : β → Nat} (v : Kind tag) (tag' : α → Nat) (to : β → α) (of : α → Option β)
    (h : ∀ b, of (to b) = some b) (ht : ∀ b, tag' (to b) = tag b) : Kind tag' where
  number := v.number
  title := v.title
  Fields := v.Fields
  layout := v.layout
  split a := (of a).bind v.split
  join f := to (v.join f)
  split_join f := by rw [h]; exact v.split_join f
  tag_join f := (ht _).trans (v.tag_join f)

/-- A type, constructor by constructor. -/
structure Kinds (α : Type) where
  /-- A value's number. -/
  tag : α → Nat
  /-- The constructors. -/
  table : List (Kind tag)
  /-- Their numbers fit a byte. -/
  small : ∀ k ∈ table, k.number < 256 := by decide
  /-- Every value is one of them. -/
  covers : ∀ a, ∃ v f, table.find? (·.number == tag a) = some v ∧ v.split a = some f ∧ v.join f = a := by
    intro a; cases a <;> exact ⟨_, _, rfl, rfl, rfl⟩

/-- None of some numbers is above their largest. -/
private theorem le_foldr_max {n : Nat} : ∀ {ns : List Nat}, n ∈ ns → n ≤ ns.foldr max 0
  | m :: ns, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

namespace Kinds

variable {α β : Type} (c : Kinds α)

/-- The constructor with a number. -/
def find (number : Nat) : Option (Kind c.tag) := c.table.find? (·.number == number)

/-- What `g` makes of a value's constructor and fields. -/
def on (a : α) (z : β) (g : (v : Kind c.tag) → v.Fields → β) : β :=
  match c.find (c.tag a) with
  | some v => match v.split a with
    | some f => g v f
    | none => z
  | none => z

/-- It is the constructor that made the value, and its fields. -/
theorem on_join {v : Kind c.tag} (hv : c.find v.number = some v) (f : v.Fields) (z : β)
    (g : (v : Kind c.tag) → v.Fields → β) : c.on (v.join f) z g = g v f := by
  simp only [on, v.tag_join, hv, v.split_join]

/-- Every value has both. -/
theorem exists_join (a : α) : ∃ v f, c.find v.number = some v ∧ v ∈ c.table ∧ v.join f = a := by
  obtain ⟨v, f, hv, -, rfl⟩ := c.covers a
  exact ⟨v, f, v.tag_join f ▸ hv, List.mem_of_find?_eq_some hv, rfl⟩

/-- The constructor found has the number asked for. -/
theorem find_number {n : Nat} {v : Kind c.tag} (h : c.find n = some v) : v.number = n := by
  simpa using List.find?_some h

/-- The values that the long form holds. -/
def Fits (a : α) : Prop := c.on a False fun v f => v.layout.long.Fits f

/-- Two values of one constructor are made by one entry of the table. -/
theorem find_unique {v w : Kind c.tag} (hv : c.find v.number = some v) (hw : c.find w.number = some w)
    (h : v.number = w.number) : v = w :=
  Option.some.inj (hv.symm.trans (h ▸ hw))

/-- A value's fields; its number is written apart. -/
def encodeFields (a : α) : Stream := c.on a [] fun v f => v.layout.long.encode f

/-- Read the fields of the constructor with this number. -/
def decodeFields (number : Nat) (s : Stream) : Except DecodeError (α × Stream) :=
  match c.find number with
  | some v => do
    let (f, s) ← v.layout.long.decode s
    .ok (v.join f, s)
  | none => .error (.invalidConstructorIndex number)

/-- One of the two byte forms: the number, then the fields. -/
def form (pick : ∀ {β}, Layout β → Codec β) (head : Codec Nat) (h : ∀ n < 256, head.Fits n) :
    Codec α where
  encode a := head.encode (c.tag a) ++ c.on a [] fun v f => (pick v.layout).encode f
  decode s := do
    let (number, s) ← head.decode s
    match c.find number with
    | some v => do
      let (f, s) ← (pick v.layout).decode s
      .ok (v.join f, s)
    | none => .error (.invalidConstructorIndex number)
  Fits a := c.on a False fun v f => (pick v.layout).Fits f
  minLength := head.minLength
  maxLength := head.maxLength + (c.table.map fun v => (pick v.layout).maxLength).foldr max 0
  roundtrip a rest hf := by
    obtain ⟨v, f, hv, hm, rfl⟩ := c.exists_join a
    rw [c.on_join hv] at hf ⊢
    simp [List.append_assoc, v.tag_join, head.roundtrip _ _ (h _ (c.small v hm)), hv,
      (pick v.layout).roundtrip f rest hf, bind, Except.bind]
  fits hd := by
    obtain ⟨n, -, hd⟩ := Codec.read_bind hd
    dsimp only at hd
    split at hd
    · next v hv =>
      obtain ⟨f, hf, hd⟩ := Codec.read_bind hd
      cases hd
      rw [c.on_join (c.find_number hv ▸ hv)]
      exact (pick v.layout).fits hf
    · cases hd
  le_length a := by
    rw [List.length_append]; exact Nat.le_trans (head.le_length _) (Nat.le_add_right _ _)
  length_le a hf := by
    obtain ⟨v, f, hv, hm, rfl⟩ := c.exists_join a
    rw [c.on_join hv] at hf ⊢
    rw [List.length_append, v.tag_join]
    exact Nat.add_le_add (head.length_le _ (h _ (c.small v hm)))
      (Nat.le_trans ((pick v.layout).length_le f hf)
        (le_foldr_max (List.mem_map.mpr ⟨v, hm, rfl⟩)))

/-- The long form. -/
def long : Codec α := c.form Layout.long .nat fun _ h => Nat.lt_trans h (by decide)

/-- The short form. -/
def short : Codec α := c.form Layout.short .byte fun _ h => h

/-- The signing keys among a value's fields. -/
def keys (a : α) : List PublicKey := c.on a [] fun v f => v.layout.keys f

/-- The short form takes the values of the long one with keys of the one
    length. -/
theorem short_fits (a : α) : c.short.Fits a ↔
    c.Fits a ∧ ∀ k ∈ c.keys a, k.size = compressedKeySize ∨ k.size = 0 := by
  obtain ⟨v, f, hv, _, rfl⟩ := c.exists_join a
  show c.on _ _ _ ↔ c.on _ _ _ ∧ ∀ k ∈ c.on _ _ _, _
  rw [c.on_join hv, c.on_join hv, c.on_join hv]
  exact v.layout.short_fits f

/-- A type as a part of a greater one: its number, which the wallet does not
    show, and its fields.  A blob holds it in the long form. -/
def layout : Layout α where
  long := c.long
  short := c.long
  keys _ := []
  short_fits _ := by simp
  shape a := c.on a .one fun v f => .kind v.number (v.layout.shape f)
  shapes := c.table.flatMap fun v => v.layout.shapes.map (.kind v.number)
  shape_mem a := by
    obtain ⟨v, f, hv, hm, rfl⟩ := c.exists_join a
    rw [c.on_join hv]
    exact List.mem_flatMap.mpr ⟨v, hm, List.mem_map.mpr ⟨_, v.layout.shape_mem f, rfl⟩⟩
  title
    | .kind n s => (c.find n).elim "" fun v => v.title ++ v.layout.title s
    | _ => ""
  members
    | .kind n s => (c.find n).elim [] fun v => v.layout.members s
    | _ => []
  words a := c.on a [] fun v f => v.layout.words f
  words_length a := by
    obtain ⟨v, f, hv, _, rfl⟩ := c.exists_join a
    simp only [c.on_join hv, hv, Option.elim, v.layout.words_length]
  words_inj {H a b} ha hb hs hcf h := by
    obtain ⟨v, f, hv, _, rfl⟩ := c.exists_join a
    obtain ⟨w, g, hw, _, rfl⟩ := c.exists_join b
    replace ha : c.on _ _ _ := ha
    replace hb : c.on _ _ _ := hb
    rw [c.on_join hv] at ha hs hcf h
    rw [c.on_join hw] at hb hs hcf h
    obtain ⟨hn, hs⟩ := Shape.kind.inj hs
    obtain rfl := c.find_unique hv hw hn
    exact congrArg v.join (v.layout.words_inj ha hb hs hcf h)

@[simp] theorem layout_fits (a : α) : c.layout.long.Fits a ↔ c.Fits a := Iff.rfl

/-- The fields read back. -/
theorem roundtrip (a : α) (rest : Stream) (h : c.Fits a) :
    c.decodeFields (c.tag a) (c.encodeFields a ++ rest) = .ok (a, rest) := by
  obtain ⟨v, f, hv, _, rfl⟩ := c.exists_join a
  unfold Fits at h
  rw [c.on_join hv] at h
  simp [encodeFields, decodeFields, c.on_join hv, v.tag_join, hv, v.layout.long.roundtrip f rest h, bind,
    Except.bind]

/-- And take no more bytes than their constructor's can. -/
theorem length_le (a : α) (h : c.Fits a) :
    (c.encodeFields a).length ≤ c.on a 0 fun v _ => v.layout.long.maxLength := by
  obtain ⟨v, f, hv, _, rfl⟩ := c.exists_join a
  unfold Fits at h
  unfold encodeFields
  rw [c.on_join hv] at h ⊢
  rw [c.on_join hv]
  exact v.layout.long.length_le f h

end Kinds

end Encoding
end LegalKernel
