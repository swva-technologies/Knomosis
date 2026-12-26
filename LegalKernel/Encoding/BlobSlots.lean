-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Encoding.BlobSlots: rows of fixed-size slots in a blob.

A blob is a row of 1,024 slots of 124 bytes
(`docs/planning/blob_da_design.md` §3, Genesis Plan §15B).  The first
byte of a slot says how many slots its action takes; every other slot of
an action starts with 0.  A reader accepts an action only if the slots it
claims are exactly the ones the writer produces for it, so padding,
missing continuations, a wrong count and a second spelling of the same
action are all refused by one comparison.

The results a dispute needs:

  * `slot_result_local`: what a slot does depends on it and the nine
    slots after it;
  * `blobDecode_blobEncode`: a blob gives back the actions written to it;
  * `blobEncode_injective`: two different lists of actions never make the
    same blob.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.Encoding.CBOR
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace Encoding

/-! ## Sizes -/

/-- Bytes of an action that one slot carries, after its first byte. -/
def slotContentBytes : Nat := 123

/-- The most slots one action takes. -/
def maxActionSlots : Nat := 10

/-- Slots in a blob: 4,096 elements, four to a slot. -/
def slotsPerBlob : Nat := 1024

/-- Usable bytes of a field element: the top one stays zero, which keeps
    the element below the BLS12-381 scalar modulus. -/
def elementContentBytes : Nat := 31

/-- Field elements in a slot. -/
abbrev elementsPerSlot : Nat := 4

/-! ## Slots as field elements -/

/-- Write a slot's 124 bytes as four 32-byte elements. -/
def slotToElements (slot : Stream) : List Stream :=
  (List.range elementsPerSlot).map fun k =>
    0 :: (slot.drop (elementContentBytes * k)).take elementContentBytes

/-- Read a slot from its elements.  An element that is not 32 bytes with a
    zero top byte makes the whole slot the empty string, which starts
    nothing and continues nothing. -/
def slotOfElements (els : List Stream) : Stream :=
  if els.all fun e => e.length == elementContentBytes + 1 && e.head? == some 0
  then els.flatMap (·.drop 1) else []

/-- A slot survives its trip through field elements. -/
@[api] theorem slotOfElements_slotToElements (slot : Stream)
    (h : slot.length = slotContentBytes + 1) :
    slotOfElements (slotToElements slot) = slot := by
  have hlen : slot.length = 124 := h
  have hall : (slotToElements slot).all
      (fun e => e.length == elementContentBytes + 1 && e.head? == some 0) = true := by
    simp [slotToElements, elementsPerSlot, elementContentBytes, List.range_succ, hlen]
  rw [slotOfElements, ite_eq_left hall]
  have e0 := List.take_append_drop 31 slot
  have e1 := List.take_append_drop 31 (slot.drop 31)
  have e2 := List.take_append_drop 31 (slot.drop 62)
  have e3 : (slot.drop 93).take 31 = slot.drop 93 :=
    List.take_of_length_le (by simp [hlen])
  simp only [List.drop_drop] at e1 e2
  simp only [slotToElements, elementsPerSlot, elementContentBytes, List.range_succ,
    List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.drop_succ_cons, List.drop_zero, Nat.mul_zero, List.append_assoc, Nat.reduceMul,
    e3, e2, e1, e0]

/-! ## Writing an action -/

/-- How many slots `bs` takes. -/
def slotCount (bs : Stream) : Nat := (bs.length + (slotContentBytes - 1)) / slotContentBytes

/-- The slots that continue an action: a zero, then the next 123 bytes,
    zeros filling the last one. -/
def continuationSlots : Nat → Stream → List Stream
  | 0,     _  => []
  | n + 1, bs =>
    (0 :: (bs.take slotContentBytes ++
      List.replicate (slotContentBytes - bs.length) 0)) ::
        continuationSlots n (bs.drop slotContentBytes)

/-- A slot that holds nothing. -/
def emptySlot : Stream := List.replicate (slotContentBytes + 1) 0

/-- The slots of one action: the first names how many there are. -/
def toSlots (bs : Stream) : List Stream :=
  (UInt8.ofNat (slotCount bs) :: (bs.take slotContentBytes ++
    List.replicate (slotContentBytes - bs.length) 0)) ::
      continuationSlots (slotCount bs - 1) (bs.drop slotContentBytes)

/-- Continuation slots number as asked. -/
theorem continuationSlots_length (n : Nat) (bs : Stream) :
    (continuationSlots n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [continuationSlots, ih]

/-- Every slot written is 124 bytes. -/
theorem continuationSlots_slot_length (n : Nat) (bs : Stream) :
    ∀ slot ∈ continuationSlots n bs, slot.length = slotContentBytes + 1 := by
  induction n generalizing bs with
  | zero => intro s h; cases h
  | succ n ih =>
    intro s h
    rcases List.mem_cons.mp h with rfl | h
    · simp [slotContentBytes]; omega
    · exact ih _ s h

/-- A continuation slot begins with 0. -/
theorem continuationSlots_zero (n : Nat) (bs : Stream) :
    ∀ slot ∈ continuationSlots n bs, ∃ content, slot = 0 :: content := by
  induction n generalizing bs with
  | zero => intro _ h; cases h
  | succ n ih =>
    intro slot h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, rfl⟩
    · exact ih _ slot h

/-- Every slot of an action is 124 bytes. -/
@[api] theorem toSlots_slot_length (bs : Stream) :
    ∀ slot ∈ toSlots bs, slot.length = slotContentBytes + 1 := by
  intro s h
  rcases List.mem_cons.mp h with rfl | h
  · simp [slotContentBytes]; omega
  · exact continuationSlots_slot_length _ _ s h

/-- A non-empty action takes `slotCount` slots. -/
theorem toSlots_length (bs : Stream) (hne : bs ≠ []) :
    (toSlots bs).length = slotCount bs := by
  have : 0 < bs.length := List.length_pos_iff.mpr hne
  simp only [toSlots, List.length_cons, continuationSlots_length, slotCount, slotContentBytes]
  omega

/-- The content of the continuation slots is the action's bytes and then
    zeros. -/
theorem continuationSlots_content (n : Nat) (bs : Stream)
    (h : bs.length ≤ slotContentBytes * n) :
    (continuationSlots n bs).flatMap (·.drop 1) =
      bs ++ List.replicate (slotContentBytes * n - bs.length) 0 := by
  induction n generalizing bs with
  | zero =>
    have : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rfl
  | succ n ih =>
    simp only [continuationSlots, List.flatMap_cons, List.drop_succ_cons, List.drop_zero]
    rw [ih (bs.drop slotContentBytes) (by simp only [List.length_drop]; rw [Nat.mul_succ] at h; omega)]
    simp only [List.length_drop]
    by_cases hle : bs.length ≤ slotContentBytes
    · rw [List.take_of_length_le hle, List.drop_of_length_le hle, List.nil_append,
        List.append_assoc, List.replicate_append_replicate]
      exact congrArg (fun k => bs ++ List.replicate k (0 : UInt8))
        (by rw [Nat.mul_succ]; omega)
    · have hz : slotContentBytes - bs.length = 0 := by omega
      rw [hz, List.replicate_zero, List.append_nil, ← List.append_assoc, List.take_append_drop]
      exact congrArg (fun k => bs ++ List.replicate k (0 : UInt8))
        (by rw [Nat.mul_succ]; omega)

/-- The content of an action's slots is its bytes and then zeros. -/
theorem toSlots_content (bs : Stream) (hne : bs ≠ []) :
    (toSlots bs).flatMap (·.drop 1) =
      bs ++ List.replicate (slotContentBytes * slotCount bs - bs.length) 0 := by
  have hpos : 0 < bs.length := List.length_pos_iff.mpr hne
  have hn : slotCount bs - 1 + 1 = slotCount bs := by
    simp only [slotCount, slotContentBytes]; omega
  have hlen : bs.length ≤ slotContentBytes * slotCount bs := by
    simp only [slotCount, slotContentBytes]; omega
  have := continuationSlots_content (slotCount bs - 1 + 1) bs (by rw [hn]; exact hlen)
  rw [hn] at this
  rw [← this, ← hn]
  rfl

/-! ## Reading a slot -/

/-- How an action is written and read.  The reader sees the bytes of every
    slot the action claims, padding included. -/
structure SlotCodec (α : Type) where
  /-- The action's bytes. -/
  encode : α → Stream
  /-- Read an action from the front of its padded bytes. -/
  decode : Stream → Option α

/-- What the first slot of `slots` does: an action, or nothing.  Only the
    first `maxActionSlots` slots are looked at.  The action counts only if
    the slots it claims are exactly the ones it would be written to. -/
def headResult {α : Type} (c : SlotCodec α) (slots : List Stream) : Option α :=
  let window := slots.take maxActionSlots
  match (window.head?.bind List.head?).map UInt8.toNat with
  | none         => none
  | some 0       => none
  | some (n + 1) =>
    let claimed := window.take (n + 1)
    match c.decode (claimed.flatMap (·.drop 1)) with
    | none   => none
    | some a => if toSlots (c.encode a) = claimed then some a else none

/-- A slot whose first byte is 0 starts nothing. -/
theorem headResult_zero {α : Type} (c : SlotCodec α) (content : Stream) (rest : List Stream)
    (n : Nat) : headResult c (((0 :: content) :: rest).take n) = none := by
  cases n <;> rfl

/-- The slots of a posting from its slot `s` to the end of the blob that
    slot is in.  A posting fills its blobs one after the other, and an action
    does not run on into the next. -/
def blobRest (slots : List Stream) (s : Nat) : List Stream :=
  (slots.drop s).take (slotsPerBlob - s % slotsPerBlob)

/-- What slot `s` does. -/
def slotResult {α : Type} (c : SlotCodec α) (slots : List Stream) (s : Nat) : Option α :=
  headResult c (slots.drop s)

/-- The result of every slot, in order: one for each, whatever its bytes
    are. -/
def slotResults {α : Type} (c : SlotCodec α) : List Stream → List (Option α)
  | []            => []
  | slot :: rest  => headResult c (slot :: rest) :: slotResults c rest

/-- The actions of a row of slots. -/
def blobDecode {α : Type} (c : SlotCodec α) (slots : List Stream) : List α :=
  (slotResults c slots).filterMap id

/-- Actions one after the other, then empty slots up to the size of the
    batch. -/
def blobEncode {α : Type} (c : SlotCodec α) (as : List α) (empty : Nat) : List Stream :=
  as.flatMap (fun a => toSlots (c.encode a)) ++
    List.replicate empty emptySlot

/-- **A slot's result is local.**  Two rows that agree on a slot and the
    nine after it agree on what it does, whatever else they hold. -/
@[api] theorem slot_result_local {α : Type} (c : SlotCodec α)
    (slots₁ slots₂ : List Stream) (s : Nat)
    (h : (slots₁.drop s).take maxActionSlots = (slots₂.drop s).take maxActionSlots) :
    slotResult c slots₁ s = slotResult c slots₂ s := by
  simp only [slotResult, headResult, h]

/-- Every slot has a result. -/
@[api] theorem slotResults_length {α : Type} (c : SlotCodec α) (slots : List Stream) :
    (slotResults c slots).length = slots.length := by
  induction slots with
  | nil => rfl
  | cons _ _ ih => simp [slotResults, ih]

/-- Entry `s` of the results is what slot `s` does. -/
@[api] theorem slotResults_getElem? {α : Type} (c : SlotCodec α) (slots : List Stream)
    (s : Nat) (h : s < slots.length) :
    (slotResults c slots)[s]? = some (slotResult c slots s) := by
  induction slots generalizing s with
  | nil => cases h
  | cons slot rest ih =>
    cases s with
    | zero => rfl
    | succ s => exact ih s (Nat.lt_of_succ_lt_succ h)

/-! ## Round trip -/

/-- `a` can be written: it is read back from its padded bytes, and it fits
    the slots an action may take. -/
def SlotCodec.Writes {α : Type} (c : SlotCodec α) (a : α) : Prop :=
  c.encode a ≠ [] ∧ (c.encode a).length ≤ slotContentBytes * maxActionSlots ∧
  ∀ k, c.decode (c.encode a ++ List.replicate k 0) = some a

/-- The first slot of a written action gives the action. -/
theorem headResult_toSlots {α : Type} (c : SlotCodec α) (a : α) (h : c.Writes a)
    (rest : List Stream) :
    headResult c (toSlots (c.encode a) ++ rest) = some a := by
  obtain ⟨hne, hfit, hdec⟩ := h
  have hpos : 0 < (c.encode a).length := List.length_pos_iff.mpr hne
  have hcount : 1 ≤ slotCount (c.encode a) ∧ slotCount (c.encode a) ≤ 10 := by
    simp only [slotCount, slotContentBytes, maxActionSlots] at hfit ⊢; omega
  have hlen := toSlots_length (c.encode a) hne
  have hwindow : ((toSlots (c.encode a) ++ rest).take maxActionSlots).take
      (slotCount (c.encode a)) = toSlots (c.encode a) := by
    rw [List.take_take, Nat.min_eq_left (by simpa [maxActionSlots] using hcount.2),
      ← hlen, List.take_left']
    rfl
  have hhead : (((toSlots (c.encode a) ++ rest).take maxActionSlots).head?.bind
      List.head?).map UInt8.toNat = some (slotCount (c.encode a)) := by
    show some (UInt8.ofNat (slotCount (c.encode a))).toNat = _
    rw [UInt8.toNat_ofNat']
    congr 1; omega
  unfold headResult
  simp only [hhead]
  obtain ⟨n, hn⟩ : ∃ n, slotCount (c.encode a) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hcount.1).symm⟩
  rw [hn] at hwindow ⊢
  simp only [hwindow, toSlots_content _ hne, hdec, ite_true]

/-- Continuation slots add nothing. -/
theorem blobDecode_continuationSlots {α : Type} (c : SlotCodec α) (n : Nat) (bs : Stream)
    (rest : List Stream) :
    blobDecode c (continuationSlots n bs ++ rest) = blobDecode c rest := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => exact ih _

/-- A written action, then whatever follows it. -/
theorem blobDecode_toSlots {α : Type} (c : SlotCodec α) (a : α) (h : c.Writes a)
    (rest : List Stream) :
    blobDecode c (toSlots (c.encode a) ++ rest) = a :: blobDecode c rest := by
  have hhead := headResult_toSlots c a h rest
  simp only [toSlots, List.cons_append] at hhead ⊢
  simp only [blobDecode, slotResults, hhead, List.filterMap_cons, id]
  exact congrArg (a :: ·) (blobDecode_continuationSlots c _ _ rest)

/-- Empty slots hold no action. -/
theorem blobDecode_empty {α : Type} (c : SlotCodec α) (empty : Nat) :
    blobDecode c (List.replicate empty emptySlot) = [] := by
  induction empty with
  | zero => rfl
  | succ n ih => exact ih

/-- **A blob gives back what was written to it.** -/
@[api] theorem blobDecode_blobEncode {α : Type} (c : SlotCodec α) (as : List α) (empty : Nat)
    (h : ∀ a ∈ as, c.Writes a) :
    blobDecode c (blobEncode c as empty) = as := by
  induction as with
  | nil => exact blobDecode_empty c empty
  | cons a as ih =>
    simp only [blobEncode, List.flatMap_cons, List.append_assoc]
    rw [blobDecode_toSlots c a (h a (List.mem_cons_self ..))]
    exact congrArg (a :: ·) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Two lists of actions never make the same blob.** -/
@[api] theorem blobEncode_injective {α : Type} (c : SlotCodec α) (as₁ as₂ : List α)
    (empty₁ empty₂ : Nat) (h₁ : ∀ a ∈ as₁, c.Writes a) (h₂ : ∀ a ∈ as₂, c.Writes a)
    (h : blobEncode c as₁ empty₁ = blobEncode c as₂ empty₂) : as₁ = as₂ := by
  rw [← blobDecode_blobEncode c as₁ empty₁ h₁, h, blobDecode_blobEncode c as₂ empty₂ h₂]

/-- **An action is read only where it was written.**  Whatever a row holds,
    a slot that yields `a` is followed by exactly the slots `a` is written
    to, so an action has one spelling. -/
@[api] theorem headResult_eq_some {α : Type} (c : SlotCodec α) (slots : List Stream) (a : α)
    (h : headResult c slots = some a) :
    ∃ rest, slots = toSlots (c.encode a) ++ rest := by
  unfold headResult at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i heq
        cases h
        rw [heq, List.take_take]
        exact ⟨_, (List.take_append_drop _ slots).symm⟩
      · cases h

end Encoding
end LegalKernel
