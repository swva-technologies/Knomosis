-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Encoding.BlobOpening: reading slots from opened elements.

L1 never sees a blob.  A dispute shows it a run of field elements and a
proof that they are what the blob holds at those places
(`docs/planning/blob_da_design.md` §7.1, Genesis Plan §15B).  This
module says what such a run decides: the results of the slots it covers.

The commitment is abstract.  KZG is not formalised; what is assumed of it
is the hypothesis `PositionBindingOn`, about the openings a theorem names
and no others.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.Encoding.BlobSlots

namespace LegalKernel
namespace Encoding

/-! ## Commitments -/

/-- A commitment to a list of field elements that can be opened at a run
    of neighbouring places. -/
structure VectorCommitment (Com Proof : Type) where
  /-- Commit to the elements. -/
  commit : List Stream → Com
  /-- Check that the committed list holds `values` from place `first` on. -/
  verifyOpen : Com → (first : Nat) → (values : List Stream) → Proof → Bool

/-- One opening, as somebody presents it. -/
structure Opening (Proof : Type) where
  /-- The elements that were committed to. -/
  data : List Stream
  /-- The first place opened. -/
  first : Nat
  /-- What is claimed to stand there. -/
  values : List Stream
  /-- The proof of it. -/
  proof : Proof

/-- **Position binding on the openings in `S`:** each of them that
    verifies shows what was committed.

    It is a statement about a finite list for the reason `CollisionFreeOn`
    is.  A KZG proof of a false value exists as a group element, so the
    statement about every proof is false and a theorem that assumed it
    would say nothing.  Finding such a proof is what is hard, and `S` is
    what somebody found. -/
def PositionBindingOn {Com Proof : Type} (S : List (Opening Proof))
    (VC : VectorCommitment Com Proof) : Prop :=
  ∀ o ∈ S, VC.verifyOpen (VC.commit o.data) o.first o.values o.proof = true →
    o.values = (o.data.drop o.first).take o.values.length

/-! ## Slots of a row of elements -/

/-- The slots that a row of elements makes, four elements to a slot. -/
def slotsOfElements (els : List Stream) : List Stream :=
  (List.range (els.length / elementsPerSlot)).map fun k =>
    slotOfElements ((els.drop (elementsPerSlot * k)).take elementsPerSlot)

/-- Slot `k` of a row of elements. -/
theorem slotsOfElements_getElem? (els : List Stream) (k : Nat) :
    (slotsOfElements els)[k]? =
      if elementsPerSlot * (k + 1) ≤ els.length
      then some (slotOfElements ((els.drop (elementsPerSlot * k)).take elementsPerSlot))
      else none := by
  simp only [slotsOfElements, List.getElem?_map, elementsPerSlot]
  split
  · rw [List.getElem?_range (by omega)]; rfl
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]; rfl

/-- The slots of a run of elements are a run of the slots. -/
theorem slotsOfElements_run (els : List Stream) (s n : Nat)
    (h : elementsPerSlot * (s + n) ≤ els.length) :
    slotsOfElements ((els.drop (elementsPerSlot * s)).take (elementsPerSlot * n)) =
      ((slotsOfElements els).drop s).take n := by
  apply List.ext_getElem?
  intro k
  simp only [slotsOfElements_getElem?, List.getElem?_take, List.getElem?_drop,
    List.length_take, List.length_drop, elementsPerSlot] at h ⊢
  by_cases hk : k < n
  · rw [ite_eq_left (by omega), ite_eq_left hk, ite_eq_left (by omega), List.drop_take, List.take_take,
      List.drop_drop, Nat.min_eq_left (by omega), Nat.mul_add]
  · rw [ite_eq_right (by omega), ite_eq_right hk]

/-! ## What an opening decides -/

/-- `n` slots from slot `s` on, cut out of elements opened from `first`. -/
def openedSlots (first : Nat) (values : List Stream) (s n : Nat) : List Stream :=
  slotsOfElements
    ((values.drop (elementsPerSlot * s - first)).take (elementsPerSlot * n))

/-- The slots that have to be open to decide `k` slots from `s` on, in a
    batch that takes the first `size` slots of its blob: the `k`, the nine
    the last of them may run on for, and none past the end of the batch. -/
def slotsToOpen (size s k : Nat) : Nat := min (k + (maxActionSlots - 1)) (size - s)

/-- **A verified opening decides its slots.**  `data` is the blob behind
    the commitment and `size` the slots its batch takes.  If elements that
    cover `slotsToOpen` slots from `s` on verify, then what each of the `k`
    slots does, read from the opened elements alone, is what it does in the
    blob. -/
@[api] theorem slotsAt_sound {Com Proof α : Type} (VC : VectorCommitment Com Proof)
    (c : SlotCodec α) (data values : List Stream) (proof : Proof) (first size s k : Nat)
    (hbind : PositionBindingOn [⟨data, first, values, proof⟩] VC)
    (hopen : VC.verifyOpen (VC.commit data) first values proof = true)
    (hfirst : first ≤ elementsPerSlot * s)
    (hcover : elementsPerSlot * (s + slotsToOpen size s k) ≤ first + values.length)
    (hsize : elementsPerSlot * size ≤ data.length) (hs : s ≤ size) :
    ∀ i < k, slotResult c (openedSlots first values s (slotsToOpen size s k)) i =
      slotResult c ((slotsOfElements data).take size) (s + i) := by
  intro i hi
  have hvalues := hbind _ (List.mem_singleton.mpr rfl) hopen
  dsimp only at hvalues
  have hn : s + slotsToOpen size s k ≤ size := by unfold slotsToOpen; omega
  have hrun : openedSlots first values s (slotsToOpen size s k) =
      ((slotsOfElements data).drop s).take (slotsToOpen size s k) := by
    rw [← slotsOfElements_run data s _
      (Nat.le_trans (Nat.mul_le_mul_left _ hn) hsize), openedSlots, hvalues,
      List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left
        (by rw [Nat.mul_add] at hcover; omega),
      Nat.add_sub_cancel' hfirst]
  have hshift : slotResult c ((slotsOfElements data).take size) (s + i) =
      slotResult c (((slotsOfElements data).take size).drop s) i := by
    simp only [slotResult, List.drop_drop]
  rw [hshift, hrun]
  apply slot_result_local
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take, List.getElem?_drop, slotsToOpen, maxActionSlots]
  by_cases hj : j < 10
  · by_cases hin : s + i + j < size
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right hj, ite_eq_right hj]

end Encoding
end LegalKernel
