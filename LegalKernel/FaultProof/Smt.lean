-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.Smt: the path-compressed Merkle tree behind the
state root and the actions root (Genesis Plan §15; remediation plan
RX.8).

A tree is a function of its entry list: `smtRoot H d entries` splits the
entries on key bit `d - 1`, then `d - 2`, and so on, and combines the two
halves with `joinHash`.  A half with no entry hashes to `emptyHash` and a
half with one entry hashes to that entry's leaf, whatever its depth, so a
path costs hashes only down to the level where its key leaves every other
key: about `log2 N` levels rather than 256.

**The kind is in the hash.**  Every leaf and node hash is 31 bytes of `H`
followed by a kind byte, `01` for a leaf and `02` for a node, and the
empty hash is 32 zero bytes.  No leaf equals a node or the empty hash by
construction, so nothing here assumes anything about tag bytes or about
the hash of a distinguished pre-image, and a verifier can see from a
sibling alone whether that sibling floats up the tree.

Everything is generic in the hash `H`, whose only required property is a
32-byte output.  Collision resistance enters as `CollisionFreeOn S
(cutHash H)` on the finite list `S` a statement hashes, for the 31-byte
hash the tree stores.

This module is non-TCB.
-/

import LegalKernel.Bridge.Eip712
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Bridge

/-! ## Keys and their bits -/

/-- The tree's depth: one level per key bit. -/
def smtDepth : Nat := 256

/-- Bit `i` of a key, most significant bit of each byte first, and
    `false` past the end of the key. -/
def keyBit (k : ByteArray) (i : Nat) : Bool :=
  if h : i / 8 < k.size then
    decide (((k[i / 8]'h).toNat >>> (7 - i % 8)) % 2 = 1)
  else
    false

/-- An entry list: a 32-byte key and the value it holds. -/
abbrev SmtEntries := List (ByteArray × ByteArray)

/-- Bit `8 * j + (7 - m)` of a key is bit `m` of its byte `j`. -/
private theorem keyBit_byte (k : ByteArray) (i j m : Nat)
    (hj : j < k.size) (h_div : i / 8 = j) (h_mod : 7 - i % 8 = m) :
    keyBit k i = (k[j]'hj).toNat.testBit m := by
  subst h_div
  subst h_mod
  simp [keyBit, Nat.testBit, hj]

/-- Two 32-byte keys with the same bits are equal. -/
theorem byteArray_eq_of_keyBits_eq {k₁ k₂ : ByteArray}
    (h₁ : k₁.size = 32) (h₂ : k₂.size = 32)
    (h : ∀ i, i < smtDepth → keyBit k₁ i = keyBit k₂ i) : k₁ = k₂ := by
  refine ByteArray.ext_getElem (by omega) (fun j hj₁ hj₂ => ?_)
  refine UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq (fun n => ?_))
  by_cases hn : n < 8
  · have h_bit := h (8 * j + (7 - n)) (by unfold smtDepth; omega)
    rwa [keyBit_byte k₁ _ j n hj₁ (by omega) (by omega),
      keyBit_byte k₂ _ j n hj₂ (by omega) (by omega)] at h_bit
  · have h_pow : (2 : Nat) ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) h_pow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) h_pow)]

/-- The entries whose key has bit `d` clear: the left half. -/
def lowHalf {α : Type} (d : Nat) (l : List (ByteArray × α)) : List (ByteArray × α) :=
  l.filter (fun e => ! keyBit e.1 d)

/-- The entries whose key has bit `d` set: the right half. -/
def highHalf {α : Type} (d : Nat) (l : List (ByteArray × α)) : List (ByteArray × α) :=
  l.filter (fun e => keyBit e.1 d)

/-- Membership in the left half. -/
theorem mem_lowHalf {α : Type} {d : Nat} {l : List (ByteArray × α)} {p : ByteArray × α} :
    p ∈ lowHalf d l ↔ p ∈ l ∧ keyBit p.1 d = false := by
  simp [lowHalf]

/-- Membership in the right half. -/
theorem mem_highHalf {α : Type} {d : Nat} {l : List (ByteArray × α)} {p : ByteArray × α} :
    p ∈ highHalf d l ↔ p ∈ l ∧ keyBit p.1 d = true := by
  simp [highHalf]

/-- The left half of nothing. -/
@[simp, api] theorem lowHalf_nil {α : Type} (d : Nat) :
    lowHalf d ([] : List (ByteArray × α)) = [] := rfl

/-- The right half of nothing. -/
@[simp, api] theorem highHalf_nil {α : Type} (d : Nat) :
    highHalf d ([] : List (ByteArray × α)) = [] := rfl

/-- Every list is a permutation of its two halves. -/
theorem perm_halves {α : Type} (d : Nat) (l : List (ByteArray × α)) :
    (lowHalf d l ++ highHalf d l).Perm l :=
  List.Perm.trans List.perm_append_comm
    (List.filter_append_perm (fun p : ByteArray × α => keyBit p.1 d) l)

/-- A list with two empty halves is empty. -/
theorem eq_nil_of_halves_nil {α : Type} {d : Nat} {l : List (ByteArray × α)}
    (h_l : lowHalf d l = []) (h_h : highHalf d l = []) : l = [] := by
  have h := perm_halves d l
  rw [h_l, h_h] at h
  exact h.symm.eq_nil

/-- Keyed items any two of which differ in some key bit below `d`: the
    invariant of a depth-`d` bucket, since each split uses up one bit. -/
def BitsDistinctBelow {α : Type} (d : Nat) (l : List (ByteArray × α)) : Prop :=
  l.Pairwise (fun a b => ∃ i, i < d ∧ keyBit a.1 i ≠ keyBit b.1 i)

/-- Two items separated below `d + 1` that agree on bit `d` are separated
    below `d`. -/
private theorem separated_descend {a b : ByteArray} {d : Nat}
    (h : ∃ i, i < d + 1 ∧ keyBit a i ≠ keyBit b i) (h_bit : keyBit a d = keyBit b d) :
    ∃ i, i < d ∧ keyBit a i ≠ keyBit b i := by
  obtain ⟨i, h_lt, h_ne⟩ := h
  rcases Nat.lt_succ_iff_lt_or_eq.mp h_lt with h_i | rfl
  · exact ⟨i, h_i, h_ne⟩
  · exact absurd h_bit h_ne

/-- The left half is distinguishable below its own level. -/
theorem BitsDistinctBelow.low {α : Type} {d : Nat} {l : List (ByteArray × α)}
    (h : BitsDistinctBelow (d + 1) l) : BitsDistinctBelow d (lowHalf d l) :=
  List.Pairwise.imp_of_mem
    (fun ha hb hab => separated_descend hab
      ((mem_lowHalf.mp ha).2.trans (mem_lowHalf.mp hb).2.symm))
    (List.Pairwise.sublist List.filter_sublist h)

/-- The right half is distinguishable below its own level. -/
theorem BitsDistinctBelow.high {α : Type} {d : Nat} {l : List (ByteArray × α)}
    (h : BitsDistinctBelow (d + 1) l) : BitsDistinctBelow d (highHalf d l) :=
  List.Pairwise.imp_of_mem
    (fun ha hb hab => separated_descend hab
      ((mem_highHalf.mp ha).2.trans (mem_highHalf.mp hb).2.symm))
    (List.Pairwise.sublist List.filter_sublist h)

/-- A depth-0 bucket holds at most one item: every key bit is used up. -/
theorem length_le_one_of_bitsDistinctBelow_zero {α : Type} {l : List (ByteArray × α)}
    (h : BitsDistinctBelow 0 l) : l.length ≤ 1 := by
  match l with
  | []          => simp
  | [_]         => simp
  | _ :: b :: _ =>
    obtain ⟨i, h_lt, _⟩ := (List.pairwise_cons.mp h).1 b (by simp)
    omega

/-- Distinct 32-byte keys are distinguishable at full depth. -/
theorem bitsDistinctBelow_of_keys_pairwise_ne {α : Type} {l : List (ByteArray × α)}
    (h_size : ∀ p ∈ l, p.1.size = 32)
    (h_ne : l.Pairwise (fun a b => a.1 ≠ b.1)) : BitsDistinctBelow smtDepth l :=
  List.Pairwise.imp_of_mem
    (fun ha hb hab => Classical.byContradiction fun h_c =>
      hab (byteArray_eq_of_keyBits_eq (h_size _ ha) (h_size _ hb) fun i hi =>
        Classical.byContradiction fun h_bit => h_c ⟨i, hi, h_bit⟩)) h_ne

/-- Distinguishable items are duplicate-free. -/
theorem nodup_of_bitsDistinct {α : Type} {d : Nat} {l : List (ByteArray × α)}
    (h : BitsDistinctBelow d l) : l.Nodup :=
  h.imp (fun {a b} ⟨_, _, h_ne⟩ h_eq => h_ne (by rw [h_eq]))

/-- Two distinguishable items with one key are one item. -/
theorem eq_of_mem_of_key_eq {α : Type} {d : Nat} {l : List (ByteArray × α)}
    (h : BitsDistinctBelow d l) {p q : ByteArray × α} (hp : p ∈ l) (hq : q ∈ l)
    (h_key : p.1 = q.1) : p = q := by
  refine Classical.byContradiction fun h_ne => ?_
  have h_sym : ∀ {a b : ByteArray × α},
      (∃ i, i < d ∧ keyBit a.1 i ≠ keyBit b.1 i) → ∃ i, i < d ∧ keyBit b.1 i ≠ keyBit a.1 i :=
    fun ⟨i, hi, hn⟩ => ⟨i, hi, hn.symm⟩
  obtain ⟨i, _, hn⟩ := List.Pairwise.forall_of_forall_of_flip
    (R := fun a b => a ≠ b → ∃ i, i < d ∧ keyBit a.1 i ≠ keyBit b.1 i)
    (fun _ _ h_c => absurd rfl h_c)
    (List.Pairwise.imp
      (S := fun a b : ByteArray × α => a ≠ b → ∃ i, i < d ∧ keyBit a.1 i ≠ keyBit b.1 i)
      (fun hab _ => hab) h)
    (List.Pairwise.imp
      (S := fun a b : ByteArray × α => b ≠ a → ∃ i, i < d ∧ keyBit b.1 i ≠ keyBit a.1 i)
      (fun hab _ => h_sym hab) h) hp hq h_ne
  exact hn (by rw [h_key])

/-! ## The hashes -/

/-- Byte-array append is injective at a known left size. -/
theorem byteArray_append_inj_left
    (a b c d : ByteArray) (h : a ++ b = c ++ d) (hs : a.size = c.size) :
    a = c ∧ b = d := by
  have h_list : a.data.toList ++ b.data.toList = c.data.toList ++ d.data.toList := by
    have : (a ++ b).data.toList = (c ++ d).data.toList := by rw [h]
    simpa using this
  obtain ⟨h_a, h_b⟩ := List.append_inj h_list (by simpa using hs)
  exact ⟨ByteArray.ext (Array.toList_inj.mp h_a), ByteArray.ext (Array.toList_inj.mp h_b)⟩

/-- The hash of a subtree with no entry, at every depth. -/
def emptyHash : ByteArray := ByteArray.mk (Array.replicate 32 0)

/-- The first 31 bytes of `H`: the part of a digest the tree stores. -/
def cutHash (H : ByteArray → ByteArray) (x : ByteArray) : ByteArray := (H x).extract 0 31

/-- 31 bytes of `H` and a kind byte. -/
def taggedHash (H : ByteArray → ByteArray) (kind : UInt8) (x : ByteArray) : ByteArray :=
  cutHash H x ++ ByteArray.mk #[kind]

/-- A leaf's hash, from its key and the digest of its value. -/
def leafHash (H : ByteArray → ByteArray) (key valueHash : ByteArray) : ByteArray :=
  taggedHash H 1 (key ++ valueHash)

/-- A branching node's hash, from its two children. -/
def nodeHash (H : ByteArray → ByteArray) (l r : ByteArray) : ByteArray :=
  taggedHash H 2 (l ++ r)

/-- The hash floats up past an empty sibling: it is not a node's. -/
def floats (h : ByteArray) : Bool := h.data[31]? != some 2

/-- **How two children combine.**  Next to an empty sibling a leaf (or an
    empty subtree) passes up unchanged; anything else is hashed as a
    node.  A node next to an empty sibling is hashed, so its level stays
    part of the commitment. -/
def joinHash (H : ByteArray → ByteArray) (l r : ByteArray) : ByteArray :=
  if l = emptyHash ∧ floats r = true then r
  else if r = emptyHash ∧ floats l = true then l
  else nodeHash H l r

/-- A hash with 32-byte outputs. -/
def Hash32 (H : ByteArray → ByteArray) : Prop := ∀ x, (H x).size = 32

section Hashes

variable {H : ByteArray → ByteArray}

/-- The empty hash is 32 bytes. -/
theorem emptyHash_size : emptyHash.size = 32 := rfl

/-- The cut hash is 31 bytes. -/
theorem cutHash_size (hH : Hash32 H) (x : ByteArray) : (cutHash H x).size = 31 := by
  simp [cutHash, ByteArray.size_extract, hH x]

/-- A tagged hash is 32 bytes. -/
theorem taggedHash_size (hH : Hash32 H) (kind : UInt8) (x : ByteArray) :
    (taggedHash H kind x).size = 32 := by
  rw [taggedHash, ByteArray.size_append, cutHash_size hH]; rfl

/-- The last byte of a tagged hash is its kind. -/
theorem taggedHash_kind (hH : Hash32 H) (kind : UInt8) (x : ByteArray) :
    (taggedHash H kind x).data[31]? = some kind := by
  have h := cutHash_size hH x
  rw [taggedHash, ByteArray.data_append, Array.getElem?_append_right (by
    show (cutHash H x).size ≤ 31; omega)]
  show (#[kind] : Array UInt8)[31 - (cutHash H x).size]? = _
  rw [h]; rfl

/-- A leaf's hash is 32 bytes. -/
theorem leafHash_size (hH : Hash32 H) (k v : ByteArray) : (leafHash H k v).size = 32 :=
  taggedHash_size hH _ _

/-- A leaf floats. -/
theorem floats_leafHash (hH : Hash32 H) (k v : ByteArray) : floats (leafHash H k v) = true := by
  simp [floats, leafHash, taggedHash_kind hH]

/-- A node does not float. -/
theorem floats_nodeHash (hH : Hash32 H) (l r : ByteArray) : floats (nodeHash H l r) = false := by
  simp [floats, nodeHash, taggedHash_kind hH]

/-- The empty hash floats. -/
theorem floats_emptyHash : floats emptyHash = true := by decide

/-- A leaf is not the empty hash. -/
theorem leafHash_ne_emptyHash (hH : Hash32 H) (k v : ByteArray) : leafHash H k v ≠ emptyHash := by
  intro h
  have h_kind := taggedHash_kind hH 1 (k ++ v)
  rw [show taggedHash H 1 (k ++ v) = emptyHash from h] at h_kind
  exact absurd h_kind (by decide)

/-- Equal tagged hashes of one kind have equal cut hashes. -/
theorem cutHash_eq_of_taggedHash_eq (hH : Hash32 H) {k : UInt8} {x y : ByteArray}
    (h : taggedHash H k x = taggedHash H k y) : cutHash H x = cutHash H y :=
  (byteArray_append_inj_left _ _ _ _ h (by rw [cutHash_size hH, cutHash_size hH])).1

/-- A leaf determines its key and its value digest. -/
theorem leafHash_inj (hH : Hash32 H) {k₁ v₁ k₂ v₂ : ByteArray} {S : List ByteArray}
    (h_cf : CollisionFreeOn S (cutHash H)) (h₁ : k₁ ++ v₁ ∈ S) (h₂ : k₂ ++ v₂ ∈ S)
    (h_size : k₁.size = k₂.size) (h : leafHash H k₁ v₁ = leafHash H k₂ v₂) :
    k₁ = k₂ ∧ v₁ = v₂ :=
  byteArray_append_inj_left _ _ _ _
    (h_cf.apply h₁ h₂ (cutHash_eq_of_taggedHash_eq hH h)) h_size

/-- A node determines its two children. -/
theorem nodeHash_inj (hH : Hash32 H) {l₁ r₁ l₂ r₂ : ByteArray} {S : List ByteArray}
    (h_cf : CollisionFreeOn S (cutHash H)) (h₁ : l₁ ++ r₁ ∈ S) (h₂ : l₂ ++ r₂ ∈ S)
    (h_size : l₁.size = l₂.size) (h : nodeHash H l₁ r₁ = nodeHash H l₂ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ :=
  byteArray_append_inj_left _ _ _ _
    (h_cf.apply h₁ h₂ (cutHash_eq_of_taggedHash_eq hH h)) h_size

/-- A digest determines its pre-image wherever the cut hash does. -/
theorem hash_inj_of_cutHash {x y : ByteArray} {S : List ByteArray}
    (h_cf : CollisionFreeOn S (cutHash H)) (hx : x ∈ S) (hy : y ∈ S) (h : H x = H y) : x = y :=
  h_cf.apply hx hy (by rw [cutHash, cutHash, h])

/-- Where the cut hash does not collide, the whole hash does not. -/
theorem collisionFreeOn_of_cutHash {S : List ByteArray}
    (h_cf : CollisionFreeOn S (cutHash H)) : CollisionFreeOn S H :=
  fun _ hx _ hy h => hash_inj_of_cutHash h_cf hx hy h

/-- Two children combine to 32 bytes. -/
theorem joinHash_size (hH : Hash32 H) {l r : ByteArray} (hl : l.size = 32) (hr : r.size = 32) :
    (joinHash H l r).size = 32 := by
  unfold joinHash
  split
  · exact hr
  · split
    · exact hl
    · exact taggedHash_size hH _ _

/-- An empty left child passes a floating right child up. -/
theorem joinHash_empty_left {r : ByteArray} (h : floats r = true) :
    joinHash H emptyHash r = r := by
  simp [joinHash, h]

/-- An empty right child passes a floating left child up. -/
theorem joinHash_empty_right {l : ByteArray} (h : floats l = true) :
    joinHash H l emptyHash = l := by
  unfold joinHash
  split
  · next h' => exact h'.1.symm
  · simp [h]

/-- **A join floats only by passing a child up.**  If the combination
    floats, one child is empty and the other is the result; if it does
    not, it is the node over both. -/
theorem joinHash_cases (hH : Hash32 H) (l r : ByteArray) :
    (floats (joinHash H l r) = true ∧
      ((l = emptyHash ∧ joinHash H l r = r) ∨ (r = emptyHash ∧ joinHash H l r = l))) ∨
    (floats (joinHash H l r) = false ∧ joinHash H l r = nodeHash H l r) := by
  unfold joinHash
  split
  · next h => exact Or.inl ⟨h.2, Or.inl ⟨h.1, rfl⟩⟩
  · split
    · next h => exact Or.inl ⟨h.2, Or.inr ⟨h.1, rfl⟩⟩
    · exact Or.inr ⟨floats_nodeHash hH l r, rfl⟩

end Hashes

/-! ## The root -/

/-- **The root of an entry list**, below depth `d`.

    Splits on key bit `d - 1` first and combines the halves with
    `joinHash`.  The one-entry case is the split's own result, taken
    without descending (`smtRoot_succ`). -/
def smtRoot (H : ByteArray → ByteArray) : Nat → SmtEntries → ByteArray
  | _,     []           => emptyHash
  | _,     [e]          => leafHash H e.1 (H e.2)
  | 0,     _ :: _ :: _  => emptyHash
  | d + 1, e :: f :: es =>
    joinHash H (smtRoot H d (lowHalf d (e :: f :: es))) (smtRoot H d (highHalf d (e :: f :: es)))

section Root

variable {H : ByteArray → ByteArray}

/-- The root of no entries. -/
@[simp, api] theorem smtRoot_nil (d : Nat) : smtRoot H d [] = emptyHash := by
  cases d <;> rfl

/-- The root of one entry is its leaf, at every depth. -/
@[simp, api] theorem smtRoot_singleton (d : Nat) (e : ByteArray × ByteArray) :
    smtRoot H d [e] = leafHash H e.1 (H e.2) := by
  cases d <;> rfl

/-- **The root splits at every depth, for every entry list.** -/
theorem smtRoot_succ (hH : Hash32 H) (d : Nat) (entries : SmtEntries) :
    smtRoot H (d + 1) entries =
      joinHash H (smtRoot H d (lowHalf d entries)) (smtRoot H d (highHalf d entries)) := by
  match entries with
  | []          => simp [joinHash_empty_left floats_emptyHash]
  | [e]         =>
    cases hb : keyBit e.1 d
    · simp [lowHalf, highHalf, hb, joinHash_empty_right (floats_leafHash hH _ _)]
    · simp [lowHalf, highHalf, hb, joinHash_empty_left (floats_leafHash hH _ _)]
  | _ :: _ :: _ => rfl

/-- The root is 32 bytes. -/
theorem smtRoot_size (hH : Hash32 H) :
    ∀ (d : Nat) (entries : SmtEntries), (smtRoot H d entries).size = 32
  | 0,     []          => emptyHash_size
  | 0,     [_]         => leafHash_size hH _ _
  | 0,     _ :: _ :: _ => emptyHash_size
  | d + 1, entries     => by
    rw [smtRoot_succ hH]
    exact joinHash_size hH (smtRoot_size hH d _) (smtRoot_size hH d _)

/-- **What a root that floats says about its entries**: there are none,
    or there is one and the root is its leaf. -/
theorem smtRoot_floats (hH : Hash32 H) :
    ∀ (d : Nat) (entries : SmtEntries), BitsDistinctBelow d entries →
      floats (smtRoot H d entries) = true → entries.length ≤ 1
  | 0,     entries, h_wf, _ => length_le_one_of_bitsDistinctBelow_zero h_wf
  | d + 1, entries, h_wf, h => by
    rw [smtRoot_succ hH] at h
    have h_len : (lowHalf d entries).length + (highHalf d entries).length = entries.length := by
      rw [← List.length_append]; exact (perm_halves d entries).length_eq
    -- The root of a half is empty only when the half is.
    have h_nil : ∀ l : SmtEntries, BitsDistinctBelow d l → smtRoot H d l = emptyHash → l = [] := by
      intro l hl h_e
      have h_one := smtRoot_floats hH d l hl (h_e ▸ floats_emptyHash)
      match l, h_one with
      | [],  _ => rfl
      | [e], _ => exact absurd (smtRoot_singleton d e ▸ h_e) (leafHash_ne_emptyHash hH _ _)
    rcases joinHash_cases hH (smtRoot H d (lowHalf d entries))
        (smtRoot H d (highHalf d entries)) with ⟨_, h_c⟩ | ⟨h_f, _⟩
    · rcases h_c with ⟨h_e, h_j⟩ | ⟨h_e, h_j⟩
      · have h_low := h_nil _ h_wf.low h_e
        have := smtRoot_floats hH d _ h_wf.high (h_j ▸ h)
        rw [h_low] at h_len; simp at h_len; omega
      · have h_high := h_nil _ h_wf.high h_e
        have := smtRoot_floats hH d _ h_wf.low (h_j ▸ h)
        rw [h_high] at h_len; simp at h_len; omega
    · rw [h_f] at h; cases h

/-- A list of at most one entry has a root that floats. -/
theorem floats_smtRoot_of_length_le_one (hH : Hash32 H) (d : Nat) {entries : SmtEntries}
    (h : entries.length ≤ 1) : floats (smtRoot H d entries) = true := by
  match entries, h with
  | [],  _ => rw [smtRoot_nil]; exact floats_emptyHash
  | [_], _ => rw [smtRoot_singleton]; exact floats_leafHash hH _ _

/-- A root that does not float is the node over the two halves' roots. -/
theorem smtRoot_succ_of_not_floats (hH : Hash32 H) {d : Nat} {entries : SmtEntries}
    (h : floats (smtRoot H (d + 1) entries) = false) :
    smtRoot H (d + 1) entries =
      nodeHash H (smtRoot H d (lowHalf d entries)) (smtRoot H d (highHalf d entries)) := by
  rw [smtRoot_succ hH] at h ⊢
  rcases joinHash_cases hH (smtRoot H d (lowHalf d entries))
      (smtRoot H d (highHalf d entries)) with ⟨h_t, _⟩ | ⟨_, h_eq⟩
  · rw [h] at h_t; cases h_t
  · exact h_eq

/-- Only the empty list has the empty root. -/
theorem smtRoot_eq_emptyHash_iff (hH : Hash32 H) {d : Nat} {entries : SmtEntries}
    (h_wf : BitsDistinctBelow d entries) : smtRoot H d entries = emptyHash ↔ entries = [] := by
  constructor
  · intro h
    have h_one := smtRoot_floats hH d entries h_wf (h ▸ floats_emptyHash)
    match entries, h_one with
    | [],  _ => rfl
    | [e], _ => exact absurd (smtRoot_singleton d e ▸ h) (leafHash_ne_emptyHash hH _ _)
  · rintro rfl; exact smtRoot_nil d

/-- **The root is order-independent**, given the distinctness the depth-0
    case needs. -/
@[headline "B-3" "The root is order-independent"]
theorem smtRoot_perm (hH : Hash32 H) :
    ∀ (d : Nat) (e e' : SmtEntries), e.Perm e' → BitsDistinctBelow d e →
      smtRoot H d e = smtRoot H d e'
  | 0, e, e', hp, hwf => by
    match e, length_le_one_of_bitsDistinctBelow_zero hwf with
    | [],  _ => rw [hp.symm.eq_nil]
    | [_], _ => rw [List.perm_singleton.mp hp.symm]
  | d + 1, e, e', hp, hwf => by
    rw [smtRoot_succ hH, smtRoot_succ hH, smtRoot_perm hH d (lowHalf d e) (lowHalf d e') (hp.filter _) hwf.low,
      smtRoot_perm hH d (highHalf d e) (highHalf d e') (hp.filter _) hwf.high]

end Root

/-! ## Permutations from membership -/

/-- Duplicate-free lists with the same members are permutations.

    Lean core has the pieces (`List.perm_cons_erase`,
    `List.mem_erase_of_ne`, `List.Nodup.erase`) but not this assembly,
    and no `List.Subperm` to route through — so it is proved here. -/
theorem perm_of_nodup_of_mem_iff {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ a, a ∈ l₁ ↔ a ∈ l₂) →
      l₁.Perm l₂
  | [],     l₂, _,  _,  h => by
    cases l₂ with
    | nil        => exact List.Perm.refl _
    | cons b _   => exact absurd ((h b).mpr List.mem_cons_self) (by simp)
  | a :: t, l₂, h₁, h₂, h => by
    have ha   : a ∈ l₂  := (h a).mp List.mem_cons_self
    have h_at : a ∉ t   := (List.nodup_cons.mp h₁).1
    have h_t  : t.Nodup := (List.nodup_cons.mp h₁).2
    -- `a` occurs once in `l₂`, so it is absent from `l₂.erase a`.
    have h_ae : a ∉ l₂.erase a :=
      (List.nodup_cons.mp (((List.perm_cons_erase ha).nodup_iff).mp h₂)).1
    refine List.Perm.trans (List.Perm.cons a ?_) (List.perm_cons_erase ha).symm
    refine perm_of_nodup_of_mem_iff t (l₂.erase a) h_t (h₂.erase a) (fun x => ?_)
    constructor
    · intro hx
      have hne : x ≠ a := fun heq => h_at (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr ((h x).mp (List.mem_cons_of_mem _ hx))
    · intro hx
      have hne : x ≠ a := fun heq => h_ae (heq ▸ hx)
      rcases List.mem_cons.mp ((h x).mpr (List.mem_of_mem_erase hx)) with rfl | hxt
      · exact absurd rfl hne
      · exact hxt

end FaultProof
end LegalKernel
