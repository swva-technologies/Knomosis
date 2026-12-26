-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.SmtWalk: one merged walk that opens many cells of
the compressed tree against one root (Genesis Plan §15; remediation plan
RX.8).

The walk descends with the whole opened set and splits it as the tree
splits its entries.  Where both halves hold an opened cell it recurses
into both; where only one does, it reads the other half's root from the
wire.  Those reads are the GAPS, and they come in the order the recursion
finishes: the opened half's gaps first, then this level's.

  * `multiWalk_append` (completeness): the honest gaps walk to the root.
  * `multiWalk_sound` (soundness): a strict walk that reaches a root
    opened every cell to what the root's tree holds, and consumed exactly
    the honest gaps.  So the same gaps walk any state that differs only
    at the opened cells to its own root.

**Lone leaves.**  A lone leaf beside an empty subtree floats up without
its position being hashed.  If the opened half is empty, a gap that is a
leaf could be the leaf of an opened cell claimed absent.  The strict walk
refuses it, and an honest prover opens that neighbour as well: a WITNESS,
its key and its value's digest (`gapWitnesses`).  Walking a post-state
needs no refusal, since the strict walk of the pre-state already fixed
every gap.

This module is non-TCB.
-/

import LegalKernel.FaultProof.SmtInjective
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Bridge

variable {H : ByteArray → ByteArray}

/-! ## Opened cells -/

/-- An opened cell: its key, and its value's digest or `none` where the
    tree holds no entry. -/
abbrev OpenedCell := ByteArray × Option ByteArray

/-- The hash an opened cell contributes to its bucket. -/
def openedHash (H : ByteArray → ByteArray) (o : OpenedCell) : ByteArray :=
  match o.2 with
  | none    => emptyHash
  | some vh => leafHash H o.1 vh

/-- The cell opens to what the entries hold at its key. -/
def Opens (H : ByteArray → ByteArray) (entries : SmtEntries) (o : OpenedCell) : Prop :=
  match o.2 with
  | none    => ∀ v, (o.1, v) ∉ entries
  | some vh => ∃ v, (o.1, v) ∈ entries ∧ H v = vh

/-- Keys of the two lists that agree on every bit below `d` are equal:
    what a depth-`d` bucket keeps of "all keys are 32 bytes". -/
def SeparatedBelow {α β : Type} (d : Nat) (l : List (ByteArray × α)) (l' : List (ByteArray × β)) :
    Prop :=
  ∀ p ∈ l, ∀ q ∈ l', (∀ i, i < d → keyBit p.1 i = keyBit q.1 i) → p.1 = q.1

/-- 32-byte keys are separated at full depth. -/
theorem separatedBelow_of_size {α β : Type} {l : List (ByteArray × α)} {l' : List (ByteArray × β)}
    (h : ∀ p ∈ l, p.1.size = 32) (h' : ∀ q ∈ l', q.1.size = 32) :
    SeparatedBelow smtDepth l l' :=
  fun p hp q hq => byteArray_eq_of_keyBits_eq (h p hp) (h' q hq)

/-- Separation descends into the left halves. -/
theorem SeparatedBelow.low {α β : Type} {d : Nat} {l : List (ByteArray × α)}
    {l' : List (ByteArray × β)} (h : SeparatedBelow (d + 1) l l') :
    SeparatedBelow d (lowHalf d l) (lowHalf d l') := by
  intro p hp q hq h_bits
  refine h p (mem_lowHalf.mp hp).1 q (mem_lowHalf.mp hq).1 (fun i hi => ?_)
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h_i | rfl
  · exact h_bits i h_i
  · rw [(mem_lowHalf.mp hp).2, (mem_lowHalf.mp hq).2]

/-- Separation descends into the right halves. -/
theorem SeparatedBelow.high {α β : Type} {d : Nat} {l : List (ByteArray × α)}
    {l' : List (ByteArray × β)} (h : SeparatedBelow (d + 1) l l') :
    SeparatedBelow d (highHalf d l) (highHalf d l') := by
  intro p hp q hq h_bits
  refine h p (mem_highHalf.mp hp).1 q (mem_highHalf.mp hq).1 (fun i hi => ?_)
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h_i | rfl
  · exact h_bits i h_i
  · rw [(mem_highHalf.mp hp).2, (mem_highHalf.mp hq).2]

/-- A cell of the left half opens in the entries exactly when it opens in
    their left half. -/
theorem opens_low_iff {d : Nat} {entries : SmtEntries} {o : OpenedCell}
    (h : keyBit o.1 d = false) : Opens H (lowHalf d entries) o ↔ Opens H entries o := by
  unfold Opens
  split <;> simp [mem_lowHalf, h]

/-- A cell of the right half opens in the entries exactly when it opens
    in their right half. -/
theorem opens_high_iff {d : Nat} {entries : SmtEntries} {o : OpenedCell}
    (h : keyBit o.1 d = true) : Opens H (highHalf d entries) o ↔ Opens H entries o := by
  unfold Opens
  split <;> simp [mem_highHalf, h]

/-- Both halves distinguishable below `d` make the list distinguishable
    below `d + 1`. -/
theorem bitsDistinctBelow_of_halves {α : Type} {d : Nat} {l : List (ByteArray × α)}
    (h_l : BitsDistinctBelow d (lowHalf d l)) (h_h : BitsDistinctBelow d (highHalf d l)) :
    BitsDistinctBelow (d + 1) l := by
  have widen : ∀ {a b : ByteArray × α}, (∃ i, i < d ∧ keyBit a.1 i ≠ keyBit b.1 i) →
      ∃ i, i < d + 1 ∧ keyBit a.1 i ≠ keyBit b.1 i :=
    fun ⟨i, hi, hn⟩ => ⟨i, Nat.lt_succ_of_lt hi, hn⟩
  refine ((perm_halves d l).pairwise_iff (fun ⟨i, hi, hn⟩ => ⟨i, hi, hn.symm⟩)).mp ?_
  refine List.pairwise_append.mpr ⟨h_l.imp widen, h_h.imp widen, fun a ha b hb => ?_⟩
  exact ⟨d, Nat.lt_succ_self d, by rw [(mem_lowHalf.mp ha).2, (mem_highHalf.mp hb).2]; simp⟩

/-- An item sits in one half or the other. -/
theorem mem_halves {α : Type} (d : Nat) {l : List (ByteArray × α)} {p : ByteArray × α}
    (h : p ∈ l) : p ∈ lowHalf d l ∨ p ∈ highHalf d l := by
  cases hb : keyBit p.1 d
  · exact Or.inl (mem_lowHalf.mpr ⟨h, hb⟩)
  · exact Or.inr (mem_highHalf.mpr ⟨h, hb⟩)

/-! ## The walk -/

/-- A lone leaf beside an empty subtree: the gap a strict walk refuses. -/
def loneLeafGap (gap opened : ByteArray) : Bool :=
  opened == emptyHash && floats gap && gap != emptyHash

/-- **The merged walk.**  Returns the subtree's root and the siblings it
    did not consume, or `none` on a refusal: nothing opened, two opened
    cells with one key, a wire that runs out, or, when `strict`, a lone
    leaf beside an empty opened half. -/
def multiWalk (H : ByteArray → ByteArray) (strict : Bool) :
    Nat → List OpenedCell → List ByteArray → Option (ByteArray × List ByteArray)
  | _,     [],          _    => none
  | 0,     [o],         sibs => some (openedHash H o, sibs)
  | 0,     _ :: _ :: _, _    => none
  | d + 1, o :: os,     sibs =>
    if (lowHalf d (o :: os)).isEmpty then
      match multiWalk H strict d (highHalf d (o :: os)) sibs with
      | some (r, s :: rest) =>
        if strict && loneLeafGap s r then none else some (joinHash H s r, rest)
      | _ => none
    else if (highHalf d (o :: os)).isEmpty then
      match multiWalk H strict d (lowHalf d (o :: os)) sibs with
      | some (l, s :: rest) =>
        if strict && loneLeafGap s l then none else some (joinHash H l s, rest)
      | _ => none
    else
      match multiWalk H strict d (lowHalf d (o :: os)) sibs with
      | some (l, rest) =>
        match multiWalk H strict d (highHalf d (o :: os)) rest with
        | some (r, rest') => some (joinHash H l r, rest')
        | none            => none
      | none => none

/-- **The honest gaps**, in the order the walk consumes them. -/
def multiSiblings {α : Type} (H : ByteArray → ByteArray) :
    Nat → SmtEntries → List (ByteArray × α) → List ByteArray
  | _,     _,       []      => []
  | 0,     _,       _ :: _  => []
  | d + 1, entries, o :: os =>
    if (lowHalf d (o :: os)).isEmpty then
      multiSiblings H d (highHalf d entries) (highHalf d (o :: os))
        ++ [smtRoot H d (lowHalf d entries)]
    else if (highHalf d (o :: os)).isEmpty then
      multiSiblings H d (lowHalf d entries) (lowHalf d (o :: os))
        ++ [smtRoot H d (highHalf d entries)]
    else
      multiSiblings H d (lowHalf d entries) (lowHalf d (o :: os))
        ++ multiSiblings H d (highHalf d entries) (highHalf d (o :: os))

/-- **The number of gaps**, from the opened keys alone: a verifier knows
    the wire's shape before it reads the wire. -/
def gapCount {α : Type} : Nat → List (ByteArray × α) → Nat
  | _,     []      => 0
  | 0,     _ :: _  => 0
  | d + 1, o :: os =>
    if (lowHalf d (o :: os)).isEmpty then gapCount d (highHalf d (o :: os)) + 1
    else if (highHalf d (o :: os)).isEmpty then gapCount d (lowHalf d (o :: os)) + 1
    else gapCount d (lowHalf d (o :: os)) + gapCount d (highHalf d (o :: os))

/-- No gap leaves a lone leaf beside an empty opened half: the condition
    under which the strict walk accepts the honest gaps. -/
def Guarded {α : Type} : Nat → SmtEntries → List (ByteArray × α) → Prop
  | _,     _,       []      => True
  | 0,     _,       _ :: _  => True
  | d + 1, entries, o :: os =>
    if (lowHalf d (o :: os)).isEmpty then
      Guarded d (highHalf d entries) (highHalf d (o :: os)) ∧
        (highHalf d entries = [] → (lowHalf d entries).length ≠ 1)
    else if (highHalf d (o :: os)).isEmpty then
      Guarded d (lowHalf d entries) (lowHalf d (o :: os)) ∧
        (lowHalf d entries = [] → (highHalf d entries).length ≠ 1)
    else
      Guarded d (lowHalf d entries) (lowHalf d (o :: os)) ∧
        Guarded d (highHalf d entries) (highHalf d (o :: os))

/-- **The three shapes of a level**: only the right half is opened, only
    the left half is, or both are.  Every proof below splits on these. -/
theorem level_cases {α : Type} (d : Nat) {opened : List (ByteArray × α)} (h : opened ≠ []) :
    (lowHalf d opened = [] ∧ highHalf d opened ≠ []) ∨
    (lowHalf d opened ≠ [] ∧ highHalf d opened = []) ∨
    (lowHalf d opened ≠ [] ∧ highHalf d opened ≠ []) := by
  by_cases h_l : lowHalf d opened = []
  · exact Or.inl ⟨h_l, fun h_h => h (eq_nil_of_halves_nil h_l h_h)⟩
  · by_cases h_h : highHalf d opened = []
    · exact Or.inr (Or.inl ⟨h_l, h_h⟩)
    · exact Or.inr (Or.inr ⟨h_l, h_h⟩)

section Unfold

variable {α : Type} {strict : Bool} {d : Nat} {opened : List OpenedCell} {sibs : List ByteArray}

/-- The walk where only the right half is opened. -/
theorem multiWalk_gapLow (h_l : lowHalf d opened = []) (h_h : highHalf d opened ≠ []) :
    multiWalk H strict (d + 1) opened sibs =
      match multiWalk H strict d (highHalf d opened) sibs with
      | some (r, s :: rest) =>
        if strict && loneLeafGap s r then none else some (joinHash H s r, rest)
      | _ => none := by
  match opened, h_l, h_h with
  | [],     _,   h_h => exact absurd rfl h_h
  | _ :: _, h_l, _   => rw [multiWalk, ite_eq_left (by rw [h_l]; rfl)]

/-- The walk where only the left half is opened. -/
theorem multiWalk_gapHigh (h_l : lowHalf d opened ≠ []) (h_h : highHalf d opened = []) :
    multiWalk H strict (d + 1) opened sibs =
      match multiWalk H strict d (lowHalf d opened) sibs with
      | some (l, s :: rest) =>
        if strict && loneLeafGap s l then none else some (joinHash H l s, rest)
      | _ => none := by
  match opened, h_l, h_h with
  | [],     h_l, _   => exact absurd rfl h_l
  | _ :: _, h_l, h_h => rw [multiWalk, ite_eq_right (by simpa using h_l), ite_eq_left (by rw [h_h]; rfl)]

/-- The walk where both halves are opened. -/
theorem multiWalk_merge (h_l : lowHalf d opened ≠ []) (h_h : highHalf d opened ≠ []) :
    multiWalk H strict (d + 1) opened sibs =
      match multiWalk H strict d (lowHalf d opened) sibs with
      | some (l, rest) =>
        match multiWalk H strict d (highHalf d opened) rest with
        | some (r, rest') => some (joinHash H l r, rest')
        | none            => none
      | none => none := by
  match opened, h_l, h_h with
  | [],     h_l, _   => exact absurd rfl h_l
  | _ :: _, h_l, h_h => rw [multiWalk, ite_eq_right (by simpa using h_l), ite_eq_right (by simpa using h_h)]

variable {entries : SmtEntries} {keyed : List (ByteArray × α)}

/-- The gaps where only the right half is opened. -/
theorem multiSiblings_gapLow (h_l : lowHalf d keyed = []) (h_h : highHalf d keyed ≠ []) :
    multiSiblings H (d + 1) entries keyed =
      multiSiblings H d (highHalf d entries) (highHalf d keyed)
        ++ [smtRoot H d (lowHalf d entries)] := by
  match keyed, h_l, h_h with
  | [],     _,   h_h => exact absurd rfl h_h
  | _ :: _, h_l, _   => rw [multiSiblings, ite_eq_left (by rw [h_l]; rfl)]

/-- The gaps where only the left half is opened. -/
theorem multiSiblings_gapHigh (h_l : lowHalf d keyed ≠ []) (h_h : highHalf d keyed = []) :
    multiSiblings H (d + 1) entries keyed =
      multiSiblings H d (lowHalf d entries) (lowHalf d keyed)
        ++ [smtRoot H d (highHalf d entries)] := by
  match keyed, h_l, h_h with
  | [],     h_l, _   => exact absurd rfl h_l
  | _ :: _, h_l, h_h =>
    rw [multiSiblings, ite_eq_right (by simpa using h_l), ite_eq_left (by rw [h_h]; rfl)]

/-- The gaps where both halves are opened. -/
theorem multiSiblings_merge (h_l : lowHalf d keyed ≠ []) (h_h : highHalf d keyed ≠ []) :
    multiSiblings H (d + 1) entries keyed =
      multiSiblings H d (lowHalf d entries) (lowHalf d keyed)
        ++ multiSiblings H d (highHalf d entries) (highHalf d keyed) := by
  match keyed, h_l, h_h with
  | [],     h_l, _   => exact absurd rfl h_l
  | _ :: _, h_l, h_h =>
    rw [multiSiblings, ite_eq_right (by simpa using h_l), ite_eq_right (by simpa using h_h)]

/-- The gap count where only the right half is opened. -/
theorem gapCount_gapLow (h_l : lowHalf d keyed = []) (h_h : highHalf d keyed ≠ []) :
    gapCount (d + 1) keyed = gapCount d (highHalf d keyed) + 1 := by
  match keyed, h_l, h_h with
  | [],     _,   h_h => exact absurd rfl h_h
  | _ :: _, h_l, _   => rw [gapCount, ite_eq_left (by rw [h_l]; rfl)]

/-- The gap count where only the left half is opened. -/
theorem gapCount_gapHigh (h_l : lowHalf d keyed ≠ []) (h_h : highHalf d keyed = []) :
    gapCount (d + 1) keyed = gapCount d (lowHalf d keyed) + 1 := by
  match keyed, h_l, h_h with
  | [],     h_l, _   => exact absurd rfl h_l
  | _ :: _, h_l, h_h => rw [gapCount, ite_eq_right (by simpa using h_l), ite_eq_left (by rw [h_h]; rfl)]

/-- The gap count where both halves are opened. -/
theorem gapCount_merge (h_l : lowHalf d keyed ≠ []) (h_h : highHalf d keyed ≠ []) :
    gapCount (d + 1) keyed = gapCount d (lowHalf d keyed) + gapCount d (highHalf d keyed) := by
  match keyed, h_l, h_h with
  | [],     h_l, _   => exact absurd rfl h_l
  | _ :: _, h_l, h_h => rw [gapCount, ite_eq_right (by simpa using h_l), ite_eq_right (by simpa using h_h)]

/-- The guard where only the right half is opened. -/
theorem guarded_gapLow (h_l : lowHalf d keyed = []) (h_h : highHalf d keyed ≠ []) :
    Guarded (d + 1) entries keyed ↔
      Guarded d (highHalf d entries) (highHalf d keyed) ∧
        (highHalf d entries = [] → (lowHalf d entries).length ≠ 1) := by
  match keyed, h_l, h_h with
  | [],     _,   h_h => exact absurd rfl h_h
  | _ :: _, h_l, _   => rw [Guarded, ite_eq_left (by rw [h_l]; rfl)]

/-- The guard where only the left half is opened. -/
theorem guarded_gapHigh (h_l : lowHalf d keyed ≠ []) (h_h : highHalf d keyed = []) :
    Guarded (d + 1) entries keyed ↔
      Guarded d (lowHalf d entries) (lowHalf d keyed) ∧
        (lowHalf d entries = [] → (highHalf d entries).length ≠ 1) := by
  match keyed, h_l, h_h with
  | [],     h_l, _   => exact absurd rfl h_l
  | _ :: _, h_l, h_h => rw [Guarded, ite_eq_right (by simpa using h_l), ite_eq_left (by rw [h_h]; rfl)]

/-- The guard where both halves are opened. -/
theorem guarded_merge (h_l : lowHalf d keyed ≠ []) (h_h : highHalf d keyed ≠ []) :
    Guarded (d + 1) entries keyed ↔
      Guarded d (lowHalf d entries) (lowHalf d keyed) ∧
        Guarded d (highHalf d entries) (highHalf d keyed) := by
  match keyed, h_l, h_h with
  | [],     h_l, _   => exact absurd rfl h_l
  | _ :: _, h_l, h_h => rw [Guarded, ite_eq_right (by simpa using h_l), ite_eq_right (by simpa using h_h)]

end Unfold

/-! ## Completeness -/

/-- An honest gap beside an honest opened half is not a lone leaf when
    the guard says so. -/
private theorem loneLeafGap_smtRoot (hH : Hash32 H) {d : Nat} {gap beside : SmtEntries}
    (h_gap : BitsDistinctBelow d gap) (h_beside : BitsDistinctBelow d beside)
    (h : beside = [] → gap.length ≠ 1) :
    loneLeafGap (smtRoot H d gap) (smtRoot H d beside) = false := by
  refine Bool.eq_false_iff.mpr fun h_c => ?_
  simp only [loneLeafGap, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h_c
  obtain ⟨⟨h_e, h_f⟩, h_ne⟩ := h_c
  have h_one := smtRoot_floats hH d gap h_gap h_f
  have h_len := h ((smtRoot_eq_emptyHash_iff hH h_beside).mp h_e)
  match gap, h_one, h_len with
  | [],  _, _     => exact h_ne (smtRoot_nil d)
  | [_], _, h_len => exact h_len rfl

/-- **The merged walk reproduces the root, consuming exactly its own
    gaps**, whatever follows them on the wire. -/
theorem multiWalk_append (hH : Hash32 H) (strict : Bool) :
    ∀ (d : Nat) (entries : SmtEntries) (opened : List OpenedCell) (tail : List ByteArray),
      opened ≠ [] → (∀ o ∈ opened, Opens H entries o) →
      BitsDistinctBelow d opened → BitsDistinctBelow d entries →
      SeparatedBelow d opened entries → (strict = true → Guarded d entries opened) →
      multiWalk H strict d opened (multiSiblings H d entries opened ++ tail)
        = some (smtRoot H d entries, tail) := by
  intro d
  induction d with
  | zero =>
    intro entries opened tail h_ne h_open h_do h_de h_sep _
    match opened, h_ne, length_le_one_of_bitsDistinctBelow_zero h_do with
    | [o], _, _ =>
      show some (openedHash H o, tail) = _
      have h_o := h_open o (by simp)
      have h_key : ∀ e ∈ entries, o.1 = e.1 :=
        fun e he => h_sep o (by simp) e he (fun i hi => absurd hi (Nat.not_lt_zero i))
      match entries, length_le_one_of_bitsDistinctBelow_zero h_de with
      | [],  _ =>
        obtain ⟨k, v⟩ := o
        cases v with
        | none    => rfl
        | some vh => obtain ⟨v, h_v, _⟩ := h_o; cases h_v
      | [e], _ =>
        have h_k := h_key e (by simp)
        obtain ⟨k, v⟩ := o
        cases v with
        | none    => exact absurd (by rw [h_k]; simp) (h_o e.2)
        | some vh =>
          obtain ⟨v, h_v, h_h⟩ := h_o
          rw [List.mem_singleton] at h_v
          subst h_v; subst h_h; rfl
  | succ k ih =>
    intro entries opened tail h_ne h_open h_do h_de h_sep h_g
    have o_l : ∀ o ∈ lowHalf k opened, Opens H (lowHalf k entries) o := fun o ho =>
      (opens_low_iff (mem_lowHalf.mp ho).2).mpr (h_open o (mem_lowHalf.mp ho).1)
    have o_h : ∀ o ∈ highHalf k opened, Opens H (highHalf k entries) o := fun o ho =>
      (opens_high_iff (mem_highHalf.mp ho).2).mpr (h_open o (mem_highHalf.mp ho).1)
    rcases level_cases k h_ne with ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩
    · rw [multiWalk_gapLow h_l h_h, multiSiblings_gapLow h_l h_h, List.append_assoc,
        List.singleton_append,
        ih _ _ _ h_h o_h h_do.high h_de.high h_sep.high
          (fun hs => ((guarded_gapLow h_l h_h).mp (h_g hs)).1), smtRoot_succ hH]
      cases strict with
      | false => rfl
      | true  =>
        simp [loneLeafGap_smtRoot hH h_de.low h_de.high
          ((guarded_gapLow h_l h_h).mp (h_g rfl)).2]
    · rw [multiWalk_gapHigh h_l h_h, multiSiblings_gapHigh h_l h_h, List.append_assoc,
        List.singleton_append,
        ih _ _ _ h_l o_l h_do.low h_de.low h_sep.low
          (fun hs => ((guarded_gapHigh h_l h_h).mp (h_g hs)).1), smtRoot_succ hH]
      cases strict with
      | false => rfl
      | true  =>
        simp [loneLeafGap_smtRoot hH h_de.high h_de.low
          ((guarded_gapHigh h_l h_h).mp (h_g rfl)).2]
    · rw [multiWalk_merge h_l h_h, multiSiblings_merge h_l h_h, List.append_assoc,
        ih _ _ _ h_l o_l h_do.low h_de.low h_sep.low
          (fun hs => ((guarded_merge h_l h_h).mp (h_g hs)).1), smtRoot_succ hH]
      simp only []
      rw [ih _ _ _ h_h o_h h_do.high h_de.high h_sep.high
          (fun hs => ((guarded_merge h_l h_h).mp (h_g hs)).2)]

/-- There is one gap per count. -/
theorem multiSiblings_length {α : Type} :
    ∀ (d : Nat) (entries : SmtEntries) (keyed : List (ByteArray × α)),
      (multiSiblings H d entries keyed).length = gapCount d keyed := by
  intro d
  induction d with
  | zero => intro entries keyed; cases keyed <;> rfl
  | succ k ih =>
    intro entries keyed
    by_cases h_ne : keyed = []
    · subst h_ne; rfl
    · rcases level_cases k h_ne with ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩
      · simp [multiSiblings_gapLow h_l h_h, gapCount_gapLow h_l h_h, ih]
      · simp [multiSiblings_gapHigh h_l h_h, gapCount_gapHigh h_l h_h, ih]
      · simp [multiSiblings_merge h_l h_h, gapCount_merge h_l h_h, ih]

/-! ## Soundness -/

/-- The pre-images of the opened leaves. -/
def leafPreimages (opened : List OpenedCell) : List ByteArray :=
  opened.filterMap (fun o => o.2.map (fun vh => o.1 ++ vh))

/-- The child pairs a walk combines. -/
def walkPairs (H : ByteArray → ByteArray) (strict : Bool) :
    Nat → List OpenedCell → List ByteArray → List ByteArray
  | _,     [],      _    => []
  | 0,     _ :: _,  _    => []
  | d + 1, o :: os, sibs =>
    if (lowHalf d (o :: os)).isEmpty then
      match multiWalk H strict d (highHalf d (o :: os)) sibs with
      | some (r, s :: _) => (s ++ r) :: walkPairs H strict d (highHalf d (o :: os)) sibs
      | _                => []
    else if (highHalf d (o :: os)).isEmpty then
      match multiWalk H strict d (lowHalf d (o :: os)) sibs with
      | some (l, s :: _) => (l ++ s) :: walkPairs H strict d (lowHalf d (o :: os)) sibs
      | _                => []
    else
      match multiWalk H strict d (lowHalf d (o :: os)) sibs with
      | some (l, rest) =>
        match multiWalk H strict d (highHalf d (o :: os)) rest with
        | some (r, _) =>
          (l ++ r) :: (walkPairs H strict d (lowHalf d (o :: os)) sibs ++
            walkPairs H strict d (highHalf d (o :: os)) rest)
        | none => []
      | none => []

/-- **The pre-images a walk hashes**: its opened leaves and its pairs. -/
def walkPreimages (H : ByteArray → ByteArray) (strict : Bool) (d : Nat)
    (opened : List OpenedCell) (sibs : List ByteArray) : List ByteArray :=
  leafPreimages opened ++ walkPairs H strict d opened sibs

/-- A present opened cell's leaf pre-image is in the list. -/
theorem mem_leafPreimages {opened : List OpenedCell} {k vh : ByteArray}
    (h : (k, some vh) ∈ opened) : k ++ vh ∈ leafPreimages opened :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- A sub-list's leaf pre-images are the list's. -/
theorem leafPreimages_subset {l l' : List OpenedCell} (h : ∀ o ∈ l, o ∈ l') :
    ∀ x ∈ leafPreimages l, x ∈ leafPreimages l' := by
  intro x hx
  obtain ⟨o, ho, hx⟩ := List.mem_filterMap.mp hx
  exact List.mem_filterMap.mpr ⟨o, h o ho, hx⟩

/-- **One level of a successful walk**, in the three shapes: the
    sub-walks it ran, what it combined, and the pairs it hashed. -/
theorem multiWalk_succ_cases {strict : Bool} {d : Nat} {opened : List OpenedCell}
    {sibs rest : List ByteArray} {r : ByteArray}
    (h : multiWalk H strict (d + 1) opened sibs = some (r, rest)) :
    (∃ s r', lowHalf d opened = [] ∧ highHalf d opened ≠ [] ∧
      multiWalk H strict d (highHalf d opened) sibs = some (r', s :: rest) ∧
      (strict = true → loneLeafGap s r' = false) ∧ r = joinHash H s r' ∧
      walkPairs H strict (d + 1) opened sibs =
        (s ++ r') :: walkPairs H strict d (highHalf d opened) sibs) ∨
    (∃ s l', lowHalf d opened ≠ [] ∧ highHalf d opened = [] ∧
      multiWalk H strict d (lowHalf d opened) sibs = some (l', s :: rest) ∧
      (strict = true → loneLeafGap s l' = false) ∧ r = joinHash H l' s ∧
      walkPairs H strict (d + 1) opened sibs =
        (l' ++ s) :: walkPairs H strict d (lowHalf d opened) sibs) ∨
    (∃ l' r' mid, lowHalf d opened ≠ [] ∧ highHalf d opened ≠ [] ∧
      multiWalk H strict d (lowHalf d opened) sibs = some (l', mid) ∧
      multiWalk H strict d (highHalf d opened) mid = some (r', rest) ∧ r = joinHash H l' r' ∧
      walkPairs H strict (d + 1) opened sibs =
        (l' ++ r') :: (walkPairs H strict d (lowHalf d opened) sibs ++
          walkPairs H strict d (highHalf d opened) mid)) := by
  have h_ne : opened ≠ [] := by rintro rfl; simp [multiWalk] at h
  rcases level_cases d h_ne with ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩
  · refine Or.inl ?_
    rw [multiWalk_gapLow h_l h_h] at h
    match h_w : multiWalk H strict d (highHalf d opened) sibs, h with
    | some (r', s :: rest'), h =>
      simp only [] at h
      split at h
      · cases h
      · next h_ok =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨s, r', h_l, h_h, rfl, fun hs => by simpa [hs] using h_ok, rfl, ?_⟩
        match opened, h_ne with
        | _ :: _, _ => rw [walkPairs, ite_eq_left (by rw [h_l]; rfl), h_w]
  · refine Or.inr (Or.inl ?_)
    rw [multiWalk_gapHigh h_l h_h] at h
    match h_w : multiWalk H strict d (lowHalf d opened) sibs, h with
    | some (l', s :: rest'), h =>
      simp only [] at h
      split at h
      · cases h
      · next h_ok =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨s, l', h_l, h_h, rfl, fun hs => by simpa [hs] using h_ok, rfl, ?_⟩
        match opened, h_ne with
        | _ :: _, _ =>
          rw [walkPairs, ite_eq_right (by simpa using h_l), ite_eq_left (by rw [h_h]; rfl), h_w]
  · refine Or.inr (Or.inr ?_)
    rw [multiWalk_merge h_l h_h] at h
    match h_w : multiWalk H strict d (lowHalf d opened) sibs, h with
    | some (l', mid), h =>
      simp only [] at h
      match h_w' : multiWalk H strict d (highHalf d opened) mid, h with
      | some (r', rest'), h =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨l', r', mid, h_l, h_h, rfl, h_w', rfl, ?_⟩
        match opened, h_ne with
        | _ :: _, _ =>
          rw [walkPairs, ite_eq_right (by simpa using h_l), ite_eq_right (by simpa using h_h), h_w]
          simp only [h_w']

/-- What a walk returns unread is a suffix of the wire. -/
theorem multiWalk_suffix {strict : Bool} :
    ∀ (d : Nat) (opened : List OpenedCell) (sibs rest : List ByteArray) (r : ByteArray),
      multiWalk H strict d opened sibs = some (r, rest) → rest <:+ sibs := by
  intro d
  induction d with
  | zero =>
    intro opened sibs rest r h
    match opened, h with
    | [_], h => rw [← (Prod.mk.inj (Option.some.inj h)).2]; exact List.suffix_refl _
  | succ k ih =>
    intro opened sibs rest r h
    rcases multiWalk_succ_cases h with ⟨s, _, _, _, h_w, _⟩ | ⟨s, _, _, _, h_w, _⟩ |
      ⟨_, _, mid, _, _, h_w, h_w', _⟩
    · exact (List.suffix_cons s rest).trans (ih _ _ _ _ h_w)
    · exact (List.suffix_cons s rest).trans (ih _ _ _ _ h_w)
    · exact (ih _ _ _ _ h_w').trans (ih _ _ _ _ h_w)

/-- A walk over 32-byte siblings returns 32 bytes. -/
theorem multiWalk_size (hH : Hash32 H) {strict : Bool} :
    ∀ (d : Nat) (opened : List OpenedCell) (sibs rest : List ByteArray) (r : ByteArray),
      (∀ s ∈ sibs, s.size = 32) →
      multiWalk H strict d opened sibs = some (r, rest) → r.size = 32 := by
  intro d
  induction d with
  | zero =>
    intro opened sibs rest r _ h
    match opened, h with
    | [(k, v)], h =>
      rw [← (Prod.mk.inj (Option.some.inj h)).1]
      cases v with
      | none   => rfl
      | some _ => exact leafHash_size hH _ _
  | succ k ih =>
    intro opened sibs rest r h_s h
    rcases multiWalk_succ_cases h with ⟨s, r', _, _, h_w, _, rfl, _⟩ |
      ⟨s, l', _, _, h_w, _, rfl, _⟩ | ⟨l', r', mid, _, _, h_w, h_w', rfl, _⟩
    · exact joinHash_size hH (h_s s ((multiWalk_suffix _ _ _ _ _ h_w).mem (by simp)))
        (ih _ _ _ _ h_s h_w)
    · exact joinHash_size hH (ih _ _ _ _ h_s h_w)
        (h_s s ((multiWalk_suffix _ _ _ _ _ h_w).mem (by simp)))
    · exact joinHash_size hH (ih _ _ _ _ h_s h_w)
        (ih _ _ _ _ (fun x hx => h_s x ((multiWalk_suffix _ _ _ _ _ h_w).mem hx)) h_w')

/-- **A walk that succeeds opened distinct keys.** -/
theorem bitsDistinctBelow_of_multiWalk {strict : Bool} :
    ∀ (d : Nat) (opened : List OpenedCell) (sibs rest : List ByteArray) (r : ByteArray),
      multiWalk H strict d opened sibs = some (r, rest) → BitsDistinctBelow d opened := by
  intro d
  induction d with
  | zero =>
    intro opened sibs rest r h
    match opened, h with
    | [_], _ => exact List.pairwise_singleton _ _
  | succ k ih =>
    intro opened sibs rest r h
    rcases multiWalk_succ_cases h with ⟨_, _, h_l, _, h_w, _⟩ | ⟨_, _, _, h_h, h_w, _⟩ |
      ⟨_, _, _, _, _, h_w, h_w', _⟩
    · exact bitsDistinctBelow_of_halves (h_l ▸ List.Pairwise.nil) (ih _ _ _ _ h_w)
    · exact bitsDistinctBelow_of_halves (ih _ _ _ _ h_w) (h_h ▸ List.Pairwise.nil)
    · exact bitsDistinctBelow_of_halves (ih _ _ _ _ h_w) (ih _ _ _ _ h_w')

/-- What a floating result says about the opened cells: none is present,
    or one is, the result is its leaf, and no other is. -/
def LoneOpened (H : ByteArray → ByteArray) (opened : List OpenedCell) (r : ByteArray) : Prop :=
  (r = emptyHash ∧ ∀ o ∈ opened, o.2 = none) ∨
  (∃ k vh, (k, some vh) ∈ opened ∧ r = leafHash H k vh ∧
    ∀ o ∈ opened, o ≠ (k, some vh) → o.2 = none)

/-- **A leaf that reaches the top of a strict walk came from an opened
    cell**, and every gap below it was empty.  This is what refusing a
    lone leaf beside an empty opened half buys. -/
theorem multiWalk_floats (hH : Hash32 H) :
    ∀ (d : Nat) (opened : List OpenedCell) (sibs rest : List ByteArray) (r : ByteArray),
      multiWalk H true d opened sibs = some (r, rest) → floats r = true →
      LoneOpened H opened r ∧ sibs = List.replicate (gapCount d opened) emptyHash ++ rest := by
  intro d
  induction d with
  | zero =>
    intro opened sibs rest r h _
    match opened, h with
    | [(k, v)], h =>
      obtain ⟨h_r, h_s⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨?_, by simp [gapCount, h_s]⟩
      cases v with
      | none    => exact Or.inl ⟨h_r.symm, by simp⟩
      | some vh => exact Or.inr ⟨k, vh, by simp, h_r.symm, by simp⟩
  | succ k ih =>
    intro opened sibs rest r h h_f
    -- An empty gap passes the opened half's own result up.
    have one_gap : ∀ (half : List OpenedCell) (s x : ByteArray),
        (∀ o, o ∈ opened ↔ o ∈ half) → gapCount (k + 1) opened = gapCount k half + 1 →
        multiWalk H true k half sibs = some (x, s :: rest) → loneLeafGap s x = false →
        ((s = emptyHash ∧ r = x) ∨ (x = emptyHash ∧ r = s)) →
        LoneOpened H opened r ∧
          sibs = List.replicate (gapCount (k + 1) opened) emptyHash ++ rest := by
      intro half s x h_mem h_gc h_w h_lone h_c
      have h_same : s = emptyHash ∧ r = x := by
        rcases h_c with h_c | ⟨h_x, h_r⟩
        · exact h_c
        · -- The gap floated: it is empty, since a leaf was refused.
          have h_s : s = emptyHash := by
            refine Classical.byContradiction fun h_ne => ?_
            rw [h_r] at h_f
            simp [loneLeafGap, h_x, h_f, h_ne] at h_lone
          exact ⟨h_s, by rw [h_r, h_s, h_x]⟩
      obtain ⟨rfl, rfl⟩ := h_same
      obtain ⟨h_lo, h_s⟩ := ih _ _ _ _ h_w h_f
      refine ⟨?_, ?_⟩
      · rcases h_lo with ⟨h_e, h_n⟩ | ⟨key, vh, h_m, h_e, h_n⟩
        · exact Or.inl ⟨h_e, fun o ho => h_n o ((h_mem o).mp ho)⟩
        · exact Or.inr ⟨key, vh, (h_mem _).mpr h_m, h_e, fun o ho => h_n o ((h_mem o).mp ho)⟩
      · rw [h_gc, List.replicate_succ', List.append_assoc]; exact h_s
    rcases multiWalk_succ_cases h with ⟨s, r', h_l, h_h, h_w, h_ok, h_r, _⟩ |
      ⟨s, l', h_l, h_h, h_w, h_ok, h_r, _⟩ | ⟨l', r', mid, h_l, h_h, h_w, h_w', h_r, _⟩
    · refine one_gap _ s r' (fun o => ⟨fun ho => ?_, fun ho => (mem_highHalf.mp ho).1⟩)
        (gapCount_gapLow h_l h_h) h_w (h_ok rfl) ?_
      · rcases mem_halves k ho with ho | ho
        · rw [h_l] at ho; cases ho
        · exact ho
      · rcases joinHash_cases hH s r' with ⟨_, ⟨h_e, h_j⟩ | ⟨h_e, h_j⟩⟩ | ⟨h_n, _⟩
        · exact Or.inl ⟨h_e, h_r.trans h_j⟩
        · exact Or.inr ⟨h_e, h_r.trans h_j⟩
        · rw [h_r, h_n] at h_f; cases h_f
    · refine one_gap _ s l' (fun o => ⟨fun ho => ?_, fun ho => (mem_lowHalf.mp ho).1⟩)
        (gapCount_gapHigh h_l h_h) h_w (h_ok rfl) ?_
      · rcases mem_halves k ho with ho | ho
        · exact ho
        · rw [h_h] at ho; cases ho
      · rcases joinHash_cases hH l' s with ⟨_, ⟨h_e, h_j⟩ | ⟨h_e, h_j⟩⟩ | ⟨h_n, _⟩
        · exact Or.inr ⟨h_e, h_r.trans h_j⟩
        · exact Or.inl ⟨h_e, h_r.trans h_j⟩
        · rw [h_r, h_n] at h_f; cases h_f
    · -- Both halves are opened, and one of them is empty.
      have h_none : ∀ {x : ByteArray} {half : List OpenedCell}, x = emptyHash →
          LoneOpened H half x → ∀ o ∈ half, o.2 = none := by
        intro x half h_e h_lo
        rcases h_lo with ⟨_, h_n⟩ | ⟨key, vh, _, h_x, _⟩
        · exact h_n
        · exact absurd (h_x.symm.trans h_e) (leafHash_ne_emptyHash hH _ _)
      have lift : ∀ {x : ByteArray} {here other : List OpenedCell},
          (∀ o ∈ opened, o ∈ here ∨ o ∈ other) → (∀ o ∈ here, o ∈ opened) →
          (∀ o ∈ other, o.2 = none) → LoneOpened H here x → LoneOpened H opened x := by
        intro x here other h_cov h_sub h_o h_lo
        rcases h_lo with ⟨h_e, h_n⟩ | ⟨key, vh, h_m, h_e, h_n⟩
        · exact Or.inl ⟨h_e, fun o ho => (h_cov o ho).elim (h_n o) (h_o o)⟩
        · exact Or.inr ⟨key, vh, h_sub _ h_m, h_e,
            fun o ho h_neq => (h_cov o ho).elim (fun hh => h_n o hh h_neq) (h_o o)⟩
      have h_fl : floats l' = true ∧ floats r' = true ∧
          ((l' = emptyHash ∧ r = r') ∨ (r' = emptyHash ∧ r = l')) := by
        rcases joinHash_cases hH l' r' with ⟨h_t, ⟨h_e, h_j⟩ | ⟨h_e, h_j⟩⟩ | ⟨h_n, _⟩
        · exact ⟨h_e ▸ floats_emptyHash, h_j ▸ h_t, Or.inl ⟨h_e, h_r.trans h_j⟩⟩
        · exact ⟨h_j ▸ h_t, h_e ▸ floats_emptyHash, Or.inr ⟨h_e, h_r.trans h_j⟩⟩
        · rw [h_r, h_n] at h_f; cases h_f
      obtain ⟨h_lo_l, h_s_l⟩ := ih _ _ _ _ h_w h_fl.1
      obtain ⟨h_lo_r, h_s_r⟩ := ih _ _ _ _ h_w' h_fl.2.1
      refine ⟨?_, ?_⟩
      · rcases h_fl.2.2 with ⟨h_e, rfl⟩ | ⟨h_e, rfl⟩
        · exact lift (fun o ho => (mem_halves k ho).symm) (fun o ho => (mem_highHalf.mp ho).1)
            (h_none h_e h_lo_l) h_lo_r
        · exact lift (fun o ho => mem_halves k ho) (fun o ho => (mem_lowHalf.mp ho).1)
            (h_none h_e h_lo_r) h_lo_l
      · rw [gapCount_merge h_l h_h, List.replicate_append_replicate.symm, List.append_assoc,
          ← h_s_r]
        exact h_s_l

/-- Where every entry is opened, every honest gap is empty. -/
theorem multiSiblings_eq_replicate {α : Type} :
    ∀ (d : Nat) (entries : SmtEntries) (keyed : List (ByteArray × α)),
      (∀ e ∈ entries, ∃ o ∈ keyed, o.1 = e.1) →
      multiSiblings H d entries keyed = List.replicate (gapCount d keyed) emptyHash := by
  intro d
  induction d with
  | zero => intro entries keyed _; cases keyed <;> rfl
  | succ k ih =>
    intro entries keyed h
    have h_low : ∀ e ∈ lowHalf k entries, ∃ o ∈ lowHalf k keyed, o.1 = e.1 := by
      intro e he
      obtain ⟨o, ho, h_eq⟩ := h e (mem_lowHalf.mp he).1
      exact ⟨o, mem_lowHalf.mpr ⟨ho, h_eq ▸ (mem_lowHalf.mp he).2⟩, h_eq⟩
    have h_high : ∀ e ∈ highHalf k entries, ∃ o ∈ highHalf k keyed, o.1 = e.1 := by
      intro e he
      obtain ⟨o, ho, h_eq⟩ := h e (mem_highHalf.mp he).1
      exact ⟨o, mem_highHalf.mpr ⟨ho, h_eq ▸ (mem_highHalf.mp he).2⟩, h_eq⟩
    have h_nil : ∀ {half : SmtEntries} {opened : List (ByteArray × α)},
        (∀ e ∈ half, ∃ o ∈ opened, o.1 = e.1) → opened = [] → half = [] := by
      intro half opened h_c h_e
      refine List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_
      obtain ⟨o, ho, _⟩ := h_c e he
      rw [h_e] at ho; cases ho
    by_cases h_ne : keyed = []
    · subst h_ne; rfl
    · rcases level_cases k h_ne with ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩
      · rw [multiSiblings_gapLow h_l h_h, gapCount_gapLow h_l h_h, ih _ _ h_high,
          h_nil h_low h_l, smtRoot_nil, List.replicate_succ']
      · rw [multiSiblings_gapHigh h_l h_h, gapCount_gapHigh h_l h_h, ih _ _ h_low,
          h_nil h_high h_h, smtRoot_nil, List.replicate_succ']
      · rw [multiSiblings_merge h_l h_h, gapCount_merge h_l h_h, ih _ _ h_low, ih _ _ h_high,
          List.replicate_append_replicate]

/-- **Soundness.**  A strict walk that reaches a tree's root opened every
    cell to what the tree holds there, present or absent, and consumed
    exactly the honest gaps. -/
theorem multiWalk_sound (hH : Hash32 H) :
    ∀ (d : Nat) (entries : SmtEntries) (opened : List OpenedCell)
      (sibs rest : List ByteArray),
      multiWalk H true d opened sibs = some (smtRoot H d entries, rest) →
      BitsDistinctBelow d entries →
      (∀ e ∈ entries, e.1.size = 32) → (∀ o ∈ opened, o.1.size = 32) →
      (∀ s ∈ sibs, s.size = 32) →
      CollisionFreeOn (walkPreimages H true d opened sibs ++ smtPreimages H d entries)
        (cutHash H) →
      (∀ o ∈ opened, Opens H entries o) ∧ sibs = multiSiblings H d entries opened ++ rest := by
  intro d
  induction d with
  | zero =>
    intro entries opened sibs rest h h_de h_ke h_ko _ h_cf
    exact of_floats hH 0 entries opened sibs rest h h_de h_ke h_ko h_cf
      (floats_smtRoot_of_length_le_one hH 0 (length_le_one_of_bitsDistinctBelow_zero h_de))
  | succ k ih =>
    intro entries opened sibs rest h h_de h_ke h_ko h_s h_cf
    cases h_f : floats (smtRoot H (k + 1) entries) with
    | true  => exact of_floats hH _ entries opened sibs rest h h_de h_ke h_ko h_cf h_f
    | false =>
      have h_big : ¬ entries.length ≤ 1 := fun h_len => by
        rw [floats_smtRoot_of_length_le_one hH _ h_len] at h_f; cases h_f
      have h_root := smtRoot_succ_of_not_floats hH h_f
      rw [smtPreimages_succ h_big] at h_cf
      -- The node the walk ends on hashes the tree's own pair.
      have pair : ∀ {l r : ByteArray}, l.size = 32 →
          l ++ r ∈ walkPairs H true (k + 1) opened sibs →
          smtRoot H (k + 1) entries = joinHash H l r →
          l = smtRoot H k (lowHalf k entries) ∧ r = smtRoot H k (highHalf k entries) := by
        intro l r h_size h_mem h_eq
        have h_node : joinHash H l r = nodeHash H l r := by
          rcases joinHash_cases hH l r with ⟨h_t, _⟩ | ⟨_, h_n⟩
          · rw [← h_eq, h_f] at h_t; cases h_t
          · exact h_n
        refine nodeHash_inj hH h_cf (by simp [walkPreimages, h_mem]) (by simp)
          (by rw [h_size, smtRoot_size hH]) ?_
        rw [← h_node, ← h_eq, h_root]
      have ke_l : ∀ e ∈ lowHalf k entries, e.1.size = 32 :=
        fun e he => h_ke e (mem_lowHalf.mp he).1
      have ke_h : ∀ e ∈ highHalf k entries, e.1.size = 32 :=
        fun e he => h_ke e (mem_highHalf.mp he).1
      have ko_l : ∀ o ∈ lowHalf k opened, o.1.size = 32 :=
        fun o ho => h_ko o (mem_lowHalf.mp ho).1
      have ko_h : ∀ o ∈ highHalf k opened, o.1.size = 32 :=
        fun o ho => h_ko o (mem_highHalf.mp ho).1
      have lp_l := leafPreimages_subset (l := lowHalf k opened) (l' := opened)
        (fun o ho => (mem_lowHalf.mp ho).1)
      have lp_h := leafPreimages_subset (l := highHalf k opened) (l' := opened)
        (fun o ho => (mem_highHalf.mp ho).1)
      have up_l : (∀ o ∈ lowHalf k opened, Opens H (lowHalf k entries) o) →
          ∀ o ∈ lowHalf k opened, Opens H entries o :=
        fun h_o o ho => (opens_low_iff (mem_lowHalf.mp ho).2).mp (h_o o ho)
      have up_h : (∀ o ∈ highHalf k opened, Opens H (highHalf k entries) o) →
          ∀ o ∈ highHalf k opened, Opens H entries o :=
        fun h_o o ho => (opens_high_iff (mem_highHalf.mp ho).2).mp (h_o o ho)
      rcases multiWalk_succ_cases h with ⟨s, r', h_l, h_h, h_w, _, h_r, h_p⟩ |
        ⟨s, l', h_l, h_h, h_w, _, h_r, h_p⟩ | ⟨l', r', mid, h_l, h_h, h_w, h_w', h_r, h_p⟩
      · obtain ⟨rfl, rfl⟩ := pair (h_s s ((multiWalk_suffix _ _ _ _ _ h_w).mem (by simp)))
          (by rw [h_p]; simp) h_r
        obtain ⟨h_o, h_g⟩ := ih _ _ _ _ h_w h_de.high ke_h ko_h h_s (h_cf.mono (by
          intro x hx
          simp only [walkPreimages, h_p, List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with (hx | hx) | hx
          · exact Or.inl (Or.inl (lp_h x hx))
          · exact Or.inl (Or.inr (Or.inr hx))
          · exact Or.inr (Or.inr (Or.inr hx))))
        refine ⟨fun o ho => ?_, ?_⟩
        · rcases mem_halves k ho with ho | ho
          · rw [h_l] at ho; cases ho
          · exact up_h h_o o ho
        · rw [multiSiblings_gapLow h_l h_h, List.append_assoc]; exact h_g
      · obtain ⟨rfl, rfl⟩ := pair (multiWalk_size hH _ _ _ _ _ h_s h_w) (by rw [h_p]; simp) h_r
        obtain ⟨h_o, h_g⟩ := ih _ _ _ _ h_w h_de.low ke_l ko_l h_s (h_cf.mono (by
          intro x hx
          simp only [walkPreimages, h_p, List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with (hx | hx) | hx
          · exact Or.inl (Or.inl (lp_l x hx))
          · exact Or.inl (Or.inr (Or.inr hx))
          · exact Or.inr (Or.inr (Or.inl hx))))
        refine ⟨fun o ho => ?_, ?_⟩
        · rcases mem_halves k ho with ho | ho
          · exact up_l h_o o ho
          · rw [h_h] at ho; cases ho
        · rw [multiSiblings_gapHigh h_l h_h, List.append_assoc]; exact h_g
      · obtain ⟨rfl, rfl⟩ := pair (multiWalk_size hH _ _ _ _ _ h_s h_w) (by rw [h_p]; simp) h_r
        obtain ⟨h_o, h_g⟩ := ih _ _ _ _ h_w h_de.low ke_l ko_l h_s (h_cf.mono (by
          intro x hx
          simp only [walkPreimages, h_p, List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with (hx | hx) | hx
          · exact Or.inl (Or.inl (lp_l x hx))
          · exact Or.inl (Or.inr (Or.inr (Or.inl hx)))
          · exact Or.inr (Or.inr (Or.inl hx))))
        obtain ⟨h_o', h_g'⟩ := ih _ _ _ _ h_w' h_de.high ke_h ko_h
          (fun x hx => h_s x ((multiWalk_suffix _ _ _ _ _ h_w).mem hx)) (h_cf.mono (by
          intro x hx
          simp only [walkPreimages, h_p, List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with (hx | hx) | hx
          · exact Or.inl (Or.inl (lp_h x hx))
          · exact Or.inl (Or.inr (Or.inr (Or.inr hx)))
          · exact Or.inr (Or.inr (Or.inr hx))))
        refine ⟨fun o ho => ?_, ?_⟩
        · exact (mem_halves k ho).elim (up_l h_o o) (up_h h_o' o)
        · rw [multiSiblings_merge h_l h_h, List.append_assoc, ← h_g']; exact h_g
where
  /-- The case of a root that floats: at most one entry, and the walk
      carried its leaf up from the cell that opened it. -/
  of_floats (hH : Hash32 H) (d : Nat) (entries : SmtEntries) (opened : List OpenedCell)
      (sibs rest : List ByteArray)
      (h : multiWalk H true d opened sibs = some (smtRoot H d entries, rest))
      (h_de : BitsDistinctBelow d entries)
      (h_ke : ∀ e ∈ entries, e.1.size = 32) (h_ko : ∀ o ∈ opened, o.1.size = 32)
      (h_cf : CollisionFreeOn (walkPreimages H true d opened sibs ++ smtPreimages H d entries)
        (cutHash H))
      (h_f : floats (smtRoot H d entries) = true) :
      (∀ o ∈ opened, Opens H entries o) ∧ sibs = multiSiblings H d entries opened ++ rest := by
    obtain ⟨h_lone, h_s⟩ := multiWalk_floats hH _ _ _ _ _ h h_f
    match entries, smtRoot_floats hH d entries h_de h_f with
    | [],  _ =>
      rw [smtRoot_nil] at h_lone
      rcases h_lone with ⟨_, h_n⟩ | ⟨_, _, _, h_e, _⟩
      · refine ⟨fun o ho => ?_, ?_⟩
        · unfold Opens; rw [h_n o ho]; simp
        · rw [multiSiblings_eq_replicate d _ _ (by simp)]; exact h_s
      · exact absurd h_e.symm (leafHash_ne_emptyHash hH _ _)
    | [e], _ =>
      rw [smtRoot_singleton] at h_lone
      rcases h_lone with ⟨h_e, _⟩ | ⟨key, vh, h_m, h_e, h_n⟩
      · exact absurd h_e (leafHash_ne_emptyHash hH _ _)
      · obtain ⟨h_key, h_val⟩ := leafHash_inj hH h_cf (by simp)
          (by simp [walkPreimages, mem_leafPreimages h_m])
          (by rw [h_ke e (by simp), h_ko _ h_m]) h_e
        refine ⟨fun o ho => ?_, ?_⟩
        · by_cases h_o : o = (key, some vh)
          · subst h_o; exact ⟨e.2, by simp [← h_key], h_val⟩
          · unfold Opens
            rw [h_n o ho h_o]
            intro v h_v
            refine h_o (eq_of_mem_of_key_eq (bitsDistinctBelow_of_multiWalk _ _ _ _ _ h) ho h_m ?_)
            exact (congrArg Prod.fst (List.mem_singleton.mp h_v)).trans h_key
        · rw [multiSiblings_eq_replicate d _ _ (by
            intro e' he'
            rw [List.mem_singleton.mp he']
            exact ⟨_, h_m, h_key.symm⟩)]
          exact h_s

/-! ## Two walks to one root

A verifier holding only a root cannot appeal to the tree behind it.
Two strict walks to the same root still agree on every cell they both
open. -/

/-- A walk that ends on a node ran a sub-walk on each opened half and
    hashed the two results. -/
private theorem node_children (hH : Hash32 H) {d : Nat} {opened : List OpenedCell}
    {sibs rest : List ByteArray} {r : ByteArray} (h_s : ∀ s ∈ sibs, s.size = 32)
    (h : multiWalk H true (d + 1) opened sibs = some (r, rest)) (h_f : floats r = false) :
    ∃ l r', r = nodeHash H l r' ∧ l.size = 32 ∧
      l ++ r' ∈ walkPreimages H true (d + 1) opened sibs ∧
      (lowHalf d opened ≠ [] → ∃ rest', multiWalk H true d (lowHalf d opened) sibs
          = some (l, rest') ∧
        ∀ x ∈ walkPreimages H true d (lowHalf d opened) sibs,
          x ∈ walkPreimages H true (d + 1) opened sibs) ∧
      (highHalf d opened ≠ [] → ∃ sibs' rest', (∀ s ∈ sibs', s ∈ sibs) ∧
        multiWalk H true d (highHalf d opened) sibs' = some (r', rest') ∧
        ∀ x ∈ walkPreimages H true d (highHalf d opened) sibs',
          x ∈ walkPreimages H true (d + 1) opened sibs) := by
  have node : ∀ {a b : ByteArray}, r = joinHash H a b → r = nodeHash H a b := by
    intro a b h_r
    rcases joinHash_cases hH a b with ⟨h_t, _⟩ | ⟨_, h_n⟩
    · rw [← h_r, h_f] at h_t; cases h_t
    · exact h_r.trans h_n
  have lp_l := leafPreimages_subset (l := lowHalf d opened) (l' := opened)
    (fun o ho => (mem_lowHalf.mp ho).1)
  have lp_h := leafPreimages_subset (l := highHalf d opened) (l' := opened)
    (fun o ho => (mem_highHalf.mp ho).1)
  rcases multiWalk_succ_cases h with ⟨s, r', h_l, _, h_w, _, h_r, h_p⟩ |
    ⟨s, l', _, h_h, h_w, _, h_r, h_p⟩ | ⟨l', r', mid, _, _, h_w, h_w', h_r, h_p⟩
  · refine ⟨s, r', node h_r, h_s s ((multiWalk_suffix _ _ _ _ _ h_w).mem (by simp)),
      by simp [walkPreimages, h_p], fun h_ne => absurd h_l h_ne,
      fun _ => ⟨sibs, _, fun _ hx => hx, h_w, ?_⟩⟩
    intro x hx
    simp only [walkPreimages, h_p, List.mem_append, List.mem_cons] at hx ⊢
    exact hx.elim (fun hx => Or.inl (lp_h x hx)) (fun hx => Or.inr (Or.inr hx))
  · refine ⟨l', s, node h_r, multiWalk_size hH _ _ _ _ _ h_s h_w,
      by simp [walkPreimages, h_p], fun _ => ⟨_, h_w, ?_⟩, fun h_ne => absurd h_h h_ne⟩
    intro x hx
    simp only [walkPreimages, h_p, List.mem_append, List.mem_cons] at hx ⊢
    exact hx.elim (fun hx => Or.inl (lp_l x hx)) (fun hx => Or.inr (Or.inr hx))
  · refine ⟨l', r', node h_r, multiWalk_size hH _ _ _ _ _ h_s h_w,
      by simp [walkPreimages, h_p], fun _ => ⟨_, h_w, ?_⟩,
      fun _ => ⟨mid, _, fun x hx => (multiWalk_suffix _ _ _ _ _ h_w).mem hx, h_w', ?_⟩⟩ <;>
    · intro x hx
      simp only [walkPreimages, h_p, List.mem_append, List.mem_cons] at hx ⊢
      first
        | exact hx.elim (fun hx => Or.inl (lp_l x hx)) (fun hx => Or.inr (Or.inr (Or.inl hx)))
        | exact hx.elim (fun hx => Or.inl (lp_h x hx)) (fun hx => Or.inr (Or.inr (Or.inr hx)))

/-- **Two strict walks to one root agree on every cell both open**,
    present or absent. -/
theorem multiWalk_opened_unique (hH : Hash32 H) {S : List ByteArray}
    (h_cf : CollisionFreeOn S (cutHash H)) :
    ∀ (d : Nat) (o₁ o₂ : List OpenedCell) (s₁ s₂ rest₁ rest₂ : List ByteArray) (r : ByteArray),
      multiWalk H true d o₁ s₁ = some (r, rest₁) → multiWalk H true d o₂ s₂ = some (r, rest₂) →
      (∀ o ∈ o₁, o.1.size = 32) → (∀ o ∈ o₂, o.1.size = 32) →
      (∀ s ∈ s₁, s.size = 32) → (∀ s ∈ s₂, s.size = 32) →
      (∀ x ∈ walkPreimages H true d o₁ s₁, x ∈ S) →
      (∀ x ∈ walkPreimages H true d o₂ s₂, x ∈ S) →
      ∀ k v₁ v₂, (k, v₁) ∈ o₁ → (k, v₂) ∈ o₂ → v₁ = v₂ := by
  -- A present cell under a floating root is the leaf that floated.
  have lone : ∀ {o₁ o₂ : List OpenedCell} {r : ByteArray},
      LoneOpened H o₁ r → LoneOpened H o₂ r →
      (∀ o ∈ o₁, o.1.size = 32) → (∀ o ∈ o₂, o.1.size = 32) →
      (∀ x ∈ leafPreimages o₁, x ∈ S) → (∀ x ∈ leafPreimages o₂, x ∈ S) →
      ∀ {k v}, (k, some v) ∈ o₁ → (k, some v) ∈ o₂ := by
    intro o₁ o₂ r h₁ h₂ k₁ k₂ p₁ p₂ k v h_m
    rcases h₁ with ⟨_, h_n⟩ | ⟨k', v', h_m', h_r, h_n⟩
    · cases h_n _ h_m
    · have h_same : ((k, some v) : OpenedCell) = (k', some v') :=
        Classical.byContradiction fun h_c => by cases h_n _ h_m h_c
      obtain ⟨rfl, h_v⟩ := Prod.mk.inj h_same
      obtain rfl := Option.some.inj h_v
      rcases h₂ with ⟨h_e, _⟩ | ⟨k₂', v₂', h_m₂, h_r₂, _⟩
      · exact absurd (h_r.symm.trans h_e) (leafHash_ne_emptyHash hH _ _)
      · obtain ⟨rfl, rfl⟩ := leafHash_inj hH h_cf (p₁ _ (mem_leafPreimages h_m))
          (p₂ _ (mem_leafPreimages h_m₂)) ((k₁ _ h_m).trans (k₂ _ h_m₂).symm)
          (h_r.symm.trans h_r₂)
        exact h_m₂
  have floating : ∀ (d : Nat) (o₁ o₂ : List OpenedCell) (s₁ s₂ rest₁ rest₂ : List ByteArray)
      (r : ByteArray), floats r = true →
      multiWalk H true d o₁ s₁ = some (r, rest₁) → multiWalk H true d o₂ s₂ = some (r, rest₂) →
      (∀ o ∈ o₁, o.1.size = 32) → (∀ o ∈ o₂, o.1.size = 32) →
      (∀ x ∈ walkPreimages H true d o₁ s₁, x ∈ S) →
      (∀ x ∈ walkPreimages H true d o₂ s₂, x ∈ S) →
      ∀ k v₁ v₂, (k, v₁) ∈ o₁ → (k, v₂) ∈ o₂ → v₁ = v₂ := by
    intro d o₁ o₂ s₁ s₂ rest₁ rest₂ r h_f h₁ h₂ k₁ k₂ p₁ p₂ k v₁ v₂ m₁ m₂
    have l₁ := (multiWalk_floats hH _ _ _ _ _ h₁ h_f).1
    have l₂ := (multiWalk_floats hH _ _ _ _ _ h₂ h_f).1
    have p₁' := fun x hx => p₁ x (List.mem_append_left _ hx)
    have p₂' := fun x hx => p₂ x (List.mem_append_left _ hx)
    cases v₁ with
    | some a =>
      have := eq_of_mem_of_key_eq (bitsDistinctBelow_of_multiWalk _ _ _ _ _ h₂)
        (lone l₁ l₂ k₁ k₂ p₁' p₂' m₁) m₂ rfl
      exact congrArg Prod.snd this
    | none =>
      cases v₂ with
      | none   => rfl
      | some b =>
        have := eq_of_mem_of_key_eq (bitsDistinctBelow_of_multiWalk _ _ _ _ _ h₁)
          (lone l₂ l₁ k₂ k₁ p₂' p₁' m₂) m₁ rfl
        exact (congrArg Prod.snd this).symm
  intro d
  induction d with
  | zero =>
    intro o₁ o₂ s₁ s₂ rest₁ rest₂ r h₁ h₂ k₁ k₂ _ _ p₁ p₂
    refine floating 0 o₁ o₂ s₁ s₂ rest₁ rest₂ r ?_ h₁ h₂ k₁ k₂ p₁ p₂
    match o₁, h₁ with
    | [(_, v)], h₁ =>
      rw [← (Prod.mk.inj (Option.some.inj h₁)).1]
      cases v with
      | none   => exact floats_emptyHash
      | some _ => exact floats_leafHash hH _ _
  | succ n ih =>
    intro o₁ o₂ s₁ s₂ rest₁ rest₂ r h₁ h₂ k₁ k₂ z₁ z₂ p₁ p₂ k v₁ v₂ m₁ m₂
    cases h_f : floats r with
    | true  => exact floating _ o₁ o₂ s₁ s₂ rest₁ rest₂ r h_f h₁ h₂ k₁ k₂ p₁ p₂ k v₁ v₂ m₁ m₂
    | false =>
      obtain ⟨a₁, b₁, h_r₁, h_z₁, h_m₁, lo₁, hi₁⟩ := node_children hH z₁ h₁ h_f
      obtain ⟨a₂, b₂, h_r₂, h_z₂, h_m₂, lo₂, hi₂⟩ := node_children hH z₂ h₂ h_f
      obtain ⟨rfl, rfl⟩ := nodeHash_inj hH h_cf (p₁ _ h_m₁) (p₂ _ h_m₂)
        (h_z₁.trans h_z₂.symm) (h_r₁.symm.trans h_r₂)
      cases h_b : keyBit k n with
      | false =>
        have m₁' := mem_lowHalf.mpr ⟨m₁, h_b⟩
        have m₂' := mem_lowHalf.mpr ⟨m₂, h_b⟩
        obtain ⟨_, w₁, q₁⟩ := lo₁ (List.ne_nil_of_mem m₁')
        obtain ⟨_, w₂, q₂⟩ := lo₂ (List.ne_nil_of_mem m₂')
        exact ih _ _ _ _ _ _ _ w₁ w₂ (fun o ho => k₁ o (mem_lowHalf.mp ho).1)
          (fun o ho => k₂ o (mem_lowHalf.mp ho).1) z₁ z₂ (fun x hx => p₁ x (q₁ x hx))
          (fun x hx => p₂ x (q₂ x hx)) k v₁ v₂ m₁' m₂'
      | true =>
        have m₁' := mem_highHalf.mpr ⟨m₁, h_b⟩
        have m₂' := mem_highHalf.mpr ⟨m₂, h_b⟩
        obtain ⟨_, _, u₁, w₁, q₁⟩ := hi₁ (List.ne_nil_of_mem m₁')
        obtain ⟨_, _, u₂, w₂, q₂⟩ := hi₂ (List.ne_nil_of_mem m₂')
        exact ih _ _ _ _ _ _ _ w₁ w₂ (fun o ho => k₁ o (mem_highHalf.mp ho).1)
          (fun o ho => k₂ o (mem_highHalf.mp ho).1) (fun x hx => z₁ x (u₁ x hx))
          (fun x hx => z₂ x (u₂ x hx)) (fun x hx => p₁ x (q₁ x hx))
          (fun x hx => p₂ x (q₂ x hx)) k v₁ v₂ m₁' m₂'

/-! ## One wire, two trees -/

/-- Two entry lists agree away from the opened keys: an entry no opened
    cell names is in one exactly when it is in the other. -/
def AgreeOffOpened {α : Type} (opened : List (ByteArray × α)) (e e' : SmtEntries) : Prop :=
  ∀ p : ByteArray × ByteArray, (¬ ∃ o ∈ opened, o.1 = p.1) → (p ∈ e ↔ p ∈ e')

/-- Agreement descends into the left halves. -/
theorem AgreeOffOpened.low {α : Type} {d : Nat} {opened : List (ByteArray × α)}
    {e e' : SmtEntries} (h : AgreeOffOpened opened e e') :
    AgreeOffOpened (lowHalf d opened) (lowHalf d e) (lowHalf d e') := by
  intro p hp
  rw [mem_lowHalf, mem_lowHalf]
  refine and_congr_left fun h_bit => h p ?_
  rintro ⟨o, ho, h_eq⟩
  exact hp ⟨o, mem_lowHalf.mpr ⟨ho, h_eq ▸ h_bit⟩, h_eq⟩

/-- Agreement descends into the right halves. -/
theorem AgreeOffOpened.high {α : Type} {d : Nat} {opened : List (ByteArray × α)}
    {e e' : SmtEntries} (h : AgreeOffOpened opened e e') :
    AgreeOffOpened (highHalf d opened) (highHalf d e) (highHalf d e') := by
  intro p hp
  rw [mem_highHalf, mem_highHalf]
  refine and_congr_left fun h_bit => h p ?_
  rintro ⟨o, ho, h_eq⟩
  exact hp ⟨o, mem_highHalf.mpr ⟨ho, h_eq ▸ h_bit⟩, h_eq⟩

/-- A half holding no opened cell has one root in both trees. -/
theorem smtRoot_congr_of_agree (hH : Hash32 H) {α : Type} {d : Nat}
    {opened : List (ByteArray × α)} {e e' : SmtEntries} (h : AgreeOffOpened opened e e')
    (h_none : opened = []) (h_wf : BitsDistinctBelow d e) (h_wf' : BitsDistinctBelow d e') :
    smtRoot H d e = smtRoot H d e' :=
  smtRoot_perm hH d e e' (perm_of_nodup_of_mem_iff _ _ (nodup_of_bitsDistinct h_wf)
    (nodup_of_bitsDistinct h_wf') fun p => h p (by simp [h_none])) h_wf

/-- **The gaps are blind to entries off the opened cells**: the wire of
    one tree serves every tree that differs from it only there. -/
@[headline "M" "The wire is blind to entries off the frontier"]
theorem multiSiblings_congr (hH : Hash32 H) {α : Type} :
    ∀ (d : Nat) (e e' : SmtEntries) (opened : List (ByteArray × α)),
      AgreeOffOpened opened e e' → BitsDistinctBelow d e → BitsDistinctBelow d e' →
      multiSiblings H d e opened = multiSiblings H d e' opened := by
  intro d
  induction d with
  | zero => intro _ _ opened _ _ _; cases opened <;> rfl
  | succ k ih =>
    intro e e' opened h h_wf h_wf'
    by_cases h_ne : opened = []
    · subst h_ne; rfl
    · rcases level_cases k h_ne with ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩
      · rw [multiSiblings_gapLow h_l h_h, multiSiblings_gapLow h_l h_h,
          ih _ _ _ h.high h_wf.high h_wf'.high,
          smtRoot_congr_of_agree hH h.low h_l h_wf.low h_wf'.low]
      · rw [multiSiblings_gapHigh h_l h_h, multiSiblings_gapHigh h_l h_h,
          ih _ _ _ h.low h_wf.low h_wf'.low,
          smtRoot_congr_of_agree hH h.high h_h h_wf.high h_wf'.high]
      · rw [multiSiblings_merge h_l h_h, multiSiblings_merge h_l h_h,
          ih _ _ _ h.low h_wf.low h_wf'.low, ih _ _ _ h.high h_wf.high h_wf'.high]

/-- Lists with the same keys have left halves with the same keys. -/
theorem lowHalf_map_fst {α : Type} (d : Nat) (l : List (ByteArray × α)) :
    (lowHalf d l).map Prod.fst = (l.map Prod.fst).filter (fun k => ! keyBit k d) := by
  simp [lowHalf, List.filter_map, Function.comp_def]

/-- Lists with the same keys have right halves with the same keys. -/
theorem highHalf_map_fst {α : Type} (d : Nat) (l : List (ByteArray × α)) :
    (highHalf d l).map Prod.fst = (l.map Prod.fst).filter (fun k => keyBit k d) := by
  simp [highHalf, List.filter_map, Function.comp_def]

/-- **The gaps are blind to the opened values**: only the keys decide
    them, so one wire serves the pre-state and the post-state openings. -/
@[headline "M" "The wire is blind to the leaves"]
theorem multiSiblings_key_congr {α β : Type} :
    ∀ (d : Nat) (e : SmtEntries) (o₁ : List (ByteArray × α)) (o₂ : List (ByteArray × β)),
      o₁.map Prod.fst = o₂.map Prod.fst →
      multiSiblings H d e o₁ = multiSiblings H d e o₂ := by
  have nil_iff : ∀ {l₁ : List (ByteArray × α)} {l₂ : List (ByteArray × β)},
      l₁.map Prod.fst = l₂.map Prod.fst → (l₁ = [] ↔ l₂ = []) := by
    intro l₁ l₂ h
    rw [← List.map_eq_nil_iff (f := Prod.fst), h, List.map_eq_nil_iff]
  intro d
  induction d with
  | zero => intro _ o₁ o₂ _; cases o₁ <;> cases o₂ <;> rfl
  | succ k ih =>
    intro e o₁ o₂ h
    have h_low : (lowHalf k o₁).map Prod.fst = (lowHalf k o₂).map Prod.fst := by
      rw [lowHalf_map_fst, lowHalf_map_fst, h]
    have h_high : (highHalf k o₁).map Prod.fst = (highHalf k o₂).map Prod.fst := by
      rw [highHalf_map_fst, highHalf_map_fst, h]
    by_cases h_ne : o₁ = []
    · have h_ne₂ := (nil_iff h).mp h_ne
      subst h_ne; subst h_ne₂; rfl
    · rcases level_cases k h_ne with ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩
      · rw [multiSiblings_gapLow h_l h_h, multiSiblings_gapLow ((nil_iff h_low).mp h_l)
          (fun h_c => h_h ((nil_iff h_high).mpr h_c)), ih _ _ _ h_high]
      · rw [multiSiblings_gapHigh h_l h_h, multiSiblings_gapHigh
          (fun h_c => h_l ((nil_iff h_low).mpr h_c)) ((nil_iff h_high).mp h_h), ih _ _ _ h_low]
      · rw [multiSiblings_merge h_l h_h, multiSiblings_merge
          (fun h_c => h_l ((nil_iff h_low).mpr h_c)) (fun h_c => h_h ((nil_iff h_high).mpr h_c)),
          ih _ _ _ h_low, ih _ _ _ h_high]

/-! ## Witnesses -/

/-- The opening of a lone entry beside a half with none. -/
def loneLeaf (H : ByteArray → ByteArray) (beside gap : SmtEntries) : List OpenedCell :=
  match beside, gap with
  | [], [e] => [(e.1, some (H e.2))]
  | _,  _   => []

/-- **The neighbours an honest prover opens as well**: each lone leaf
    beside an opened half that holds no entry. -/
def gapWitnesses {α : Type} (H : ByteArray → ByteArray) :
    Nat → SmtEntries → List (ByteArray × α) → List OpenedCell
  | _,     _,       []      => []
  | 0,     _,       _ :: _  => []
  | d + 1, entries, o :: os =>
    if (lowHalf d (o :: os)).isEmpty then
      loneLeaf H (highHalf d entries) (lowHalf d entries)
        ++ gapWitnesses H d (highHalf d entries) (highHalf d (o :: os))
    else if (highHalf d (o :: os)).isEmpty then
      gapWitnesses H d (lowHalf d entries) (lowHalf d (o :: os))
        ++ loneLeaf H (lowHalf d entries) (highHalf d entries)
    else
      gapWitnesses H d (lowHalf d entries) (lowHalf d (o :: os))
        ++ gapWitnesses H d (highHalf d entries) (highHalf d (o :: os))

/-- The two halves' share of the witnesses. -/
theorem gapWitnesses_succ {α : Type} {d : Nat} {entries : SmtEntries}
    {opened : List (ByteArray × α)} (h_ne : opened ≠ []) :
    gapWitnesses H (d + 1) entries opened =
      (if lowHalf d opened = [] then loneLeaf H (highHalf d entries) (lowHalf d entries)
       else gapWitnesses H d (lowHalf d entries) (lowHalf d opened)) ++
      (if highHalf d opened = [] then loneLeaf H (lowHalf d entries) (highHalf d entries)
       else gapWitnesses H d (highHalf d entries) (highHalf d opened)) := by
  match opened, h_ne with
  | o :: os, h_ne =>
    rcases level_cases d h_ne with ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩ <;>
      simp [gapWitnesses, h_l, h_h]

/-- A lone leaf's opening is an entry's. -/
theorem mem_loneLeaf {beside gap : SmtEntries} {w : OpenedCell} (h : w ∈ loneLeaf H beside gap) :
    ∃ e ∈ gap, w = (e.1, some (H e.2)) := by
  unfold loneLeaf at h
  split at h
  · next e => exact ⟨e, by simp, List.mem_singleton.mp h⟩
  · cases h

/-- **Every witness is an entry of the tree**, so it opens. -/
theorem mem_gapWitnesses {α : Type} :
    ∀ (d : Nat) (entries : SmtEntries) (opened : List (ByteArray × α)) (w : OpenedCell),
      w ∈ gapWitnesses H d entries opened → ∃ e ∈ entries, w = (e.1, some (H e.2)) := by
  intro d
  induction d with
  | zero => intro _ opened w h; cases opened <;> cases h
  | succ k ih =>
    intro entries opened w h
    by_cases h_ne : opened = []
    · subst h_ne; cases h
    · rw [gapWitnesses_succ h_ne] at h
      have up_l : (∃ e ∈ lowHalf k entries, w = (e.1, some (H e.2))) →
          ∃ e ∈ entries, w = (e.1, some (H e.2)) :=
        fun ⟨e, he, h_w⟩ => ⟨e, (mem_lowHalf.mp he).1, h_w⟩
      have up_h : (∃ e ∈ highHalf k entries, w = (e.1, some (H e.2))) →
          ∃ e ∈ entries, w = (e.1, some (H e.2)) :=
        fun ⟨e, he, h_w⟩ => ⟨e, (mem_highHalf.mp he).1, h_w⟩
      rcases List.mem_append.mp h with h | h
      · split at h
        · exact up_l (mem_loneLeaf h)
        · exact up_l (ih _ _ _ h)
      · split at h
        · exact up_h (mem_loneLeaf h)
        · exact up_h (ih _ _ _ h)

/-- A present entry opens. -/
theorem opens_of_mem {entries : SmtEntries} {e : ByteArray × ByteArray} (h : e ∈ entries) :
    Opens H entries (e.1, some (H e.2)) :=
  ⟨e.2, h, rfl⟩

/-- One entry, opened, leaves no lone leaf. -/
private theorem guarded_singleton {α : Type} :
    ∀ (d : Nat) (e : ByteArray × ByteArray) (x : α), Guarded d [e] [(e.1, x)] := by
  intro d
  induction d with
  | zero => intro _ _; exact True.intro
  | succ k ih =>
    intro e x
    cases hb : keyBit e.1 k
    · rw [guarded_gapHigh (by simp [lowHalf, hb]) (by simp [highHalf, hb])]
      have h1 : lowHalf k [e] = [e] := by simp [lowHalf, hb]
      have h2 : lowHalf k [(e.1, x)] = [(e.1, x)] := by simp [lowHalf, hb]
      rw [h1, h2]
      exact ⟨ih e x, by simp⟩
    · rw [guarded_gapLow (by simp [lowHalf, hb]) (by simp [highHalf, hb])]
      have h1 : highHalf k [e] = [e] := by simp [highHalf, hb]
      have h2 : highHalf k [(e.1, x)] = [(e.1, x)] := by simp [highHalf, hb]
      rw [h1, h2]
      exact ⟨ih e x, by simp⟩

/-- **The witnesses complete the opened set.**  Adding them keeps the
    keys distinct and leaves no gap a strict walk refuses. -/
theorem gapWitnesses_complete :
    ∀ (d : Nat) (entries : SmtEntries) (opened : List OpenedCell),
      BitsDistinctBelow d opened →
      BitsDistinctBelow d (opened ++ gapWitnesses H d entries opened) ∧
        Guarded d entries (opened ++ gapWitnesses H d entries opened) := by
  intro d
  induction d with
  | zero =>
    intro entries opened h_do
    have h_w : gapWitnesses H 0 entries opened = [] := by cases opened <;> rfl
    rw [h_w, List.append_nil]
    exact ⟨h_do, by cases opened <;> exact True.intro⟩
  | succ k ih =>
    intro entries opened h_do
    by_cases h_ne : opened = []
    · subst h_ne; exact ⟨h_do, True.intro⟩
    · -- Each half of the completed set is that half's completion, or the
      -- lone neighbour of the opened half.
      let wl : List OpenedCell :=
        if lowHalf k opened = [] then loneLeaf H (highHalf k entries) (lowHalf k entries)
        else gapWitnesses H k (lowHalf k entries) (lowHalf k opened)
      let wh : List OpenedCell :=
        if highHalf k opened = [] then loneLeaf H (lowHalf k entries) (highHalf k entries)
        else gapWitnesses H k (highHalf k entries) (highHalf k opened)
      have h_w : gapWitnesses H (k + 1) entries opened = wl ++ wh := gapWitnesses_succ h_ne
      have bit_l : ∀ w ∈ wl, keyBit w.1 k = false := by
        intro w hw
        have : ∃ e ∈ lowHalf k entries, w = (e.1, some (H e.2)) := by
          simp only [wl] at hw
          split at hw
          · exact mem_loneLeaf hw
          · exact mem_gapWitnesses _ _ _ _ hw
        obtain ⟨e, he, rfl⟩ := this
        exact (mem_lowHalf.mp he).2
      have bit_h : ∀ w ∈ wh, keyBit w.1 k = true := by
        intro w hw
        have : ∃ e ∈ highHalf k entries, w = (e.1, some (H e.2)) := by
          simp only [wh] at hw
          split at hw
          · exact mem_loneLeaf hw
          · exact mem_gapWitnesses _ _ _ _ hw
        obtain ⟨e, he, rfl⟩ := this
        exact (mem_highHalf.mp he).2
      have h_low : lowHalf k (opened ++ (wl ++ wh)) = lowHalf k opened ++ wl := by
        have h1 : lowHalf k wl = wl := List.filter_eq_self.mpr (fun w hw => by simp [bit_l w hw])
        have h2 : lowHalf k wh = [] :=
          List.filter_eq_nil_iff.mpr (fun w hw => by simp [bit_h w hw])
        simp only [lowHalf, List.filter_append] at h1 h2 ⊢
        rw [h1, h2, List.append_nil]
      have h_high : highHalf k (opened ++ (wl ++ wh)) = highHalf k opened ++ wh := by
        have h1 : highHalf k wl = [] :=
          List.filter_eq_nil_iff.mpr (fun w hw => by simp [bit_l w hw])
        have h2 : highHalf k wh = wh :=
          List.filter_eq_self.mpr (fun w hw => by simp [bit_h w hw])
        simp only [highHalf, List.filter_append] at h1 h2 ⊢
        rw [h1, h2, List.nil_append]
      -- A lone neighbour stands alone, opened and guarded.
      have lone : ∀ (beside gap : SmtEntries),
          (loneLeaf H beside gap = [] ∧ (beside = [] → gap.length ≠ 1)) ∨
          (∃ e, beside = [] ∧ gap = [e] ∧ loneLeaf H beside gap = [(e.1, some (H e.2))]) := by
        intro beside gap
        match beside, gap with
        | [],     [e]         => exact Or.inr ⟨e, rfl, rfl, rfl⟩
        | [],     []          => exact Or.inl ⟨rfl, by simp⟩
        | [],     _ :: _ :: _ => exact Or.inl ⟨rfl, by simp⟩
        | _ :: _, _           => exact Or.inl ⟨rfl, by simp⟩
      rw [h_w]
      have app_ne : ∀ {l w : List OpenedCell}, l ≠ [] → l ++ w ≠ [] := by
        intro l w h h_c; exact h (List.append_eq_nil_iff.mp h_c).1
      rcases level_cases k h_ne with ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩
      · have e_l : wl = loneLeaf H (highHalf k entries) (lowHalf k entries) := ite_eq_left h_l
        have e_h : wh = gapWitnesses H k (highHalf k entries) (highHalf k opened) := ite_eq_right h_h
        have ih_h := ih (highHalf k entries) _ h_do.high
        rw [← e_h, ← h_high] at ih_h
        rw [h_l, List.nil_append] at h_low
        have ne_h : highHalf k (opened ++ (wl ++ wh)) ≠ [] := h_high ▸ app_ne h_h
        rcases lone (highHalf k entries) (lowHalf k entries) with ⟨h_e, h_len⟩ | ⟨e, _, h_g, h_e⟩
        · have h_low' := h_low.trans (e_l.trans h_e)
          exact ⟨bitsDistinctBelow_of_halves (h_low' ▸ List.Pairwise.nil) ih_h.1,
            (guarded_gapLow h_low' ne_h).mpr ⟨ih_h.2, h_len⟩⟩
        · have h_low' := h_low.trans (e_l.trans h_e)
          refine ⟨bitsDistinctBelow_of_halves (h_low' ▸ List.pairwise_singleton _ _) ih_h.1,
            (guarded_merge (by rw [h_low']; simp) ne_h).mpr ⟨?_, ih_h.2⟩⟩
          rw [h_low', h_g]; exact guarded_singleton k e _
      · have e_l : wl = gapWitnesses H k (lowHalf k entries) (lowHalf k opened) := ite_eq_right h_l
        have e_h : wh = loneLeaf H (lowHalf k entries) (highHalf k entries) := ite_eq_left h_h
        have ih_l := ih (lowHalf k entries) _ h_do.low
        rw [← e_l, ← h_low] at ih_l
        rw [h_h, List.nil_append] at h_high
        have ne_l : lowHalf k (opened ++ (wl ++ wh)) ≠ [] := h_low ▸ app_ne h_l
        rcases lone (lowHalf k entries) (highHalf k entries) with ⟨h_e, h_len⟩ | ⟨e, _, h_g, h_e⟩
        · have h_high' := h_high.trans (e_h.trans h_e)
          exact ⟨bitsDistinctBelow_of_halves ih_l.1 (h_high' ▸ List.Pairwise.nil),
            (guarded_gapHigh ne_l h_high').mpr ⟨ih_l.2, h_len⟩⟩
        · have h_high' := h_high.trans (e_h.trans h_e)
          refine ⟨bitsDistinctBelow_of_halves ih_l.1 (h_high' ▸ List.pairwise_singleton _ _),
            (guarded_merge ne_l (by rw [h_high']; simp)).mpr ⟨ih_l.2, ?_⟩⟩
          rw [h_high', h_g]; exact guarded_singleton k e _
      · have e_l : wl = gapWitnesses H k (lowHalf k entries) (lowHalf k opened) := ite_eq_right h_l
        have e_h : wh = gapWitnesses H k (highHalf k entries) (highHalf k opened) := ite_eq_right h_h
        have ih_l := ih (lowHalf k entries) _ h_do.low
        have ih_h := ih (highHalf k entries) _ h_do.high
        rw [← e_l, ← h_low] at ih_l
        rw [← e_h, ← h_high] at ih_h
        exact ⟨bitsDistinctBelow_of_halves ih_l.1 ih_h.1,
          (guarded_merge (h_low ▸ app_ne h_l) (h_high ▸ app_ne h_h)).mpr ⟨ih_l.2, ih_h.2⟩⟩

end FaultProof
end LegalKernel
