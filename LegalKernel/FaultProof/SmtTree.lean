-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.SmtTree: the tree of `Smt.lean`, kept in memory
with its hashes (Genesis Plan §15; remediation plan CK.5).

`smtRoot` is a function of the whole entry list, so recomputing it after
a step costs a walk over the state.  An `SmtTree` stores the hash of
every subtree; `SmtTree.set` changes one entry and rehashes the nodes on
its path, about `log2 N` of them.

The tree is canonical: `ofEntries` builds one tree from an entry list, in
any order, and `set_ofEntries` says that setting an entry of that tree
gives the tree of the changed list.  So nothing depends on how a cached
tree was reached.

This module is non-TCB.
-/

import LegalKernel.FaultProof.SmtWalk

namespace LegalKernel
namespace FaultProof

open LegalKernel.Bridge

/-- A path-compressed tree with every subtree's hash. -/
inductive SmtTree where
  /-- No entry. -/
  | empty
  /-- One entry, at any depth: its key and its leaf hash. -/
  | leaf (key hash : ByteArray)
  /-- Two or more entries: the node's hash and its halves. -/
  | node (hash : ByteArray) (low high : SmtTree)

namespace SmtTree

/-- The subtree's hash. -/
def hash : SmtTree → ByteArray
  | empty      => emptyHash
  | leaf _ h   => h
  | node h _ _ => h

/-- The tree of at most one entry. -/
def single (H : ByteArray → ByteArray) (key : ByteArray) : Option ByteArray → SmtTree
  | none   => empty
  | some v => leaf key (leafHash H key (H v))

/-- How two halves combine: `joinHash`, on trees. -/
def join (H : ByteArray → ByteArray) : SmtTree → SmtTree → SmtTree
  | empty,    empty    => empty
  | empty,    leaf k h => leaf k h
  | leaf k h, empty    => leaf k h
  | l,        r        => node (nodeHash H l.hash r.hash) l r

/-- The halves of a tree that splits on key bit `d`. -/
def halves (d : Nat) : SmtTree → SmtTree × SmtTree
  | empty      => (empty, empty)
  | leaf k h   => if keyBit k d then (empty, leaf k h) else (leaf k h, empty)
  | node _ l r => (l, r)

/-- The tree holds no key but `key`. -/
def onlyKey (key : ByteArray) : SmtTree → Bool
  | empty      => true
  | leaf k _   => k == key
  | node _ _ _ => false

/-- **Set one key** of a tree of depth `d` to a value, or clear it.
    Only the halves the key falls in are rebuilt. -/
def set (H : ByteArray → ByteArray) (key : ByteArray) (v : Option ByteArray) :
    Nat → SmtTree → SmtTree
  | 0,     _ => single H key v
  | d + 1, t =>
    if t.onlyKey key then single H key v
    else
      let (l, r) := t.halves d
      if keyBit key d then join H l (set H key v d r) else join H (set H key v d l) r

/-- The tree of an entry list. -/
def ofEntries (H : ByteArray → ByteArray) : Nat → SmtEntries → SmtTree
  | _,     []           => empty
  | _,     [e]          => single H e.1 (some e.2)
  | 0,     _ :: _ :: _  => empty
  | d + 1, e :: f :: es =>
    join H (ofEntries H d (lowHalf d (e :: f :: es))) (ofEntries H d (highHalf d (e :: f :: es)))

variable {H : ByteArray → ByteArray}

/-! ## The tree of a list -/

/-- The tree of no entries. -/
@[simp] theorem ofEntries_nil (d : Nat) : ofEntries H d [] = empty := by cases d <;> rfl

/-- The tree of one entry. -/
@[simp] theorem ofEntries_singleton (d : Nat) (e : ByteArray × ByteArray) :
    ofEntries H d [e] = single H e.1 (some e.2) := by cases d <;> rfl

/-- The tree splits at every depth, for every entry list. -/
theorem ofEntries_succ (d : Nat) (entries : SmtEntries) :
    ofEntries H (d + 1) entries =
      join H (ofEntries H d (lowHalf d entries)) (ofEntries H d (highHalf d entries)) := by
  match entries with
  | []          => simp [join]
  | [e]         => cases hb : keyBit e.1 d <;> simp [lowHalf, highHalf, hb, single, join]
  | _ :: _ :: _ => rfl

/-- A tree's hash tells what the tree is: empty, one entry or more. -/
private def Tagged : SmtTree → Prop
  | empty      => True
  | leaf _ h   => h ≠ emptyHash ∧ floats h = true
  | node h _ _ => h ≠ emptyHash ∧ floats h = false

/-- A node's hash is tagged as one. -/
private theorem nodeHash_tagged (hH : Hash32 H) (a b : ByteArray) :
    nodeHash H a b ≠ emptyHash ∧ floats (nodeHash H a b) = false := by
  refine ⟨fun h => ?_, floats_nodeHash hH a b⟩
  have := floats_nodeHash hH a b
  rw [h, floats_emptyHash] at this
  cases this

/-- A list's tree is tagged. -/
private theorem tagged_ofEntries (hH : Hash32 H) :
    ∀ (d : Nat) (entries : SmtEntries), Tagged (ofEntries H d entries)
  | 0,     []          => trivial
  | 0,     [_]         => ⟨leafHash_ne_emptyHash hH _ _, floats_leafHash hH _ _⟩
  | 0,     _ :: _ :: _ => trivial
  | d + 1, entries     => by
    rw [ofEntries_succ]
    have hl := tagged_ofEntries hH d (lowHalf d entries)
    have hr := tagged_ofEntries hH d (highHalf d entries)
    revert hl hr
    generalize ofEntries H d (lowHalf d entries) = l
    generalize ofEntries H d (highHalf d entries) = r
    intro hl hr
    cases l <;> cases r <;>
      first | exact trivial | exact hl | exact hr | exact nodeHash_tagged hH _ _

/-- Joining trees joins their hashes. -/
private theorem hash_join {l r : SmtTree} (hl : Tagged l) (hr : Tagged r) :
    (join H l r).hash = joinHash H l.hash r.hash := by
  cases l <;> cases r <;> simp_all [join, hash, joinHash, Tagged, floats_emptyHash]

/-- **The tree's hash is the root.** -/
theorem hash_ofEntries (hH : Hash32 H) :
    ∀ (d : Nat) (entries : SmtEntries), (ofEntries H d entries).hash = smtRoot H d entries
  | 0,     []          => rfl
  | 0,     [_]         => rfl
  | 0,     _ :: _ :: _ => rfl
  | d + 1, entries     => by
    rw [ofEntries_succ, hash_join (tagged_ofEntries hH d _) (tagged_ofEntries hH d _),
      hash_ofEntries hH d, hash_ofEntries hH d, smtRoot_succ hH]

/-- The tree does not depend on the entries' order. -/
theorem ofEntries_perm :
    ∀ (d : Nat) (e e' : SmtEntries), e.Perm e' → BitsDistinctBelow d e →
      ofEntries H d e = ofEntries H d e'
  | 0, e, e', hp, hwf => by
    match e, length_le_one_of_bitsDistinctBelow_zero hwf with
    | [],  _ => rw [hp.symm.eq_nil]
    | [_], _ => rw [List.perm_singleton.mp hp.symm]
  | d + 1, e, e', hp, hwf => by
    rw [ofEntries_succ, ofEntries_succ,
      ofEntries_perm d (lowHalf d e) (lowHalf d e') (hp.filter _) hwf.low,
      ofEntries_perm d (highHalf d e) (highHalf d e') (hp.filter _) hwf.high]

/-! ## Setting an entry -/

/-- A join that is a leaf is one of its halves. -/
private theorem leaf_of_join {l r : SmtTree} {k h : ByteArray} (h_j : join H l r = leaf k h) :
    l = leaf k h ∨ r = leaf k h := by
  cases l <;> cases r <;> simp_all [join]

/-- A tree that is a leaf holds one of the list's keys. -/
private theorem key_of_ofEntries_leaf {k h : ByteArray} :
    ∀ (d : Nat) (entries : SmtEntries), ofEntries H d entries = leaf k h →
      ∃ e ∈ entries, e.1 = k
  | 0,     [],          h' => by cases h'
  | 0,     [e],         h' => by cases h'; exact ⟨e, by simp, rfl⟩
  | 0,     _ :: _ :: _, h' => by cases h'
  | d + 1, entries,     h' => by
    rw [ofEntries_succ] at h'
    rcases leaf_of_join h' with h' | h'
    · obtain ⟨e, he, h_k⟩ := key_of_ofEntries_leaf d _ h'
      exact ⟨e, (mem_lowHalf.mp he).1, h_k⟩
    · obtain ⟨e, he, h_k⟩ := key_of_ofEntries_leaf d _ h'
      exact ⟨e, (mem_highHalf.mp he).1, h_k⟩

/-- The halves of a list's tree are the trees of its halves. -/
private theorem halves_ofEntries (d : Nat) (entries : SmtEntries) :
    (ofEntries H (d + 1) entries).halves d =
      (ofEntries H d (lowHalf d entries), ofEntries H d (highHalf d entries)) := by
  have h_l : ∀ k h, ofEntries H d (lowHalf d entries) = leaf k h → keyBit k d = false := by
    intro k h h'
    obtain ⟨e, he, rfl⟩ := key_of_ofEntries_leaf d _ h'
    exact (mem_lowHalf.mp he).2
  have h_r : ∀ k h, ofEntries H d (highHalf d entries) = leaf k h → keyBit k d = true := by
    intro k h h'
    obtain ⟨e, he, rfl⟩ := key_of_ofEntries_leaf d _ h'
    exact (mem_highHalf.mp he).2
  rw [ofEntries_succ]
  revert h_l h_r
  generalize ofEntries H d (lowHalf d entries) = l
  generalize ofEntries H d (highHalf d entries) = r
  intro h_l h_r
  cases l <;> cases r <;> simp_all [join, halves]

/-- A tree with no other key becomes the one entry. -/
private theorem set_of_onlyKey {t : SmtTree} {key : ByteArray} (v : Option ByteArray) (d : Nat)
    (h : t.onlyKey key = true) : set H key v d t = single H key v := by
  cases d <;> simp [set, h]

/-- The shortcut of `set` is what descending gives. -/
private theorem set_succ (d : Nat) (t : SmtTree) (key : ByteArray) (v : Option ByteArray) :
    set H key v (d + 1) t =
      if keyBit key d then join H (t.halves d).1 (set H key v d (t.halves d).2)
      else join H (set H key v d (t.halves d).1) (t.halves d).2 := by
  rw [set]
  split
  · next h =>
    have h_none : set H key v d empty = single H key v := set_of_onlyKey v d rfl
    cases t with
    | empty => cases v <;> split <;> simp only [halves, h_none] <;> rfl
    | leaf k h' =>
      have h_self : set H key v d (leaf k h') = single H key v := set_of_onlyKey v d h
      obtain rfl : k = key := by simpa [onlyKey] using h
      cases h_b : keyBit k d <;> cases v <;>
        simp only [halves, h_b, Bool.false_eq_true, if_true, if_false, h_self] <;> rfl
    | node _ _ _ => cases h
  · rfl

/-- The entry list with one key set to a value, or cleared. -/
def setEntry (entries : SmtEntries) (key : ByteArray) (v : Option ByteArray) : SmtEntries :=
  (v.map (key, ·)).toList ++ entries.filter (·.1 ≠ key)

/-- What the changed list holds. -/
theorem mem_setEntry {entries : SmtEntries} {key : ByteArray} {v : Option ByteArray}
    {p : ByteArray × ByteArray} :
    p ∈ setEntry entries key v ↔ (p.1 = key ∧ v = some p.2) ∨ (p ∈ entries ∧ p.1 ≠ key) := by
  rw [setEntry, List.mem_append, List.mem_filter, decide_eq_true_iff]
  refine or_congr_left ?_
  cases v with
  | none   => simp
  | some w => simp [Prod.ext_iff, eq_comm]

/-- The changed list's keys are separated if the key is separated from
    the old ones. -/
theorem bitsDistinctBelow_setEntry {d : Nat} {entries : SmtEntries} {key : ByteArray}
    (v : Option ByteArray) (h_wf : BitsDistinctBelow d entries)
    (h_sep : SeparatedBelow d [(key, ())] entries) :
    BitsDistinctBelow d (setEntry entries key v) := by
  refine List.pairwise_append.mpr ⟨by cases v <;> simp, h_wf.sublist List.filter_sublist, ?_⟩
  intro a ha b hb
  obtain ⟨h_b, h_ne⟩ := List.mem_filter.mp hb
  have h_a : a.1 = key := by
    cases v with
    | none   => cases ha
    | some w => rw [List.mem_singleton.mp ha]
  refine Classical.byContradiction fun h_c => of_decide_eq_true h_ne ?_
  exact (h_sep (key, ()) List.mem_cons_self b h_b fun i hi =>
    Classical.byContradiction fun h_bit => h_c ⟨i, hi, h_a ▸ h_bit⟩).symm

/-- Clearing a key the list does not hold changes nothing. -/
private theorem setEntry_none {entries : SmtEntries} {key : ByteArray}
    (h : ∀ e ∈ entries, e.1 ≠ key) : setEntry entries key none = entries :=
  List.filter_eq_self.mpr fun e he => decide_eq_true (h e he)

/-- The changed list's left half. -/
private theorem lowHalf_setEntry (d : Nat) (entries : SmtEntries) (key : ByteArray)
    (v : Option ByteArray) :
    lowHalf d (setEntry entries key v) =
      setEntry (lowHalf d entries) key (if keyBit key d then none else v) := by
  unfold setEntry lowHalf
  rw [List.filter_append, List.filter_filter, List.filter_filter]
  congr 1
  · cases h_b : keyBit key d <;> cases v <;> simp [h_b]
  · exact List.filter_congr fun _ _ => Bool.and_comm _ _

/-- The changed list's right half. -/
private theorem highHalf_setEntry (d : Nat) (entries : SmtEntries) (key : ByteArray)
    (v : Option ByteArray) :
    highHalf d (setEntry entries key v) =
      setEntry (highHalf d entries) key (if keyBit key d then v else none) := by
  unfold setEntry highHalf
  rw [List.filter_append, List.filter_filter, List.filter_filter]
  congr 1
  · cases h_b : keyBit key d <;> cases v <;> simp [h_b]
  · exact List.filter_congr fun _ _ => Bool.and_comm _ _

/-- **Setting a key of a list's tree gives the changed list's tree.**
    Strategy: induction on the depth; the key falls in one half, where
    the hypothesis applies, and the other half does not mention it. -/
theorem set_ofEntries (key : ByteArray) (v : Option ByteArray) :
    ∀ (d : Nat) (entries : SmtEntries), SeparatedBelow d [(key, ())] entries →
      set H key v d (ofEntries H d entries) = ofEntries H d (setEntry entries key v)
  | 0, entries, h_sep => by
    have h_nil : entries.filter (·.1 ≠ key) = [] :=
      List.filter_eq_nil_iff.mpr fun e he h =>
        of_decide_eq_true h (h_sep (key, ()) List.mem_cons_self e he fun _ h => nomatch h).symm
    rw [setEntry, h_nil]
    cases v <;> rfl
  | d + 1, entries, h_sep => by
    rw [set_succ, halves_ofEntries, ofEntries_succ, lowHalf_setEntry, highHalf_setEntry]
    cases h_b : keyBit key d with
    | true =>
      have h_off : ∀ e ∈ lowHalf d entries, e.1 ≠ key := fun e he h => by
        rw [← h, (mem_lowHalf.mp he).2] at h_b; cases h_b
      have h_sub : SeparatedBelow d [(key, ())] (highHalf d entries) := by
        have h := h_sep.high; simpa [highHalf, h_b] using h
      simp only [if_true]
      rw [set_ofEntries key v d _ h_sub, setEntry_none h_off]
    | false =>
      have h_off : ∀ e ∈ highHalf d entries, e.1 ≠ key := fun e he h => by
        rw [← h, (mem_highHalf.mp he).2] at h_b; cases h_b
      have h_sub : SeparatedBelow d [(key, ())] (lowHalf d entries) := by
        have h := h_sep.low; simpa [lowHalf, h_b] using h
      simp only [Bool.false_eq_true, if_false]
      rw [set_ofEntries key v d _ h_sub, setEntry_none h_off]

end SmtTree
end FaultProof
end LegalKernel
