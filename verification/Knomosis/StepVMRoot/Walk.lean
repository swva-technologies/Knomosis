-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Climb
import Mathlib.Data.Nat.Bitwise

/-!
Knomosis.StepVMRoot.Walk: the walk of `SmtMultiVerifier.roots` over words,
in two forms (MV.1b).

`runCells` is the code's: the cells from left to right, with a stack of
pending left halves.  `walkCells` is the specification's: a recursion that
splits the cells as the tree does.  `run_eq_walk` proves them equal on cells in
path order.
-/

namespace Knomosis.StepVMRoot

open Jaune Knomosis.Evm

/-- An opened cell: its path, and its hashes before and after. -/
structure Cell where
  /-- The key, bit `d` of the word being level `d`. -/
  path : U256
  /-- The hash before. -/
  pre : U256
  /-- The hash after. -/
  post : U256

/-- A left half that waits for its right half, with the level where they meet. -/
abbrev Pending := Nat × U256 × U256

variable (gap : Nat → U256)

/-- `k` levels up from `lvl`, one gap each, from gap `g` on.  `none` is the lone leaf that the
strict walk refuses. -/
def rise (path : U256) : Nat → Nat → Nat → U256 → U256 → Option (U256 × U256)
  | 0, _, _, pre, post => some (pre, post)
  | k + 1, lvl, g, pre, post =>
    if pre = 0 ∧ gap g ≠ 0 ∧ Floats (gap g) then none
    else rise path k (lvl + 1) (g + 1) (side path lvl (gap g) pre) (side path lvl (gap g) post)

/-! ### The code's walk -/

/-- The level where a cell meets the next one, or the root's. -/
def endOf (path : U256) : List Cell → Nat
  | [] => 256
  | c :: _ => (path.toNat ^^^ c.path.toNat).log2

/-- One cell's hashes from level `lvl` to `e`, joined with the pending halves on the way, and
pending in turn. -/
def settle (path : U256) (e : Nat) :
    List Pending → Nat → Nat → U256 → U256 → Option (Nat × List Pending)
  | [], lvl, g, pre, post =>
    (rise gap path (e - lvl) lvl g pre post).map fun r => (g + (e - lvl), [(e, r)])
  | (l, a, b) :: P, lvl, g, pre, post =>
    if l < e then
      (rise gap path (l - lvl) lvl g pre post).bind fun r =>
        settle path e P (l + 1) (g + (l - lvl)) (join a r.1) (join b r.2)
    else (rise gap path (e - lvl) lvl g pre post).map fun r =>
      (g + (e - lvl), (e, r) :: (l, a, b) :: P)

/-- **The code's walk**: the cells from left to right. -/
def runCells : List Cell → List Pending → Nat → Option (Nat × List Pending)
  | [], P, g => some (g, P)
  | c :: cs, P, g =>
    (settle gap c.path (endOf c.path cs) P 0 g c.pre c.post).bind fun r => runCells cs r.2 r.1

/-! ### The specification's walk -/

/-- The cells in the left half of level `d`. -/
def lows (d : Nat) (cs : List Cell) : List Cell := cs.filter fun c => !c.path.toNat.testBit d

/-- The cells in its right half. -/
def highs (d : Nat) (cs : List Cell) : List Cell := cs.filter fun c => c.path.toNat.testBit d

/-- One level up beside a gap. -/
def beside (right : Bool) (r : Nat × U256 × U256) : Option (Nat × U256 × U256) :=
  if r.2.1 = 0 ∧ gap r.1 ≠ 0 ∧ Floats (gap r.1) then none
  else if right then some (r.1 + 1, join (gap r.1) r.2.1, join (gap r.1) r.2.2)
  else some (r.1 + 1, join r.2.1 (gap r.1), join r.2.2 (gap r.1))

/-- **The specification's walk**: split where the tree does.  It returns the next gap, and the
subtree's roots before and after. -/
def walkCells : Nat → List Cell → Nat → Option (Nat × U256 × U256)
  | _, [], _ => none
  | 0, [c], g => some (g, c.pre, c.post)
  | 0, _ :: _ :: _, _ => none
  | d + 1, c :: cs, g =>
    if lows d (c :: cs) = [] then (walkCells d (highs d (c :: cs)) g).bind (beside gap true)
    else if highs d (c :: cs) = [] then
      (walkCells d (lows d (c :: cs)) g).bind (beside gap false)
    else (walkCells d (lows d (c :: cs)) g).bind fun l =>
      (walkCells d (highs d (c :: cs)) l.1).map fun r => (r.1, join l.2.1 r.2.1, join l.2.2 r.2.2)

/-- One level of it. -/
theorem walkCells_succ {d g : Nat} {cs : List Cell} (h : cs ≠ []) : walkCells gap (d + 1) cs g =
    if lows d cs = [] then (walkCells gap d (highs d cs) g).bind (beside gap true)
    else if highs d cs = [] then (walkCells gap d (lows d cs) g).bind (beside gap false)
    else (walkCells gap d (lows d cs) g).bind fun l =>
      (walkCells gap d (highs d cs) l.1).map fun r => (r.1, join l.2.1 r.2.1, join l.2.2 r.2.2) := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs => rw [walkCells]

/-! ### They are equal -/

/-- The cells of one subtree of height `d`: they agree from level `d` on, and ascend. -/
def Bucket (d : Nat) (cs : List Cell) : Prop :=
  cs.Pairwise fun a b => a.path.toNat < b.path.toNat ∧
    ∀ i, d ≤ i → a.path.toNat.testBit i = b.path.toNat.testBit i

/-- The rest of the code's walk, from a cell's hashes at level `d`. -/
def finish (path : U256) (rs : List Cell) (P : List Pending) (d : Nat)
    (r : Nat × U256 × U256) : Option (Nat × List Pending) :=
  (settle gap path (endOf path rs) P d r.1 r.2.1 r.2.2).bind fun r => runCells gap rs r.2 r.1

/-- Where two paths part. -/
theorem log2_xor {a b d : Nat} (hd : a.testBit d ≠ b.testBit d)
    (h : ∀ i, d + 1 ≤ i → a.testBit i = b.testBit i) : (a ^^^ b).log2 = d := by
  have hb : (a ^^^ b).testBit d = true := by
    rw [Nat.testBit_xor]; cases ha : a.testBit d <;> cases hb : b.testBit d <;> simp_all
  have hne : a ^^^ b ≠ 0 := fun e => by rw [e, Nat.zero_testBit] at hb; cases hb
  refine (Nat.log2_eq_iff hne).2 ⟨Nat.ge_two_pow_of_testBit hb, Nat.lt_pow_two_of_testBit _ ?_⟩
  intro i hi
  rw [Nat.testBit_xor, h i hi, Bool.xor_self]

/-- A bucket is its left half and then its right half. -/
theorem Bucket.split {d : Nat} {cs : List Cell} (h : Bucket (d + 1) cs) :
    cs = lows d cs ++ highs d cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    by_cases hc : c.path.toNat.testBit d
    · have hall : ∀ b ∈ cs, b.path.toNat.testBit d = true := by
        intro b hb
        by_contra hn
        have := Nat.lt_of_testBit d (Bool.eq_false_iff.2 hn) hc
          fun j hj => ((h1 b hb).2 j hj).symm
        exact absurd (h1 b hb).1 (by omega)
      rw [show lows d (c :: cs) = [] from List.filter_eq_nil_iff.2 (by
          intro b hb; rcases List.mem_cons.1 hb with rfl | hb <;> simp [*]),
        show highs d (c :: cs) = c :: cs from List.filter_eq_self.2 (by
          intro b hb; rcases List.mem_cons.1 hb with rfl | hb <;> simp [*])]
      rfl
    · have := ih h2
      simp only [lows, highs, List.filter_cons, hc] at this ⊢
      simpa using this

/-- The left half is a bucket of the level below. -/
theorem Bucket.lows {d : Nat} {cs : List Cell} (h : Bucket (d + 1) cs) :
    Bucket d (lows d cs) := by
  refine (List.pairwise_filter.2 (List.Pairwise.imp ?_ h))
  intro a b hab ha hb
  refine ⟨hab.1, fun i hi => ?_⟩
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · simp_all
  · exact hab.2 i hi

/-- So is the right half. -/
theorem Bucket.highs {d : Nat} {cs : List Cell} (h : Bucket (d + 1) cs) :
    Bucket d (highs d cs) := by
  refine (List.pairwise_filter.2 (List.Pairwise.imp ?_ h))
  intro a b hab ha hb
  refine ⟨hab.1, fun i hi => ?_⟩
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · simp_all
  · exact hab.2 i hi

/-- A cell that is where it waits. -/
theorem settle_here {path : U256} {e g : Nat} {P : List Pending} {pre post : U256}
    (hP : ∀ p ∈ P, e ≤ p.1) : settle gap path e P e g pre post = some (g, (e, pre, post) :: P) := by
  cases P with
  | nil => simp [settle, rise]
  | cons p P =>
    have := hP p (by simp)
    simp [settle, rise, Nat.not_lt.2 this]

/-- One level of a settling cell, where nothing meets it. -/
theorem finish_up {path : U256} {rs : List Cell} {P : List Pending} {d : Nat}
    {r : Nat × U256 × U256} (he : d + 1 ≤ endOf path rs) (hP : ∀ p ∈ P, d + 1 ≤ p.1) :
    finish gap path rs P d r =
      (beside gap (path.toNat.testBit d) r).bind (finish gap path rs P (d + 1)) := by
  obtain ⟨g, pre, post⟩ := r
  unfold finish
  generalize endOf path rs = e at he
  have hrise (l : Nat) (hl : d + 1 ≤ l) : rise gap path (l - d) d g pre post =
      (beside gap (path.toNat.testBit d) (g, pre, post)).bind fun r =>
        rise gap path (l - (d + 1)) (d + 1) (g + 1) r.2.1 r.2.2 := by
    rw [show l - d = l - (d + 1) + 1 by omega, rise, beside]
    by_cases h : pre = 0 ∧ gap g ≠ 0 ∧ Floats (gap g)
    · simp only [ite_eq_left h, Option.bind_none]
    · simp only [ite_eq_right h]
      cases hb : path.toNat.testBit d <;> simp [side, hb]
  have hg (r) (h : beside gap (path.toNat.testBit d) (g, pre, post) = some r) : r.1 = g + 1 := by
    simp only [beside] at h
    split at h
    · cases h
    · split at h <;> cases h <;> rfl
  cases P with
  | nil =>
    simp only [settle, hrise e he]
    cases hb : beside gap (path.toNat.testBit d) (g, pre, post) with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, hg r hb, show g + (e - d) = g + 1 + (e - (d + 1)) by omega]
  | cons p P =>
    obtain ⟨l, a, b⟩ := p
    have hl : d + 1 ≤ l := hP _ List.mem_cons_self
    simp only [settle, hrise e he, hrise l hl]
    cases hb : beside gap (path.toNat.testBit d) (g, pre, post) with
    | none => split <;> rfl
    | some r =>
      simp only [Option.bind_some, hg r hb, show g + (e - d) = g + 1 + (e - (d + 1)) by omega,
        show g + (l - d) = g + 1 + (l - (d + 1)) by omega]

/-- **The code's walk over a subtree's cells** is the specification's walk of the subtree, and then
the rest of the code's walk from there. -/
theorem run_bucket : ∀ (d : Nat) (cs rs : List Cell) (P : List Pending) (g : Nat) (h : cs ≠ []),
    Bucket d cs → d ≤ endOf (cs.getLast h).path rs → (∀ p ∈ P, d ≤ p.1) →
    runCells gap (cs ++ rs) P g =
      (walkCells gap d cs g).bind (finish gap (cs.getLast h).path rs P d) := by
  intro d
  induction d with
  | zero =>
    intro cs rs P g h hc he hP
    match cs, h with
    | [c], _ => rfl
    | a :: b :: _, _ =>
      have h := (List.pairwise_cons.1 hc).1 b (by simp)
      have := Nat.eq_of_testBit_eq fun i => h.2 i (Nat.zero_le i)
      omega
  | succ d ih =>
    intro cs rs P g h hc he hP
    have hs := hc.split
    have hlast (hh : highs d cs ≠ []) : cs.getLast h = (highs d cs).getLast hh := by
      conv_lhs => rw [List.getLast_congr h (by simp [hh]) hs, List.getLast_append_of_ne_nil _ hh]
    have hP' : ∀ p ∈ P, d ≤ p.1 := fun p hp => Nat.le_of_succ_le (hP p hp)
    rw [walkCells_succ gap h]
    split
    · -- the right half only
      rename_i hl
      have hh : cs = highs d cs := by rw [hl] at hs; exact hs
      have hne : highs d cs ≠ [] := by rw [← hh]; exact h
      have hbit : (cs.getLast h).path.toNat.testBit d = true := by
        have := List.getLast_mem hne
        rw [← hlast hne] at this
        exact (List.mem_filter.1 this).2
      rw [show runCells gap (cs ++ rs) P g = runCells gap (highs d cs ++ rs) P g by rw [← hh]]
      rw [ih _ rs P g hne hc.highs (by rw [← hlast hne]; omega) hP', ← hlast hne,
        Option.bind_assoc]
      congr 1; funext r
      rw [finish_up gap he hP, hbit]
    split
    · -- the left half only
      rename_i hl hh
      have hl' : cs = lows d cs := by rw [hh, List.append_nil] at hs; exact hs
      have hne : lows d cs ≠ [] := hl
      have hll : cs.getLast h = (lows d cs).getLast hne := List.getLast_congr h hne hl'
      have hbit : (cs.getLast h).path.toNat.testBit d = false := by
        have := List.getLast_mem hne
        rw [← hll] at this
        simpa using (List.mem_filter.1 this).2
      rw [show runCells gap (cs ++ rs) P g = runCells gap (lows d cs ++ rs) P g by rw [← hl']]
      rw [ih _ rs P g hne hc.lows (by rw [← hll]; omega) hP', ← hll, Option.bind_assoc]
      congr 1; funext r
      rw [finish_up gap he hP, hbit]
    · -- both halves
      rename_i hl hh
      have hmeet : endOf ((lows d cs).getLast hl).path (highs d cs ++ rs) = d := by
        have ha := List.getLast_mem hl
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hh
        have hb : x ∈ highs d cs := by rw [hx]; simp
        rw [hx, List.cons_append, endOf]
        refine log2_xor ?_ ?_
        · have h1 := (List.mem_filter.1 ha).2
          have h2 := (List.mem_filter.1 hb).2
          intro e
          rw [e, h2] at h1
          cases h1
        · have hc' := hc
          rw [Bucket, hs, List.pairwise_append] at hc'
          exact (hc'.2.2 _ ha _ hb).2
      rw [show runCells gap (cs ++ rs) P g = runCells gap (lows d cs ++ (highs d cs ++ rs)) P g by
          rw [← List.append_assoc, ← hs],
        ih _ _ P g hl hc.lows (by rw [hmeet]) hP', Option.bind_assoc]
      congr 1; funext l
      rw [finish, hmeet, settle_here gap hP', Option.bind_some,
        ih _ rs _ l.1 hh hc.highs (by rw [← hlast hh]; omega)
          (fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; exacts [le_rfl, hP' p hp]),
        ← hlast hh, Option.bind_map]
      congr 1; funext r
      simp only [finish, settle, Nat.sub_self, rise, Function.comp, Option.bind_some, Nat.add_zero,
        ite_eq_left (show d < endOf (cs.getLast h).path rs by omega)]

/-- **The code's walk of the whole tree** leaves the specification's roots, alone. -/
theorem run_eq_walk {cs : List Cell} (h : cs ≠ []) (hc : Bucket 256 cs) :
    runCells gap cs [] 0 =
      (walkCells gap 256 cs 0).map fun r => (r.1, [(256, r.2.1, r.2.2)]) := by
  have := run_bucket gap 256 cs [] [] 0 h hc (by simp [endOf]) (by simp)
  rw [List.append_nil] at this
  rw [this, Option.map_eq_bind]
  refine congrArg (Option.bind _) (funext fun r => ?_)
  rw [finish, endOf, settle_here gap (by simp)]
  simp only [Option.bind_some, runCells, Function.comp]

end Knomosis.StepVMRoot
