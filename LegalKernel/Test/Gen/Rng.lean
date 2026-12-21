-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


/-!
LegalKernel.Test.Gen.Rng — the deterministic pseudo-random source of
the mirror-differential generator (remediation plan §11.1 MX.1, Genesis Plan
§15D.9).

SplitMix64 over `UInt64`: a 64-bit state advanced by a fixed odd
increment and finalised by two xor-shift-multiply rounds.  It is not a
cryptographic generator and need not be one: what the corpus needs is
that a seed names one case list on every machine and every run, so a
failing case is reproduced by its seed alone, and that the draws are
spread well enough to reach the rare shapes the distribution test
checks for.  `Gen` threads the state through a `StateM`.
-/

namespace LegalKernel.Test.Gen

/-- The generator state: one SplitMix64 word. -/
structure Rng where
  /-- The current 64-bit state. -/
  state : UInt64
  deriving Repr, BEq

/-- The generator a seed names.  The seed is mixed once so that
    neighbouring seeds do not start on neighbouring streams. -/
def Rng.ofSeed (seed : Nat) : Rng := { state := UInt64.ofNat seed ^^^ 0x9E3779B97F4A7C15 }

/-- One SplitMix64 step: the next output word and the next state. -/
def Rng.next (g : Rng) : UInt64 × Rng :=
  let s := g.state + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), { state := s })

/-- A computation that draws from the generator. -/
abbrev Gen := StateM Rng

/-- Run a generator from a seed, discarding the final state. -/
def Gen.run' {α : Type} (m : Gen α) (seed : Nat) : α := (m.run (Rng.ofSeed seed)).1

/-- A raw 64-bit word. -/
def word : Gen UInt64 := modifyGet Rng.next

/-- A natural below `n` (`0` when `n = 0`).  Modulo bias is at most
    `n / 2^64`, irrelevant at the sizes drawn here. -/
def below (n : Nat) : Gen Nat := do
  if n = 0 then pure 0 else pure ((← word).toNat % n)

/-- A natural in `[lo, hi]`. -/
def range (lo hi : Nat) : Gen Nat := do pure (lo + (← below (hi + 1 - lo)))

/-- `true` with probability `num / den`. -/
def chance (num den : Nat) : Gen Bool := do pure ((← below den) < num)

/-- A uniformly chosen element of a non-empty list; `d` for the empty one. -/
def pick {α : Type} (d : α) (xs : List α) : Gen α := do
  pure (xs.getD (← below xs.length) d)

/-- A choice among weighted alternatives: each pair is a weight and a
    generator; the weights need not sum to anything in particular. -/
def weighted {α : Type} (d : Gen α) (alts : List (Nat × Gen α)) : Gen α := do
  let total := alts.foldl (fun acc p => acc + p.1) 0
  let r ← below total
  let rec go : List (Nat × Gen α) → Nat → Gen α
    | [], _ => d
    | (w, m) :: rest, r => if r < w then m else go rest (r - w)
  go alts r

/-- A sublist: each element kept independently with probability `num / den`. -/
def subset {α : Type} (num den : Nat) (xs : List α) : Gen (List α) :=
  xs.filterM fun _ => chance num den

/-- `n` independent draws. -/
def replicateGen {α : Type} (n : Nat) (m : Gen α) : Gen (List α) :=
  (List.range n).mapM fun _ => m

end LegalKernel.Test.Gen
