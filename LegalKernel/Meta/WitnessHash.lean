-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.Smt

/-!
# A hash the kernel can run

Remediation plan HP.4b.  The hash theorems assume `CollisionFreeOn S H`
on the finite list `S` of strings they hash.  The production hash is
opaque, so no such fact about it is provable, and the strings hashed
depend on the hash itself (a tree node hashes its children's hashes), so
a hash cannot be chosen after the list.  A witness therefore fixes a
hash first and checks the list it produces.

`checksumHash` is a polynomial checksum with 32-byte outputs, built from
`Nat` arithmetic the kernel runs natively.  It is no cryptographic hash:
its only job is to be collision-free on the short lists the witnesses
name, which `collisionFreeOn_checksumHash` reduces to one Boolean check.
-/

namespace LegalKernel.Meta

open LegalKernel.Bridge LegalKernel.FaultProof

/-- A byte string as a number: its bytes, each plus one, as base-257
    digits. -/
def digits : List UInt8 → Nat
  | []      => 0
  | x :: xs => x.toNat + 1 + 257 * digits xs

/-- Digits are at least one, so the number determines the string. -/
theorem digits_inj : ∀ {l m : List UInt8}, digits l = digits m → l = m
  | [],      [],      _ => rfl
  | [],      _ :: _,  h => by simp only [digits] at h; omega
  | _ :: _,  [],      h => by simp only [digits] at h; omega
  | x :: xs, y :: ys, h => by
    simp only [digits] at h
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    rw [UInt8.toNat_inj.mp (show x.toNat = y.toNat by omega),
      digits_inj (show digits xs = digits ys by omega)]

/-- The checksum: the string's number modulo `2 ^ 248`, so that it fits
    the 31 bytes the tree keeps. -/
def checksum (b : ByteArray) : Nat := digits b.data.toList % 2 ^ 248

/-- The low `k` little-endian bytes of a number. -/
def littleEndian : Nat → Nat → List UInt8
  | 0,     _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: littleEndian k (n / 256)

/-- `littleEndian k` has `k` bytes. -/
theorem littleEndian_length : ∀ k n, (littleEndian k n).length = k
  | 0,     _ => rfl
  | k + 1, _ => by simp [littleEndian, littleEndian_length k]

/-- The encoding determines numbers that fit it. -/
theorem littleEndian_inj : ∀ k {m n : Nat}, m < 256 ^ k → n < 256 ^ k →
    littleEndian k m = littleEndian k n → m = n
  | 0,     _, _, hm, hn, _ => by simp at hm hn; omega
  | k + 1, m, n, hm, hn, h => by
    simp only [littleEndian, List.cons.injEq] at h
    have h_low := congrArg UInt8.toNat h.1
    simp only [UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_mod] at h_low
    have h_high := littleEndian_inj k (by rw [Nat.pow_succ] at hm; omega)
      (by rw [Nat.pow_succ] at hn; omega) h.2
    omega

/-- The checksum fits 31 bytes. -/
theorem checksum_lt (b : ByteArray) : checksum b < 256 ^ 31 := Nat.mod_lt _ (by decide)

/-- **The witnesses' hash**: the checksum in 31 little-endian bytes, and
    its low byte again.  The tree branches on the last byte first, so
    the repeat is what makes two keys part near the root. -/
def checksumHash (b : ByteArray) : ByteArray :=
  ⟨(littleEndian 31 (checksum b) ++ littleEndian 1 (checksum b)).toArray⟩

/-- Its outputs are 32 bytes. -/
theorem checksumHash_size : Hash32 checksumHash := fun b => by
  show (littleEndian 31 (checksum b) ++ littleEndian 1 (checksum b)).toArray.size = 32
  rw [List.size_toArray, List.length_append, littleEndian_length, littleEndian_length]

/-- The 31 bytes the tree keeps determine the checksum. -/
theorem checksum_eq_of_cutHash_eq {x y : ByteArray}
    (h : cutHash checksumHash x = cutHash checksumHash y) : checksum x = checksum y := by
  refine littleEndian_inj 31 (checksum_lt x) (checksum_lt y) ?_
  have h_cut : ∀ b, (cutHash checksumHash b).data.toList = littleEndian 31 (checksum b) := by
    intro b
    simp [cutHash, checksumHash, ByteArray.data_extract, littleEndian_length]
    exact List.dropLast_concat
  rw [← h_cut, ← h_cut, h]

/-! ## The check

Comparing two hashes evaluates both strings, so a naive check over all
pairs evaluates each string once per pair.  `withDigits` evaluates each
string once, to a literal, and the pairs compare literals. -/

/-- Pass a number on as a literal: the match makes the kernel evaluate
    it first. -/
def evaluated {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0     => k 0
  | m + 1 => k (m + 1)

/-- `evaluated` is application. -/
theorem evaluated_eq {α : Type} (n : Nat) (k : Nat → α) : evaluated n k = k n := by
  cases n <;> rfl

/-- Pass on each string's number, evaluated. -/
def withDigits {α : Type} : List ByteArray → (List Nat → α) → α
  | [],      k => k []
  | x :: xs, k => evaluated (digits x.data.toList) fun n => withDigits xs fun l => k (n :: l)

/-- `withDigits` is the map it says it is. -/
theorem withDigits_eq {α : Type} : ∀ (S : List ByteArray) (k : List Nat → α),
    withDigits S k = k (S.map fun x => digits x.data.toList)
  | [],      _ => rfl
  | x :: xs, k => by rw [withDigits, evaluated_eq, withDigits_eq xs]; rfl

/-- No two different strings of the list share a checksum. -/
def checksumsSeparate (S : List ByteArray) : Bool :=
  withDigits S fun l => l.all fun m => l.all fun n =>
    m == n || !(m % 2 ^ 248 == n % 2 ^ 248)

/-- **`checksumHash` is collision-free on a list that passes the
    check**, already in the 31 bytes the tree keeps. -/
theorem collisionFreeOn_checksumHash {S : List ByteArray} (h : checksumsSeparate S = true) :
    CollisionFreeOn S (cutHash checksumHash) := by
  intro x hx y hy h_eq
  rw [checksumsSeparate, withDigits_eq, List.all_eq_true] at h
  have h_xy := List.all_eq_true.mp (h _ (List.mem_map_of_mem hx)) _ (List.mem_map_of_mem hy)
  have h_mod : digits x.data.toList % 2 ^ 248 = digits y.data.toList % 2 ^ 248 :=
    checksum_eq_of_cutHash_eq h_eq
  rw [h_mod] at h_xy
  exact ByteArray.ext (Array.toList_inj.mp (digits_inj (by simpa using h_xy)))

end LegalKernel.Meta
