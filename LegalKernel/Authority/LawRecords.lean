-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Agents.State
import Std.Data.DTreeMap.Lemmas

/-!
# LegalKernel.Authority.LawRecords — the records of the newer laws, in one map

Genesis Plan §8.14; design `docs/planning/agent_laws_design.md` §9.  A key
says what lies at it, so one map holds every kind of record.  A new family of
laws adds its keys here, and has a state, a reader and a writer.

This module is not part of the trusted computing base.
-/

namespace LegalKernel

/-- Two 8-byte halves of a word determine each other. -/
theorem halves_inj {a b c d : UInt64} :
    a.toNat * 18446744073709551616 + b.toNat = c.toNat * 18446744073709551616 + d.toNat ↔
      a = c ∧ b = d := by
  have := b.toNat_lt; have := d.toNat_lt
  rw [← UInt64.toNat_inj, ← UInt64.toNat_inj]
  omega

namespace Authority

open LegalKernel.Governance (RoomId)

/-- Where a record of the newer laws lies. -/
inductive LawKey
  /-- Who acts for a room.  Cell kind 27. -/
  | agent (room : RoomId)
  /-- A room's budget.  Cell kind 28. -/
  | allowance (room : RoomId) (number : UInt64)
  /-- A room's open payment to all members.  Cell kind 29. -/
  | shares (room : RoomId)
  /-- The last such payment that a member had its share of.  Cell kind 30. -/
  | lastShare (room : RoomId) (member : ActorId)
  deriving Repr, DecidableEq

namespace LawKey

/-- The cell kind of a key. -/
def kind : LawKey → Nat
  | .agent _       => 27
  | .allowance _ _ => 28
  | .shares _      => 29
  | .lastShare _ _ => 30

/-- A key as the two words of its cell. -/
def parts : LawKey → Nat × Nat
  | .agent r       => (r.toNat, 0)
  | .allowance r n => (r.toNat * 2 ^ 64 + n.toNat, 0)
  | .shares r      => (r.toNat, 0)
  | .lastShare r a => (r.toNat, a.toNat)

/-- What lies at a key. -/
abbrev Value : LawKey → Type
  | .agent _       => Agents.Agent
  | .allowance _ _ => Agents.Allowance
  | .shares _      => Agents.Shares
  | .lastShare _ _ => Governance.ProposalId

/-- The kinds of these records follow those of the older ones. -/
theorem kind_range (k : LawKey) : 27 ≤ k.kind ∧ k.kind < 256 := by
  cases k <;> simp [kind]

/-- A key's words hold it. -/
theorem parts_lt (k : LawKey) : k.parts.1 < 256 ^ 32 ∧ k.parts.2 < 256 ^ 32 := by
  cases k <;> simp only [parts]
  case agent r | shares r => have := r.toNat_lt; omega
  case allowance r n => have := r.toNat_lt; have := n.toNat_lt; omega
  case lastShare r a => have := r.toNat_lt; have := a.toNat_lt; omega

/-- The kind and the words name the key. -/
theorem ext {k k' : LawKey} (h : k.kind = k'.kind) (h' : k.parts = k'.parts) : k = k' := by
  cases k <;> cases k' <;>
    simp_all [kind, parts, Prod.ext_iff, UInt64.toNat_inj, halves_inj]

/-- Keys in the order of their kinds and words. -/
def order : LawKey → LawKey → Ordering :=
  compareLex (compareOn kind) (compareLex (compareOn (·.parts.1)) (compareOn (·.parts.2)))

instance : Std.TransCmp order := inferInstanceAs (Std.TransCmp (compareLex _ (compareLex _ _)))

instance : Std.LawfulEqCmp order where
  eq_of_compare h := by
    simp only [order, compareLex, compareOn, Ordering.then_eq_eq, Std.LawfulEqOrd.compare_eq_iff_eq] at h
    exact ext h.1 (Prod.ext h.2.1 h.2.2)

end LawKey

/-- The records of the newer laws. -/
abbrev LawRecords := Std.DTreeMap LawKey LawKey.Value LawKey.order

namespace LawRecords

instance : Repr LawRecords where
  reprPrec _ _ := "⟨law records⟩"

/-- Put a record at a key, or take it out. -/
def put (s : LawRecords) (k : LawKey) : Option k.Value → LawRecords
  | some v => s.insert k v
  | none   => s.erase k

/-- A record reads back. -/
theorem put_self (s : LawRecords) (k : LawKey) (v : Option k.Value) : (s.put k v).get? k = v := by
  cases v <;> simp [put]

/-- And the others stay. -/
theorem put_ne (s : LawRecords) {k k' : LawKey} (v : Option k.Value) (h : k' ≠ k) :
    (s.put k v).get? k' = s.get? k' := by
  have : k.order k' ≠ .eq := fun he => h (Std.LawfulEqCmp.eq_of_compare he).symm
  cases v <;> simp [put, Std.DTreeMap.get?_insert, Std.DTreeMap.get?_erase, this]

/-- **Write the records at some keys**, and nothing else. -/
def write (s : LawRecords) (ks : List LawKey) (v : (k : LawKey) → Option k.Value) : LawRecords :=
  ks.foldl (fun s k => s.put k (v k)) s

/-- What is there afterwards. -/
theorem get?_write (v : (k : LawKey) → Option k.Value) (k : LawKey) (ks : List LawKey) :
    ∀ s : LawRecords, (s.write ks v).get? k = if k ∈ ks then v k else s.get? k := by
  induction ks with
  | nil => intro s; simp [write]
  | cons a ks ih =>
    intro s
    refine (ih (s.put a (v a))).trans ?_
    by_cases h : k ∈ ks
    · simp [h]
    · by_cases ha : k = a
      · subst ha; simp [h, put_self]
      · simp [h, ha, put_ne _ _ ha]

end LawRecords
end Authority
end LegalKernel
