-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.Vacuity
import LegalKernel.Meta.WitnessHash
import LegalKernel.Bridge.WithdrawalRoot
import LegalKernel.FaultProof.HonestPreimages
import LegalKernel.FaultProof.MultiProof

/-!
# Non-vacuity witnesses for the hash headlines

Remediation plan HP.4b.  Every headline here assumes a hash that does
not collide on the strings the theorem hashes.  Each witness runs the
theorem's own objects (a wrap, a withdrawal proof, a tree, a state root)
under `checksumHash` and has the kernel check that hypothesis along with
the rest.
-/

namespace LegalKernel.Meta.Witnesses

open LegalKernel LegalKernel.Authority LegalKernel.Encoding
open LegalKernel.FaultProof LegalKernel.Bridge

set_option maxRecDepth 100000

/-- `collisionFreeOn_checksumHash`, checked by the kernel. -/
macro "separate" : term => `(collisionFreeOn_checksumHash (by decide +kernel))

/-- The message actor 1 signs to send 3 units to actor 2. -/
def sampleMessage : Eip712Message := ⟨.transfer 0 1 2 3, 1, 0, emptyHash⟩

/-- One message wraps to one string. -/
@[witness_for eip712Wrap_injective]
theorem eip712Wrap_injective_witness : witness_type% eip712Wrap_injective :=
  ⟨checksumHash, checksumHash_size, sampleMessage, sampleMessage, emptyHash,
   collisionFreeOn_of_cutHash separate, rfl, trivial⟩

/-- Two pending withdrawals. -/
def twoWithdrawals : BridgeState :=
  let w : PendingWithdrawal := ⟨0, EthAddress.zero, 5, 0, 0⟩
  { BridgeState.empty with
    pending := ((∅ : Std.TreeMap _ _ _).insert 0 w).insert 1 { w with wdId := 1 } }

/-- The honest proof of the first of two withdrawals. -/
@[witness_for verifyProof_sound]
theorem verifyProof_sound_witness : witness_type% verifyProof_sound :=
  ⟨checksumHash, checksumHash_size, twoWithdrawals, constructProof checksumHash twoWithdrawals 0,
   collisionFreeOn_of_cutHash separate, rfl, by unfold siblingsHaveMatchingSizes; decide +kernel,
   by decide +kernel, trivial⟩

/-! ## Trees -/

/-- A 32-byte key whose last byte, the first the tree branches on, is
    `n`. -/
def key (n : UInt8) : ByteArray := ⟨(List.replicate 31 0 ++ [n]).toArray⟩

/-- A tree entry holding the one byte `v` at `key n`. -/
def entry (n v : UInt8) : ByteArray × ByteArray := (key n, ⟨#[v]⟩)

/-- What `key n` opens to when the tree holds `v` there. -/
def opening (n v : UInt8) : OpenedCell := (key n, some (checksumHash ⟨#[v]⟩))

/-- Three entries, in different quarters of the tree. -/
def threeEntries : SmtEntries := [entry 0x00 10, entry 0x81 20, entry 0x42 30]

/-- Keys the kernel finds different are separated. -/
theorem bitsDistinct_of_decide {α : Type} {l : List (ByteArray × α)}
    (h_size : ∀ p ∈ l, p.1.size = 32) (h : l.Pairwise (fun a b => a.1 ≠ b.1)) :
    BitsDistinctBelow smtDepth l := bitsDistinctBelow_of_keys_pairwise_ne h_size h

/-- The keys of the three entries are separated. -/
theorem threeEntries_distinct : BitsDistinctBelow smtDepth threeEntries :=
  bitsDistinct_of_decide (by decide) (by decide)

/-- One entry list and its reverse have one root. -/
@[witness_for smtRoot_perm_of_eq_under_collision_free]
theorem smtRoot_perm_of_eq_under_collision_free_witness :
    witness_type% smtRoot_perm_of_eq_under_collision_free :=
  ⟨checksumHash, checksumHash_size, smtDepth, threeEntries, threeEntries.reverse,
   threeEntries_distinct, bitsDistinct_of_decide (by decide) (by decide),
   by decide, by decide, separate, by decide +kernel, trivial⟩

/-- `key 0x00` holds a value and `key 0xC3` holds none. -/
def presentAndAbsent : List OpenedCell := [opening 0x00 10, (key 0xC3, none)]

/-- Both opened cells are the tree's. -/
theorem presentAndAbsent_opens : ∀ o ∈ presentAndAbsent, Opens checksumHash threeEntries o := by
  intro o ho
  rcases List.mem_cons.mp ho with rfl | ho
  · exact ⟨⟨#[10]⟩, by decide, rfl⟩
  · rw [List.mem_singleton.mp ho]
    intro v hv
    have : key 0xC3 ∈ threeEntries.map Prod.fst := List.mem_map_of_mem hv
    exact absurd this (by decide)

/-- An honest proof against a tree is collision-free with it, given one
    check of the tree's own strings. -/
theorem honest_collisionFree {entries : SmtEntries} {opened : List OpenedCell}
    (h_ne : opened ≠ []) (h_open : ∀ o ∈ opened, Opens checksumHash entries o)
    (h_do : BitsDistinctBelow smtDepth opened) (h_de : BitsDistinctBelow smtDepth entries)
    (h_ko : ∀ o ∈ opened, o.1.size = 32) (h_ke : ∀ e ∈ entries, e.1.size = 32)
    (h : checksumsSeparate
      (smtPreimages checksumHash smtDepth entries ++ floatPairs checksumHash entries) = true) :
    CollisionFreeOn ((proveCells checksumHash entries opened).preimages checksumHash opened ++
      smtPreimages checksumHash smtDepth entries) (cutHash checksumHash) :=
  (collisionFreeOn_checksumHash h).mono fun x hx => (List.mem_append.mp hx).elim
    (preimages_proveCells_subset checksumHash_size h_ne h_open h_do h_de h_ko h_ke x)
    (List.mem_append_left _)

/-- The honest proof of a present and an absent cell. -/
@[witness_for SmtMultiProof.opens_of_root]
theorem opens_of_root_witness : witness_type% SmtMultiProof.opens_of_root :=
  have h_do := bitsDistinct_of_decide (l := presentAndAbsent) (by decide) (by decide)
  ⟨checksumHash, checksumHash_size, proveCells checksumHash threeEntries presentAndAbsent,
   threeEntries, presentAndAbsent,
   SmtMultiProof.root_proveCells checksumHash_size true _ _ (by decide) presentAndAbsent_opens
     h_do threeEntries_distinct (by decide) (by decide),
   threeEntries_distinct, by decide, by decide,
   honest_collisionFree (by decide) presentAndAbsent_opens h_do threeEntries_distinct (by decide)
     (by decide) (by decide +kernel), trivial⟩

/-- The present cell alone. -/
theorem present_opens : ∀ o ∈ [opening 0x00 10], Opens checksumHash threeEntries o :=
  fun o ho => presentAndAbsent_opens o (by rw [List.mem_singleton.mp ho]; exact List.mem_cons_self)

/-- Two proofs that open `key 0x00`, one of them with the absent cell
    beside it. -/
@[witness_for SmtMultiProof.opened_unique]
theorem opened_unique_witness : witness_type% SmtMultiProof.opened_unique :=
  have h_do := bitsDistinct_of_decide (l := presentAndAbsent) (by decide) (by decide)
  have h_do' := bitsDistinct_of_decide (l := [opening 0x00 10]) (by decide) (by decide)
  ⟨checksumHash, checksumHash_size, proveCells checksumHash threeEntries presentAndAbsent,
   proveCells checksumHash threeEntries [opening 0x00 10],
   smtRoot checksumHash smtDepth threeEntries, presentAndAbsent, [opening 0x00 10],
   SmtMultiProof.root_proveCells checksumHash_size true _ _ (by decide) presentAndAbsent_opens
     h_do threeEntries_distinct (by decide) (by decide),
   SmtMultiProof.root_proveCells checksumHash_size true _ _ (by decide) present_opens
     h_do' threeEntries_distinct (by decide) (by decide),
   by decide, by decide,
   (collisionFreeOn_checksumHash (S := smtPreimages checksumHash smtDepth threeEntries ++
      floatPairs checksumHash threeEntries) (by decide +kernel)).mono
     fun x hx => (List.mem_append.mp hx).elim
       (preimages_proveCells_subset checksumHash_size (by decide) presentAndAbsent_opens h_do
         threeEntries_distinct (by decide) (by decide) x)
       (preimages_proveCells_subset checksumHash_size (by decide) present_opens h_do'
         threeEntries_distinct (by decide) (by decide) x),
   key 0x00, some (checksumHash ⟨#[10]⟩), some (checksumHash ⟨#[10]⟩),
   List.mem_cons_self, List.mem_cons_self, trivial⟩

/-- The honest proof of one cell, whose value then changes. -/
@[witness_for SmtMultiProof.root_of_agree]
theorem root_of_agree_witness : witness_type% SmtMultiProof.root_of_agree :=
  have h_do := bitsDistinct_of_decide (l := [opening 0x00 10]) (by decide) (by decide)
  ⟨checksumHash, checksumHash_size, proveCells checksumHash threeEntries [opening 0x00 10],
   threeEntries, [entry 0x00 11, entry 0x81 20, entry 0x42 30], [opening 0x00 10],
   [opening 0x00 11],
   SmtMultiProof.root_proveCells checksumHash_size true _ _ (by decide) present_opens h_do
     threeEntries_distinct (by decide) (by decide),
   by decide, threeEntries_distinct, bitsDistinct_of_decide (by decide) (by decide), by decide,
   by decide, by decide, by decide,
   fun o ho => by rw [List.mem_singleton.mp ho]; exact ⟨⟨#[11]⟩, by decide, rfl⟩,
   fun p hp => by
     have h₁ : p.1 ≠ key 0x00 := fun h => hp ⟨opening 0x00 10, by simp, h.symm⟩
     have h_a : p ≠ entry 0x00 10 := fun h => h₁ (h ▸ rfl)
     have h_b : p ≠ entry 0x00 11 := fun h => h₁ (h ▸ rfl)
     simp [threeEntries, h_a, h_b],
   honest_collisionFree (by decide) present_opens h_do threeEntries_distinct (by decide)
     (by decide) (by decide +kernel), trivial⟩

/-! ## States -/

/-- Actor 7 holds 100 units of resource 1. -/
def oneHolder : ExtendedState :=
  { ExtendedState.empty with
    base := { balances := (∅ : Std.TreeMap _ _ _).insert 1 ((∅ : Std.TreeMap _ _ _).insert 7 100) } }

/-- The same, after actor 7 emptied a balance of resource 3: a different
    state whose every cell reads the same. -/
def oneHolderEmptied : ExtendedState :=
  { oneHolder with
    base := { balances := oneHolder.base.balances.insert 3 ((∅ : Std.TreeMap _ _ _).insert 7 0) } }

/-- Every key of the two states fits its word. -/
theorem oneHolder_wellFormed :
    StateCellsWellFormed oneHolder ∧ StateCellsWellFormed oneHolderEmptied := by
  unfold StateCellsWellFormed CellTag.KeyBounded
  decide +kernel

/-- Two different states with one root. -/
@[witness_for commitExtendedStateWith_determines_cells]
theorem commitExtendedStateWith_determines_cells_witness :
    witness_type% commitExtendedStateWith_determines_cells :=
  ⟨checksumHash, checksumHash_size, oneHolder, oneHolderEmptied, oneHolder_wellFormed.1,
   oneHolder_wellFormed.2, separate, by decide +kernel, .nonce 0, trivial⟩

end LegalKernel.Meta.Witnesses
