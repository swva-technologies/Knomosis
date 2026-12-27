-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.StateCells — the cell view of an
`ExtendedState`, and the PUBLISHED state root over it.

## Why the root is built this way

The root this module defines is `commitExtendedState`: the value a
sequencer publishes to L1.  The L1 never holds a state; it holds the
32-byte root and whatever cells a party opens against it.  A root over
CELLS lets it compute a post-state root from a pre-state root and a
step's writes, since a write changes exactly the leaves it names
(`SmtProof.lean`).

## Completeness

`stateCellTags` must enumerate every cell the state has, or the
root binds less than the retired concatenation did and the swap
would have been a regression.  The two halves:

  * **keyed cells** — one per live entry of each sub-state map.
  * **singleton cells** — the bridge scalars,
    which exist unconditionally.

`stateCells_covers_every_kind` pins that every constructor of
`CellTag` is reachable, so a tag added without an enumeration arm
is caught rather than silently dropped from the root.
-/

import LegalKernel.FaultProof.CellValue
import LegalKernel.FaultProof.KeyDerivation
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge

/-! ## Cell enumeration -/

/-- The singleton cells: present in every state regardless of which
    map entries are live. -/
def singletonCellTags : List CellTag :=
  [.bridgeNextWdId]

/-- The cells of a state's rooms, one per map entry. -/
def governanceCellTags (g : Governance.GovernanceState) : List CellTag :=
  (g.rooms.toList.map (fun e => CellTag.room e.1)) ++
  (g.roles.toList.map (fun e => CellTag.role e.1.1 e.1.2)) ++
  (g.proposals.toList.map (fun e => CellTag.proposal e.1.1 e.1.2)) ++
  (g.votes.toList.map (fun e => CellTag.vote e.1.1.1 e.1.1.2 e.1.2))

/-- The cells of a state's swaps: the pool, and one per map entry. -/
def swapCellTags (s : Swaps.SwapState) : List CellTag :=
  (s.pool.toList.map (fun _ => CellTag.swapPool)) ++
  (s.rounds.toList.map (fun e => CellTag.swapRound e.1)) ++
  (s.orders.toList.map (fun e => CellTag.swapOrder e.1.1.1 e.1.1.2 e.1.2))

/-- The cells of a state's deals: one per map entry. -/
def dealCellTags (s : Deals.DealState) : List CellTag :=
  (s.pools.toList.map (fun e => CellTag.juryPool e.1)) ++
  (s.places.toList.map (fun e => CellTag.juryPlace e.1.1 e.1.2)) ++
  (s.counts.toList.map (fun e => CellTag.dealCount e.1)) ++
  (s.deals.toList.map (fun e => CellTag.deal e.1)) ++
  (s.ballots.toList.map (fun e => CellTag.ballot e.1.1 e.1.2))

/-- Every cell tag of a state: one per live map entry, plus the
    singletons.

    Absent entries are deliberately NOT enumerated — an SMT leaf
    that is not present reads as the canonical empty sub-tree, which
    is what `canonicalAbsentValue` mirrors on the read side.  Adding
    them would change the root without changing the state. -/
def stateCellTags (es : ExtendedState) : List CellTag :=
  -- Balances: the outer map is resource → per-resource balance map.
  (es.base.balances.toList.flatMap (fun rbm =>
      rbm.2.toList.map (fun av => CellTag.balance rbm.1 av.1))) ++
  (es.nonces.next.toList.map (fun an => CellTag.nonce an.1)) ++
  (es.registry.toList.map (fun ak => CellTag.registry ak.1)) ++
  (es.localPolicies.toList.map (fun ap => CellTag.localPolicy ap.1)) ++
  (es.bridge.consumed.toList.map (fun dr => CellTag.bridgeConsumed dr.1)) ++
  (es.bridge.pending.toList.map (fun wp => CellTag.bridgePending wp.1)) ++
  (es.budgets.toList.map (fun ab => CellTag.budget ab.1)) ++
  governanceCellTags es.governance ++
  swapCellTags es.swaps ++
  dealCellTags es.deals ++
  singletonCellTags

/-- The `(smtKey, value)` entries the state's SMT root is built
    from — the enumerated tags, MINUS any whose value is the
    canonical absent one.

    The subtraction is not tidiness.  A verifier holding only a claimed
    value must know whether the tree holds an entry at its key, and it
    does exactly when "the value is canonically absent" and "the key has
    no entry" coincide.  Without the filter they do not: `setBalance s r
    a 0` leaves a live map entry whose value is `encodeAmount 0`, which
    is reachable the moment a sender transfers their whole balance.

    The filter also makes the root a function of the state's
    OBSERVABLE content: a balance explicitly set to zero and a
    balance never written are indistinguishable through
    `getCellValue`, and now indistinguishable in the root too. -/
def stateCellEntries (H : ByteArray → ByteArray) (es : ExtendedState) :
    List (ByteArray × ByteArray) :=
  (stateCellTags es).filterMap (fun t =>
    let v := getCellValue es t
    if v = canonicalAbsentValue t then none else some (smtCellKey H t, v))

variable {H : ByteArray → ByteArray}

/-- A live, non-absent cell contributes its entry. -/
theorem mem_stateCellEntries_of_ne_absent (es : ExtendedState) (t : CellTag)
    (h_mem : t ∈ stateCellTags es)
    (h_ne : getCellValue es t ≠ canonicalAbsentValue t) :
    (smtCellKey H t, getCellValue es t) ∈ stateCellEntries H es := by
  refine List.mem_filterMap.mpr ⟨t, h_mem, ?_⟩
  show (if getCellValue es t = canonicalAbsentValue t then none
        else some (smtCellKey H t, getCellValue es t)) = _
  rw [ite_eq_right h_ne]

/-- Conversely, every entry came from an enumerated tag whose value
    is not the canonical absent one.  Together with the lemma above
    this is the characterisation the verifier's present-vs-absent
    test rests on. -/
theorem stateCellEntries_spec (es : ExtendedState) :
    ∀ p ∈ stateCellEntries H es, ∃ t, t ∈ stateCellTags es ∧
      p = (smtCellKey H t, getCellValue es t) ∧
      getCellValue es t ≠ canonicalAbsentValue t := by
  intro p hp
  obtain ⟨t, ht, h_eq⟩ := List.mem_filterMap.mp hp
  by_cases h_abs : getCellValue es t = canonicalAbsentValue t
  · rw [show (if getCellValue es t = canonicalAbsentValue t then none
              else some (smtCellKey H t, getCellValue es t)) = none from
      ite_eq_left h_abs] at h_eq
    exact absurd h_eq (by simp)
  · rw [show (if getCellValue es t = canonicalAbsentValue t then none
              else some (smtCellKey H t, getCellValue es t))
            = some (smtCellKey H t, getCellValue es t) from ite_eq_right h_abs] at h_eq
    exact ⟨t, ht, (Option.some.inj h_eq).symm, h_abs⟩

/-! ## The SMT state root -/

/-- The SMT state root under a hash `H`. -/
def commitExtendedStateWith (H : ByteArray → ByteArray) (es : ExtendedState) : StateCommit :=
  smtRoot H smtDepth (stateCellEntries H es)

/-- The SMT root over the state's cells.

    Distinct keys are load-bearing: two entries with one key share a
    depth-0 bucket, whose hash does not see them, so a key collision
    would silently change the root.  `smtCellKey`'s injectivity
    (`smtCellKey_injective_under_collision_free`) rules that out. -/
def commitExtendedState (es : ExtendedState) : StateCommit :=
  commitExtendedStateWith LegalKernel.Runtime.hashBytes es

/-! ## Coverage

The enumeration is only as good as its completeness: a cell the
root does not include is a field the fault-proof game cannot
adjudicate, which is the defect this whole line of work exists to
close. -/

/-- Every singleton cell is enumerated for every state. -/
theorem singleton_tags_enumerated (es : ExtendedState) (t : CellTag)
    (h : t ∈ singletonCellTags) : t ∈ stateCellTags es := by
  unfold stateCellTags
  simp only [List.mem_append]
  exact Or.inr h

/-- A live balance entry is enumerated. -/
theorem balance_tag_enumerated
    (es : ExtendedState) (r : ResourceId) (a : ActorId) (bm : BalanceMap) (v : Amount)
    (h_outer : (r, bm) ∈ es.base.balances.toList)
    (h_inner : (a, v) ∈ bm.toList) :
    CellTag.balance r a ∈ stateCellTags es := by
  -- The balance block is the head of a left-associated append
  -- chain, so `simp` normalises the membership into a disjunction
  -- and the witness discharges the first disjunct.
  unfold stateCellTags
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    ⟨(r, bm), h_outer, (a, v), h_inner, rfl⟩)))))))))

/-- A live budget entry is enumerated.  Stated separately
    because this is the sub-state whose omission from the cell space
    meant an inflated actor budget could not be challenged. -/
theorem budget_tag_enumerated
    (es : ExtendedState) (a : ActorId) (b : Nat)
    (h : (a, b) ∈ es.budgets.toList) :
    CellTag.budget a ∈ stateCellTags es := by
  unfold stateCellTags
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, b), h, rfl⟩))))

end FaultProof
end LegalKernel
