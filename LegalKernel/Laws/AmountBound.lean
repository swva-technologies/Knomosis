-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Laws.AmountBound — the balance ceiling every crediting
law enforces.

`Encoding.encodeAmount` carries a value in a fixed-width head, so it
is lossy above that width: a balance at a nonzero multiple of the
modulus encodes byte-for-byte as `encodeAmount 0`, which *is*
`canonicalAbsentValue (.balance _ _)`.  `stateCellEntries` drops a
canonically-absent cell, so such a balance has no leaf and **the
published state root cannot see it at all**.

That is not a rounding complaint.  Two states differing only in such
a balance commit to the SAME root and reach DIFFERENT post-roots
under the same action, so the pre-state root stops being a sufficient
statistic for the transition — the premise the whole fault proof
rests on.  An honest sequencer reaching such a state would lose every
game it correctly defended.  Recorded as finding **C-3**.

The bound had been raised once before, from `2^64` to `2^128`, which
moved the ceiling without establishing it.  This module is the other
half: `maxAmount` is `2^256`, the width of an EVM word — so no
mirrored L1 surface can hold a value the head cannot — and the
ceiling is *enforced* rather than assumed, as a precondition conjunct
on every balance-increasing law.

**Why the precondition and not the admission gate.**  `step_impl` is
`if pre then apply_impl else id`, so a conjunct here makes an
over-ceiling credit a no-op rather than a rejected submission.  That
is the fail-closed direction and, more to the point, it is what
`productionApplyBudget` — the function the terminal step adjudicates
— actually evaluates.  A check in the admission gate would bind who
may submit, not what the transition does, and the fault proof does
not read the admission gate.

**Why cell-local and not `TotalSupply`-shaped.**  The L1 verifier
holds a pre-root and a bundle of openings, not a state.  It can
evaluate `getBalance s r a + amount < maxAmount` from the single
opened cell it already needs for the write derivation
(`solidity/src/lib/StepWrites.sol`); it cannot evaluate a predicate
over a whole resource's supply without opening every actor at that
resource.  A supply-shaped bound would be unenforceable exactly where
enforcement matters.
-/

import LegalKernel.Kernel

namespace LegalKernel
namespace Laws

/-- The exclusive ceiling on any balance a law may create.

    `256 ^ 32 = 2 ^ 256` — the CBE amount head's capacity
    (`Encoding.cborAmountHeadEncode` carries 32 little-endian body
    bytes) and equally the width of an EVM word, so the L1 mirror
    (`solidity/src/lib/CBEEncode.sol`) represents exactly the same
    range with no narrowing on either side.

    Stated as `256 ^ 32` rather than `2 ^ 256` to match the form every
    `ExtendedState.CanonicalBounds` field and every encoder
    round-trip lemma is written in; they are definitionally equal and
    `Nat.pow` reassociation in a bound hypothesis is a needless
    obstacle. -/
def maxAmount : Nat := 256 ^ 32

/-- A credit of `amount` onto actor `a`'s balance at `r` stays under
    the ceiling.

    Read the arguments as "the state the credit reads", not "the
    state the action was submitted against".  The two differ for laws
    that debit before crediting — `transfer` reads the receiver from
    the POST-DEBIT state (§4.11's read-after-debit, which is what
    makes a self-transfer conserve), so its conjunct is stated over
    that intermediate state and a self-transfer is bounded by the
    sender's balance rather than by twice it. -/
def AmountBounded (s : State) (r : ResourceId) (a : ActorId)
    (amount : Amount) : Prop :=
  getBalance s r a + amount < maxAmount

/-- Decidable, so it composes into a `Transition.decPre` built by
    `inferInstance` like every other precondition on this project.

    This is the §13.6-step-2 discipline: the predicate is a single
    arithmetic comparison over `Nat`, so no bespoke decision procedure
    is needed and none should be written. -/
instance AmountBounded.decidable (s : State) (r : ResourceId) (a : ActorId)
    (amount : Amount) : Decidable (AmountBounded s r a amount) := by
  unfold AmountBounded; exact inferInstance

end Laws
end LegalKernel
