-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.Relay: which signed actions a relayer brings to L1
(`docs/planning/open_sequencing_design.md` §9; remediation plan DA.6d,
Genesis Plan §15B).

A relayer is paid by the actions of its batch that run, and what one pays
depends on how many share the batch.  `relayChoice` picks those that run at
the price they then have, so that the batch pays for itself:
`relayChoice_runs`.

This module is not part of the trusted computing base.
-/

import LegalKernel.Runtime.ActionList

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Encoding

/-- A signed action, and its number among those a relayer has. -/
abbrev Relayable := Nat × SignedAction

/-- How many slots it takes. -/
def Relayable.slots (r : Relayable) : Nat := (projectSigned r.2).slots

/-- The slots these take together. -/
def relayedSlots (wanted : List Relayable) : Nat := (wanted.map Relayable.slots).sum

/-- Those of `wanted` that run in `turn` at these rates, each behind the ones
    picked before it, as long as a blob that has `used` slots taken has room. -/
def relayRun (cfg : RuntimeConfig) (turn : Nat) (rates : SlotRates) (es : ExtendedState)
    (used : Nat) : List Relayable → List Relayable
  | [] => []
  | r :: rest =>
    match runtimeStep cfg es (turn * Governance.slotsPerTurn) (r.2.toLedger (rates.terms r.slots)) with
    | .ok es' =>
      if used + r.slots ≤ slotsPerBlob then
        r :: relayRun cfg turn rates es' (used + r.slots) rest
      else relayRun cfg turn rates es used rest
    | .error _ => relayRun cfg turn rates es used rest

/-- The actions to relay: those that run when they, and no others, share the
    cost of the batch.  Each one that is dropped leaves the others with more
    to pay, so they are asked again. -/
def relayChoice (cfg : RuntimeConfig) (turn : Nat) (rates : Nat → SlotRates) (es : ExtendedState)
    (wanted : List Relayable) : List Relayable :=
  let chosen := relayRun cfg turn (rates (min slotsPerBlob (relayedSlots wanted))) es 0 wanted
  if chosen.length < wanted.length then relayChoice cfg turn rates es chosen else chosen
termination_by wanted.length

/-- What is picked is a part of what was offered, in its order. -/
@[api] theorem relayRun_sublist (cfg : RuntimeConfig) (turn : Nat) (rates : SlotRates)
    (es : ExtendedState) (used : Nat) (wanted : List Relayable) :
    (relayRun cfg turn rates es used wanted).Sublist wanted := by
  induction wanted generalizing es used with
  | nil => exact .slnil
  | cons r rest ih =>
    unfold relayRun
    split
    · split
      · exact (ih _ _).cons_cons r
      · exact (ih _ _).cons r
    · exact (ih _ _).cons r

/-- What is picked fits one blob. -/
private theorem relayRun_fits (cfg : RuntimeConfig) (turn : Nat) (rates : SlotRates)
    (es : ExtendedState) (used : Nat) (wanted : List Relayable) (h : used ≤ slotsPerBlob) :
    used + relayedSlots (relayRun cfg turn rates es used wanted) ≤ slotsPerBlob := by
  induction wanted generalizing es used with
  | nil => simpa [relayRun, relayedSlots] using h
  | cons r rest ih =>
    unfold relayRun
    split
    · next es' _ =>
      split
      · next h_room =>
        have := ih es' _ h_room
        simp only [relayedSlots, List.map_cons, List.sum_cons] at this ⊢
        omega
      · exact ih _ _ h
    · exact ih _ _ h

/-- **A relayer's batch pays for itself**: every action in it runs, one behind
    the other, at the price they have together. -/
@[api] theorem relayChoice_runs (cfg : RuntimeConfig) (turn : Nat) (rates : Nat → SlotRates)
    (es : ExtendedState) (wanted : List Relayable) :
    let chosen := relayChoice cfg turn rates es wanted
    relayedSlots chosen ≤ slotsPerBlob ∧
      relayRun cfg turn (rates (relayedSlots chosen)) es 0 chosen = chosen := by
  fun_induction relayChoice cfg turn rates es wanted with
  | case1 _ _ _ ih => exact ih
  | case2 wanted chosen h =>
    have h_all : chosen = wanted :=
      (relayRun_sublist ..).eq_of_length_le (Nat.le_of_not_lt h)
    have h_fits : relayedSlots chosen ≤ slotsPerBlob := by
      have := relayRun_fits cfg turn (rates (min slotsPerBlob (relayedSlots wanted))) es 0 wanted
        (Nat.zero_le _)
      rwa [Nat.zero_add] at this
    refine ⟨h_fits, ?_⟩
    have h_price : min slotsPerBlob (relayedSlots wanted) = relayedSlots chosen := by
      rw [← h_all]; exact Nat.min_eq_right h_fits
    show relayRun cfg turn (rates (relayedSlots chosen)) es 0 chosen = chosen
    rw [← h_price]
    exact (congrArg (relayRun cfg turn _ es 0) h_all).trans rfl

/-- The slots that hold these actions, one behind the other. -/
def relaySlots (chosen : List Relayable) : List Stream :=
  chosen.flatMap fun r => toSlots (projectSigned r.2).encode

end LegalKernel.Runtime
