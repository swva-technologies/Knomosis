-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.PolicyTable
import LegalKernel.Bridge.GasPoolPolicy
import LegalKernel.Bridge.AmmReservePolicy

/-!
# The shipped authority policies as `PolicyTable`s (remediation plan PT.1)

Each hand-written `AuthorityPolicy` the deployments use is re-expressed
as a `PolicyTable`, and `toPolicy` of the table is proved to authorise
exactly what the hand-written policy authorises:

* `unrestrictedTable` ↔ `AuthorityPolicy.unrestricted` (the base policy
  of the shipped examples and of replay);
* `gasPoolTable mEth mBold` ↔ `gasPoolAuthorityPolicy mEth mBold`
  (GP.7.4: the gas-pool actor signs only a capped transfer of its own
  funds to the sequencer, on ETH or BOLD);
* `ammReserveTable` ↔ `ammReserveAuthorityPolicy` (GP.11.6: the AMM
  reserve actor signs nothing).

PT.2 then builds each deployment's genesis from tables, so the policy a
deployment runs is the data its manifest hashes.  Genesis Plan §8.2.
-/

namespace LegalKernel.Bridge

open LegalKernel.Authority

/-- The table that authorises everything. -/
def unrestrictedTable : PolicyTable where
  rows := []
  defaultAllow := true

/-- The gas-pool restriction as a table: one row for `gasPoolActor`
    allowing only a `transfer` (kind 0) of ETH or BOLD from itself to
    `sequencerActor`, capped per resource; every other signer unlimited. -/
def gasPoolTable (mEth mBold : Amount) : PolicyTable where
  rows := [{ signer := gasPoolActor
           , kinds := [0]
           , resources := some [0, 1]
           , senderIsSigner := true
           , receivers := some [sequencerActor]
           , amountCaps := [(0, mEth), (1, mBold)] }]
  defaultAllow := true

/-- The AMM-reserve restriction as a table: `ammReserveActor` may sign no
    kind at all; every other signer unlimited. -/
def ammReserveTable : PolicyTable where
  rows := [{ signer := ammReserveActor, kinds := [] }]
  defaultAllow := true

/-- `unrestrictedTable` is `AuthorityPolicy.unrestricted`. -/
@[api] theorem unrestrictedTable_agrees (a : ActorId) (act : Action) :
    unrestrictedTable.toPolicy.authorized a act ↔
      AuthorityPolicy.unrestricted.authorized a act := by
  simp [PolicyTable.toPolicy, PolicyTable.permits, unrestrictedTable,
    AuthorityPolicy.unrestricted]

/-- **`gasPoolTable` is `gasPoolAuthorityPolicy`.**  Strategy: off the
    pool actor both sides allow everything (the table's lookup misses
    and the default allows; the hand-written policy's `else` branch is
    `True`).  On the pool actor, every non-transfer kind fails the
    table's kind list and hits the policy's `False` arm; a transfer
    reduces on both sides to "resource 0 or 1, sender the pool,
    receiver the sequencer, amount under that resource's cap", split
    by the resource. -/
@[api] theorem gasPoolTable_agrees (mEth mBold : Amount) (a : ActorId) (act : Action) :
    (gasPoolTable mEth mBold).toPolicy.authorized a act ↔
      (gasPoolAuthorityPolicy mEth mBold).authorized a act := by
  show (gasPoolTable mEth mBold).permits a act = true ↔ gasPoolActorAuthorized mEth mBold a act
  by_cases h : a = gasPoolActor
  · subst h
    unfold gasPoolActorAuthorized
    simp only [if_true]
    cases act with
    | transfer r sender receiver amount =>
      simp only [PolicyTable.permits, gasPoolTable, List.find?, beq_self_eq_true,
        PolicyRow.allows, Action.tag, Action.resource?]
      by_cases h0 : r = 0
      · subst h0
        simp [List.lookup, sequencerActor, gasPoolActor, and_assoc]
      · by_cases h1 : r = 1
        · subst h1
          simp [List.lookup, sequencerActor, gasPoolActor, and_assoc]
        · simp [h0, h1]
    | _ =>
      simp [PolicyTable.permits, gasPoolTable, PolicyRow.allows, Action.tag]
  · unfold gasPoolActorAuthorized
    simp only [h, if_false, iff_true]
    have hne : (gasPoolActor == a) = false := by
      simpa [beq_iff_eq] using fun e => h e.symm
    simp [PolicyTable.permits, gasPoolTable, List.find?, hne]

/-- **`ammReserveTable` is `ammReserveAuthorityPolicy`.** -/
@[api] theorem ammReserveTable_agrees (a : ActorId) (act : Action) :
    ammReserveTable.toPolicy.authorized a act ↔
      ammReserveAuthorityPolicy.authorized a act := by
  show ammReserveTable.permits a act = true ↔ ammReserveActorAuthorized a act
  unfold ammReserveActorAuthorized
  by_cases h : a = ammReserveActor
  · subst h
    simp [PolicyTable.permits, ammReserveTable, PolicyRow.allows]
  · have hne : (ammReserveActor == a) = false := by
      simpa [beq_iff_eq] using fun e => h e.symm
    simp [PolicyTable.permits, ammReserveTable, List.find?, hne, h]

end LegalKernel.Bridge
