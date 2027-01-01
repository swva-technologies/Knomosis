-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.PolicyTable
import LegalKernel.Bridge.GasPoolCover

/-!
# LegalKernel.Bridge.PolicyTables: the policy every deployment runs, as data

`PolicyTable` is a first-order policy the adjudicating contract can
evaluate.  `binaryTable` is the one the `knomosis` binary runs, and the
binary has no setting that changes it:

  * an action that names whose balance it takes or whose key it replaces
    must name its own signer (`signerBinding`), because the laws do not
    check that themselves;
  * the gas pool, the court and the swap reserve sign nothing: the pool pays
    only for budget sold back to it, the court only for its deals, the
    reserve only for swaps (`binaryTable_poolGuarded`).

The deploy manifest records `PolicyTable.hash` of it (`knomosis
policy-table`).  Genesis Plan §8.2.
-/

namespace LegalKernel.Bridge

open LegalKernel.Authority

/-- The table that authorises everything. -/
def unrestrictedTable : PolicyTable where
  rows := []
  default := .allowAll

/-- `unrestrictedTable` is `AuthorityPolicy.unrestricted`. -/
@[api] theorem unrestrictedTable_agrees (a : ActorId) (act : Action) :
    unrestrictedTable.toPolicy.authorized a act ↔
      AuthorityPolicy.unrestricted.authorized a act := by
  simp [PolicyTable.toPolicy, PolicyTable.permits, PolicyTable.ruleFor,
    unrestrictedTable, PolicyRule.allows, PolicyRule.grantFor, PolicyRule.allowAll,
    AuthorityPolicy.unrestricted]

/-- What every signer is held to: an action that names a principal (the
    party whose balance it debits or whose key it replaces,
    `Action.principal?`) names the signer.  The laws do not bind their principal to the
    signer (`Laws.transfer` debits whichever sender the action names), so
    without this any registered key could move any actor's balance or
    replace any actor's key. -/
def signerBinding (a : ActorId) (act : Action) : Prop :=
  act.principal?.all (· == a) = true

/-- `signerBinding` is decidable. -/
instance (a : ActorId) (act : Action) : Decidable (signerBinding a act) := by
  unfold signerBinding; infer_instance

/-- A grant that binds kind `k`'s principal to the signer. -/
def selfBoundGrant (k : Nat) : KindGrant := { kind := k, selfBound := true }

/-- The rule of every signer but the three reserved accounts: every
    principal-bearing kind bound to its signer (`transfer` 0, `replaceKey`
    4, `withdraw` 14).  Grants ascend by kind. -/
def binaryRule : PolicyRule where
  grants := [selfBoundGrant 0, selfBoundGrant 4, selfBoundGrant 14]
  otherKinds := true

/-- The rule allows exactly the bound actions.
    Strategy: by action; each kind reads one grant, or none. -/
@[api] theorem binaryRule_allows (a : ActorId) (act : Action) :
    binaryRule.allows a act = true ↔ signerBinding a act := by
  cases act <;> (try rename_i ra; cases ra) <;>
    simp [binaryRule, PolicyRule.allows, PolicyRule.grantFor, selfBoundGrant,
      Governance.RoomAction.tag, Swaps.SwapAction.tag, Deals.DealAction.tag, Agents.AgentAction.tag, KindGrant.allows, Action.tag, Action.resource?,
      Action.principal?, Action.amount?, signerBinding, Option.all]

/-- **The table the `knomosis` binary runs.**  The gas pool, the court
    and the swap reserve sign nothing, and everyone else signs under `binaryRule`.  Rows ascend by signer. -/
def binaryTable : PolicyTable where
  rows := [{ signer := gasPoolActor, rule := .deny }, { signer := courtActor, rule := .deny },
    { signer := ammReserveActor, rule := .deny }]
  default := binaryRule

/-- **What the binary authorises**, in one line.  Strategy: a signer with a
    row is denied everything; for any other `binaryRule_allows` decides. -/
@[api] theorem binaryTable_authorized_iff (a : ActorId) (act : Action) :
    binaryTable.toPolicy.authorized a act ↔
      a ≠ gasPoolActor ∧ a ≠ courtActor ∧ a ≠ ammReserveActor ∧ signerBinding a act := by
  rw [PolicyTable.toPolicy_authorized_iff, PolicyTable.permits]
  by_cases hp : a = gasPoolActor
  · subst hp
    simp [PolicyTable.ruleFor, binaryTable, PolicyRule.allows, PolicyRule.grantFor,
      PolicyRule.deny]
  by_cases hc : a = courtActor
  · subst hc
    simp [PolicyTable.ruleFor, binaryTable, List.find?, gasPoolActor, courtActor,
      PolicyRule.allows, PolicyRule.grantFor, PolicyRule.deny]
  by_cases hr : a = ammReserveActor
  · subst hr
    simp [PolicyTable.ruleFor, binaryTable, List.find?, gasPoolActor, courtActor, ammReserveActor,
      PolicyRule.allows, PolicyRule.grantFor, PolicyRule.deny]
  have hrule : binaryTable.ruleFor a = binaryRule := by
    have h1 : (gasPoolActor == a) = false := by simpa [beq_iff_eq] using fun e => hp e.symm
    have h3 : (courtActor == a) = false := by simpa [beq_iff_eq] using fun e => hc e.symm
    have h2 : (ammReserveActor == a) = false := by simpa [beq_iff_eq] using fun e => hr e.symm
    simp [PolicyTable.ruleFor, binaryTable, List.find?, h1, h2, h3]
  rw [hrule, binaryRule_allows]
  exact ⟨fun h => ⟨hp, hc, hr, h⟩, fun h => h.2.2.2⟩

/-- **The binary's table guards the gas pool.**  The pool signs nothing,
    every other signer is bound to its own balance, and a room pays from its treasury.  Strategy: by
    action, from `binaryTable_authorized_iff`. -/
@[api] theorem binaryTable_poolGuarded : PoolGuardedPolicy binaryTable.toPolicy := by
  intro signer act hauth
  obtain ⟨hne, _, _, hbind⟩ := (binaryTable_authorized_iff signer act).1 hauth
  have hne := hne.symm
  have hres : gasPoolActor ≠ ammReserveActor := by decide
  have hroom (a : Governance.RoomAction) (x : ActorId) (v : Amount) :
      a.payment? ≠ some (0, gasPoolActor, x, v) :=
    fun h => a.payment?_ne h (by decide : gasPoolActor < _) rfl
  have hswap (a : Swaps.SwapAction) : gasPoolActor ≠ (a.payment signer).2.1 := by
    cases a <;> simp_all [Swaps.SwapAction.payment]
  have hdeal (a : Deals.DealAction) (r : ResourceId) (cs : Laws.Credits) :
      a.payment? signer ≠ some (r, gasPoolActor, cs) := by
    have hcourt : gasPoolActor ≠ courtActor := by decide
    cases a <;> simp_all [Deals.DealAction.payment?, eq_comm]
  have hagent (a : Agents.AgentAction) (x : ActorId) (v : Amount) :
      a.payment? ≠ some (0, gasPoolActor, x, v) :=
    fun h => a.payment?_ne h (by decide : gasPoolActor < _) rfl
  cases act <;>
    simp_all [signerBinding, Action.sparesPool, Action.debits, Action.principal?, Option.all]

end LegalKernel.Bridge
