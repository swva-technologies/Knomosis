-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.ChainAccounting
import LegalKernel.Authority.PolicyTable
import LegalKernel.Laws.TopUpActionBudget
import LegalKernel.Laws.TopUpActionBudgetFor
import LegalKernel.Laws.ClaimBudgetRefund
import LegalKernel.Laws.ReserveSwap
import LegalKernel.Laws.ReclaimAmmReserves
import LegalKernel.Laws.Freeze
import LegalKernel.Meta.Attributes

/-!
# LegalKernel.Bridge.SupplyClass — every action has a supply class

Genesis Plan §7.6.4 (chain accounting); remediation plan CB.1,
statement approved in `docs/planning/statements/sp2.md`.

Each action is, for the supply of every resource, one of three things:

* **neutral**: it moves value between actors (or nothing), so total
  supply at every resource is unchanged: `transfer`, `reserveSwap`,
  `reclaimAmmReserves`, `freezeResource`, the identity, local-policy,
  dispute and fault-proof metadata actions, both top-ups and the
  budget refund;
* **bridge-backed**: it moves supply against an L1 flow the bridge
  ledger records: `deposit`, `depositWithFee`, `withdraw`;
* **unbacked**: it creates or destroys supply with no bridge flow:
  `mint`, `burn`, `reward`, `distributeOthers`, `proportionalDilute`.

`supplyClass_unbacked_iff` ties the unbacked class to
`Authority.unbackedMoverTags`, the list the policy-table check
`BridgeBackedPolicy` reads, so the check and the accounting speak of
one set.  `totalSupply_step_of_neutral` and
`bridgeConserves_step_of_bridgeBacked` are the two per-step facts CB.3
composes along the runtime trace.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority

/-- How an action moves the supply of a resource. -/
inductive SupplyClass where
  /-- Moves value between actors, or nothing. -/
  | neutral
  /-- Moves supply against an L1 flow the bridge ledger records. -/
  | bridgeBacked
  /-- Creates or destroys supply with no bridge flow. -/
  | unbacked
  deriving Repr, DecidableEq

/-- The supply class of each action. -/
def _root_.LegalKernel.Authority.Action.supplyClass : Action → SupplyClass
  | .transfer _ _ _ _ | .freezeResource _ | .replaceKey _ _ | .dispute _
  | .disputeWithdraw _ | .verdict _ | .rollback _ | .registerIdentity _ _
  | .declareLocalPolicy _ | .revokeLocalPolicy | .faultProofChallenge _ _ _ _
  | .faultProofResolution _ _ _ _ | .topUpActionBudget _ _ _ _
  | .topUpActionBudgetFor _ _ _ _ _ | .claimBudgetRefund _ _ _ _
  | .reclaimAmmReserves _ _ _ _ | .reserveSwap _ _ _ _ _ _ => .neutral
  | .deposit _ _ _ _ | .depositWithFee _ _ _ _ _ _ _ _ | .withdraw _ _ _ _ => .bridgeBacked
  | .mint _ _ _ | .burn _ _ _ | .reward _ _ _ | .distributeOthers _ _ _
  | .proportionalDilute _ _ _ => .unbacked

/-- The unbacked class is exactly the policy table's unbacked movers.
    Strategy: case on the action; both sides compute. -/
@[api] theorem supplyClass_unbacked_iff (a : Action) :
    a.supplyClass = .unbacked ↔ a.tag ∈ unbackedMoverTags := by
  cases a <;> simp [Action.supplyClass, Action.tag, unbackedMoverTags]

/-- A conservative law leaves total supply unchanged whether or not its
    precondition holds: when it fails, `step_impl` is the identity. -/
@[api] theorem totalSupply_step_impl_of_conservative (t : Transition) [IsConservative t]
    (s : State) (r : ResourceId) :
    TotalSupply (step_impl s t) r = TotalSupply s r := by
  by_cases hpre : t.pre s
  · exact IsConservative.conserves r s hpre
  · rw [step_impl, if_neg hpre]

/-- A neutral action leaves total supply unchanged at every resource.
    Strategy: case on the action; each neutral action compiles to a law
    with an `IsConservative` instance, and every other class
    contradicts the hypothesis. -/
@[api] theorem totalSupply_step_of_neutral (a : Action) (signer : ActorId) (s : State)
    (hc : a.supplyClass = .neutral) (r : ResourceId) :
    TotalSupply (step_impl s (Action.toTransition a signer)) r = TotalSupply s r := by
  cases a <;> simp only [Action.supplyClass, reduceCtorEq] at hc
  case transfer rr sender receiver amount =>
    exact totalSupply_step_impl_of_conservative (Laws.transfer rr sender receiver amount) s r
  case freezeResource rr =>
    exact totalSupply_step_impl_of_conservative (Laws.freezeResource rr) s r
  case replaceKey => exact totalSupply_step_impl_of_conservative (Laws.freezeResource 0) s r
  case dispute => exact totalSupply_step_impl_of_conservative (Laws.freezeResource 0) s r
  case disputeWithdraw => exact totalSupply_step_impl_of_conservative (Laws.freezeResource 0) s r
  case verdict => exact totalSupply_step_impl_of_conservative (Laws.freezeResource 0) s r
  case rollback => exact totalSupply_step_impl_of_conservative (Laws.freezeResource 0) s r
  case registerIdentity =>
    exact totalSupply_step_impl_of_conservative (Laws.freezeResource 0) s r
  case declareLocalPolicy =>
    exact totalSupply_step_impl_of_conservative (Laws.freezeResource 0) s r
  case revokeLocalPolicy =>
    exact totalSupply_step_impl_of_conservative (Laws.freezeResource 0) s r
  case faultProofChallenge =>
    exact totalSupply_step_impl_of_conservative (Laws.freezeResource 0) s r
  case faultProofResolution =>
    exact totalSupply_step_impl_of_conservative (Laws.freezeResource 0) s r
  case topUpActionBudget gr ga bi pa =>
    exact totalSupply_step_impl_of_conservative (Laws.topUpActionBudget signer gr ga bi pa) s r
  case topUpActionBudgetFor recipient gr ga bi pa =>
    exact totalSupply_step_impl_of_conservative
      (Laws.topUpActionBudgetFor recipient signer gr ga bi pa) s r
  case claimBudgetRefund gr bu w pa =>
    exact totalSupply_step_impl_of_conservative
      (Laws.claimBudgetRefund signer pa gr (bu * w)) s r
  case reclaimAmmReserves rr amount reserveActor poolActor =>
    exact totalSupply_step_impl_of_conservative
      (Laws.reclaimAmmReserves rr amount reserveActor poolActor) s r
  case reserveSwap fr tr user amountIn minOut reserveActor =>
    exact totalSupply_step_impl_of_conservative
      (Laws.reserveSwap fr tr user amountIn minOut reserveActor) s r

/-- A bridge-backed action is a `BridgeAction`. -/
@[api] theorem exists_bridgeAction_of_bridgeBacked (a : Action)
    (hc : a.supplyClass = .bridgeBacked) : ∃ ba : BridgeAction, a = ba.toAction := by
  cases a <;> simp only [Action.supplyClass, reduceCtorEq] at hc
  case deposit r recipient amount d => exact ⟨.deposit r recipient amount d, rfl⟩
  case depositWithFee r recipient pool ua pa bg d sa =>
    exact ⟨.depositWithFee r recipient pool ua pa bg d sa, rfl⟩
  case withdraw r sender amount rcp => exact ⟨.withdraw r sender amount rcp, rfl⟩

/-- A bridge-backed step preserves the conservation equation at a
    resource.  Strategy: the action is a `BridgeAction`, and
    `bridgeConserves_step_at` is the per-resource step for those. -/
@[api] theorem bridgeConserves_step_of_bridgeBacked
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState) (st : SignedAction)
    (idx : Nat) (h : BridgeAdmissibleWith verify P d es st)
    (hc : st.action.supplyClass = .bridgeBacked) (r : ResourceId)
    (hmono : WithdrawalsMonotonic es)
    (hcons : totalWithdrawn es r + TotalSupply es.base r = totalDeposited es r) :
    let es' := apply_bridge_admissible_with verify P d es st idx h
    totalWithdrawn es' r + TotalSupply es'.base r = totalDeposited es' r := by
  obtain ⟨ba, hba⟩ := exists_bridgeAction_of_bridgeBacked st.action hc
  exact bridgeConserves_step_at hba h hmono r hcons

end Bridge
end LegalKernel
