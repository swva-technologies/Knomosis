-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.Action

/-!
# LegalKernel.Authority.GovernanceGate — the rooms after one action

Genesis Plan §8.11.  `nextGovernance` is to the rooms what `nextBudgets`
is to the budgets: the state after the action, or `none` where the ledger
refuses it.

It also keeps the promise a treasury rests on.  A treasury is an account
nobody holds a key for, and only `enact` pays from it.  So an action that
would write a key for one, or that names one as the account to take
money from, is refused.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Authority

open LegalKernel.Governance

/-- The accounts an action takes money from, each with the resource. -/
def Action.debits (action : Action) (signer : ActorId) : List (ResourceId × ActorId) :=
  match action with
  | .transfer r sender _ _ | .withdraw r sender _ _ | .burn r sender _ => [(r, sender)]
  | .topUpActionBudget _ _ => [(0, signer)]
  | .sellBudget _ => [(0, Bridge.gasPoolActor)]
  | .reclaimAmmReserves r _ reserveActor _ => [(r, reserveActor)]
  | .reserveSwap r toR user _ _ reserveActor => [(r, user), (toR, reserveActor)]
  | .room a => (a.payment?.map fun (r, treasury, _, _) => (r, treasury)).toList
  -- Every other constructor, by name: a new `Action` must decide.
  | .mint .. | .reward .. | .distributeOthers .. | .proportionalDilute .. | .deposit ..
  | .depositWithFee .. | .freezeResource .. | .replaceKey .. | .registerIdentity ..
  | .declareLocalPolicy .. | .revokeLocalPolicy => []

/-- The accounts an action takes money from, or writes the key of. -/
def Action.controls (action : Action) (signer : ActorId) : List ActorId :=
  match action with
  | .replaceKey actor _ | .registerIdentity actor _ => [actor]
  | _ => (action.debits signer).map Prod.snd

/-- **The rooms after one action**, taken in turn `now`; `none` where a
    room action does not apply, or where another action would reach into
    a treasury. -/
def nextGovernance (now : Turn) (action : Action) (signer : ActorId) (g : GovernanceState) :
    Option GovernanceState :=
  match action with
  | .room a => a.apply now signer g
  | _ => if (action.controls signer).all (· < firstTreasury) then some g else none

end Authority
end LegalKernel
