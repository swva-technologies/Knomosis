-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Authority.Action — the §4.13 Action layer.

Phase 3 WU 3.1.  Defines the deployment's `Action` inductive (a
first-order data form: one constructor per law, each carrying only
scalars and identifiers) and its one transition function,
`Action.toTransition action signer`, which maps each action to the
kernel `Transition` it runs.

**One transition function (remediation plan KR.2).**  `toTransition` is
the only function from an action to a law, so the precondition
admission checks is the precondition of the law that runs.  It takes
the signer because `topUpActionBudget` moves the signer's ETH.

`toTransition` is not injective, by design: every action whose effect
lies outside the kernel's state runs `Laws.noop`.  Distinct actions are
told apart where it matters, by the injective canonical encoding the
signature covers (`Encoding.action_encode_injective`).

The `Action` type is the boundary between the kernel's *operational*
representation (functions in `Transition`, which cannot be
canonically serialised) and the deployment's *external*
representation (CBOR bytes that can be signed, logged, and replayed).
Everything that crosses a network, a disk, or a signature lives in
`Action`-space; everything that crosses the kernel's executable path
lives in `Transition`-space (Genesis Plan §4.13).

This module is **not** part of the trusted computing base.  It is
deployment-facing infrastructure: a bug here can produce a wrong
`Transition` from an `Action`, but cannot violate any kernel
invariant (the kernel's proofs all bottom out at `Transition` and
its `decPre` field, regardless of how the `Transition` was built).

Adding a law to a deployment requires:

  1. A new `Action` constructor here (with fields matching the law's
     scalar parameters).
  2. A new branch in `Action.toTransition`.
  3. A new `IsConservative` instance (or an explicit non-conservation
     witness, like `withdraw_not_monotonic`).
-/

import LegalKernel.Kernel
import LegalKernel.Conservation
import LegalKernel.Laws.Transfer
import LegalKernel.Laws.NoOp
import LegalKernel.Laws.Deposit
import LegalKernel.Laws.Withdraw
import LegalKernel.Laws.DepositWithFee
import LegalKernel.Laws.PayOut
import LegalKernel.Authority.Budget
import LegalKernel.Authority.Crypto
import LegalKernel.Authority.LocalPolicy
import LegalKernel.Bridge.AddressBook
import LegalKernel.Bridge.State
import LegalKernel.Governance.Action
import LegalKernel.Swaps.Action
import LegalKernel.Deals.Action
import LegalKernel.Agents.Action

namespace LegalKernel
namespace Authority


/-! ## The `Action` inductive (§4.13 / WU 3.1) -/

/-- The set of actions a deployment recognises.  One constructor per
    law, each carrying only first-order data (scalars and IDs).

    Adding a constructor here is a deployment-level decision: the kernel
    never refers to `Action`; only the authority module does.

    **Indices are stable and append-only.**  Every encoding writes an
    action's index, so a new constructor takes a new index at the end and
    a retired index is never used again.

    `DecidableEq` is needed so that `Action` can be hashed, signed, and
    compared at the runtime layer (Phase 5).  `Repr` is needed for the
    test suite's failure messages. -/
inductive Action
  /-- Move `amount` units of `r` from `sender` to `receiver`. -/
  | transfer (r : ResourceId) (sender receiver : ActorId) (amount : Amount)
  /-- Re-point `actor`'s identity to `newKey`, signed by the *old* key.
      Kernel-level effect is identity on `State`; the authority-level
      effect (registry update) happens in `apply_admissible`. -/
  | replaceKey (actor : ActorId) (newKey : PublicKey)
  /-- Bridge deposit (Workstream C.4 / §7.4) at frozen index 13.
      Credits `amount` units of resource `r` to `recipient` on L2,
      marking the L1 `depositId` as consumed.

      Kernel-level effect: `Laws.deposit`-shaped balance increment.
      Bridge-level effect: `BridgeState.consumed` is updated via
      `applyActionToBridgeState` (Workstream C.0).  The `depositId`
      uniqueness check lives at the bridge-admissibility layer
      (`BridgeAdmissibleWith`); the kernel-level precondition is
      trivial. -/
  | deposit (r : ResourceId) (recipient : ActorId)
            (amount : Amount) (depositId : Bridge.DepositId)
  /-- Bridge withdrawal (Workstream C.4 / §7.4) at frozen index 14.
      Debits `amount` units of resource `r` from `sender`'s balance
      and schedules an L1 redemption to `recipientL1`.

      Kernel-level effect: `Laws.withdraw`-shaped balance decrement
      (gated by sufficient-balance precondition).  Bridge-level
      effect: `BridgeState.pending` gains a `PendingWithdrawal`
      entry at `BridgeState.nextWdId`, and `nextWdId` is bumped,
      via `applyActionToBridgeState`.  `maxFee` is what the owner
      gives up at most to be paid on L1 before the bridge pays. -/
  | withdraw (r : ResourceId) (sender : ActorId)
             (amount : Amount) (recipientL1 : Bridge.EthAddress) (maxFee : Amount)
  /-- LP.4: declare (or replace) the signer's local policy
      (Workstream LP §5.2) at frozen index 15.  Mutates the
      `ExtendedState.localPolicies` table to map the signer's
      `ActorId` to `policy`.  Idempotent on equal `policy`;
      replaces on differing `policy`.

      Kernel-level effect: `Laws.noop` (no `base`-state
      effect).  Authority-level effect: `localPolicies` insertion
      via `applyActionToLocalPolicies` inside `apply_admissible`
      (LP.5).

      Signed by the actor whose policy is being set: the signer's
      `ActorId` (carried by `SignedAction.signer`) is what the
      runtime inserts into `localPolicies`.  A different actor
      signing this action sets *that signer*'s policy, not someone
      else's — there is no "set policy for actor X" capability
      short of revealing X's signing key. -/
  | declareLocalPolicy (policy : LocalPolicy)
  /-- LP.4: revoke the signer's local policy (Workstream LP §5.3)
      at frozen index 16.  Mutates the `ExtendedState.localPolicies`
      table to erase the signer's `ActorId` entry.  Idempotent:
      revoking a non-existent entry is a no-op.  Compiles to
      `Laws.noop` at the kernel level.

      No fields: which actor is being revoked is the signer.  The
      meta-action exemption in admissibility (LP.7) ensures an
      actor can always revoke their own policy regardless of the
      policy's contents (the structural lockout-prevention proof). -/
  | revokeLocalPolicy
  /-- An ETH deposit that also buys action budget (Genesis Plan §15E,
      frozen index 19), bridge-signed from the L1 deposit event.

      `userAmount` goes to `recipient`, `seedAmount` to the swap pool's
      reserve, and `poolAmount - seedAmount` to the gas pool, whose
      whole gweis become `recipient`'s action budget
      (`budgetCredit`).  `poolAmount` is the gross fee, seed included.
      The receiving accounts are the reserved ones
      (`Bridge.gasPoolActor`, `Bridge.ammReserveActor`), so the action
      cannot name another. -/
  | depositWithFee (recipient : ActorId) (userAmount poolAmount : Amount)
                    (depositId : Bridge.DepositId) (seedAmount : Amount)
  /-- Buy `units` of action budget for `recipient` (Genesis Plan §15E,
      frozen index 20).  The signer pays the gas pool
      `weiPerBudgetUnit * units` wei of L2 ETH.  A recipient other than
      the signer must have allowed the signer by an `allowTopUpFrom`
      clause. -/
  | topUpActionBudget (recipient : ActorId) (units : Nat)
  /-- An action on a governed room (Genesis Plan §8.11), frozen indices
      26 to 31 (`Governance.RoomAction.tag`).  Its effect on the rooms is
      `Governance.RoomAction.apply`, run by the admission layer. -/
  | room (a : Governance.RoomAction)
  /-- Sell `units` of the signer's action budget (Genesis Plan §15E, frozen
      index 32).  The gas pool pays the signer `weiPerBudgetUnit * units`
      wei of L2 ETH, what buying them put in. -/
  | sellBudget (units : Nat)
  /-- An order for a swap round, or the payment of one (Genesis Plan §8.12),
      frozen indices 33 and 34 (`Swaps.SwapAction.tag`).  Its effect on the
      rounds is `Swaps.SwapAction.apply`, run by the admission layer. -/
  | swap (a : Swaps.SwapAction)
  /-- An action on a jury pool or a deal (Genesis Plan §8.13), frozen indices
      35 to 42 (`Deals.DealAction.tag`).  Its effect on the deals is
      `Deals.DealAction.apply`, run by the admission layer. -/
  | deal (a : Deals.DealAction)
  /-- A payment, a trade or a pause of a room's agent, or a payment to the
      room's members (Genesis Plan §8.14), frozen indices 43 to 47
      (`Agents.AgentAction.tag`).  Its effect on the records is
      `AgentAction.apply`, run by the admission layer. -/
  | agent (a : Agents.AgentAction)
  -- Indices 1 to 3, 5 to 12, 17, 18 and 21 to 25 are retired: every decoder
  -- refuses them and none is ever used again.
  deriving Repr, DecidableEq

/-! ## The transition function (§4.13 / WU 3.1, KR.2) -/

/-- The kernel `Transition` an action runs when signed by `signer`.
    Cases:

    * `transfer`, `deposit`, `withdraw`, `depositWithFee` → the law of that
      name;
    * `topUpActionBudget` → a `Laws.transfer` of ETH from `signer` to
      the gas pool, and `sellBudget` → one back;
    * the authority-level actions (`replaceKey`, the local-policy actions, the room actions) → the kernel no-op
      `Laws.noop`; their effect is applied outside the kernel
      step by the admission layer;
    * a room action that pays → `Laws.transfer` out of the treasury;
    * a swap action → `Laws.transfer` into the reserve or out of it;
    * a deal action that pays → `Laws.payOut` into the court or out of
      it;
    * an action under a room's votes that pays → `Laws.transfer` out of the
      room's accounts. -/
def Action.toTransition (a : Action) (signer : ActorId) : Transition :=
  match a with
  | .transfer r s r' a            => Laws.transfer r s r' a
  | .replaceKey _ _               => Laws.noop
  -- Workstream C: bridge actions.  Compile to the corresponding
  -- balance-mutating laws.  The bridge-level effects (`consumed`
  -- map insertion, `pending` map insertion + `nextWdId` bump) are
  -- handled separately by `applyActionToBridgeState` inside
  -- `apply_bridge_admissible_with`.
  | .deposit r recipient amount d   => Laws.deposit  r recipient amount d
  | .withdraw r sender amount rcp _ => Laws.withdraw r sender amount rcp
  -- Workstream LP: actor-scoped local-policy actions.  Both compile
  -- to the kernel-level no-op (`Laws.noop`).  The
  -- authority-level effect (`localPolicies` mutation) lives in
  -- `applyActionToLocalPolicies` inside `apply_admissible` (LP.5).
  | .declareLocalPolicy _           => Laws.noop
  | .revokeLocalPolicy              => Laws.noop
  -- The budget an ETH deposit or a top-up buys is credited by the
  -- admission layer (`BudgetState.advance`).
  | .depositWithFee recipient userAmount poolAmount _ seedAmount =>
      Laws.depositWithFee 0 recipient Bridge.gasPoolActor userAmount poolAmount
        seedAmount Bridge.ammReserveActor
  | .topUpActionBudget _ units =>
      -- `units` is the second factor: `Nat.mul` recurses on it, and the
      -- Lean kernel would unfold a literal 10^9 there.
      Laws.transfer 0 signer Bridge.gasPoolActor (weiPerBudgetUnit * units)
  | .room a =>
    match a.payment? with
    | some (r, treasury, recipient, amount) => Laws.transfer r treasury recipient amount
    | none => Laws.noop
  | .sellBudget units =>
      Laws.transfer 0 Bridge.gasPoolActor signer (weiPerBudgetUnit * units)
  | .swap a =>
    let (r, payer, payee, amount) := a.payment signer
    Laws.transfer r payer payee amount
  | .deal a =>
    match a.payment? signer with
    | some (r, payer, credits) => Laws.payOut r payer credits
    | none => Laws.noop
  | .agent a =>
    match a.payment? with
    | some (r, payer, payee, amount) => Laws.transfer r payer payee amount
    | none => Laws.noop

/-- The swap action that an action is, and for whom: a room's agent orders
    for the treasury. -/
def Action.swap? (signer : ActorId) : Action → Option (ActorId × Swaps.SwapAction)
  | .swap a => some (signer, a)
  | .agent (.trade k round fromResource amount minOut) =>
    some (Governance.treasuryOf k, .order round fromResource amount minOut)
  | _ => none

end Authority
end LegalKernel
