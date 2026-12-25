-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
# LegalKernel.Bridge.Reachable — the bridge actions

GENESIS_PLAN §7.6.4 / §7.6.5 (chain-level bridge accounting).

`BridgeAction` enumerates exactly the three `Action` constructors whose
`applyActionToBridgeState` arm is non-identity: `deposit`,
`depositWithFee` and `withdraw`.  They move the per-resource L2 supply
in lockstep with `totalDeposited` / `totalWithdrawn`
(`Bridge/ChainAccounting.lean`); `Bridge/SupplyClass.lean` classes them
as bridge-backed, and `Bridge/RuntimeAccounting.lean` composes every
action's per-step fact along the runtime trace.
`apply_bridge_admissible_with_base` reduces a bridge step's kernel
state to `step_impl`.

This is a Lean-level proof artefact: nothing here serialises, and
`BridgeAction` is **not** a wire extension of `Action`.

This module is **not** part of the kernel TCB.
-/

import LegalKernel.Bridge.Admissible

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority

/-- The bridge-state-mutating actions: exactly the three `Action`
    constructors whose `applyActionToBridgeState` arm is non-identity. -/
inductive BridgeAction where
  /-- An L1 → L2 deposit (no fee): credits `amount` of `r` to
      `recipient`, recording `depositId` as consumed. -/
  | deposit (r : ResourceId) (recipient : ActorId) (amount : Amount)
      (depositId : DepositId)
  /-- An ETH deposit with a fee: credits `userAmount` to `recipient` and
      `poolAmount` to the gas pool (`seedAmount` of it to the swap
      pool), and records `depositId` as consumed. -/
  | depositWithFee (recipient : ActorId) (userAmount poolAmount : Amount)
      (depositId : DepositId) (seedAmount : Amount)
  /-- An L2 → L1 withdrawal: burns `amount` of `r` from `sender` and
      appends a pending withdrawal to `recipient`, who gives up at most
      `maxFee` to be paid early. -/
  | withdraw (r : ResourceId) (sender : ActorId) (amount : Amount)
      (recipient : EthAddress) (maxFee : Amount)
  deriving Repr, DecidableEq

/-- Embed a `BridgeAction` into the full `Action` type. -/
def BridgeAction.toAction : BridgeAction → Action
  | .deposit r recipient amount d => Action.deposit r recipient amount d
  | .depositWithFee recipient ua pa d sa =>
      Action.depositWithFee recipient ua pa d sa
  | .withdraw r sender amount rcp maxFee => Action.withdraw r sender amount rcp maxFee

/-- `BridgeAction.toAction` is injective: distinct bridge actions embed
    to distinct `Action`s.  Each target `Action` constructor is
    injective and the three are pairwise distinct. -/
theorem BridgeAction.toAction_injective {a b : BridgeAction}
    (h : a.toAction = b.toAction) : a = b := by
  cases a <;> cases b <;> simp_all [BridgeAction.toAction]

/-- The kernel `base` field after one bridge step is exactly the
    `step_impl` of the signer-aware compiled transition: the bridge
    override `{ … with bridge := … }` leaves `.base` untouched and the
    underlying `apply_admissible_with` reduces by
    `apply_admissible_with_base`.  Holds definitionally. -/
theorem apply_bridge_admissible_with_base
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : LedgerAction) (idx : Nat)
    (h : BridgeAdmissibleWith verify P d es st) :
    (apply_bridge_admissible_with verify P d es st idx h).base =
      step_impl es.base (Action.toTransition st.action st.signer) := rfl

end Bridge
end LegalKernel
