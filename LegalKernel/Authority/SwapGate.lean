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
# LegalKernel.Authority.SwapGate — the swap rounds after one action

Genesis Plan §8.12.  `nextSwaps` is to the swap rounds what
`nextGovernance` is to the rooms: the state after the action, or `none`
where the ledger refuses it.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Authority

open LegalKernel.Swaps

/-- What the reserve holds of a resource. -/
def reserveOf (base : State) (r : ResourceId) : Amount :=
  getBalance base r Bridge.ammReserveActor

/-- **The swap rounds after one action**, taken in turn `now` from
    balances `base`; `none` where a swap action does not apply. -/
def nextSwaps (now : Governance.Turn) (action : Action) (signer : ActorId) (base : State)
    (s : SwapState) : Option SwapState :=
  match action.swap? signer with
  | some (account, a) => a.apply now account (reserveOf base) s
  | none => some s

end Authority
end LegalKernel
