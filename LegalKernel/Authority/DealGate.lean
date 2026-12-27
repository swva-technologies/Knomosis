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
# LegalKernel.Authority.DealGate — the deals after one action

Genesis Plan §8.13.  `nextDeals` is to the deals what `nextGovernance` is
to the rooms: the state after the action, or `none` where the ledger
refuses it.  A deal is opened by its payer, or by a room's vote.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Authority

open LegalKernel.Deals

/-- **The deals after one action**, taken in turn `now`; `none` where a deal
    action does not apply, or where a room would open a deal that another
    account pays. -/
def nextDeals (now : Governance.Turn) (action : Action) (signer : ActorId) (s : DealState) :
    Option DealState :=
  match action with
  | .deal a => a.apply now signer s
  | .room (.enact room number (.deal terms)) =>
    if terms.payer = Governance.treasuryOf room then s.openDeal now number terms else none
  | _ => some s

end Authority
end LegalKernel
