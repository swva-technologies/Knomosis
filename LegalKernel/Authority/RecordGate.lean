-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.DealGate
import LegalKernel.Authority.GovernanceGate
import LegalKernel.Authority.LawGate
import LegalKernel.Authority.SwapGate

/-!
# LegalKernel.Authority.RecordGate — one action's effect on all records

Genesis Plan §8.11 to §8.14.  Rooms, swap rounds, deals and the newer laws
each have a rule for what an action does to them (`nextGovernance`,
`nextSwaps`, `nextDeals`, `nextLaws`).  The ledger asks them together: it takes the action where all of
them do, and stores what each of them makes of it.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Authority

namespace Records

/-- **Whether the rules take an action**, in turn `now` and from balances
    `base`. -/
def accepts (now : Governance.Turn) (action : Action) (signer : ActorId) (base : State)
    (s : Records) : Bool :=
  (nextGovernance now action signer s.governance).isSome &&
    (nextSwaps now action signer base s.swaps).isSome &&
    (nextDeals now action signer s.deals).isSome &&
    (nextLaws now action signer base s).isSome

/-- **The records after it.**  A rule that refuses leaves its own alone. -/
def after (now : Governance.Turn) (action : Action) (signer : ActorId) (base : State)
    (s : Records) : Records :=
  { governance := (nextGovernance now action signer s.governance).getD s.governance
    swaps := (nextSwaps now action signer base s.swaps).getD s.swaps
    deals := (nextDeals now action signer s.deals).getD s.deals
    laws := (nextLaws now action signer base s).getD s.laws }

/-- An accepted action takes each family where its own rule does. -/
theorem accepts_iff {now : Governance.Turn} {action : Action} {signer : ActorId} {base : State}
    {s : Records} : s.accepts now action signer base = true ↔
      nextGovernance now action signer s.governance = some (s.after now action signer base).governance ∧
      nextSwaps now action signer base s.swaps = some (s.after now action signer base).swaps ∧
      nextDeals now action signer s.deals = some (s.after now action signer base).deals ∧
      nextLaws now action signer base s = some (s.after now action signer base).laws := by
  have h {α : Type} (o : Option α) (x : α) : o.isSome = true ↔ o = some (o.getD x) := by
    cases o <;> simp
  simp only [accepts, after, Bool.and_eq_true, h _ s.governance, h _ s.swaps, h _ s.deals, h _ s.laws, and_assoc]

end Records

end Authority
end LegalKernel
