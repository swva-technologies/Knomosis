-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-!
# LegalKernel.Checks.Said — what a check of a law looks like to a person

Remediation plan LI.7.  Before a wallet asks for a signature, an app shows the
conditions of the action, and which of them do not hold now.  The families of
laws each have a list of checks (`Checks/Rooms.lean`, `Checks/Swaps.lean`,
`Checks/Deals.lean`): a check carries the values it compares, says whether
they pass, and has one sentence.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Checks

/-- What a person is shown of a check. -/
structure Said where
  /-- Its name, which never changes, so that an app can translate it. -/
  name   : String
  /-- The condition, as one sentence to who signs. -/
  text   : String
  /-- The values it compares, each with what it is.  `none` is something that
      never happened. -/
  values : List (String × Option Nat) := []
  deriving Repr, DecidableEq

/-- What a person is told of a check: the condition, whether it holds, and what
    would make it hold. -/
structure Answer extends Said where
  /-- Whether it holds now. -/
  holds  : Bool
  /-- If it does not, the values that would have to change, and to what.  Empty
      if nothing that the signer names, and no wait, would do. -/
  change : List (String × Nat) := []
  deriving Repr, DecidableEq

/-- The answer of a check: `near` proposes values, and they count only if they
    pass. -/
def Answer.of {α : Type} (holds : α → Bool) (said : α → Said) (near : α → Option α) (c : α) : Answer :=
  { said c with
    holds  := holds c
    change := if holds c then [] else
      (((near c).filter holds).map fun c' => ((said c).values.zip (said c').values).filterMap fun
        | ((_, was), (label, some is)) => if was = some is then none else some (label, is)
        | _ => none).getD [] }

/-- What a law asks before it goes on. -/
theorem guard_isSome {β : Type} (p : Prop) [Decidable p] (f : Unit → Option β) :
    ((guard p : Option Unit).bind f).isSome ↔ p ∧ (f ()).isSome := by
  by_cases h : p <;> simp [guard, h]

/-- And what follows once nothing more can fail. -/
theorem bind_some_isSome {α β : Type} (o : Option α) (f : α → β) :
    (o.bind fun a => some (f a)).isSome = o.isSome := by cases o <;> rfl

end Checks
end LegalKernel
