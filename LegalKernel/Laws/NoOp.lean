-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Laws.NoOp — the transition that changes no balance.

The actions whose effect lies outside the kernel's `State` (keys, local
policies, room and deal actions that pay nobody) run it as their kernel
step (Genesis Plan §4.13); the admission layer applies their effect.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.Conservation

namespace LegalKernel
namespace Laws

/-- The transition that is always allowed and leaves the state as it is. -/
def noop : Transition where
  pre        := fun _ => True
  decPre     := fun _ => inferInstance
  apply_impl := fun s => s

/-- `noop` keeps every resource's supply. -/
instance noop_isConservative : IsConservative noop where
  conserves := fun _ _ _ => rfl

end Laws
end LegalKernel
