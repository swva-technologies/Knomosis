-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-!
# The permanent holes in the tag spaces

`Action` and `Event` constructors carry frozen indices (`docs/abi.md`
§4 and §5).  Deleting a constructor leaves its index as a hole that is
never used again, so a frame an old build wrote cannot decode as
something else.  The codec and corpus suites share these lists.
-/

namespace LegalKernel.Test

/-- Retired `Action` tags: mint, burn, freeze, reward and the two bulk
    payments, the dispute and fault-proof record actions,
    the separate delegated top-up, the budget refund, the L1-AMM
    mirror, the sweep of the swap reserves, the bridge's registration of
    a key and the swap priced one at a time. -/
def retiredActionTags : List Nat :=
  [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 21, 22, 23, 24, 25]

/-- Retired `Event` tags: the dispute and fault-proof game events, the
    reward, the separate delegated top-up, the gas-pool claim, the L1-AMM mirror,
    the sweep of the swap reserves and the swap priced one at a time. -/
def retiredEventTags : List Nat := [5, 6, 7, 8, 13, 14, 15, 18, 19, 21, 22, 23]

/-- The `Action` tags in use, ascending. -/
def liveActionTags : List Nat := (List.range 43).filter (!retiredActionTags.contains ·)

/-- The `Event` tags in use, ascending. -/
def liveEventTags : List Nat := (List.range 43).filter (!retiredEventTags.contains ·)

end LegalKernel.Test
