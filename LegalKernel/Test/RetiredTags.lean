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

/-- Retired `Action` tags: the dispute and fault-proof record actions,
    the separate delegated top-up, the budget refund and the L1-AMM
    mirror. -/
def retiredActionTags : List Nat := [8, 9, 10, 11, 17, 18, 21, 22, 23]

/-- Retired `Event` tags: the dispute and fault-proof game events, the
    separate delegated top-up and the L1-AMM mirror. -/
def retiredEventTags : List Nat := [5, 6, 7, 13, 14, 15, 19, 21]

/-- The `Action` tags in use, ascending. -/
def liveActionTags : List Nat := (List.range 32).filter (!retiredActionTags.contains ·)

/-- The `Action` tags the L1's step verifier settles: all but the room
    actions, which join it with plan unit GL.5a.  Until then the binary's
    policy refuses them (`Bridge.binaryRule`). -/
def l1ActionTags : List Nat := liveActionTags.filter (· < 26)

/-- The `Event` tags in use, ascending. -/
def liveEventTags : List Nat := (List.range 31).filter (!retiredEventTags.contains ·)

end LegalKernel.Test
