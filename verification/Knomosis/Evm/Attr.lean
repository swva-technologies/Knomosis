-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Mathlib.Tactic.Common

/-!
Knomosis.Evm.Attr: the rewriting rules that step through lifted code (MV.1a).
-/

/-- One instruction's rule: what is left to show once it has run. -/
register_simp_attr evm_step
