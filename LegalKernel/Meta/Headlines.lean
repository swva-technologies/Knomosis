-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.Attributes
import LegalKernel.Kernel
import LegalKernel.RBMapLemmas

/-!
# Headline tags for the trusted core

Remediation plan §7.2, unit QG.0.  `Kernel.lean` and `RBMapLemmas.lean`
are under the two-reviewer rule and no remediation unit edits them, so
their headline theorems are tagged here, from outside.  Every other
headline carries `@[headline]` in its own file.
-/

namespace LegalKernel

attribute [headline TCB "Refinement"] impl_refines_spec
attribute [headline TCB "No silent illegality"] impl_noop_if_not_pre
attribute [headline TCB "Certified ≡ executable"] apply_certified_eq_step_impl
attribute [headline TCB "Invariant preservation"] invariant_preservation
attribute [headline TCB "Compositionality"] invariants_compose
attribute [headline TCB "Reachability"] Reachable.refl Reachable.trans
attribute [headline TCB "Per-law-set invariant"] invariant_preservation_via_laws
attribute [headline TCB "RBMap lemmas"]
  RBMap.find?_insert_self RBMap.find?_insert_other
  RBMap.sumValues_insert_absent RBMap.sumValues_insert_present

end LegalKernel
