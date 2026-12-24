-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.Evm.Ends
import Knomosis.Lift.KnomosisStepVMRoot.Cert

/-!
Knomosis.StepVMRoot.Functions: where the functions of `KnomosisStepVMRoot`
are in its lifted program (MV.1a).

The numbers are the entries of the generated certificate, so they move when
the bytes do.  Nothing trusts them: a proof about the wrong function fails.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm

/-- The lifted program of the deployed bytes. -/
abbrev prog : List SFunc := Lift.KnomosisStepVMRoot.cert.prog

/-- Entering the function at `k` runs the code there. -/
theorem code (k : Nat) (h : k < prog.length := by decide +kernel) {ctx : CallContext} {s : St}
    {Q : Res → Prop} : Enter prog ctx k s Q ↔ Ends prog ctx prog[k] s Q := enter h

/-- `SmtMultiVerifier._join`. -/
abbrev joinFn : Nat := 206

end Knomosis.StepVMRoot
