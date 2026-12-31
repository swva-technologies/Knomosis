-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.Lift.KnomosisStepVMRoot.Check
import Knomosis.StepVMRoot.Functions

/-!
Knomosis.StepVMRoot.Bytes: from the lifted program to the deployed bytes
(MV.1a).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm

/-- **From the deployed bytes.**  A call of `KnomosisStepVMRoot` that does not halt exceptionally
ends in a way that `Q` accepts, if its lifted program does. -/
theorem of_program {x : Frame.Running} {ex : Frame.Exit} {Q : Res → Prop}
    (hcode : x.context.code = Lift.KnomosisStepVMRoot.code) (hpc : x.pc = 0)
    (hstack : x.state.machine.stack = []) (hmem : x.state.machine.memory = .empty)
    (hstops : Stops ex) (t : Frame.Run x (.exit (.ok ex))) {ctx : Env} (hx : x.context = ctx)
    (hn : ctx.answer = none)
    (hw : ∀ op s s', StepIn ⟨x, .ok ex, t⟩ ctx s (.plain op) s' → ctx.Holds s.world op)
    (h : Enter prog ctx 0 ⟨[], .empty⟩ Q) : ∃ r : Res, r.Of (StepIn ⟨x, .ok ex, t⟩) prog ctx (.halted ex) ∧ Q r :=
  bytes_sound Lift.KnomosisStepVMRoot.cert_check hcode hpc hstops t hx hw hn
    (by rwa [show St.of x.state = ⟨[], .empty⟩ from St.ext hstack hmem])

end Knomosis.StepVMRoot
