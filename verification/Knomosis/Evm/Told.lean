-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Evm.Answer

/-!
Knomosis.Evm.Told: what a run learns from the calls that it makes (MV.1e, MV.2b).
-/

namespace Knomosis.Evm

open Jaune Blanc.Lift

/-- What a run was told: a call that it made returned `out`, or failed. -/
def Told (T : Frame.Run.Node) (ctx : CallContext) (target : U256) (input : Bytes) : Option Bytes → Prop
  | some out => Asked T ctx target input out
  | none => Unanswered T ctx target input

end Knomosis.Evm
