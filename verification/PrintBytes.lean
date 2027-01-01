-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.Lift.KnomosisLawGate.Cert
import Knomosis.Lift.KnomosisStepLaws.Cert
import Knomosis.Lift.KnomosisStepVMRoot.Cert

/-!
PrintBytes: the bytes that the proofs are about, in hex, for `check.sh` to
compare with the build of the contract.
-/

/-- Two hex digits. -/
def hexByte (b : UInt8) : String :=
  String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]

/-- Print the bytes of the contract named. -/
def main (args : List String) : IO UInt32 := do
  let code ← match args with
    | ["KnomosisStepVMRoot"] => pure Knomosis.Lift.KnomosisStepVMRoot.code
    | ["KnomosisStepLaws"] => pure Knomosis.Lift.KnomosisStepLaws.code
    | ["KnomosisLawGate"] => pure Knomosis.Lift.KnomosisLawGate.code
    | _ => IO.eprintln "usage: PrintBytes.lean <contract>"; return 2
  IO.print (String.join (code.toList.map hexByte))
  return 0
