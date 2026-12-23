-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-!
# LegalKernel.Runtime.HexFormat — hex text for the CLIs

The hex rendering shared by the `knomosis` and `knomosis-replay`
binaries.  Genesis Plan §8.7.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Runtime.HexFormat

/-- Bytes as lowercase hex with no `0x` prefix, two digits a byte. -/
def bytesHex (bs : ByteArray) : String :=
  let digit (n : Nat) : Char :=
    if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n - 10 + 97)
  bs.toList.foldl
    (fun acc b => acc ++ String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)])
    ""

end LegalKernel.Runtime.HexFormat
