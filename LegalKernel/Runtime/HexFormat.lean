-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.Cell

/-!
# LegalKernel.Runtime.HexFormat — hex and cell-key text for the CLIs

The hex rendering shared by the `knomosis` and `knomosis-replay`
binaries and the terminate-bundle JSON
(`FaultProof/TerminateBundle.lean`), which the Rust observer's
`OpenedCell` parses.  Genesis Plan §8.7.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Runtime.HexFormat

open LegalKernel.FaultProof

/-- Bytes as lowercase hex with no `0x` prefix, two digits a byte. -/
def bytesHex (bs : ByteArray) : String :=
  let digit (n : Nat) : Char :=
    if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n - 10 + 97)
  bs.toList.foldl
    (fun acc b => acc ++ String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)])
    ""

/-- Format a `CellTag` as `(kindIndex, keyA, keyB)` JSON-stable
    decimal + hex strings.  Both keys are formatted as 16 hex
    chars (low 64 bits, big-endian, left-zero-padded).

    Note: `DepositId` / `WithdrawalId` are `Nat` and may
    structurally exceed `2^64`.  The cross-stack contract
    truncates to the low 64 bits because the Rust `OpenedCell`
    struct's `u128` keys use the same low-bit projection in JSON.  Production
    deployments must keep their deposit / withdrawal IDs within
    the `u64` range (this is also the Solidity contract's bound
    since the L1-side `depositId` field is `uint64`).  -/
def formatCellTag (t : CellTag) : String × String × String :=
  let toHexU64 (n : Nat) : String :=
    let lo : Nat := n % (1 <<< 64)
    -- 16 hex chars = 8 bytes; left-padded with '0'.
    let raw := Nat.toDigits 16 lo
    let pad := List.replicate (16 - raw.length) '0'
    String.ofList (pad ++ raw)
  let (kind, keyA, keyB) := t.flatKey
  (toString kind, toHexU64 keyA, toHexU64 keyB)

end LegalKernel.Runtime.HexFormat
