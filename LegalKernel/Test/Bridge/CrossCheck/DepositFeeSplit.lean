-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.DepositFeeSplit — how the L1 bridge
splits an ETH deposit that pays into the gas pool.

Authors `deposit_fee_split.json`, which the Solidity suite of the same
name checks against the live `KnomosisBridge`:

```
poolAmount    = msgValue * chosenFeeBps / 10000
userAmount    = msgValue - poolAmount
ammSeedAmount = poolAmount * ammSeedRatioBps / 10000
receiptHash   = keccak256(abi.encode(deploymentId, sender, resourceId,
                  userAmount, poolAmount, ammSeedAmount, depositorNonce))
```

The budget the deposit buys is no field of the event: L2 derives it from
the amounts (`Authority.budgetCredit`).

This module is non-TCB.
-/

import LegalKernel
import LegalKernel.Test.Framework
import LegalKernel.Test.Property
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Bridge.CrossCheck.DepositReceiptHash

namespace LegalKernel.Test.Bridge.CrossCheck

open LegalKernel
open LegalKernel.Runtime
open LegalKernel.Bridge
open LegalKernel.Test
open LegalKernel.Test.Property

namespace DepositFeeSplit

/-- `amount * bps / 10000`, the one rounding rule both splits use. -/
def bpsShare (amount bps : Nat) : Nat := amount * bps / 10000

/-- A share of at most 10000 basis points is at most the amount, so
    neither split's subtraction truncates. -/
theorem bpsShare_le (amount bps : Nat) (h : bps ≤ 10000) : bpsShare amount bps ≤ amount :=
  Nat.div_le_of_le_mul (Nat.mul_comm 10000 amount ▸ Nat.mul_le_mul_left amount h)

/-- What a deposit's sender chose and what the deployment fixed. -/
structure Entry where
  /-- What the entry covers. -/
  category        : String
  /-- The deployment identifier (32 bytes). -/
  deploymentId    : ByteArray
  /-- The depositor's L1 address (20 bytes). -/
  sender          : ByteArray
  /-- The ETH sent, in wei. -/
  msgValue        : Nat
  /-- The share the depositor pays into the pool, in basis points. -/
  chosenFeeBps    : Nat
  /-- The deployment's swap-pool share of that, in basis points. -/
  ammSeedRatioBps : Nat
  /-- The depositor's L1 deposit counter. -/
  depositorNonce  : Nat

/-- The amount paid into the gas pool and the swap pool together. -/
def Entry.poolAmount (e : Entry) : Nat := bpsShare e.msgValue e.chosenFeeBps

/-- The amount credited to the depositor. -/
def Entry.userAmount (e : Entry) : Nat := e.msgValue - e.poolAmount

/-- The swap pool's part of `poolAmount`. -/
def Entry.ammSeedAmount (e : Entry) : Nat := bpsShare e.poolAmount e.ammSeedRatioBps

/-- The receipt hash's preimage after the deployment id: six 32-byte ABI
    words.  It involves no hashing, so Solidity checks it under every
    hash binding. -/
def Entry.receiptTail (e : Entry) : ByteArray :=
  DepositReceiptHash.concatBytes
    (DepositReceiptHash.encodeAddressLeftPadded e.sender ::
      [0, e.userAmount, e.poolAmount, e.ammSeedAmount, e.depositorNonce].map
        DepositReceiptHash.encodeUint256BE)

/-- The hand-picked entries: both ends of each parameter, and amounts
    that round. -/
def cornerEntries (deploymentId sender : ByteArray) : List Entry :=
  [ ("zero-fee",         10 ^ 18,     0,    8000, 0)
  , ("max-fee",          10 ^ 18,     5000, 0,    0)
  , ("max-fee-max-seed", 10 ^ 18,     5000, 8000, 0)
  , ("fee-rounds-away",  1,           100,  8000, 0)
  , ("seed-rounds-away", 3,           5000, 8000, 0)
  , ("residue-to-user",  12345,       333,  1,    0)
  , ("max-nonce",        1000,        100,  5000, 2 ^ 64 - 1)
  , ("ten-percent",      5 * 10 ^ 18, 1000, 3000, 7) ].map
    fun (category, msgValue, chosenFeeBps, ammSeedRatioBps, depositorNonce) =>
      { category, deploymentId, sender, msgValue, chosenFeeBps, ammSeedRatioBps, depositorNonce }

/-- One random entry: up to `2^96` wei, any admissible fee and seed
    share. -/
def genEntry (i : Nat) : Gen Entry := fun s0 =>
  let (deploymentId, s1) := DepositReceiptHash.genBytes 32 s0
  let (sender, s2) := DepositReceiptHash.genBytes 20 s1
  let (hi, s3) := genNat (2 ^ 32) s2
  let (mid, s4) := genNat (2 ^ 32) s3
  let (lo, s5) := genNat (2 ^ 32) s4
  let (chosenFeeBps, s6) := genNat 5001 s5
  let (ammSeedRatioBps, s7) := genNat 8001 s6
  let (depositorNonce, s8) := genNat (2 ^ 32) s7
  ({ category := s!"random:{i}", deploymentId, sender,
     msgValue := hi * 2 ^ 64 + mid * 2 ^ 32 + lo + 1,
     chosenFeeBps, ammSeedRatioBps, depositorNonce }, s8)

/-- The corpus `seed` names. -/
def entries (seed : UInt64) : List Entry :=
  let (deploymentId, s1) := DepositReceiptHash.genBytes 32 ⟨seed⟩
  let (sender, s2) := DepositReceiptHash.genBytes 20 s1
  cornerEntries deploymentId sender ++ (DepositReceiptHash.genN genEntry 64 s2).1

/-- One entry as JSON. -/
def Entry.toJson (e : Entry) : Json := .obj
  [ ("category",        .str e.category)
  , ("deploymentId",    .str (hexFromBytes e.deploymentId))
  , ("sender",          .str (hexFromBytes e.sender))
  , ("msgValue",        .str (hexFromUint256BE e.msgValue))
  , ("chosenFeeBps",    .num e.chosenFeeBps)
  , ("ammSeedRatioBps", .num e.ammSeedRatioBps)
  , ("userAmount",      .str (hexFromUint256BE e.userAmount))
  , ("poolAmount",      .str (hexFromUint256BE e.poolAmount))
  , ("ammSeedAmount",   .str (hexFromUint256BE e.ammSeedAmount))
  , ("receiptTail",     .str (hexFromBytes e.receiptTail))
  , ("expectedHash",    .str (hexFromBytes (hashBytes (e.deploymentId ++ e.receiptTail)))) ]

/-- The fixture. -/
def buildFixture (seed : UInt64) : Json :=
  let es := entries seed
  .obj
    [ ("header", .obj
        [ ("seed",              .num seed.toNat)
        , ("isKeccak256Linked", .bool isKeccak256Linked)
        , ("hashIdentifier",    .str (hashImplementationIdentifier ()))
        , ("count",             .num es.length) ])
    , ("entries", .arr (es.map Entry.toJson)) ]

/-- Fixture file name. -/
def fixtureName : String := "deposit_fee_split.json"

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "deposit split: the shares never exceed the amount they split"
    , body := do
        let _pin : ∀ amount bps : Nat, bps ≤ 10000 → bpsShare amount bps ≤ amount := bpsShare_le
        for e in entries (← readSeed) do
          assertEq (expected := e.msgValue) (actual := e.userAmount + e.poolAmount)
            s!"{e.category}: user + pool = value"
          assertThat (e.ammSeedAmount ≤ e.poolAmount) s!"{e.category}: seed exceeds the pool amount"
          assertEq (expected := 192) (actual := e.receiptTail.size) s!"{e.category}: tail size"
    }
  , { name := "deposit split: hand-computed values"
    , body := do
        assertEq (expected := 411) (actual := bpsShare 12345 333) "12345 at 3.33%"
        assertEq (expected := 0) (actual := bpsShare 1 100) "one wei at 1%"
        assertEq (expected := 50) (actual := bpsShare 100 5000) "exact half"
    }
  , { name := "deposit split: most entries seed the swap pool"
    , body := do
        let seeded := (entries (← readSeed)).filter (·.ammSeedAmount > 0)
        assertThat (seeded.length ≥ 50) s!"only {seeded.length} entries bind a non-zero seed"
    }
  , { name := "deposit split: write deposit_fee_split.json"
    , body := do writeHashDependentFixture fixtureName (buildFixture (← readSeed)).encode
    } ]

end DepositFeeSplit
end LegalKernel.Test.Bridge.CrossCheck
