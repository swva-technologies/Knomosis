-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.Eip712: the shared EIP-712 parts
(`LegalKernel/Bridge/Eip712.lean`): the prefix, the 32-byte number
encoding, the L1 domain separator, and the full types of their theorems.
What a user signs is tested in `Test/Authority/TypedAction.lean`.
-/

import LegalKernel
import LegalKernel.Bridge.Eip712
import LegalKernel.Test.Framework

namespace LegalKernel.Test.Bridge
namespace Eip712Tests

open LegalKernel
open LegalKernel.Runtime
open LegalKernel.Bridge
open LegalKernel.Test

/-! ## Test fixtures -/

/-- A test domain on Ethereum mainnet. -/
def testDomain : DomainParams := {
  name := ByteArray.mk "Knomosis".toUTF8.data
  version := ByteArray.mk "1".toUTF8.data
  chainId := 1
  rollupId := 42
  verifyingContract := ByteArray.mk #[
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00  -- 20-byte zero address
  ]
}

/-- The same domain on Sepolia. -/
def altDomain : DomainParams :=
  { testDomain with chainId := 11155111 }

/-! ## Prefix-shape tests -/

/-- The EIP-712 prefix is exactly 2 bytes (0x19, 0x01). -/
def prefixIsTwoBytes : TestCase := {
  name := "eip712Prefix is 2 bytes"
  body := assertEq (expected := 2) (actual := eip712Prefix.size) "prefix size"
}

/-- The first byte of the prefix is 0x19. -/
def prefixFirstByte : TestCase := {
  name := "eip712Prefix[0] = 0x19"
  body := do
    match eip712Prefix.toList with
    | head :: _ => assertEq (expected := (0x19 : UInt8)) (actual := head) "prefix[0]"
    | [] => throw <| IO.userError "prefix empty"
}

/-- The second byte of the prefix is 0x01. -/
def prefixSecondByte : TestCase := {
  name := "eip712Prefix[1] = 0x01"
  body := do
    match eip712Prefix.toList with
    | _ :: second :: _ => assertEq (expected := (0x01 : UInt8)) (actual := second) "prefix[1]"
    | _ => throw <| IO.userError "prefix too short"
}

/-! ## Type-string sanity tests

The type strings declare each field's EIP-712 type (`bytes32`,
`uint256`, `bytes`, `string`, etc.).  A spec-compliant wallet
parses the type string and applies the per-field encoding rule.
These tests pin the type strings to the exact values the Lean
encoder agrees with — a future change that desyncs the type
string from the encoder would fail here. -/

/-- The EIP-712 domain type string declares the five fields in the
    expected order with the documented types.  Used by the wallet
    to determine encoding rules. -/
def domainTypeStringExact : TestCase := {
  name := "eip712DomainTypeString declares 5 fields in EIP-712 order"
  body := assertEq
    (expected := "EIP712Domain(string name,string version,uint256 chainId,uint256 rollupId,bytes verifyingContract)")
    (actual := eip712DomainTypeString) "domain type string"
}

/-- The domain type string declares `bytes verifyingContract` (not
    `address`) — matching our hash-based canonicalization. -/
def domainTypeStringContractIsBytes : TestCase := {
  name := "eip712DomainTypeString declares bytes (not address) for verifyingContract"
  body := do
    let expected :=
      "EIP712Domain(string name,string version,uint256 chainId,uint256 rollupId,bytes verifyingContract)"
    assertEq (expected := expected) (actual := eip712DomainTypeString)
      "verifyingContract is bytes"
}

/-! ## Domain separator shape tests -/

/-- The domain separator is 32 bytes. -/
def domainSeparatorSize : TestCase := {
  name := "eip712DomainSeparator is 32 bytes"
  body := assertEq (expected := 32) (actual := (eip712DomainSeparator hashBytes testDomain).size)
    "ds size"
}

/-- The domain pre-hash is 192 bytes (6 × 32). -/
def domainPreHashSize : TestCase := {
  name := "domainPreHash is 192 bytes"
  body := assertEq (expected := 192) (actual := (domainPreHash hashBytes testDomain).size)
    "preHash size"
}

/-- The domain type hash is 32 bytes. -/
def domainTypeHashSize : TestCase := {
  name := "eip712DomainTypeHash is 32 bytes"
  body := assertEq (expected := 32) (actual := (eip712DomainTypeHash hashBytes).size) "size"
}

/-! ## Determinism tests -/

/-- The domain separator is deterministic. -/
def dsDeterministic : TestCase := {
  name := "eip712DomainSeparator is deterministic"
  body := do
    let ds1 := eip712DomainSeparator hashBytes testDomain
    let ds2 := eip712DomainSeparator hashBytes testDomain
    if ds1.toList == ds2.toList then pure ()
    else throw <| IO.userError "non-deterministic domain separator"
}

/-! ## Cross-deployment distinguishability (value-level §25 analogue) -/

/-- Distinct domain params (different chainId) produce distinct
    domain separators (assuming no hash collision in the FNV
    fallback's specific computation; this test exercises the
    expected behaviour). -/
def crossDomainsDistinguishable : TestCase := {
  name := "distinct DomainParams produce distinct domain separators"
  body := do
    let ds1 := eip712DomainSeparator hashBytes testDomain
    let ds2 := eip712DomainSeparator hashBytes altDomain
    if ds1.toList == ds2.toList then
      throw <| IO.userError
        "domain separators collided across distinct chainId — fallback hash collision OR bug"
    else pure ()
}

/-! ## encodeUint256BE tests -/

/-- `encodeUint256BE` produces 32 bytes for any input. -/
def encodeUintSize : TestCase := {
  name := "encodeUint256BE is always 32 bytes"
  body := do
    assertEq (expected := 32) (actual := (encodeUint256BE 0).size) "0"
    assertEq (expected := 32) (actual := (encodeUint256BE 1).size) "1"
    assertEq (expected := 32) (actual := (encodeUint256BE 0xCAFEBABE).size) "0xCAFEBABE"
}

/-- `encodeUint256BE 0` is 32 zero bytes. -/
def encodeUintZero : TestCase := {
  name := "encodeUint256BE 0 is all zeros"
  body := do
    let bs := (encodeUint256BE 0).toList
    -- All 32 bytes should be 0.
    for i in [0:32] do
      match bs[i]? with
      | some b =>
        if b ≠ 0 then
          throw <| IO.userError s!"byte {i} is {b}, expected 0"
      | none => throw <| IO.userError s!"index {i} out of range"
}

/-- `encodeUint256BE 1` has 31 zero bytes followed by a single
    `0x01` (the BE encoding of 1 in 32 bytes). -/
def encodeUintOne : TestCase := {
  name := "encodeUint256BE 1 is 31 zeros + 0x01"
  body := do
    let bs := (encodeUint256BE 1).toList
    -- Last byte should be 0x01; all others 0.
    match bs.getLast? with
    | some last => assertEq (expected := (0x01 : UInt8)) (actual := last) "last byte"
    | none => throw <| IO.userError "encoding empty"
    -- First 31 bytes should be 0.
    for i in [0:31] do
      match bs[i]? with
      | some b =>
        if b ≠ 0 then
          throw <| IO.userError s!"byte {i} is {b}, expected 0"
      | none => throw <| IO.userError s!"index {i} out of range"
}

/-- `encodeUint256BE` is injective on UInt64-bounded inputs. -/
def encodeUintInjectiveValueLevel : TestCase := {
  name := "encodeUint256BE 1 ≠ encodeUint256BE 2 (value-level)"
  body := do
    if (encodeUint256BE 1).toList == (encodeUint256BE 2).toList then
      throw <| IO.userError "encodings of 1 and 2 collided"
}

/-! ## Term-level API stability for the headline theorems -/

/-- Theorem #25 (`eip712DomainSeparator_distinguishes`) API stability. -/
def dsDistinguishesAPI : TestCase := {
  name := "eip712DomainSeparator_distinguishes API stability"
  body := do
    let _proof :
        ∀ {H : ByteArray → ByteArray}, Hash32 H →
        ∀ (p₁ p₂ : DomainParams),
          CollisionFreeOn
            (domainPreHash H p₁ :: domainPreHash H p₂ ::
              domainPreHashPreimages p₁ p₂) H →
          ∀ (_hcb₁ : p₁.chainId < 256 ^ 32) (_hcb₂ : p₂.chainId < 256 ^ 32)
            (_hrb₁ : p₁.rollupId < 256 ^ 32) (_hrb₂ : p₂.rollupId < 256 ^ 32),
            p₁ ≠ p₂ →
            eip712DomainSeparator H p₁ ≠ eip712DomainSeparator H p₂ :=
      @eip712DomainSeparator_distinguishes
    pure ()
}

/-- `domainPreHash_injective` API stability. -/
def domainPreHashInjectiveAPI : TestCase := {
  name := "domainPreHash_injective API stability"
  body := do
    let _proof :
        ∀ {H : ByteArray → ByteArray}, Hash32 H →
        ∀ (p₁ p₂ : DomainParams),
          CollisionFreeOn (domainPreHashPreimages p₁ p₂) H →
          ∀ (_hcb₁ : p₁.chainId < 256 ^ 32) (_hcb₂ : p₂.chainId < 256 ^ 32)
            (_hrb₁ : p₁.rollupId < 256 ^ 32) (_hrb₂ : p₂.rollupId < 256 ^ 32),
            domainPreHash H p₁ = domainPreHash H p₂ → p₁ = p₂ :=
      @domainPreHash_injective
    pure ()
}

/-- `encodeUint256BE_injective` API stability. -/
def encodeUintInjectiveAPI : TestCase := {
  name := "encodeUint256BE_injective API stability"
  body := do
    let _proof :
        ∀ (n₁ n₂ : Nat), n₁ < 256 ^ 32 → n₂ < 256 ^ 32 →
          encodeUint256BE n₁ = encodeUint256BE n₂ → n₁ = n₂ :=
      encodeUint256BE_injective
    pure ()
}

/-- `encodeUint256BE_size` API stability. -/
def encodeUintSizeAPI : TestCase := {
  name := "encodeUint256BE_size API stability"
  body := do
    let _proof : ∀ (n : Nat), (encodeUint256BE n).size = 32 :=
      encodeUint256BE_size
    pure ()
}

/-- `eip712Prefix_size` API stability. -/
def prefixSizeAPI : TestCase := {
  name := "eip712Prefix_size API stability"
  body := do
    let _proof : eip712Prefix.size = 2 := eip712Prefix_size
    pure ()
}

/-- `eip712DomainSeparator_size` API stability. -/
def dsSizeAPI : TestCase := {
  name := "eip712DomainSeparator_size API stability"
  body := do
    let _proof : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (p : DomainParams), (eip712DomainSeparator H p).size = 32 :=
      @eip712DomainSeparator_size
    pure ()
}

/-- All tests. -/
def tests : List TestCase :=
  [ prefixIsTwoBytes, prefixFirstByte, prefixSecondByte,
    domainTypeStringExact, domainTypeStringContractIsBytes,
    domainSeparatorSize, domainPreHashSize, domainTypeHashSize,
    dsDeterministic, crossDomainsDistinguishable,
    encodeUintSize, encodeUintZero, encodeUintOne, encodeUintInjectiveValueLevel,
    dsDistinguishesAPI, domainPreHashInjectiveAPI, encodeUintInjectiveAPI, encodeUintSizeAPI,
    prefixSizeAPI, dsSizeAPI ]

end Eip712Tests
end LegalKernel.Test.Bridge
