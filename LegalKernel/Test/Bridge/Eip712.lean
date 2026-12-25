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
encoding, and the full types of their theorems.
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

/-- All tests. -/
def tests : List TestCase :=
  [ prefixIsTwoBytes, prefixFirstByte, prefixSecondByte,
    encodeUintSize, encodeUintZero, encodeUintOne, encodeUintInjectiveValueLevel,
    encodeUintInjectiveAPI, encodeUintSizeAPI,
    prefixSizeAPI ]

end Eip712Tests
end LegalKernel.Test.Bridge
