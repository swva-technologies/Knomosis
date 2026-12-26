-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Encoding.SignedAction — Phase-4 WU 4.4 / WU 4.6 /
WU 4.7 tests for the `SignedAction` encoder.
-/

import LegalKernel.Test.Framework
import LegalKernel.Encoding.SignedAction

namespace LegalKernel.Test.Encoding
namespace SignedActionTests

open LegalKernel.Encoding
open LegalKernel.Authority

/-- Round-trip of a signed transfer. -/
def signedTransferRT : TestCase := {
  name := "SignedAction with transfer roundtrip"
  body := do
    let st : SignedAction := {
      action := .transfer 1 2 3 4,
      signer := 5,
      nonce  := 7,
      sig    := ⟨Array.replicate wireSignatureSize 0xAA⟩, limits := {}
    }
    match Encodable.decode (T := SignedAction) (Encodable.encode st) with
    | .ok (st', rest) =>
      assertEq st.signer st'.signer "decoded signer"
      assertEq st.nonce st'.nonce "decoded nonce"
      assertEq st.sig.size st'.sig.size "decoded sig size"
      assertEq st.action st'.action "decoded action"
      assertEq (0 : Nat) rest.length "no residual"
    | .error _ => throw <| IO.userError "decode failed"
}

/-- Round-trip of a signed replaceKey. -/
def signedReplaceKeyRT : TestCase := {
  name := "SignedAction with replaceKey roundtrip"
  body := do
    let pk : PublicKey := ⟨#[0x11, 0x22, 0x33, 0x44]⟩
    let sig : Signature := ⟨Array.replicate wireSignatureSize 0xAA⟩
    let st : SignedAction := {
      action := .replaceKey 10 pk,
      signer := 10,
      nonce  := 0,
      sig    := sig, limits := {}
    }
    match Encodable.decode (T := SignedAction) (Encodable.encode st) with
    | .ok (st', _) =>
      assertEq st.signer st'.signer "decoded signer"
      assertEq st.nonce st'.nonce "decoded nonce"
    | .error _ => throw <| IO.userError "decode failed"
}

/-- A signature of any other length does not decode. -/
def signatureLengthRefused : TestCase := {
  name := "a signature that is not 65 bytes is refused"
  body := do
    for n in [0, 1, 64, 66, 256] do
      let st : SignedAction :=
        { action := .transfer 1 2 3 4, signer := 2, nonce := 0, sig := ⟨Array.replicate n 0xAA⟩, limits := {} }
      match Encodable.decode (T := SignedAction) (Encodable.encode st) with
      | .ok _ => throw <| IO.userError s!"a {n}-byte signature decoded"
      | .error _ => pure ()
}

/-- A policy whose one clause lists `n` actors: `36 + 9 * n` bytes. -/
def allowlist (n : Nat) : LocalPolicy :=
  { clauses := [.requireRecipientIn 1 ((List.range n).map UInt64.ofNat)] }

/-- The longest allowlist the policy limit takes is well inside the
    signed-action limit, and one entry more is refused. -/
def longestAction : TestCase := {
  name := "an action with the longest allowlist fits, one entry more does not decode"
  body := do
    let signed (n : Nat) : SignedAction :=
      { action := .declareLocalPolicy (allowlist n), signer := 2, nonce := 0
      , sig := ⟨Array.replicate wireSignatureSize 0xAA⟩, limits := {} }
    let longest := (LocalPolicy.MAX_POLICY_ENCODE_BYTES - 36) / 9
    let bytes := Encodable.encode (signed longest)
    assertEq (36 + 9 * longest) (LocalPolicy.encode (allowlist longest)).length "policy size"
    assertEq (36 + 9 * longest + 128) bytes.length "action size"
    assertThat (decide (bytes.length ≤ MAX_SIGNED_ACTION_BYTES)) "inside the limit"
    match Encodable.decode (T := SignedAction) bytes with
    | .ok (st, _) => assertEq (signed longest).action st.action "it round-trips"
    | .error _ => throw <| IO.userError "the longest action did not decode"
    match Encodable.decode (T := SignedAction) (Encodable.encode (signed (longest + 1))) with
    | .ok _ => throw <| IO.userError "an over-length policy decoded"
    | .error _ => pure ()
}

/-- Term-level API check: `signedAction_encode_length_le` signature. -/
def signedActionLengthAPI : TestCase := {
  name := "signedAction_encode_length_le API stability"
  body := do
    let _proof : ∀ (st : SignedAction) (es : ExtendedState),
        widthGate st es = true →
        st.sig.size = wireSignatureSize →
        (Encodable.encode (T := SignedAction) st).length ≤ MAX_SIGNED_ACTION_BYTES :=
      signedAction_encode_length_le
    pure ()
}

/-- Term-level API check: `signedAction_roundtrip` signature. -/
def signedActionRoundtripAPI : TestCase := {
  name := "signedAction_roundtrip API stability"
  body := do
    let _proof : ∀ (st : SignedAction) (rest : Stream),
        SignedAction.fieldsBounded st →
        Encodable.decode (T := SignedAction) (Encodable.encode st ++ rest)
          = .ok (st, rest) :=
      signedAction_roundtrip
    pure ()
}

/-- Term-level API check: `signedAction_encode_injective` signature. -/
def signedActionInjectiveAPI : TestCase := {
  name := "signedAction_encode_injective API stability"
  body := do
    let _proof : ∀ (st₁ st₂ : SignedAction),
        SignedAction.fieldsBounded st₁ → SignedAction.fieldsBounded st₂ →
        Encodable.encode (T := SignedAction) st₁ =
        Encodable.encode (T := SignedAction) st₂ → st₁ = st₂ :=
      signedAction_encode_injective
    pure ()
}

/-- All tests. -/
def tests : List TestCase :=
  [signedTransferRT, signedReplaceKeyRT, signatureLengthRefused, longestAction,
   signedActionLengthAPI, signedActionRoundtripAPI,
   signedActionInjectiveAPI]

end SignedActionTests
end LegalKernel.Test.Encoding
