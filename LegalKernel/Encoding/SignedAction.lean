-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Encoding.SignedAction — `Encodable` instance for `SignedAction`.

Phase 4 WU 4.4 + WU 4.6 + WU 4.7.  The `SignedAction` structure (an
`Action` plus signer / nonce / signature) is the canonical wire form
that the runtime (Phase 5) accepts over the network.  This module
provides the canonical bytes for that wire form.

Genesis Plan §8.8.3 specifies a CBOR map encoding with sorted keys:

  ```
  SignedAction → CBOR map { 0: action, 1: signer, 2: nonce, 3: maxCharge, 4: lastTurn, 5: relayOnly, 6: sig }
  ```

CBE (Phase 4's simpler binary encoding) uses the same field-ordering
discipline (canonically sorted) but encodes as a *fixed* sequence
rather than a tagged map, `sig` last.  The
canonicalisation property is identical (one byte sequence per value)
because the field order is fixed at the type level.

This module is **not** part of the trusted computing base.  Bugs
here produce wrong serialisations, but cannot violate any kernel
invariant.
-/

import LegalKernel.Authority.BudgetGate
import LegalKernel.Encoding.Action
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace Encoding

open LegalKernel.Authority

/-! ## Numerical bound predicate -/

/-- Canonical-encoding bound on every numeric / byte field of a
    `SignedAction`.  Combines `Action.fieldsBounded` with bounds on
    `signer` and `nonce`, and fixes the signature's length. -/
def SignedAction.fieldsBounded (st : SignedAction) : Prop :=
  Action.fieldsBounded st.action ∧
  st.signer.toNat < 256 ^ 8 ∧
  st.nonce < 256 ^ 8 ∧
  st.sig.size = wireSignatureSize

/-- Decidability of `SignedAction.fieldsBounded`. -/
instance SignedAction.decFieldsBounded (st : SignedAction) :
    Decidable (SignedAction.fieldsBounded st) := by
  unfold SignedAction.fieldsBounded
  exact inferInstance

/-! ## Encoder

CBE form: `[action, signer, nonce, maxCharge, lastTurn, relayOnly, sig]`,
the concatenation of the field encodings.

**What the decoder checks.**  Every integer field is read from an
8-byte head, so a decoded `nonce` is below `2^64` by construction, and
the signature must be exactly `wireSignatureSize` bytes: the batch leaf
packs that many, so an action with any other length could never be
published.  The limits an accepted action must also meet are
`Authority.widthGate`'s, and together they keep it within
`MAX_SIGNED_ACTION_BYTES` (`signedAction_encode_length_le`). -/

/-- Encode a signer's limits as `[maxCharge ++ lastTurn ++ relayOnly]`. -/
def Limits.encode (l : Limits) : Stream :=
  Encodable.encode (T := Nat) l.maxCharge.toNat ++ Encodable.encode (T := Nat) l.lastTurn.toNat ++
    Encodable.encode (T := Bool) l.relayOnly

/-- Decode a signer's limits from the front of `s`. -/
def Limits.decode (s : Stream) : Except DecodeError (Limits × Stream) := do
  let (maxCharge, s) ← Action.readUInt64Field s
  let (lastTurn, s) ← Action.readUInt64Field s
  let (relayOnly, s) ← Encodable.decode (T := Bool) s
  return ({ maxCharge, lastTurn, relayOnly }, s)

/-- Encode a `SignedAction`, its signature last. -/
def SignedAction.encode (st : SignedAction) : Stream :=
  Encodable.encode (T := Action) st.action ++
  Encodable.encode (T := Nat) st.signer.toNat ++
  Encodable.encode (T := Nat) st.nonce ++
  Limits.encode st.limits ++
  Encodable.encode (T := ByteArray) st.sig

/-- Decode a `SignedAction` from the front of `s`. -/
def SignedAction.decode (s : Stream) : Except DecodeError (SignedAction × Stream) :=
  match Encodable.decode (T := Action) s with
  | .ok (action, s₁) =>
    match Action.readUInt64Field s₁ with
    | .ok (signer, s₂) =>
      match Action.readNatField s₂ with
      | .ok (nonce, s₃) =>
        match Limits.decode s₃ with
        | .ok (limits, s₄) =>
          match Encodable.decode (T := ByteArray) s₄ with
          | .ok (sig, s₅) =>
            if sig.size = wireSignatureSize then
              .ok ({ action, signer, nonce, sig, limits }, s₅)
            else
              .error (.invalidLength
                s!"SignedAction: signature is {sig.size} bytes, not {wireSignatureSize}")
          | .error e => .error e
        | .error e => .error e
      | .error e => .error e
    | .error e => .error e
  | .error e => .error e

instance instEncodableSignedAction : Encodable SignedAction where
  encode := SignedAction.encode
  decode := SignedAction.decode

/-! ## Round-trip + injectivity

The proof composes the per-field round-trips: `action_roundtrip` for
the `Action` prefix, `readUInt64Field_roundtrip` (re-used from
`Encoding.Action`) for the `signer` field, `readNatField_roundtrip`
for the `nonce` field, `limits_roundtrip` for the limits, and
`byteArray_roundtrip` for the `sig` suffix. -/

/-- Round-trip with suffix for a signer's limits. -/
theorem limits_roundtrip (l : Limits) (rest : Stream) :
    Limits.decode (Limits.encode l ++ rest) = .ok (l, rest) := by
  simp only [Limits.encode, Limits.decode, List.append_assoc]
  rw [readUInt64Field_roundtrip l.maxCharge _]
  dsimp only [Bind.bind, Except.bind]
  rw [readUInt64Field_roundtrip l.lastTurn _]
  dsimp only
  rw [bool_roundtrip l.relayOnly _]
  rfl

/-- Round-trip with suffix for `SignedAction`, conditional on
    `fieldsBounded`.

    Note on the `hSigner` clause of `fieldsBounded`: `signer.toNat <
    2^64` is automatic since `signer : UInt64`; we accept the
    explicit bound in the predicate for symmetry with
    `Action.fieldsBounded` and so a future migration to a
    `BoundedNat`-typed `signer` can keep the same predicate shape
    without API churn. -/
@[headline "Phase 4" "CBE round-trip"]
theorem signedAction_roundtrip (st : SignedAction) (rest : Stream)
    (h : SignedAction.fieldsBounded st) :
    Encodable.decode (T := SignedAction) (Encodable.encode st ++ rest) = .ok (st, rest) := by
  obtain ⟨hAction, _hSigner, hNonce, hSig⟩ := h
  show SignedAction.decode (SignedAction.encode st ++ rest) = .ok (st, rest)
  unfold SignedAction.encode SignedAction.decode
  rw [show
    Encodable.encode (T := Action) st.action ++ Encodable.encode (T := Nat) st.signer.toNat ++
      Encodable.encode (T := Nat) st.nonce ++ Limits.encode st.limits ++
      Encodable.encode (T := ByteArray) st.sig ++ rest =
    Encodable.encode (T := Action) st.action ++
      (Encodable.encode (T := Nat) st.signer.toNat ++
        (Encodable.encode (T := Nat) st.nonce ++
          (Limits.encode st.limits ++ (Encodable.encode (T := ByteArray) st.sig ++ rest))))
      from by simp [List.append_assoc]]
  rw [show (Encodable.decode (T := Action) (Encodable.encode (T := Action) st.action ++ _))
    = .ok (st.action, _) from action_roundtrip st.action _ hAction]
  dsimp only
  rw [readUInt64Field_roundtrip st.signer _]
  dsimp only
  rw [readNatField_roundtrip st.nonce _ hNonce]
  dsimp only
  rw [limits_roundtrip st.limits _]
  dsimp only
  rw [byteArray_roundtrip st.sig rest (by rw [hSig]; decide)]
  dsimp only
  rw [ite_eq_left hSig]

/-- Empty-suffix round-trip for `SignedAction`. -/
theorem signedAction_roundtrip_empty (st : SignedAction)
    (h : SignedAction.fieldsBounded st) :
    Encodable.decode (T := SignedAction) (Encodable.encode st) = .ok (st, []) := by
  have := signedAction_roundtrip st [] h
  simpa using this

/-- `SignedAction` injectivity (bounded). -/
@[headline "Phase 4" "CBE injectivity"]
theorem signedAction_encode_injective (st₁ st₂ : SignedAction)
    (h₁ : SignedAction.fieldsBounded st₁) (h₂ : SignedAction.fieldsBounded st₂)
    (h : Encodable.encode (T := SignedAction) st₁ = Encodable.encode (T := SignedAction) st₂) :
    st₁ = st₂ := by
  have r₁ := signedAction_roundtrip_empty st₁ h₁
  have r₂ := signedAction_roundtrip_empty st₂ h₂
  rw [h] at r₁
  have heq : (Except.ok (st₁, ([] : Stream)) : Except DecodeError (SignedAction × Stream))
           = Except.ok (st₂, []) := r₁.symm.trans r₂
  exact (Prod.mk.injEq _ _ _ _).mp (Except.ok.inj heq) |>.1

/-! ## Encoded size

One disputed action has to be opened from its blob inside one L1
transaction, so its size needs a limit small enough to pay for.  Every
field is fixed-width except a registered key, which the width gate holds
to one length, and a declared policy, which it holds to
`LocalPolicy.MAX_POLICY_ENCODE_BYTES`; so the limit is a consequence of
the gate, not a check of its own. -/

/-- The most bytes an accepted signed action encodes to. -/
def MAX_SIGNED_ACTION_BYTES : Nat := 2048

/-- An action whose fields fit is its kind and a full-size policy at the
    longest. -/
theorem action_encode_length_le (a : Action) (hbounded : Action.fieldsBounded a)
    (hkey : registeredKeyFits a = true) :
    (Encodable.encode (T := Action) a).length ≤ 9 + LocalPolicy.MAX_POLICY_ENCODE_BYTES := by
  show (Action.encode a).length ≤ _
  cases a with
  | room a =>
    have : _ ≤ 221 := Codec.roomAction.length_le a hbounded
    simp only [Action.encode, List.length_append, nat_encode_length,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | deal a =>
    have : _ ≤ 203 := Codec.dealAction.length_le a hbounded
    simp only [Action.encode, List.length_append, nat_encode_length,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | swap a =>
    have : _ ≤ 84 := Codec.swapAction.length_le a hbounded
    simp only [Action.encode, List.length_append, nat_encode_length,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | _ =>
    simp only [Action.encode, List.length_append, nat_encode_length, encodeAmount_length,
      byteArray_encode_length, Bridge.EthAddress.toBytes_size,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES] <;>
    simp only [registeredKeyFits, compressedKeySize] at hkey <;>
    first
    | omega
    | (have := of_decide_eq_true hkey; omega)
    | exact Nat.add_le_add_left hbounded.2.2 9

/-- **An accepted action is small enough to dispute.**  One that passes
    the width gate, with a wire signature, encodes to at most
    `MAX_SIGNED_ACTION_BYTES`. -/
@[api] theorem signedAction_encode_length_le (st : SignedAction) (es : ExtendedState)
    (hgate : widthGate st es = true)
    (hsig : st.sig.size = wireSignatureSize) :
    (Encodable.encode (T := SignedAction) st).length ≤ MAX_SIGNED_ACTION_BYTES := by
  simp only [widthGate, widthGateAt, Bool.and_eq_true, decide_eq_true_eq] at hgate
  have haction := action_encode_length_le st.action hgate.1.1.1 hgate.1.1.2
  show (SignedAction.encode st).length ≤ _
  have hbool : (Encodable.encode (T := Bool) st.limits.relayOnly).length = 9 := by
    cases st.limits.relayOnly <;> rfl
  simp only [SignedAction.encode, Limits.encode, List.length_append, nat_encode_length, hbool,
    byteArray_encode_length, hsig, wireSignatureSize, MAX_SIGNED_ACTION_BYTES,
    LocalPolicy.MAX_POLICY_ENCODE_BYTES] at haction ⊢
  omega

end Encoding
end LegalKernel
