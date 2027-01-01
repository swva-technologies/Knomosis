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

open scoped Codec in
/-- A signed action, its signature last. -/
def Codec.signedAction : Codec SignedAction :=
  .record (actionKinds.long ⊹ word ⊹ nat ⊹ Layout.limits.long ⊹
      only (bytes wireSignatureSize (by decide)) (·.size = wireSignatureSize) "no signature has this length"
        fun _ h => Nat.le_of_eq h)
    (fun st => (st.action, st.signer, st.nonce, st.limits, st.sig))
    (fun (action, signer, nonce, limits, sig) => { action, signer, nonce, limits, sig })
    SignedAction.fieldsBounded (fun _ => rfl) (fun _ => rfl)
    fun st => ⟨fun ⟨h1, _, h2, h3⟩ => ⟨(Action.fits_iff _).mpr h1, ⟨⟩, h2, ⟨⟩, h3⟩,
      fun ⟨h1, _, h2, _, h3⟩ => ⟨(Action.fits_iff _).mp h1, st.signer.toNat_lt, h2, h3⟩⟩

instance instEncodableSignedAction : Encodable SignedAction := Codec.signedAction.toEncodable

/-! ## Round-trip + injectivity -/

/-- Round-trip with suffix for `SignedAction`, conditional on
    `fieldsBounded`. -/
@[headline "Phase 4" "CBE round-trip"]
theorem signedAction_roundtrip (st : SignedAction) (rest : Stream)
    (h : SignedAction.fieldsBounded st) :
    Encodable.decode (T := SignedAction) (Encodable.encode st ++ rest) = .ok (st, rest) :=
  Codec.signedAction.roundtrip st rest h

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
    st₁ = st₂ :=
  Codec.signedAction.injective h₁ h₂ h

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
  show (Encodable.encode (Action.tag a) ++ actionKinds.encodeFields a).length ≤ _
  rw [List.length_append, nat_encode_length]
  refine Nat.add_le_add_left ?_ 9
  have h := actionKinds.length_le a ((Action.fits_iff a).mpr hbounded)
  cases a with
  | replaceKey actor key =>
    show (Encodable.encode actor ++ Encodable.encode key).length ≤ _
    have hlen := of_decide_eq_true hkey
    simp only [compressedKeySize] at hlen
    rw [List.length_append, byteArray_encode_length, LocalPolicy.MAX_POLICY_ENCODE_BYTES,
      show (Encodable.encode actor).length = 9 from cborHeadEncode_length _ _]
    omega
  | room a | swap a | deal a => cases a <;> exact Nat.le_trans h (Nat.le_of_ble_eq_true rfl)
  | _ => exact Nat.le_trans h (Nat.le_of_ble_eq_true rfl)

/-- **An accepted action is small enough to dispute.**  One that passes
    the width gate, with a wire signature, encodes to at most
    `MAX_SIGNED_ACTION_BYTES`. -/
@[api] theorem signedAction_encode_length_le (st : SignedAction) (es : ExtendedState)
    (hgate : widthGate st es = true)
    (hsig : st.sig.size = wireSignatureSize) :
    (Encodable.encode (T := SignedAction) st).length ≤ MAX_SIGNED_ACTION_BYTES := by
  simp only [widthGate, widthGateAt, Bool.and_eq_true, decide_eq_true_eq] at hgate
  have haction := action_encode_length_le st.action hgate.1.1.1 hgate.1.1.2
  show (Encodable.encode st.action ++ (Encodable.encode st.signer ++ (Encodable.encode st.nonce ++
    (Layout.limits.long.encode st.limits ++ Encodable.encode st.sig)))).length ≤ _
  have hlimits := Layout.limits.long.length_le st.limits ⟨⟩
  have hsigner : (Encodable.encode st.signer).length = 9 := cborHeadEncode_length _ _
  simp only [List.length_append, nat_encode_length, byteArray_encode_length, hsig, wireSignatureSize,
    MAX_SIGNED_ACTION_BYTES, LocalPolicy.MAX_POLICY_ENCODE_BYTES,
    show Layout.limits.long.maxLength = 27 from rfl] at haction hlimits ⊢
  omega

end Encoding
end LegalKernel
