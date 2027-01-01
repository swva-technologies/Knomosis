-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Authority.TypedAction: what a wallet signs (Genesis Plan
§8.8.5, §15D.7).

A signature on this ledger is over EIP-712 typed data, the one form a
browser or hardware wallet will sign and can show.  Every kind of action
has its own type, whose members are the action's own fields, the signer,
the nonce and the signer's limits, so the wallet's screen names what is
being approved:

```
0x19 ‖ 0x01 ‖ H(domain) ‖ H(H(type string) ‖ member₁ ‖ … ‖ memberₙ)
```

A member is one 32-byte word: a number big-endian, or the hash of a byte
string (`eth_signTypedData_v4`'s rules for `uintN`, `address` and
`bytes`).

The domain is `EIP712Domain(string name,string version,bytes32 salt)`,
with the hash of the deployment id as its salt.  The deployment id
already commits to the L1 chain and the bridge's address, so a signature
made for one deployment says nothing to another, and there is no
`chainId` for a wallet to compare with the network it is on.

`signingInputWith_injective` is the guarantee: one signed message names
one action, one signer, one nonce, one set of limits and one deployment.

This module is not part of the trusted computing base.
-/

import LegalKernel.Authority.Crypto
import LegalKernel.Bridge.Eip712
import LegalKernel.Encoding.Action
import LegalKernel.Meta.Attributes
import LegalKernel.Runtime.Hash

namespace LegalKernel
namespace Authority

open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Governance (Turn)

/-! ## The signer's limits -/

/-- What the signer of an action agrees to.  Past any of these the action
    does nothing, costs nothing and leaves its nonce unused. -/
structure Limits where
  /-- The most budget units the action may cost. -/
  maxCharge : UInt64 := 0xFFFFFFFFFFFFFFFF
  /-- The last turn it may run in. -/
  lastTurn  : Turn := 0xFFFFFFFFFFFFFFFF
  /-- Whether it may not run in a turn holder's posting. -/
  relayOnly : Bool := false
  deriving Repr, DecidableEq

/-! ## The typed form of each action -/

open scoped Layout

/-- The signer's limits. -/
def _root_.LegalKernel.Encoding.Layout.limits : Layout Limits :=
  .record (.id "maxCharge" ⊕ .id "lastTurn" ⊕ .bool "relayOnly")
    (fun l => (l.maxCharge, l.lastTurn, l.relayOnly))
    (fun (maxCharge, lastTurn, relayOnly) => { maxCharge, lastTurn, relayOnly })
    (fun _ => True) (fun _ => rfl) (fun _ => rfl) fun _ => ⟨fun _ => ⟨⟨⟩, ⟨⟩, ⟨⟩⟩, fun _ => ⟨⟩⟩

/-- What is signed: the action's own members, then those that every type ends
    with. -/
def signedLayout : Layout (Action × ActorId × Nonce × Limits) :=
  actionKinds.layout ⊕ .id "signer" ⊕ .count "nonce" ⊕ .limits

/-- The EIP-712 type of an action: its name, its own members and those that
    every type ends with.  This string is what the wallet reads the names on
    its screen from. -/
def typeString (action : Action) : String :=
  signedLayout.typeString (signedLayout.shape (action, 0, 0, {}))

/-- Every member of the struct that is signed, in the order its type names
    them. -/
def signedFields (action : Action) (signer : ActorId) (nonce : Nonce) (limits : Limits) :
    List TypedField :=
  signedLayout.words (action, signer, nonce, limits)

/-! ## The signed message -/

/-- The members' words, one after another. -/
def encodeFields (H : ByteArray → ByteArray) : List TypedField → ByteArray
  | [] => ByteArray.empty
  | f :: fs => f.encode H ++ encodeFields H fs

/-- What the struct hash is taken over. -/
def structPreimage (H : ByteArray → ByteArray) (action : Action) (signer : ActorId)
    (nonce : Nonce) (limits : Limits) : ByteArray :=
  H (typeString action).toUTF8 ++ encodeFields H (signedFields action signer nonce limits)

/-- What the domain separator is taken over. -/
def domainPreimage (H : ByteArray → ByteArray) (deploymentId : ByteArray) : ByteArray :=
  H "EIP712Domain(string name,string version,bytes32 salt)".toUTF8 ++
    H "Knomosis".toUTF8 ++ H "1".toUTF8 ++ H deploymentId

/-- The message a signature is over, for any 32-byte hash.  A wallet and
    the L1 hash it once more before the elliptic-curve step, as `Verify`
    does. -/
def signingInputWith (H : ByteArray → ByteArray) (action : Action) (signer : ActorId)
    (nonce : Nonce) (limits : Limits) (deploymentId : ByteArray) : SigningInput :=
  eip712Prefix ++ H (domainPreimage H deploymentId) ++
    H (structPreimage H action signer nonce limits)

/-- The message a signature on this ledger is over. -/
def signingInput : Action → ActorId → Nonce → Limits → ByteArray → SigningInput :=
  signingInputWith Runtime.hashBytes

/-! ## One message, one action -/

/-- Everything `signingInputWith` hashes for one message. -/
def signingPreimages (H : ByteArray → ByteArray) (action : Action) (signer : ActorId)
    (nonce : Nonce) (limits : Limits) (deploymentId : ByteArray) : List ByteArray :=
  domainPreimage H deploymentId :: deploymentId :: structPreimage H action signer nonce limits ::
    (typeString action).toUTF8 :: fieldBlobs (signedFields action signer nonce limits)

variable {H : ByteArray → ByteArray}

/-- The message is always 66 bytes: the prefix and two hashes. -/
@[api] theorem signingInputWith_size (hH : Hash32 H) (a : Action) (s : ActorId) (n : Nonce)
    (l : Limits) (d : ByteArray) : (signingInputWith H a s n l d).size = 66 := by
  simp only [signingInputWith, ByteArray.size_append, hH _]
  rfl

/-- Equal pre-images of equally many members have the same words. -/
theorem encodeFields_inj (hH : Hash32 H) :
    ∀ (fs gs : List TypedField), fs.length = gs.length →
      encodeFields H fs = encodeFields H gs →
      fs.map (TypedField.encode H) = gs.map (TypedField.encode H)
  | [], [], _, _ => rfl
  | f :: fs, g :: gs, hlen, h => by
      obtain ⟨hf, hfs⟩ := byteArray_append_inj_of_size_left _ _ _ _ h
        (by rw [f.encode_size hH, g.encode_size hH])
      rw [List.map_cons, List.map_cons, hf, encodeFields_inj hH fs gs (by simpa using hlen) hfs]

/-- **No two types have one name and the same members**, so the type names
    what is done. -/
theorem typeString_inj : ∀ s ∈ signedLayout.shapes, ∀ t ∈ signedLayout.shapes,
    signedLayout.typeString s = signedLayout.typeString t → s = t := by
  decide +kernel

/-- **One signed message names one action, by one signer, at one nonce,
    under one set of limits, in one deployment.**  So what the wallet shows is what the ledger
    runs, and a signature cannot be used for anything else or anywhere
    else.  The bounds are the ones admission checks: a number past its
    width would be cut. -/
@[headline "E-A" "One signed message names one action"]
theorem signingInputWith_injective (hH : Hash32 H) (a₁ a₂ : Action) (s₁ s₂ : ActorId)
    (n₁ n₂ : Nonce) (l₁ l₂ : Limits) (d₁ d₂ : ByteArray)
    (ha₁ : Action.fieldsBounded a₁) (ha₂ : Action.fieldsBounded a₂)
    (hn₁ : n₁ < 256 ^ 8) (hn₂ : n₂ < 256 ^ 8)
    (hcf : CollisionFreeOn
      (signingPreimages H a₁ s₁ n₁ l₁ d₁ ++ signingPreimages H a₂ s₂ n₂ l₂ d₂) H)
    (h : signingInputWith H a₁ s₁ n₁ l₁ d₁ = signingInputWith H a₂ s₂ n₂ l₂ d₂) :
    a₁ = a₂ ∧ s₁ = s₂ ∧ n₁ = n₂ ∧ l₁ = l₂ ∧ d₁ = d₂ := by
  obtain ⟨hleft, hstruct⟩ := byteArray_append_inj_of_size_left _ _ _ _ h
    (by simp only [ByteArray.size_append, hH _])
  obtain ⟨_, hdomain⟩ := byteArray_append_inj_of_size_left _ _ _ _ hleft rfl
  -- The deployment: the salt is the domain's last word.
  have hdom := hcf.apply (by simp [signingPreimages]) (by simp [signingPreimages]) hdomain
  obtain ⟨_, hsalt⟩ := byteArray_append_inj_of_size_left _ _ _ _ hdom rfl
  have hd := hcf.apply (by simp [signingPreimages]) (by simp [signingPreimages]) hsalt
  -- The kind: the struct's first word is its type.
  have hpre := hcf.apply (by simp [signingPreimages]) (by simp [signingPreimages]) hstruct
  obtain ⟨htype, hfields⟩ := byteArray_append_inj_of_size_left _ _ _ _ hpre (by rw [hH, hH])
  have hstr : typeString a₁ = typeString a₂ := String.toByteArray_inj.mp
    (hcf.apply (by simp [signingPreimages]) (by simp [signingPreimages]) htype)
  -- The members: one type, so equally many.
  have hshape : signedLayout.shape (a₁, s₁, n₁, l₁) = signedLayout.shape (a₂, s₂, n₂, l₂) :=
    typeString_inj _ (signedLayout.shape_mem (a₁, 0, 0, {})) _ (signedLayout.shape_mem (a₂, 0, 0, {})) hstr
  cases signedLayout.words_inj (a := (a₁, s₁, n₁, l₁)) (b := (a₂, s₂, n₂, l₂))
    ⟨(Action.fits_iff a₁).mpr ha₁, ⟨⟩, hn₁, ⟨⟩⟩ ⟨(Action.fits_iff a₂).mpr ha₂, ⟨⟩, hn₂, ⟨⟩⟩ hshape
    (fun x hx y hy => hcf.apply (List.mem_append_left _ (List.mem_append_right [_, _, _, _] hx))
      (List.mem_append_right _ (List.mem_append_right [_, _, _, _] hy)))
    (encodeFields_inj hH _ _ (by
      simp only [signedLayout.words_length, hshape]) hfields)
  exact ⟨rfl, rfl, rfl, rfl, hd⟩

end Authority
end LegalKernel
