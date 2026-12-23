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
has its own type, whose members are the action's own fields, the signer
and the nonce, so the wallet's screen names what is being approved:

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
one action, one signer, one nonce and one deployment.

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

/-! ## The typed form of each action -/

/-- One member of an EIP-712 struct. -/
inductive TypedField where
  /-- A `uintN` or an `address`: the number, in 32 big-endian bytes. -/
  | word (n : Nat)
  /-- A `bytes`: the hash of the byte string. -/
  | blob (b : ByteArray)

/-- The 32 bytes a member contributes to the struct's pre-image. -/
def TypedField.encode (H : ByteArray → ByteArray) : TypedField → ByteArray
  | .word n => encodeUint256BE n
  | .blob b => H b

/-- The EIP-712 type of an action: its name and its members, which end
    with the signer and the nonce.  This string is what the wallet reads
    the names on its screen from. -/
def typeString : Action → String
  | .transfer .. => "Transfer(uint64 resource,uint64 sender,uint64 recipient,\
      uint256 amount,uint64 signer,uint64 nonce)"
  | .mint .. => "Mint(uint64 resource,uint64 recipient,uint256 amount,\
      uint64 signer,uint64 nonce)"
  | .burn .. => "Burn(uint64 resource,uint64 actor,uint256 amount,\
      uint64 signer,uint64 nonce)"
  | .freezeResource .. => "FreezeResource(uint64 resource,uint64 signer,uint64 nonce)"
  | .replaceKey .. => "ReplaceKey(uint64 actor,bytes newKey,uint64 signer,uint64 nonce)"
  | .reward .. => "Reward(uint64 resource,uint64 recipient,uint256 amount,\
      uint64 signer,uint64 nonce)"
  | .distributeOthers .. => "DistributeOthers(uint64 resource,uint64 excluded,\
      uint256 amount,uint64 signer,uint64 nonce)"
  | .proportionalDilute .. => "ProportionalDilute(uint64 resource,uint64 excluded,\
      uint256 amount,uint64 signer,uint64 nonce)"
  | .registerIdentity .. => "RegisterIdentity(uint64 actor,bytes key,\
      uint64 signer,uint64 nonce)"
  | .deposit .. => "Deposit(uint64 resource,uint64 recipient,uint256 amount,\
      uint64 depositId,uint64 signer,uint64 nonce)"
  | .withdraw .. => "Withdraw(uint64 resource,uint64 sender,uint256 amount,\
      address recipientL1,uint64 signer,uint64 nonce)"
  | .declareLocalPolicy .. => "DeclareLocalPolicy(bytes policy,uint64 signer,uint64 nonce)"
  | .revokeLocalPolicy => "RevokeLocalPolicy(uint64 signer,uint64 nonce)"
  | .depositWithFee .. => "DepositWithFee(uint64 recipient,uint256 userAmount,\
      uint256 poolAmount,uint64 depositId,uint256 seedAmount,uint64 signer,uint64 nonce)"
  | .topUpActionBudget .. => "TopUpActionBudget(uint64 recipient,uint64 units,\
      uint64 signer,uint64 nonce)"
  | .reclaimAmmReserves .. => "ReclaimAmmReserves(uint64 resource,uint256 amount,\
      uint64 reserveActor,uint64 poolActor,uint64 signer,uint64 nonce)"
  | .reserveSwap .. => "ReserveSwap(uint64 fromResource,uint64 toResource,uint64 actor,\
      uint256 amountIn,uint256 minAmountOut,uint64 reserveActor,uint64 signer,uint64 nonce)"

/-- An action's own members, in the order its type names them. -/
def typedFields : Action → List TypedField
  | .transfer r s r' a => [.word r.toNat, .word s.toNat, .word r'.toNat, .word a]
  | .mint r to a | .burn r to a | .reward r to a
  | .distributeOthers r to a | .proportionalDilute r to a =>
      [.word r.toNat, .word to.toNat, .word a]
  | .freezeResource r => [.word r.toNat]
  | .replaceKey actor pk | .registerIdentity actor pk => [.word actor.toNat, .blob pk]
  | .deposit r to a d => [.word r.toNat, .word to.toNat, .word a, .word d]
  | .withdraw r s a l1 => [.word r.toNat, .word s.toNat, .word a, .word l1.val]
  | .declareLocalPolicy p => [.blob ⟨(Encodable.encode (T := LocalPolicy) p).toArray⟩]
  | .revokeLocalPolicy => []
  | .depositWithFee to u p d seed =>
      [.word to.toNat, .word u, .word p, .word d, .word seed]
  | .topUpActionBudget to units => [.word to.toNat, .word units]
  | .reclaimAmmReserves r a reserve pool =>
      [.word r.toNat, .word a, .word reserve.toNat, .word pool.toNat]
  | .reserveSwap f t user i m reserve =>
      [.word f.toNat, .word t.toNat, .word user.toNat, .word i, .word m, .word reserve.toNat]

/-- Every member of the struct that is signed. -/
def signedFields (action : Action) (signer : ActorId) (nonce : Nonce) : List TypedField :=
  typedFields action ++ [.word signer.toNat, .word nonce]

/-! ## The signed message -/

/-- The members' words, one after another. -/
def encodeFields (H : ByteArray → ByteArray) : List TypedField → ByteArray
  | [] => ByteArray.empty
  | f :: fs => f.encode H ++ encodeFields H fs

/-- What the struct hash is taken over. -/
def structPreimage (H : ByteArray → ByteArray) (action : Action) (signer : ActorId)
    (nonce : Nonce) : ByteArray :=
  H (typeString action).toUTF8 ++ encodeFields H (signedFields action signer nonce)

/-- What the domain separator is taken over. -/
def domainPreimage (H : ByteArray → ByteArray) (deploymentId : ByteArray) : ByteArray :=
  H "EIP712Domain(string name,string version,bytes32 salt)".toUTF8 ++
    H "Knomosis".toUTF8 ++ H "1".toUTF8 ++ H deploymentId

/-- The message a signature is over, for any 32-byte hash.  A wallet and
    the L1 hash it once more before the elliptic-curve step, as `Verify`
    does. -/
def signingInputWith (H : ByteArray → ByteArray) (action : Action) (signer : ActorId)
    (nonce : Nonce) (deploymentId : ByteArray) : SigningInput :=
  eip712Prefix ++ H (domainPreimage H deploymentId) ++ H (structPreimage H action signer nonce)

/-- The message a signature on this ledger is over. -/
def signingInput : Action → ActorId → Nonce → ByteArray → SigningInput :=
  signingInputWith Runtime.hashBytes

/-! ## One message, one action -/

/-- The byte strings an action's `bytes` members hash. -/
def fieldBlobs : List TypedField → List ByteArray
  | [] => []
  | .word _ :: fs => fieldBlobs fs
  | .blob b :: fs => b :: fieldBlobs fs

/-- Everything `signingInputWith` hashes for one message. -/
def signingPreimages (H : ByteArray → ByteArray) (action : Action) (signer : ActorId)
    (nonce : Nonce) (deploymentId : ByteArray) : List ByteArray :=
  domainPreimage H deploymentId :: deploymentId :: structPreimage H action signer nonce ::
    (typeString action).toUTF8 :: fieldBlobs (signedFields action signer nonce)

variable {H : ByteArray → ByteArray}

/-- The message is always 66 bytes: the prefix and two hashes. -/
@[api] theorem signingInputWith_size (hH : Hash32 H) (a : Action) (s : ActorId) (n : Nonce)
    (d : ByteArray) : (signingInputWith H a s n d).size = 66 := by
  simp only [signingInputWith, ByteArray.size_append, hH _]
  rfl

/-- A member is one word. -/
theorem TypedField.encode_size (hH : Hash32 H) (f : TypedField) : (f.encode H).size = 32 := by
  cases f with
  | word n => exact encodeUint256BE_size n
  | blob b => exact hH b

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

/-- Two numbers below `2 ^ 256` with one word are one number. -/
theorem word_inj {m n : Nat} (hm : m < 256 ^ 32) (hn : n < 256 ^ 32)
    (h : encodeUint256BE m = encodeUint256BE n) : m = n :=
  encodeUint256BE_injective m n hm hn h

/-- The same for numbers bounded by an 8-byte field. -/
theorem short_inj {m n : Nat} (hm : m < 256 ^ 8) (hn : n < 256 ^ 8)
    (h : encodeUint256BE m = encodeUint256BE n) : m = n :=
  encodeUint256BE_injective_uint64 m n hm hn h

/-- The same for the 64-bit identifiers. -/
theorem id_inj {m n : UInt64} (h : encodeUint256BE m.toNat = encodeUint256BE n.toNat) :
    m = n :=
  UInt64.toNat_inj.mp (encodeUint256BE_injective_uint64 _ _ m.toNat_lt n.toNat_lt h)

/-- The type string names the kind: two actions of one type have the same
    constructor. -/
theorem ctorIdx_eq_of_typeString (a₁ a₂ : Action) (h : typeString a₁ = typeString a₂) :
    a₁.ctorIdx = a₂.ctorIdx := by
  cases a₁ <;> cases a₂ <;> first | rfl | simp [typeString] at h

attribute [local irreducible] encodeUint256BE UInt64.toNat in
/-- **One signed message names one action, by one signer, at one nonce,
    in one deployment.**  So what the wallet shows is what the ledger
    runs, and a signature cannot be used for anything else or anywhere
    else.  The bounds are the ones admission checks: a number past its
    width would be cut. -/
@[headline "E-A" "One signed message names one action"]
theorem signingInputWith_injective (hH : Hash32 H) (a₁ a₂ : Action) (s₁ s₂ : ActorId)
    (n₁ n₂ : Nonce) (d₁ d₂ : ByteArray)
    (ha₁ : Action.fieldsBounded a₁) (ha₂ : Action.fieldsBounded a₂)
    (hn₁ : n₁ < 256 ^ 8) (hn₂ : n₂ < 256 ^ 8)
    (hcf : CollisionFreeOn
      (signingPreimages H a₁ s₁ n₁ d₁ ++ signingPreimages H a₂ s₂ n₂ d₂) H)
    (h : signingInputWith H a₁ s₁ n₁ d₁ = signingInputWith H a₂ s₂ n₂ d₂) :
    a₁ = a₂ ∧ s₁ = s₂ ∧ n₁ = n₂ ∧ d₁ = d₂ := by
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
  have hstr := String.toByteArray_inj.mp
    (hcf.apply (by simp [signingPreimages]) (by simp [signingPreimages]) htype)
  have hctor := ctorIdx_eq_of_typeString a₁ a₂ hstr
  clear h hleft hdomain hdom hsalt hstruct hpre htype hstr
  subst hd
  have hsum : ∀ {m n : Nat}, m + n < 256 ^ 32 → m < 256 ^ 32 ∧ n < 256 ^ 32 :=
    fun h => ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h,
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h⟩
  -- The members: same kind, so equally many; peel them off one at a time.
  cases a₁ <;> cases a₂ <;> first
    | (exfalso; simp [Action.ctorIdx] at hctor; done)
    | skip
  all_goals
    replace hfields := encodeFields_inj hH _ _ (by rfl) hfields
    simp only [signedFields, typedFields, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, TypedField.encode, List.cons.injEq, and_true] at hfields
    simp only [Action.fieldsBounded] at ha₁ ha₂
  case depositWithFee.depositWithFee =>
    obtain ⟨_, hu₁, hd₁, he₁⟩ := ha₁
    obtain ⟨_, hu₂, hd₂, he₂⟩ := ha₂
    obtain ⟨hto, hu, hp, hd, he, hs, hn⟩ := hfields
    cases id_inj hto; cases word_inj (hsum hu₁).1 (hsum hu₂).1 hu
    cases word_inj (hsum hu₁).2 (hsum hu₂).2 hp; cases short_inj hd₁ hd₂ hd
    cases word_inj he₁ he₂ he; cases id_inj hs; cases short_inj hn₁ hn₂ hn
    exact ⟨rfl, rfl, rfl, rfl⟩
  case withdraw.withdraw =>
    obtain ⟨hr, hf, ha, hl, hs, hn⟩ := hfields
    cases id_inj hr; cases id_inj hf; cases word_inj ha₁.2.2 ha₂.2.2 ha
    cases Fin.ext (word_inj (Nat.lt_trans (Fin.isLt _) (by decide))
      (Nat.lt_trans (Fin.isLt _) (by decide)) hl)
    cases id_inj hs; cases short_inj hn₁ hn₂ hn
    exact ⟨rfl, rfl, rfl, rfl⟩
  case declareLocalPolicy.declareLocalPolicy =>
    obtain ⟨hp, hs, hn⟩ := hfields
    have hbytes := hcf.apply (by simp [signingPreimages, signedFields, typedFields, fieldBlobs])
      (by simp [signingPreimages, signedFields, typedFields, fieldBlobs]) hp
    cases localPolicy_encode_injective _ _ ha₁ ha₂
      (congrArg (·.data.toList) hbytes)
    cases id_inj hs; cases short_inj hn₁ hn₂ hn
    exact ⟨rfl, rfl, rfl, rfl⟩
  case revokeLocalPolicy.revokeLocalPolicy =>
    cases id_inj hfields.1; cases short_inj hn₁ hn₂ hfields.2
    exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals repeat first
    | cases id_inj hfields.1; replace hfields := hfields.2
    | cases word_inj (by simp only [ha₁]) (by simp only [ha₂]) hfields.1
      replace hfields := hfields.2
    | cases short_inj (by simp only [ha₁]) (by simp only [ha₂]) hfields.1
      replace hfields := hfields.2
    | cases hcf.apply (by simp [signingPreimages, signedFields, typedFields, fieldBlobs])
        (by simp [signingPreimages, signedFields, typedFields, fieldBlobs]) hfields.1
      replace hfields := hfields.2
  all_goals
    cases short_inj hn₁ hn₂ hfields
    exact ⟨rfl, rfl, rfl, rfl⟩

end Authority
end LegalKernel
