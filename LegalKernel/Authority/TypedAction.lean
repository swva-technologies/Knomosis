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
open LegalKernel.Governance
open LegalKernel.Swaps (SwapAction)
open LegalKernel.Deals (DealAction DealTerms Side)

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

/-- The members both rules of a charter take on the wallet's screen. -/
def ruleMembers : String :=
  "uint64 charterQuorumBps,uint64 charterThresholdBps,uint64 charterMinApprovals,uint64 charterWindow,\
    uint64 charterDelay,uint64 charterGrace,uint64 payoutQuorumBps,uint64 payoutThresholdBps,uint64 payoutMinApprovals,\
    uint64 payoutWindow,uint64 payoutDelay,uint64 payoutGrace"

/-- The members of a deal's terms. -/
def termMembers : String :=
  "bytes agreement,uint64 resource,uint64 payer,uint64 agent,uint64 payee,uint64 pool,\
    uint256 amount,uint256 fallbackShare,uint64 contestBefore,uint256 minJurorPay"

/-- The members of an effect. -/
def effectMembers : Effect → String
  | .charter .. => "bytes charterHash,address exitAddress," ++ ruleMembers
  | .officers .. => "uint64 registrar,uint64 steward"
  | .payout .. => "uint64 resource,uint64 recipient,uint256 amount"
  | .deal .. => termMembers

/-- What an effect is called. -/
def effectName : Effect → String
  | .charter .. => "Charter"
  | .officers .. => "Officers"
  | .payout .. => "Payout"
  | .deal .. => "Deal"

/-- A room action's type up to the members every type ends with.  A proposal
    has one type for each effect, so the wallet names what is being
    proposed. -/
def roomTypeHead : RoomAction → String
  | .openRoom .. => "OpenRoom(uint64 room,uint64 registrar,uint64 steward,bytes charterHash,\
      address exitAddress," ++ ruleMembers ++ ","
  | .setRole .. => "SetRole(uint64 room,uint64 actor,bool member,"
  | .propose _ _ e => "Propose" ++ effectName e ++ "(uint64 room,uint64 proposal," ++
      effectMembers e ++ ","
  | .castVote .. => "CastVote(uint64 room,uint64 proposal,string choice,"
  | .cancelProposal .. => "CancelProposal(uint64 room,uint64 proposal,"
  | .enact _ _ e => "Enact" ++ effectName e ++ "(uint64 room,uint64 proposal," ++
      effectMembers e ++ ","

/-- A swap action's type up to the members every type ends with. -/
def swapTypeHead : SwapAction → String
  | .order .. => "SwapOrder(uint64 round,uint64 fromResource,uint256 amount,uint256 minAmountOut,"
  | .settle .. => "SwapSettle(uint64 round,uint64 fromResource,uint64 account,uint256 amountOut,"

/-- A deal action's type up to the members every type ends with. -/
def dealTypeHead : DealAction → String
  | .openPool .. => "OpenPool(uint64 pool,uint256 largestDeal,uint256 mostOpen,"
  | .setPlace .. => "SetPlace(uint64 pool,uint64 place,uint64 juror,"
  | .openDeal .. => "OpenDeal(uint64 deal," ++ termMembers ++ ","
  | .accept .. => "AcceptDeal(uint64 payer,uint64 deal,uint64 pool,"
  | .offer .. => "OfferSplit(uint64 payer,uint64 deal,uint64 pool,uint256 payeeShare,bytes file,\
      uint64 resource,uint256 deposit,"
  | .ballot .. => "CastBallot(uint64 payer,uint64 deal,uint64 pool,bool onAppeal,uint64 seat,uint64 place,\
      uint64 period,uint64 random,string choice,uint64 resource,uint256 pay,"
  | .appeal .. => "AppealRuling(uint64 payer,uint64 deal,uint64 pool,uint64 resource,uint256 bond,"
  | .close .. => "CloseDeal(uint64 payer,uint64 deal,uint64 pool,uint64 resource,uint64 payee,\
      uint64 appellant,uint256 toPayer,uint256 toPayee,uint256 toAppellant,"

/-- An action's type up to the members every type ends with: its name and
    its own members. -/
def typeHead : Action → String
  | .transfer .. => "Transfer(uint64 resource,uint64 sender,uint64 recipient,\
      uint256 amount,"
  | .mint .. => "Mint(uint64 resource,uint64 recipient,uint256 amount,"
  | .burn .. => "Burn(uint64 resource,uint64 actor,uint256 amount,"
  | .freezeResource .. => "FreezeResource(uint64 resource,"
  | .replaceKey .. => "ReplaceKey(uint64 actor,bytes newKey,"
  | .reward .. => "Reward(uint64 resource,uint64 recipient,uint256 amount,"
  | .distributeOthers .. => "DistributeOthers(uint64 resource,uint64 excluded,\
      uint256 amount,"
  | .proportionalDilute .. => "ProportionalDilute(uint64 resource,uint64 excluded,\
      uint256 amount,"
  | .deposit .. => "Deposit(uint64 resource,uint64 recipient,uint256 amount,\
      uint64 depositId,"
  | .withdraw .. => "Withdraw(uint64 resource,uint64 sender,uint256 amount,\
      address recipientL1,uint256 maxFee,"
  | .declareLocalPolicy .. => "DeclareLocalPolicy(bytes policy,"
  | .revokeLocalPolicy => "RevokeLocalPolicy("
  | .depositWithFee .. => "DepositWithFee(uint64 recipient,uint256 userAmount,\
      uint256 poolAmount,uint64 depositId,uint256 seedAmount,"
  | .topUpActionBudget .. => "TopUpActionBudget(uint64 recipient,uint64 units,"
  | .room a => roomTypeHead a
  | .sellBudget .. => "SellBudget(uint64 units,"
  | .swap a => swapTypeHead a
  | .deal a => dealTypeHead a

/-- The members every type ends with. -/
def signedMembers : String :=
  "uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"

/-- The EIP-712 type of an action: its name, its own members and those that
    every type ends with.  This string is what the wallet reads the names on
    its screen from. -/
def typeString (action : Action) : String := typeHead action ++ signedMembers

/-- A rule's members. -/
def ruleFields (r : VoteRule) : List TypedField :=
  [.word r.quorumBps.toNat, .word r.thresholdBps.toNat, .word r.minApprovals.toNat, .word r.window.toNat,
   .word r.delay.toNat, .word r.grace.toNat]

/-- The terms' members. -/
def termFields (t : DealTerms) : List TypedField :=
  [.blob t.text, .word t.resource.toNat, .word t.payer.toNat, .word t.agent.toNat,
   .word t.payee.toNat, .word t.pool.toNat, .word t.amount, .word t.fallback, .word t.last.toNat,
   .word t.minPay]

/-- An effect's members. -/
def effectFields : Effect → List TypedField
  | .charter charterHash exitAddress charterRule payoutRule =>
      [.blob charterHash, .word exitAddress.val] ++ ruleFields charterRule ++ ruleFields payoutRule
  | .officers registrar steward => [.word registrar.toNat, .word steward.toNat]
  | .payout r to a => [.word r.toNat, .word to.toNat, .word a]
  | .deal terms => termFields terms

/-- The word a voter sees. -/
def choiceText : Choice → String
  | .approve => "approve"
  | .reject  => "reject"
  | .abstain => "abstain"

/-- A room action's own members. -/
def roomTypedFields : RoomAction → List TypedField
  | .openRoom room registrar steward charterHash exitAddress charterRule payoutRule =>
      [.word room.toNat, .word registrar.toNat, .word steward.toNat] ++
        effectFields (.charter charterHash exitAddress charterRule payoutRule)
  | .setRole room actor member => [.word room.toNat, .word actor.toNat, .word member.toNat]
  | .propose room n e | .enact room n e => [.word room.toNat, .word n.toNat] ++ effectFields e
  | .castVote room n c => [.word room.toNat, .word n.toNat, .blob (choiceText c).toUTF8]
  | .cancelProposal room n => [.word room.toNat, .word n.toNat]

/-- A swap action's own members. -/
def swapTypedFields : SwapAction → List TypedField
  | .order number r amount minOut =>
      [.word number.toNat, .word r.toNat, .word amount, .word minOut]
  | .settle number r account out =>
      [.word number.toNat, .word r.toNat, .word account.toNat, .word out]

/-- The word a juror sees. -/
def sideText : Side → String
  | .payer => "payer"
  | .payee => "payee"

/-- A deal action's own members. -/
def dealTypedFields : DealAction → List TypedField
  | .openPool pool maxDeal maxOpen => [.word pool.toNat, .word maxDeal, .word maxOpen]
  | .setPlace pool place juror => [.word pool.toNat, .word place.toNat, .word juror.toNat]
  | .openDeal number terms => .word number.toNat :: termFields terms
  | .accept (payer, n) pool => [.word payer.toNat, .word n.toNat, .word pool.toNat]
  | .offer (payer, n) pool share file r deposit =>
      [.word payer.toNat, .word n.toNat, .word pool.toNat, .word share, .blob file, .word r.toNat,
       .word deposit]
  | .ballot (payer, n) pool onAppeal seat place period random choice r pay =>
      [.word payer.toNat, .word n.toNat, .word pool.toNat, .word onAppeal.toNat, .word seat.toNat,
       .word place.toNat, .word period.toNat, .word random.toNat, .blob (sideText choice).toUTF8,
       .word r.toNat, .word pay]
  | .appeal (payer, n) pool r bond =>
      [.word payer.toNat, .word n.toNat, .word pool.toNat, .word r.toNat, .word bond]
  | .close (payer, n) pool r payee appellant toPayer toPayee toAppellant =>
      [.word payer.toNat, .word n.toNat, .word pool.toNat, .word r.toNat, .word payee.toNat,
       .word appellant.toNat, .word toPayer, .word toPayee, .word toAppellant]

/-- An action's own members, in the order its type names them. -/
def typedFields : Action → List TypedField
  | .transfer r s r' a => [.word r.toNat, .word s.toNat, .word r'.toNat, .word a]
  | .mint r to a | .burn r to a | .reward r to a
  | .distributeOthers r to a | .proportionalDilute r to a =>
      [.word r.toNat, .word to.toNat, .word a]
  | .freezeResource r => [.word r.toNat]
  | .replaceKey actor pk => [.word actor.toNat, .blob pk]
  | .deposit r to a d => [.word r.toNat, .word to.toNat, .word a, .word d]
  | .withdraw r s a l1 maxFee => [.word r.toNat, .word s.toNat, .word a, .word l1.val, .word maxFee]
  | .declareLocalPolicy p => [.blob ⟨(Encodable.encode (T := LocalPolicy) p).toArray⟩]
  | .revokeLocalPolicy => []
  | .depositWithFee to u p d seed =>
      [.word to.toNat, .word u, .word p, .word d, .word seed]
  | .topUpActionBudget to units => [.word to.toNat, .word units]
  | .room a => roomTypedFields a
  | .sellBudget units => [.word units]
  | .swap a => swapTypedFields a
  | .deal a => dealTypedFields a

/-- Every member of the struct that is signed. -/
def signedFields (action : Action) (signer : ActorId) (nonce : Nonce) (limits : Limits) :
    List TypedField :=
  typedFields action ++ [.word signer.toNat, .word nonce, .word limits.maxCharge.toNat,
    .word limits.lastTurn.toNat, .word limits.relayOnly.toNat]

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

/-- The byte strings an action's `bytes` members hash. -/
def fieldBlobs : List TypedField → List ByteArray
  | [] => []
  | .word _ :: fs => fieldBlobs fs
  | .blob b :: fs => b :: fieldBlobs fs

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

/-- The same for a yes or no. -/
theorem bool_inj {a b : Bool} (h : encodeUint256BE a.toNat = encodeUint256BE b.toNat) : a = b := by
  have := word_inj (Nat.lt_of_lt_of_le a.toNat_lt (by decide))
    (Nat.lt_of_lt_of_le b.toNat_lt (by decide)) h
  cases a <;> cases b <;> first | rfl | cases this

/-- The words of a nonce and of the signer's limits name them. -/
private theorem limits_inj {n₁ n₂ : Nonce} {l₁ l₂ : Limits} (hn₁ : n₁ < 256 ^ 8) (hn₂ : n₂ < 256 ^ 8)
    (h : encodeUint256BE n₁ = encodeUint256BE n₂ ∧
      encodeUint256BE l₁.maxCharge.toNat = encodeUint256BE l₂.maxCharge.toNat ∧
      encodeUint256BE l₁.lastTurn.toNat = encodeUint256BE l₂.lastTurn.toNat ∧
      encodeUint256BE l₁.relayOnly.toNat = encodeUint256BE l₂.relayOnly.toNat) :
    n₁ = n₂ ∧ l₁ = l₂ := by
  obtain ⟨charge₁, turn₁, relay₁⟩ := l₁
  obtain ⟨charge₂, turn₂, relay₂⟩ := l₂
  obtain ⟨hn, hc, ht, hr⟩ := h
  cases id_inj hc
  cases id_inj ht
  cases bool_inj hr
  exact ⟨short_inj hn₁ hn₂ hn, rfl⟩

/-- A voter's word names the choice. -/
private theorem choiceText_inj {a b : Choice} (h : (choiceText a).toUTF8 = (choiceText b).toUTF8) :
    a = b := by
  have h := String.toByteArray_inj.mp h
  cases a <;> cases b <;> first | rfl | simp [choiceText] at h

/-- A juror's word names the side. -/
private theorem sideText_inj {a b : Side} (h : (sideText a).toUTF8 = (sideText b).toUTF8) :
    a = b := by
  have h := String.toByteArray_inj.mp h
  cases a <;> cases b <;> first | rfl | simp [sideText] at h

/-- Two words of amounts that a deal may hold name one amount. -/
private theorem small_inj {m n : Nat} (hm : m < Swaps.sizeLimit) (hn : n < Swaps.sizeLimit)
    (h : encodeUint256BE m = encodeUint256BE n) : m = n :=
  word_inj (Nat.lt_trans hm (by decide)) (Nat.lt_trans hn (by decide)) h

attribute [local irreducible] encodeUint256BE UInt64.toNat in
/-- Two signed room actions of one type with one list of words are one
    action, by one signer, at one nonce, under one set of limits.  Strategy: the type string fixes
    the kind and the effect's kind, so the members line up; peel them off
    one at a time. -/
private theorem roomSignedFields_inj (hH : Hash32 H) {a b : RoomAction} {s₁ s₂ : ActorId}
    {n₁ n₂ : Nonce} {l₁ l₂ : Limits} (ha : RoomAction.fieldsBounded a) (hb : RoomAction.fieldsBounded b)
    (hn₁ : n₁ < 256 ^ 8) (hn₂ : n₂ < 256 ^ 8) (hstr : roomTypeHead a = roomTypeHead b)
    (hcf : ∀ x ∈ fieldBlobs (signedFields (.room a) s₁ n₁ l₁),
      ∀ y ∈ fieldBlobs (signedFields (.room b) s₂ n₂ l₂), H x = H y → x = y)
    (h : encodeFields H (signedFields (.room a) s₁ n₁ l₁)
      = encodeFields H (signedFields (.room b) s₂ n₂ l₂)) : a = b ∧ s₁ = s₂ ∧ n₁ = n₂ ∧ l₁ = l₂ := by
  have addr {x y : EthAddress} (h : encodeUint256BE x.val = encodeUint256BE y.val) : x = y :=
    Fin.ext (word_inj (Nat.lt_trans x.isLt (by decide)) (Nat.lt_trans y.isLt (by decide)) h)
  cases a <;> cases b <;> (try rename Effect => e₁; cases e₁) <;>
    (try rename Effect => e₂; cases e₂) <;> (repeat (rename VoteRule => r; cases r)) <;>
    (repeat (rename DealTerms => t; cases t)) <;>
    first
    | (exfalso; simp [roomTypeHead, effectName, effectMembers, ruleMembers, termMembers] at hstr; done)
    | skip
  all_goals
    replace h := encodeFields_inj hH _ _ (by rfl) h
    simp only [signedFields, typedFields, roomTypedFields, effectFields, ruleFields, termFields,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, TypedField.encode,
      List.cons.injEq, and_true] at h
    simp only [signedFields, typedFields, roomTypedFields, effectFields, ruleFields, termFields, fieldBlobs,
      List.cons_append, List.nil_append, List.mem_singleton, forall_eq] at hcf
    simp only [RoomAction.fieldsBounded, Effect.fieldsBounded, DealTerms.fieldsBounded] at ha hb
  all_goals repeat first
    | cases id_inj h.1; replace h := h.2
    | cases addr h.1; replace h := h.2
    | cases bool_inj h.1; replace h := h.2
    | cases word_inj ha hb h.1; replace h := h.2
    | cases small_inj ha.2.1 hb.2.1 h.1; replace h := h.2
    | cases small_inj ha.2.2.1 hb.2.2.1 h.1; replace h := h.2
    | cases small_inj ha.2.2.2 hb.2.2.2 h.1; replace h := h.2
    | cases choiceText_inj (hcf h.1); replace h := h.2
    | cases hcf h.1; replace h := h.2
  all_goals
    obtain ⟨rfl, rfl⟩ := limits_inj hn₁ hn₂ h
    exact ⟨rfl, rfl, rfl, rfl⟩

attribute [local irreducible] encodeUint256BE UInt64.toNat in
/-- The same for two signed swap actions. -/
private theorem swapSignedFields_inj (hH : Hash32 H) {a b : SwapAction} {s₁ s₂ : ActorId}
    {n₁ n₂ : Nonce} {l₁ l₂ : Limits} (ha : SwapAction.fieldsBounded a)
    (hb : SwapAction.fieldsBounded b) (hn₁ : n₁ < 256 ^ 8) (hn₂ : n₂ < 256 ^ 8)
    (hstr : swapTypeHead a = swapTypeHead b)
    (h : encodeFields H (signedFields (.swap a) s₁ n₁ l₁)
      = encodeFields H (signedFields (.swap b) s₂ n₂ l₂)) : a = b ∧ s₁ = s₂ ∧ n₁ = n₂ ∧ l₁ = l₂ := by
  cases a <;> cases b <;> first
    | (exfalso; simp [swapTypeHead] at hstr; done)
    | skip
  all_goals
    replace h := encodeFields_inj hH _ _ (by rfl) h
    simp only [signedFields, typedFields, swapTypedFields, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, TypedField.encode, List.cons.injEq, and_true] at h
    simp only [SwapAction.fieldsBounded] at ha hb
  all_goals repeat first
    | cases id_inj h.1; replace h := h.2
    | cases word_inj ha.1 hb.1 h.1; replace h := h.2
    | cases word_inj ha.2 hb.2 h.1; replace h := h.2
    | cases word_inj ha hb h.1; replace h := h.2
  all_goals
    obtain ⟨rfl, rfl⟩ := limits_inj hn₁ hn₂ h
    exact ⟨rfl, rfl, rfl, rfl⟩

attribute [local irreducible] encodeUint256BE UInt64.toNat in
/-- The same for two signed deal actions. -/
private theorem dealSignedFields_inj (hH : Hash32 H) {a b : DealAction} {s₁ s₂ : ActorId}
    {n₁ n₂ : Nonce} {l₁ l₂ : Limits} (ha : DealAction.fieldsBounded a)
    (hb : DealAction.fieldsBounded b) (hn₁ : n₁ < 256 ^ 8) (hn₂ : n₂ < 256 ^ 8)
    (hstr : dealTypeHead a = dealTypeHead b)
    (hcf : ∀ x ∈ fieldBlobs (signedFields (.deal a) s₁ n₁ l₁),
      ∀ y ∈ fieldBlobs (signedFields (.deal b) s₂ n₂ l₂), H x = H y → x = y)
    (h : encodeFields H (signedFields (.deal a) s₁ n₁ l₁)
      = encodeFields H (signedFields (.deal b) s₂ n₂ l₂)) : a = b ∧ s₁ = s₂ ∧ n₁ = n₂ ∧ l₁ = l₂ := by
  cases a <;> cases b <;> (repeat (rename DealTerms => t; cases t)) <;>
    (repeat (rename Deals.DealId => d; cases d)) <;> first
    | (exfalso; simp [dealTypeHead, termMembers] at hstr; done)
    | skip
  all_goals
    replace h := encodeFields_inj hH _ _ (by rfl) h
    simp only [signedFields, typedFields, dealTypedFields, termFields, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, TypedField.encode, List.cons.injEq,
      and_true] at h
    simp only [signedFields, typedFields, dealTypedFields, termFields, fieldBlobs,
      List.cons_append, List.nil_append, List.mem_singleton, forall_eq] at hcf
    simp only [DealAction.fieldsBounded, DealTerms.fieldsBounded] at ha hb
  all_goals repeat first
    | cases id_inj h.1; replace h := h.2
    | cases bool_inj h.1; replace h := h.2
    | cases small_inj ha.1 hb.1 h.1; replace h := h.2
    | cases small_inj ha.2 hb.2 h.1; replace h := h.2
    | cases small_inj ha.2.1 hb.2.1 h.1; replace h := h.2
    | cases small_inj ha.2.2.1 hb.2.2.1 h.1; replace h := h.2
    | cases small_inj ha.2.2.2 hb.2.2.2 h.1; replace h := h.2
    | cases word_inj ha hb h.1; replace h := h.2
    | cases word_inj ha.1 hb.1 h.1; replace h := h.2
    | cases word_inj ha.2.1 hb.2.1 h.1; replace h := h.2
    | cases word_inj ha.2.2 hb.2.2 h.1; replace h := h.2
    | cases sideText_inj (hcf h.1); replace h := h.2
    | cases hcf h.1; replace h := h.2
  all_goals
    obtain ⟨rfl, rfl⟩ := limits_inj hn₁ hn₂ h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The type string names the kind: two actions of one type have the same
    constructor. -/
theorem ctorIdx_eq_of_typeHead (a₁ a₂ : Action) (h : typeHead a₁ = typeHead a₂) :
    a₁.ctorIdx = a₂.ctorIdx := by
  have room (a : RoomAction) : ∀ b, typeHead (.room a) = typeHead b →
      b.ctorIdx = (Action.room a).ctorIdx := by
    intro b h
    cases b <;> first
      | rfl
      | (exfalso; cases a <;> (try rename Effect => e; cases e) <;>
          (try rename SwapAction => w; cases w) <;> (try rename DealAction => w; cases w) <;>
          simp [typeHead, roomTypeHead, swapTypeHead, dealTypeHead, effectName, effectMembers,
            ruleMembers, termMembers] at h)
  have swap (a : SwapAction) : ∀ b, typeHead (.swap a) = typeHead b →
      b.ctorIdx = (Action.swap a).ctorIdx := by
    intro b h
    cases b <;> first
      | rfl
      | (rename RoomAction => a; exact (room a _ h.symm).symm)
      | (exfalso; cases a <;> (try rename DealAction => w; cases w) <;>
          simp [typeHead, swapTypeHead, dealTypeHead, termMembers] at h)
  have deal (a : DealAction) : ∀ b, typeHead (.deal a) = typeHead b →
      b.ctorIdx = (Action.deal a).ctorIdx := by
    intro b h
    cases b <;> first
      | rfl
      | (rename RoomAction => a; exact (room a _ h.symm).symm)
      | (rename SwapAction => a; exact (swap a _ h.symm).symm)
      | (exfalso; cases a <;> simp [typeHead, dealTypeHead, termMembers] at h)
  cases a₁ <;> cases a₂ <;> first
    | rfl
    | exact deal _ _ h.symm
    | exact (deal _ _ h).symm
    | exact swap _ _ h.symm
    | exact (swap _ _ h).symm
    | exact room _ _ h.symm
    | exact (room _ _ h).symm
    | simp [typeHead] at h

attribute [local irreducible] encodeUint256BE UInt64.toNat in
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
  replace hstr : typeHead a₁ = typeHead a₂ := (String.append_left_inj _).mp hstr
  have hctor := ctorIdx_eq_of_typeHead a₁ a₂ hstr
  clear h hleft hdomain hdom hsalt hstruct hpre htype
  subst hd
  have hsum : ∀ {m n : Nat}, m + n < 256 ^ 32 → m < 256 ^ 32 ∧ n < 256 ^ 32 :=
    fun h => ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h,
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h⟩
  -- The members: same kind, so equally many; peel them off one at a time.
  cases a₁ <;> cases a₂ <;> first
    | (exfalso; simp [Action.ctorIdx] at hctor; done)
    | skip
  case room.room a b =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := roomSignedFields_inj hH ha₁ ha₂ hn₁ hn₂ hstr (fun x hx y hy =>
      hcf.apply (List.mem_append_left _ (List.mem_append_right [_, _, _, _] hx))
        (List.mem_append_right _ (List.mem_append_right [_, _, _, _] hy))) hfields
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case swap.swap a b =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := swapSignedFields_inj hH ha₁ ha₂ hn₁ hn₂ hstr hfields
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case deal.deal a b =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dealSignedFields_inj hH ha₁ ha₂ hn₁ hn₂ hstr (fun x hx y hy =>
      hcf.apply (List.mem_append_left _ (List.mem_append_right [_, _, _, _] hx))
        (List.mem_append_right _ (List.mem_append_right [_, _, _, _] hy))) hfields
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hstr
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
    cases word_inj he₁ he₂ he; cases id_inj hs; obtain ⟨rfl, rfl⟩ := limits_inj hn₁ hn₂ hn
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case withdraw.withdraw =>
    obtain ⟨hr, hf, ha, hl, hm, hs, hn⟩ := hfields
    cases id_inj hr; cases id_inj hf; cases word_inj ha₁.2.2.1 ha₂.2.2.1 ha
    cases word_inj ha₁.2.2.2 ha₂.2.2.2 hm
    cases Fin.ext (word_inj (Nat.lt_trans (Fin.isLt _) (by decide))
      (Nat.lt_trans (Fin.isLt _) (by decide)) hl)
    cases id_inj hs; obtain ⟨rfl, rfl⟩ := limits_inj hn₁ hn₂ hn
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case declareLocalPolicy.declareLocalPolicy =>
    obtain ⟨hp, hs, hn⟩ := hfields
    have hbytes := hcf.apply (by simp [signingPreimages, signedFields, typedFields, fieldBlobs])
      (by simp [signingPreimages, signedFields, typedFields, fieldBlobs]) hp
    cases localPolicy_encode_injective _ _ ha₁ ha₂
      (congrArg (·.data.toList) hbytes)
    cases id_inj hs; obtain ⟨rfl, rfl⟩ := limits_inj hn₁ hn₂ hn
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case revokeLocalPolicy.revokeLocalPolicy =>
    cases id_inj hfields.1; obtain ⟨rfl, rfl⟩ := limits_inj hn₁ hn₂ hfields.2
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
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
    obtain ⟨rfl, rfl⟩ := limits_inj hn₁ hn₂ hfields
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Authority
end LegalKernel
