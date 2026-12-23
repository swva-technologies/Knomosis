-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Governance.State
import LegalKernel.Encoding.Encodable
import LegalKernel.Meta.Attributes

/-!
LegalKernel.Encoding.Governance — the bytes of a governed room.

`docs/GENESIS_PLAN.md` §8.10.  Each record is its fields in declaration
order, and a sum type is a constructor number and then its fields.  A
charter hash is refused unless it is 32 bytes, so a decoded record needs
no further check.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Encoding

open LegalKernel.Governance
open LegalKernel.Bridge (EthAddress)

/-- What a room must satisfy to be stored: its hash is a hash. -/
def Room.fieldsBounded (r : Room) : Prop := r.charterHash.size = 32

/-- What an effect must satisfy: a hash is a hash, an amount an amount. -/
def Effect.fieldsBounded : Effect → Prop
  | .charter charterHash _ _ _ => charterHash.size = 32
  | .officers _ _ => True
  | .payout _ _ amount => amount < 256 ^ 32

instance (r : Room) : Decidable (Room.fieldsBounded r) :=
  inferInstanceAs (Decidable (_ = _))

instance (e : Effect) : Decidable (Effect.fieldsBounded e) := by
  cases e <;> unfold Effect.fieldsBounded <;> infer_instance

/-! ## Codecs -/

/-- Read an L1 address off its 20 bytes. -/
def decodeEthAddress (s : Stream) : Except DecodeError (EthAddress × Stream) :=
  match Encodable.decode (T := ByteArray) s with
  | .ok (bs, s) =>
    match EthAddress.ofBytes bs with
    | some a => .ok (a, s)
    | none => .error (.invalidLength "an L1 address is 20 bytes")
  | .error e => .error e

/-- An L1 address, as its 20 bytes. -/
instance instEncodableEthAddress : Encodable EthAddress where
  encode a := Encodable.encode a.toBytes
  decode := decodeEthAddress

/-- A 32-byte hash, and nothing longer or shorter. -/
def decodeHash (s : Stream) : Except DecodeError (ByteArray × Stream) := do
  let (bs, s) ← Encodable.decode (T := ByteArray) s
  if bs.size = 32 then .ok (bs, s) else .error (.invalidLength "a hash is 32 bytes")

instance instEncodableVoteRule : Encodable VoteRule where
  encode r := Encodable.encode r.quorumBps ++ (Encodable.encode r.thresholdBps ++
    (Encodable.encode r.window ++ (Encodable.encode r.delay ++ Encodable.encode r.grace)))
  decode s := do
    let (quorumBps, s) ← Encodable.decode s
    let (thresholdBps, s) ← Encodable.decode s
    let (window, s) ← Encodable.decode s
    let (delay, s) ← Encodable.decode s
    let (grace, s) ← Encodable.decode s
    .ok ({ quorumBps, thresholdBps, window, delay, grace }, s)

instance instEncodableRoom : Encodable Room where
  encode r := Encodable.encode r.registrar ++ (Encodable.encode r.steward ++
    (Encodable.encode r.charterHash ++ (Encodable.encode r.exitAddress ++
      (Encodable.encode r.members ++ (Encodable.encode r.charterRule ++
        Encodable.encode r.payoutRule)))))
  decode s := do
    let (registrar, s) ← Encodable.decode s
    let (steward, s) ← Encodable.decode s
    let (charterHash, s) ← decodeHash s
    let (exitAddress, s) ← Encodable.decode s
    let (members, s) ← Encodable.decode s
    let (charterRule, s) ← Encodable.decode s
    let (payoutRule, s) ← Encodable.decode s
    .ok ({ registrar, steward, charterHash, exitAddress, members, charterRule, payoutRule }, s)

instance instEncodableEffect : Encodable Effect where
  encode
    | .charter charterHash exitAddress charterRule payoutRule =>
      Encodable.encode (T := Nat) 0 ++ (Encodable.encode charterHash ++
        (Encodable.encode exitAddress ++ (Encodable.encode charterRule ++
          Encodable.encode payoutRule)))
    | .officers registrar steward =>
      Encodable.encode (T := Nat) 1 ++ (Encodable.encode registrar ++ Encodable.encode steward)
    | .payout resource recipient amount =>
      Encodable.encode (T := Nat) 2 ++ (Encodable.encode resource ++
        (Encodable.encode recipient ++ encodeAmount amount))
  decode s := do
    let (tag, s) ← Encodable.decode (T := Nat) s
    match tag with
    | 0 =>
      let (charterHash, s) ← decodeHash s
      let (exitAddress, s) ← Encodable.decode s
      let (charterRule, s) ← Encodable.decode s
      let (payoutRule, s) ← Encodable.decode s
      .ok (.charter charterHash exitAddress charterRule payoutRule, s)
    | 1 =>
      let (registrar, s) ← Encodable.decode s
      let (steward, s) ← Encodable.decode s
      .ok (.officers registrar steward, s)
    | 2 =>
      let (resource, s) ← Encodable.decode s
      let (recipient, s) ← Encodable.decode s
      let (amount, s) ← decodeAmount s
      .ok (.payout resource recipient amount, s)
    | n => .error (.invalidConstructorIndex n)

instance instEncodableOutcome : Encodable Outcome where
  encode o := Encodable.encode (T := Nat) o.ctorIdx
  decode s := do
    let (tag, s) ← Encodable.decode (T := Nat) s
    match tag with
    | 0 => .ok (.pending, s)
    | 1 => .ok (.enacted, s)
    | 2 => .ok (.cancelled, s)
    | n => .error (.invalidConstructorIndex n)

instance instEncodableChoice : Encodable Choice where
  encode c := Encodable.encode (T := Nat) c.ctorIdx
  decode s := do
    let (tag, s) ← Encodable.decode (T := Nat) s
    match tag with
    | 0 => .ok (.approve, s)
    | 1 => .ok (.reject, s)
    | 2 => .ok (.abstain, s)
    | n => .error (.invalidConstructorIndex n)

instance instEncodableProposal : Encodable Proposal where
  encode p := Encodable.encode p.effect ++ (Encodable.encode p.rule ++
    (Encodable.encode p.opened ++ (Encodable.encode p.electorate ++
      (Encodable.encode p.approve ++ (Encodable.encode p.reject ++
        (Encodable.encode p.abstain ++ Encodable.encode p.outcome))))))
  decode s := do
    let (effect, s) ← Encodable.decode s
    let (rule, s) ← Encodable.decode s
    let (opened, s) ← Encodable.decode s
    let (electorate, s) ← Encodable.decode s
    let (approve, s) ← Encodable.decode s
    let (reject, s) ← Encodable.decode s
    let (abstain, s) ← Encodable.decode s
    let (outcome, s) ← Encodable.decode s
    .ok ({ effect, rule, opened, electorate, approve, reject, abstain, outcome }, s)

/-- A pair, component by component: the keys of the maps below. -/
instance instEncodableProd {α β : Type} [Encodable α] [Encodable β] : Encodable (α × β) where
  encode p := Encodable.encode p.1 ++ Encodable.encode p.2
  decode s := do
    let (a, s) ← Encodable.decode s
    let (b, s) ← Encodable.decode s
    .ok ((a, b), s)

/-- The four maps, in declaration order. -/
instance instEncodableGovernanceState : Encodable GovernanceState where
  encode g := encodeSortedPairs g.rooms.toList ++ encodeSortedPairs g.roles.toList ++
    encodeSortedPairs g.proposals.toList ++ encodeSortedPairs g.votes.toList
  decode s := do
    let (rooms, s) ← decodeMap s
    let (roles, s) ← decodeMap s (pairCmp compare compare)
    let (proposals, s) ← decodeMap s (pairCmp compare compare)
    let (votes, s) ← decodeMap s (pairCmp (pairCmp compare compare) compare)
    .ok ({ rooms := .ofList rooms _, roles := .ofList roles _,
           proposals := .ofList proposals _, votes := .ofList votes _ }, s)

/-! ## Round trips

Each proof unfolds one codec and lets the round trips of its fields
rewrite the reads, left to right. -/

/-- An address reads back. -/
theorem ethAddress_roundtrip (a : EthAddress) (rest : Stream) :
    Encodable.decode (Encodable.encode a ++ rest) = .ok (a, rest) := by
  show decodeEthAddress (Encodable.encode a.toBytes ++ rest) = _
  rw [decodeEthAddress, byteArray_roundtrip _ _ (by rw [EthAddress.toBytes_size]; decide)]
  simp only [EthAddress.ofBytes_toBytes]

private theorem hash_roundtrip (h : ByteArray) (rest : Stream) (hs : h.size = 32) :
    decodeHash (Encodable.encode h ++ rest) = .ok (h, rest) := by
  unfold decodeHash
  rw [byteArray_roundtrip _ _ (by rw [hs]; decide)]
  simp [bind, Except.bind, hs]

/-- A rule reads back. -/
theorem voteRule_roundtrip (r : VoteRule) (rest : Stream) :
    Encodable.decode (Encodable.encode r ++ rest) = .ok (r, rest) := by
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodableVoteRule, uInt64_roundtrip, bind, Except.bind]

/-- A room reads back. -/
theorem room_roundtrip (r : Room) (rest : Stream) (h : Room.fieldsBounded r) :
    Encodable.decode (Encodable.encode r ++ rest) = .ok (r, rest) := by
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodableRoom, uInt64_roundtrip, voteRule_roundtrip, ethAddress_roundtrip,
    hash_roundtrip _ _ h, bind, Except.bind]

/-- An effect reads back. -/
theorem effect_roundtrip (e : Effect) (rest : Stream) (h : Effect.fieldsBounded e) :
    Encodable.decode (Encodable.encode e ++ rest) = .ok (e, rest) := by
  rw [Encodable.encode, Encodable.decode]
  cases e with
  | charter c x r₁ r₂ =>
    simp [instEncodableEffect, nat_roundtrip, voteRule_roundtrip, ethAddress_roundtrip,
      hash_roundtrip _ _ h, bind, Except.bind]
  | officers r s =>
    simp [instEncodableEffect, nat_roundtrip, uInt64_roundtrip, bind, Except.bind]
  | payout r a n =>
    simp [instEncodableEffect, nat_roundtrip, uInt64_roundtrip, amount_roundtrip _ _ h,
      bind, Except.bind]

/-- An outcome reads back. -/
theorem outcome_roundtrip (o : Outcome) (rest : Stream) :
    Encodable.decode (Encodable.encode o ++ rest) = .ok (o, rest) := by
  rw [Encodable.encode, Encodable.decode]
  cases o <;> simp [instEncodableOutcome, Outcome.ctorIdx, nat_roundtrip, bind, Except.bind]

/-- A vote reads back. -/
theorem choice_roundtrip (c : Choice) (rest : Stream) :
    Encodable.decode (Encodable.encode c ++ rest) = .ok (c, rest) := by
  rw [Encodable.encode, Encodable.decode]
  cases c <;> simp [instEncodableChoice, Choice.ctorIdx, nat_roundtrip, bind, Except.bind]

/-- A proposal reads back. -/
theorem proposal_roundtrip (p : Proposal) (rest : Stream) (h : Effect.fieldsBounded p.effect) :
    Encodable.decode (Encodable.encode p ++ rest) = .ok (p, rest) := by
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodableProposal, uInt64_roundtrip, voteRule_roundtrip, outcome_roundtrip,
    effect_roundtrip _ _ h, bind, Except.bind]

/-! ## Injectivity: equal bytes, equal record -/

private theorem eq_of_decode {α : Type} [Encodable α] {a b : α}
    (ha : Encodable.decode (Encodable.encode a ++ []) = .ok (a, []))
    (hb : Encodable.decode (Encodable.encode b ++ []) = .ok (b, []))
    (h : Encodable.encode a = Encodable.encode b) : a = b := by
  rw [h, hb] at ha
  exact (congrArg Prod.fst (Except.ok.inj ha)).symm

/-- One encoding names one room record. -/
@[api] theorem room_encode_injective (a b : Room) (ha : Room.fieldsBounded a)
    (hb : Room.fieldsBounded b) (h : Encodable.encode a = Encodable.encode b) : a = b :=
  eq_of_decode (room_roundtrip a [] ha) (room_roundtrip b [] hb) h

/-- One encoding names one proposal. -/
@[api] theorem proposal_encode_injective (a b : Proposal) (ha : Effect.fieldsBounded a.effect)
    (hb : Effect.fieldsBounded b.effect) (h : Encodable.encode a = Encodable.encode b) : a = b :=
  eq_of_decode (proposal_roundtrip a [] ha) (proposal_roundtrip b [] hb) h

/-- One encoding names one vote. -/
@[api] theorem choice_encode_injective (a b : Choice)
    (h : Encodable.encode a = Encodable.encode b) : a = b :=
  eq_of_decode (choice_roundtrip a []) (choice_roundtrip b []) h

end Encoding
end LegalKernel
