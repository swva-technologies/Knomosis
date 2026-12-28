-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Encoding.DealTerms
import LegalKernel.Governance.Action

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
  | .deal terms => DealTerms.fieldsBounded terms

instance (r : Room) : Decidable (Room.fieldsBounded r) :=
  inferInstanceAs (Decidable (_ = _))

instance (e : Effect) : Decidable (Effect.fieldsBounded e) := by
  cases e <;> unfold Effect.fieldsBounded <;> infer_instance

/-- What a room action must satisfy to be encoded. -/
def RoomAction.fieldsBounded : RoomAction → Prop
  | .openRoom _ _ _ charterHash _ _ _ => charterHash.size = 32
  | .propose _ _ effect | .enact _ _ effect => Effect.fieldsBounded effect
  | .setRole _ _ _ | .castVote _ _ _ | .cancelProposal _ _ => True

instance (a : RoomAction) : Decidable (RoomAction.fieldsBounded a) := by
  cases a <;> unfold RoomAction.fieldsBounded <;> infer_instance

/-! ## Codecs -/

namespace Codec

/-- The six numbers of a rule. -/
def voteRule : Codec VoteRule :=
  .record (word ⊹ word ⊹ word ⊹ word ⊹ word ⊹ word)
    (fun r => (r.quorumBps, r.thresholdBps, r.minApprovals, r.window, r.delay, r.grace))
    (fun (quorumBps, thresholdBps, minApprovals, window, delay, grace) =>
      { quorumBps, thresholdBps, minApprovals, window, delay, grace })
    (fun _ => True) (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun _ => ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, fun _ => ⟨⟩⟩

/-- A room. -/
def room : Codec Room :=
  .record (word ⊹ word ⊹ hash ⊹ address ⊹ word ⊹ voteRule ⊹ voteRule)
    (fun r => (r.registrar, r.steward, r.charterHash, r.exitAddress, r.members, r.charterRule, r.payoutRule))
    (fun (registrar, steward, charterHash, exitAddress, members, charterRule, payoutRule) =>
      { registrar, steward, charterHash, exitAddress, members, charterRule, payoutRule })
    Room.fieldsBounded (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun h => ⟨⟨⟩, ⟨⟩, h, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, fun h => h.2.2.1⟩

/-- An effect: which one, then its fields. -/
def effect : Codec Effect := Variants.codec {
  kind := Effect.ctorIdx
  kind_lt a := by cases a <;> exact Nat.le_of_ble_eq_true rfl
  variant := fun
    | 0 => some ⟨_, hash ⊹ address ⊹ voteRule ⊹ voteRule,
        fun | .charter h x r₁ r₂ => some (h, x, r₁, r₂) | _ => none, fun (h, x, r₁, r₂) => .charter h x r₁ r₂, fun _ h => h.1⟩
    | 1 => some ⟨_, word ⊹ word, fun | .officers r s => some (r, s) | _ => none, fun (r, s) => .officers r s, fun _ _ => ⟨⟩⟩
    | 2 => some ⟨_, word ⊹ word ⊹ amount,
        fun | .payout r a n => some (r, a, n) | _ => none, fun (r, a, n) => .payout r a n, fun _ h => h.2.2⟩
    | 3 => some ⟨_, dealTerms, fun | .deal t => some t | _ => none, .deal, fun _ h => h⟩
    | _ => none
  Fits := Effect.fieldsBounded
  maxLength := 194
  covers := fun
    | .charter .., h => ⟨_, _, rfl, rfl, rfl, ⟨h, ⟨⟩, ⟨⟩, ⟨⟩⟩, by decide⟩
    | .officers .., _ => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟩, ⟨⟩⟩, by decide⟩
    | .payout .., h => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟩, ⟨⟩, h⟩, by decide⟩
    | .deal _, h => ⟨_, _, rfl, rfl, rfl, h, by decide⟩ }

/-- What became of a proposal. -/
def outcome : Codec Outcome :=
  .choice [.pending, .enacted, .cancelled] Outcome.ctorIdx (by intro a; cases a <;> rfl) (by decide)

/-- A vote. -/
def vote : Codec Choice :=
  .choice [.approve, .reject, .abstain] Choice.ctorIdx (by intro a; cases a <;> rfl) (by decide)

/-- A proposal. -/
def proposal : Codec Proposal :=
  .record (effect ⊹ voteRule ⊹ word ⊹ word ⊹ word ⊹ word ⊹ word ⊹ outcome)
    (fun p => (p.effect, p.rule, p.opened, p.electorate, p.approve, p.reject, p.abstain, p.outcome))
    (fun (effect, rule, opened, electorate, approve, reject, abstain, outcome) =>
      { effect, rule, opened, electorate, approve, reject, abstain, outcome })
    (Effect.fieldsBounded ·.effect) (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun h => ⟨h, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, (·.1)⟩

/-- The six room actions.  The kind is written by the two action codecs
    (`Encoding/Action.lean`, `Encoding/PostedAction.lean`). -/
def roomAction : Variants RoomAction where
  kind := RoomAction.tag
  kind_lt a := by cases a <;> exact Nat.le_of_ble_eq_true rfl
  variant
    | 26 => some ⟨_, word ⊹ word ⊹ word ⊹ hash ⊹ address ⊹ voteRule ⊹ voteRule,
        fun | .openRoom k r s h x r₁ r₂ => some (k, r, s, h, x, r₁, r₂) | _ => none,
        fun (k, r, s, h, x, r₁, r₂) => .openRoom k r s h x r₁ r₂, fun _ h => h.2.2.2.1⟩
    | 27 => some ⟨_, word ⊹ word ⊹ bool,
        fun | .setRole k a m => some (k, a, m) | _ => none, fun (k, a, m) => .setRole k a m, fun _ _ => ⟨⟩⟩
    | 28 => some ⟨_, word ⊹ word ⊹ effect,
        fun | .propose k n e => some (k, n, e) | _ => none, fun (k, n, e) => .propose k n e, fun _ h => h.2.2⟩
    | 29 => some ⟨_, word ⊹ word ⊹ vote,
        fun | .castVote k n c => some (k, n, c) | _ => none, fun (k, n, c) => .castVote k n c, fun _ _ => ⟨⟩⟩
    | 30 => some ⟨_, word ⊹ word,
        fun | .cancelProposal k n => some (k, n) | _ => none, fun (k, n) => .cancelProposal k n, fun _ _ => ⟨⟩⟩
    | 31 => some ⟨_, word ⊹ word ⊹ effect,
        fun | .enact k n e => some (k, n, e) | _ => none, fun (k, n, e) => .enact k n e, fun _ h => h.2.2⟩
    | _ => none
  Fits := RoomAction.fieldsBounded
  maxLength := 221
  covers
    | .openRoom .., h => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟩, ⟨⟩, ⟨⟩, h, ⟨⟩, ⟨⟩, ⟨⟩⟩, by decide⟩
    | .propose .., h | .enact .., h => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟩, ⟨⟩, h⟩, by decide⟩
    | .setRole .., _ | .castVote .., _ => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟩, ⟨⟩, ⟨⟩⟩, by decide⟩
    | .cancelProposal .., _ => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟩, ⟨⟩⟩, by decide⟩

end Codec

instance instEncodableEthAddress : Encodable EthAddress := Codec.address.toEncodable
instance instEncodableVoteRule : Encodable VoteRule := Codec.voteRule.toEncodable
instance instEncodableRoom : Encodable Room := Codec.room.toEncodable
instance instEncodableEffect : Encodable Effect := Codec.effect.toEncodable
instance instEncodableOutcome : Encodable Outcome := Codec.outcome.toEncodable
instance instEncodableChoice : Encodable Choice := Codec.vote.toEncodable
instance instEncodableProposal : Encodable Proposal := Codec.proposal.toEncodable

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

end Encoding
end LegalKernel
