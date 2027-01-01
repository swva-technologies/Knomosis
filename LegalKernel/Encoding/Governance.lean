-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Encoding.AgentTerms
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
  | .agent _ trades => TradeLimits.fieldsBounded trades
  | .allowance _ terms => AllowanceTerms.fieldsBounded terms
  | .shares _ each _ _ => each < 256 ^ 32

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

/-! ## Layouts -/

open scoped Layout

/-- The six numbers of a rule.  A wallet shows them under the rule's name. -/
def Layout.voteRule (rule : String) : Layout VoteRule :=
  .record (id (rule ++ "QuorumBps") ⊕ id (rule ++ "ThresholdBps") ⊕ id (rule ++ "MinApprovals") ⊕
      id (rule ++ "Window") ⊕ id (rule ++ "Delay") ⊕ id (rule ++ "Grace"))
    (fun r => (r.quorumBps, r.thresholdBps, r.minApprovals, r.window, r.delay, r.grace))
    (fun (quorumBps, thresholdBps, minApprovals, window, delay, grace) =>
      { quorumBps, thresholdBps, minApprovals, window, delay, grace })
    (fun _ => True) (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun _ => ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, fun _ => ⟨⟩⟩

/-- What a charter says. -/
def Layout.charter : Layout (ByteArray × EthAddress × VoteRule × VoteRule) :=
  hash "charterHash" ⊕ address "exitAddress" ⊕ voteRule "charter" ⊕ voteRule "payout"

/-- The effects.  Each has a name of its own, so a wallet names what is
    proposed. -/
def Codec.effectKinds : Kinds Effect where
  tag := Effect.ctorIdx
  table := [
    .mk 0 "Charter" _ .charter
      (fun | .charter h x r₁ r₂ => some (h, x, r₁, r₂) | _ => none)
      (fun (h, x, r₁, r₂) => .charter h x r₁ r₂),
    .mk 1 "Officers" _ (.id "registrar" ⊕ .id "steward")
      (fun | .officers r s => some (r, s) | _ => none)
      (fun (r, s) => .officers r s),
    .mk 2 "Payout" _ (.id "resource" ⊕ .id "recipient" ⊕ .amount "amount")
      (fun | .payout r a n => some (r, a, n) | _ => none)
      (fun (r, a, n) => .payout r a n),
    .mk 3 "Deal" _ .dealTerms
      (fun | .deal t => some t | _ => none)
      .deal,
    .mk 4 "Agent" _ (.id "account" ⊕ .tradeLimits)
      (fun | .agent a t => some (a, t) | _ => none)
      (fun (a, t) => .agent a t),
    .mk 5 "Allowance" _ (.id "number" ⊕ .allowanceTerms)
      (fun | .allowance n t => some (n, t) | _ => none)
      (fun (n, t) => .allowance n t),
    .mk 6 "Shares" _ (.id "resource" ⊕ .amount "each" ⊕ .id "count" ⊕ .id "window")
      (fun | .shares r x c w => some (r, x, c, w) | _ => none)
      (fun (r, x, c, w) => .shares r x c w)]

/-- The table holds the effects whose fields are bounded. -/
theorem Effect.fits_iff (e : Effect) : Codec.effectKinds.Fits e ↔ Effect.fieldsBounded e := by
  cases e <;> simp [Kinds.Fits, Kinds.on, Kinds.find, Codec.effectKinds, fieldsBounded, Effect.ctorIdx, Layout.charter,
    Layout.voteRule]

/-- A vote, which a wallet shows as a word. -/
def Layout.vote (name : String) : Layout Choice :=
  .choice name [.approve, .reject, .abstain] Choice.ctorIdx
    (fun | .approve => "approve" | .reject => "reject" | .abstain => "abstain")
    (by intro a; cases a <;> exact ⟨rfl, by decide⟩) (by intro a b; cases a <;> cases b <;> simp)

/-- The six room actions.  A blob holds their fields in the long form. -/
def Codec.roomAction : Kinds RoomAction where
  tag := RoomAction.tag
  table := [
    .mk 26 "OpenRoom" _ ((.id "room" ⊕ .id "registrar" ⊕ .id "steward" ⊕ .charter).plain)
      (fun | .openRoom k r s h x r₁ r₂ => some (k, r, s, h, x, r₁, r₂) | _ => none)
      (fun (k, r, s, h, x, r₁, r₂) => .openRoom k r s h x r₁ r₂),
    .mk 27 "SetRole" _ ((.id "room" ⊕ .id "actor" ⊕ .bool "member").plain)
      (fun | .setRole k a m => some (k, a, m) | _ => none)
      (fun (k, a, m) => .setRole k a m),
    .mk 28 "Propose" _ ((.id "room" ⊕ .id "proposal" ⊕ effectKinds.layout).plain)
      (fun | .propose k n e => some (k, n, e) | _ => none)
      (fun (k, n, e) => .propose k n e),
    .mk 29 "CastVote" _ ((.id "room" ⊕ .id "proposal" ⊕ .vote "choice").plain)
      (fun | .castVote k n c => some (k, n, c) | _ => none)
      (fun (k, n, c) => .castVote k n c),
    .mk 30 "CancelProposal" _ ((.id "room" ⊕ .id "proposal").plain)
      (fun | .cancelProposal k n => some (k, n) | _ => none)
      (fun (k, n) => .cancelProposal k n),
    .mk 31 "Enact" _ ((.id "room" ⊕ .id "proposal" ⊕ effectKinds.layout).plain)
      (fun | .enact k n e => some (k, n, e) | _ => none)
      (fun (k, n, e) => .enact k n e)]

/-- The table holds the actions whose fields are bounded. -/
theorem RoomAction.fits_iff (a : RoomAction) : Codec.roomAction.Fits a ↔ RoomAction.fieldsBounded a := by
  cases a <;> simp [Kinds.Fits, Kinds.on, Kinds.find, Codec.roomAction, fieldsBounded, RoomAction.tag, Layout.charter,
    Layout.voteRule, Layout.vote] <;> exact Effect.fits_iff _

/-! ## Codecs of the records -/

namespace Codec
open scoped Codec

/-- The six numbers of a rule. -/
abbrev voteRule : Codec VoteRule := (Layout.voteRule "").long

/-- A vote. -/
abbrev vote : Codec Choice := (Layout.vote "").long

/-- An effect: which one, then its fields. -/
abbrev effect : Codec Effect := effectKinds.long

/-- A room. -/
def room : Codec Room :=
  .record (word ⊹ word ⊹ hash ⊹ address ⊹ word ⊹ voteRule ⊹ voteRule)
    (fun r => (r.registrar, r.steward, r.charterHash, r.exitAddress, r.members, r.charterRule, r.payoutRule))
    (fun (registrar, steward, charterHash, exitAddress, members, charterRule, payoutRule) =>
      { registrar, steward, charterHash, exitAddress, members, charterRule, payoutRule })
    Room.fieldsBounded (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun h => ⟨⟨⟩, ⟨⟩, h, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, fun h => h.2.2.1⟩

/-- What became of a proposal. -/
def outcome : Codec Outcome :=
  .choice .nat [.pending, .enacted, .cancelled] Outcome.ctorIdx
    (by intro a; cases a <;> exact ⟨rfl, Nat.le_of_ble_eq_true rfl⟩)

/-- A proposal. -/
def proposal : Codec Proposal :=
  .record (effect ⊹ voteRule ⊹ word ⊹ word ⊹ word ⊹ word ⊹ word ⊹ outcome)
    (fun p => (p.effect, p.rule, p.opened, p.electorate, p.approve, p.reject, p.abstain, p.outcome))
    (fun (effect, rule, opened, electorate, approve, reject, abstain, outcome) =>
      { effect, rule, opened, electorate, approve, reject, abstain, outcome })
    (Effect.fieldsBounded ·.effect) (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun h => ⟨(Effect.fits_iff _).mpr h, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, fun h => (Effect.fits_iff _).mp h.1⟩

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
