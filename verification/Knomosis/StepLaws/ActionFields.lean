-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Tally

/-!
Knomosis.StepLaws.ActionFields: the fields of each room action and each deal
action, as the contract names them (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune LegalKernel LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

/-! ### A room action's fields -/

/-- A voting rule's. -/
def ruleFields (r : Governance.VoteRule) : List Field :=
  [.num r.quorumBps.toNat, .num r.thresholdBps.toNat, .num r.minApprovals.toNat, .num r.window.toNat,
    .num r.delay.toNat, .num r.grace.toNat]

/-- A deal's terms'. -/
def termsFields (t : Deals.DealTerms) : List Field :=
  [.hash t.text.data.toList, .num t.resource.toNat, .num t.payer.toNat, .num t.agent.toNat, .num t.payee.toNat,
    .num t.pool.toNat, .small t.amount, .small t.fallback, .num t.last.toNat, .small t.minPay]

/-- An effect's. -/
def effectFields : Governance.Effect → List Field
  | .charter h x c p => .tag 0 :: .hash h.data.toList :: .address (Bridge.EthAddress.toBytes x).data.toList ::
      (ruleFields c ++ ruleFields p)
  | .officers a b => [.tag 1, .num a.toNat, .num b.toNat]
  | .payout r x v => [.tag 2, .num r.toNat, .num x.toNat, .amount v]
  | .deal t => .tag 3 :: termsFields t
  | .agent a l => [.tag 4, .num a.toNat, .amount l.mostEth, .amount l.mostBold, .amount l.keepEth, .amount l.keepBold,
      .num l.interval.toNat]
  | .allowance n t => [.tag 5, .num n.toNat, .num t.resource.toNat, .num t.recipient.toNat, .amount t.perPayment,
      .amount t.perPeriod, .num t.period.toNat, .num t.last.toNat]
  | .shares r v n w => [.tag 6, .num r.toNat, .amount v, .num n.toNat, .num w.toNat]

/-- The action's. -/
def roomFields : Governance.RoomAction → List Field
  | .openRoom r a b h x c p => .num r.toNat :: .num a.toNat :: .num b.toNat :: .hash h.data.toList ::
      .address (Bridge.EthAddress.toBytes x).data.toList :: (ruleFields c ++ ruleFields p)
  | .setRole r x b => [.num r.toNat, .num x.toNat, .flag (if b then 1 else 0)]
  | .propose r n e | .enact r n e => .num r.toNat :: .num n.toNat :: effectFields e
  | .castVote r n c => [.num r.toNat, .num n.toNat, .third c.ctorIdx]
  | .cancelProposal r n => [.num r.toNat, .num n.toNat]

/-- A deal action's. -/
def dealFields : Deals.DealAction → List Field
  | .openPool p x y => [.num p.toNat, .num x.toNat, .small y]
  | .setPlace p i x => [.num p.toNat, .num i.toNat, .num x.toNat]
  | .openDeal n t => .num n.toNat :: termsFields t
  | .accept x => [.num x.1.toNat, .num x.2.toNat]
  | .offer x v h r e => [.num x.1.toNat, .num x.2.toNat, .amount v, .hash h.data.toList, .num r.toNat, .amount e]
  | .ballot x p b i j k z c r v => [.num x.1.toNat, .num x.2.toNat, .num p.toNat, .flag (if b then 1 else 0), .num i.toNat,
      .num j.toNat, .num k.toNat, .num z.toNat, .side c.ctorIdx, .num r.toNat, .amount v]
  | .appeal x r v => [.num x.1.toNat, .num x.2.toNat, .num r.toNat, .amount v]
  | .close x r y z u v w => [.num x.1.toNat, .num x.2.toNat, .num r.toNat, .num y.toNat, .num z.toNat,
      .amount u, .amount v, .amount w]

/-- The effect it holds. -/
def effectOf : Governance.RoomAction → Option Governance.Effect
  | .propose _ _ e | .enact _ _ e => some e
  | _ => none

/-- A hash's encoding. -/
theorem hash_bytes {h : ByteArray} (hh : h.size = 32) : Encodable.encode h = (Field.hash h.data.toList).bytes := by
  show encodeBytesList _ = _
  have : h.data.toList.length = 32 := by rw [Array.length_toList]; exact hh
  show head h.data.toList.length ++ h.data.toList = head 32 ++ h.data.toList
  rw [this]

/-- An address's encoding. -/
theorem address_bytes (x : Bridge.EthAddress) :
    Encodable.encode x = (Field.address (Bridge.EthAddress.toBytes x).data.toList).bytes := by
  show head (Bridge.EthAddress.toBytes x).data.toList.length ++ _ = head 20 ++ _
  rw [show (Bridge.EthAddress.toBytes x).data.toList.length = 20 by
    rw [Array.length_toList]; exact Bridge.EthAddress.toBytes_size x]

/-- A rule's encoding. -/
theorem rule_bytes (r : Governance.VoteRule) : Encodable.encode r = (ruleFields r).flatMap Field.bytes := by
  simp only [ruleFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

/-- The encoding of terms. -/
theorem terms_bytes {t : Deals.DealTerms} (h : t.text.size = 32) : Encodable.encode t = (termsFields t).flatMap Field.bytes := by
  simp only [termsFields, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hash_bytes h]; rfl

/-- An effect's encoding. -/
theorem effect_bytes {e : Governance.Effect} (h : Encoding.Effect.fieldsBounded e) :
    Encodable.encode e = (effectFields e).flatMap Field.bytes := by
  cases e with
  | charter h' x c p =>
    simp only [effectFields, List.flatMap_cons, List.flatMap_append, ← rule_bytes, ← address_bytes, ← hash_bytes h]; rfl
  | officers => simp only [effectFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  | payout => simp only [effectFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  | deal => simp only [effectFields, List.flatMap_cons, ← terms_bytes h.1]; rfl
  | agent | allowance | shares => simp only [effectFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

/-- The action's encoding. -/
theorem room_bytes {a : Governance.RoomAction} (h : Encoding.RoomAction.fieldsBounded a) :
    Codec.roomAction.encodeFields a = (roomFields a).flatMap Field.bytes := by
  cases a with
  | openRoom =>
    simp only [roomFields, List.flatMap_cons, List.flatMap_append, ← rule_bytes, ← address_bytes, ← hash_bytes h]; rfl
  | propose r n e => simp only [roomFields, List.flatMap_cons, ← effect_bytes h]; rfl
  | enact r n e => simp only [roomFields, List.flatMap_cons, ← effect_bytes h]; rfl
  | setRole => simp only [roomFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  | castVote => simp only [roomFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  | cancelProposal => simp only [roomFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

/-- A deal action's encoding. -/
theorem deal_bytes {a : Deals.DealAction} (h : InWords (.deal a)) : Codec.dealAction.encodeFields a = (dealFields a).flatMap Field.bytes := by
  cases a with
  | openDeal => simp only [dealFields, List.flatMap_cons, ← terms_bytes h.1]; rfl
  | offer => simp only [dealFields, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hash_bytes h.2.1]; rfl
  | _ => simp only [dealFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

/-- So are an action's. -/
theorem room_letters (a : Governance.RoomAction) :
    (roomFields a).map Field.letter = actionText a.tag ++ (effectOf a).elim [] (effectText <| effectTag ·) := by
  cases a with
  | propose r n e | enact r n e => cases e <;> rfl
  | _ => rfl

/-- And a deal action's. -/
theorem deal_letters (a : Deals.DealAction) : (dealFields a).map Field.letter = actionText a.tag := by
  cases a <;> rfl

/-- A rule's fields have values of their types. -/
theorem rule_ok (r : Governance.VoteRule) : ∀ f ∈ ruleFields r, f.Ok := by
  intro f hf
  simp only [ruleFields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact UInt64.toNat_lt _

/-- Those of terms do. -/
theorem terms_ok {t : Deals.DealTerms} (h : t.text.size = 32 ∧ t.amount < 2 ^ 256 ∧ t.fallback < 2 ^ 256 ∧ t.minPay < 2 ^ 256) :
    ∀ f ∈ termsFields t, f.Ok := by
  intro f hf
  simp only [termsFields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [(Array.length_toList ..).trans h.1, UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _,
    UInt64.toNat_lt _, h.2.1, h.2.2.1, UInt64.toNat_lt _, h.2.2.2]

/-- An effect's do. -/
theorem effect_ok {e : Governance.Effect} (h : Encoding.Effect.fieldsBounded e) : ∀ f ∈ effectFields e, f.Ok := by
  cases e with
  | charter h' x c p =>
    intro f hf
    simp only [effectFields, List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | rfl | rfl | hf | hf
    · exact Nat.two_pow_pos 64
    · exact (Array.length_toList ..).trans h
    · exact (Array.length_toList ..).trans (Bridge.EthAddress.toBytes_size x)
    · exact rule_ok _ _ hf
    · exact rule_ok _ _ hf
  | officers a b =>
    intro f hf
    simp only [effectFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact Nat.one_lt_two_pow (by decide)
    · exact a.toNat_lt
    · exact b.toNat_lt
  | payout r x v =>
    intro f hf
    simp only [effectFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le (show 2 < 4 by decide) (Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ 64 by decide))
    · exact r.toNat_lt
    · exact x.toNat_lt
    · exact h
  | deal t =>
    intro f hf
    obtain rfl | hf := List.mem_cons.1 hf
    · exact Nat.lt_of_lt_of_le (show 3 < 4 by decide) (Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ 64 by decide))
    · obtain ⟨h1, h2, h3, h4⟩ := h
      have hs : Swaps.sizeLimit < 2 ^ 256 := by decide
      exact terms_ok ⟨h1, h2.trans hs, h3.trans hs, h4.trans hs⟩ _ hf
  | agent a l =>
    intro f hf
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [effectFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.lt_of_lt_of_le (show 4 < 8 by decide) (Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ 64 by decide)), a.toNat_lt, h1, h2, h3, h4,
      l.interval.toNat_lt]
  | allowance n l =>
    intro f hf
    obtain ⟨h1, h2⟩ := h
    simp only [effectFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.lt_of_lt_of_le (show 5 < 8 by decide) (Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ 64 by decide)), n.toNat_lt, l.resource.toNat_lt,
      l.recipient.toNat_lt, h1, h2, l.period.toNat_lt, l.last.toNat_lt]
  | shares r v n w =>
    intro f hf
    simp only [effectFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    exacts [Nat.lt_of_lt_of_le (show 6 < 8 by decide) (Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ 64 by decide)), r.toNat_lt, h, n.toNat_lt, w.toNat_lt]

/-- So do the action's. -/
theorem fields_ok {a : Governance.RoomAction} (h : Encoding.RoomAction.fieldsBounded a) : ∀ f ∈ roomFields a, f.Ok := by
  cases a with
  | openRoom r a b h' x c p =>
    intro f hf
    simp only [roomFields, List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | hf | hf
    · exact r.toNat_lt
    · exact a.toNat_lt
    · exact b.toNat_lt
    · exact (Array.length_toList ..).trans h
    · exact (Array.length_toList ..).trans (Bridge.EthAddress.toBytes_size x)
    · exact rule_ok _ _ hf
    · exact rule_ok _ _ hf
  | propose r n e | enact r n e =>
    intro f hf
    simp only [roomFields, List.mem_cons] at hf
    rcases hf with rfl | rfl | hf
    · exact r.toNat_lt
    · exact n.toNat_lt
    · exact effect_ok h _ hf
  | setRole r x b =>
    intro f hf
    simp only [roomFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact r.toNat_lt
    · exact x.toNat_lt
    · show (if b then 1 else 0) < 2; split <;> decide
  | castVote r n c =>
    intro f hf
    simp only [roomFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact r.toNat_lt
    · exact n.toNat_lt
    · show c.ctorIdx < 3; cases c <;> decide
  | cancelProposal r n =>
    intro f hf
    simp only [roomFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact r.toNat_lt
    · exact n.toNat_lt

/-- And a deal action's. -/
theorem deal_ok {a : Deals.DealAction} (h : InWords (.deal a)) : ∀ f ∈ dealFields a, f.Ok := by
  cases a with
  | openDeal n t =>
    intro f hf
    obtain rfl | hf := List.mem_cons.1 hf
    exacts [UInt64.toNat_lt _, terms_ok h _ hf]
  | ballot x p b i j k z c r v =>
    simp only [dealFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, by show (if b then 1 else 0) < 2; split <;> decide, UInt64.toNat_lt _,
      UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, by show c.ctorIdx < 2; cases c <;> decide, UInt64.toNat_lt _, h⟩
  | offer x v h' r e =>
    simp only [dealFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, h.1, (Array.length_toList ..).trans h.2.1, UInt64.toNat_lt _, h.2.2⟩
  | openPool p x y =>
    simp only [dealFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, h⟩
  | close x r y z u v w =>
    simp only [dealFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, h.1, h.2.1, h.2.2⟩
  | appeal x r v =>
    simp only [dealFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, h⟩
  | accept x =>
    simp only [dealFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _⟩
  | _ =>
    simp only [dealFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _⟩

end Knomosis.StepLaws
