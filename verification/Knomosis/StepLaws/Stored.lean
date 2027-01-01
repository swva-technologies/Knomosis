-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Cells
import Knomosis.StepLaws.Tally
import Knomosis.StepLaws.ActionFields

/-!
Knomosis.StepLaws.Stored: the values that the contract takes for a room's
cell are the encodings of what such a cell holds (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance LegalKernel.Bridge
open Knomosis.StepVMRoot hiding prog code

variable {xs : List UInt8} {cs ds : List UInt8} {fs : List Field}

/-- Fields from the start of a value are the whole value. -/
theorem fielded_iff : Fielded xs 0 cs fs ↔ fs.map Field.letter = cs ∧ (∀ fld ∈ fs, fld.Ok) ∧ xs = fs.flatMap Field.bytes := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨h, hl⟩ => ?_, fun h => ⟨?_, ?_⟩⟩
  · rw [← h, List.drop_zero, List.take_of_length_le (by omega)]
  · exact has_start (h.trans (List.append_nil _).symm)
  · rw [h, Nat.zero_add]

/-- Fields of their types that the letters name. -/
def Named (cs : List UInt8) (fs : List Field) : Prop := fs.map Field.letter = cs ∧ ∀ fld ∈ fs, fld.Ok

/-- The first field, and the rest. -/
theorem Named.cons {c : UInt8} (h : Named (c :: cs) fs) :
    ∃ fld gs, fs = fld :: gs ∧ fld.letter = c ∧ fld.Ok ∧ Named cs gs := by
  obtain ⟨h1, h2⟩ := h
  cases fs with
  | nil => cases h1
  | cons a gs =>
    obtain ⟨h3, h4⟩ := List.cons.inj h1
    exact ⟨a, gs, rfl, h3, h2 a List.mem_cons_self, h4, fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩

/-- There are no more. -/
theorem Named.nil (h : Named [] fs) : fs = [] := List.map_eq_nil_iff.1 h.1

/-- The first is a number. -/
theorem Named.num (h : Named (0x75 :: cs) fs) : ∃ (u : UInt64) (gs : List Field), fs = .num u.toNat :: gs ∧ Named cs gs := by
  obtain ⟨a, gs, rfl, h3, ha, hg⟩ := h.cons
  cases a with
  | num n => exact ⟨UInt64.ofNat n, gs, by rw [UInt64.toNat_ofNat_of_lt' (show n < UInt64.size from ha)], hg⟩
  | _ => exact absurd h3 (by simp [Field.letter])

/-- It is an amount. -/
theorem Named.amount (h : Named (0x6d :: cs) fs) : ∃ (n : Nat) (gs : List Field), n < 256 ^ 32 ∧ fs = .amount n :: gs ∧ Named cs gs := by
  obtain ⟨a, gs, rfl, h3, ha, hg⟩ := h.cons
  cases a with
  | amount n => exact ⟨n, gs, ha, rfl, hg⟩
  | _ => exact absurd h3 (by simp [Field.letter])

/-- It is one of three. -/
theorem Named.third (h : Named (0x63 :: cs) fs) : ∃ (n : Nat) (gs : List Field), n < 3 ∧ fs = .third n :: gs ∧ Named cs gs := by
  obtain ⟨a, gs, rfl, h3, ha, hg⟩ := h.cons
  cases a with
  | third n => exact ⟨n, gs, ha, rfl, hg⟩
  | _ => exact absurd h3 (by simp [Field.letter])

/-- It is an amount of a deal. -/
theorem Named.small (h : Named (0x6c :: cs) fs) : ∃ (n : Nat) (gs : List Field), n < 256 ^ 32 ∧ fs = .small n :: gs ∧ Named cs gs := by
  obtain ⟨a, gs, rfl, h3, ha, hg⟩ := h.cons
  cases a with
  | small n => exact ⟨n, gs, ha, rfl, hg⟩
  | _ => exact absurd h3 (by simp [Field.letter])

/-- It is an effect's tag. -/
theorem Named.tag (h : Named (0x74 :: cs) fs) : ∃ (n : Nat) (gs : List Field), n < 2 ^ 64 ∧ fs = .tag n :: gs ∧ Named cs gs := by
  obtain ⟨a, gs, rfl, h3, ha, hg⟩ := h.cons
  cases a with
  | tag n => exact ⟨n, gs, ha, rfl, hg⟩
  | _ => exact absurd h3 (by simp [Field.letter])

/-- It is a hash. -/
theorem Named.hash (h : Named (0x68 :: cs) fs) :
    ∃ (b : ByteArray) (gs : List Field), b.size = 32 ∧ fs = .hash b.data.toList :: gs ∧ Named cs gs := by
  obtain ⟨a, gs, rfl, h3, ha, hg⟩ := h.cons
  cases a with
  | hash ys => exact ⟨⟨ys.toArray⟩, gs, ha, rfl, hg⟩
  | _ => exact absurd h3 (by simp [Field.letter])

/-- Any twenty bytes are an address. -/
theorem address_of (ys : List UInt8) (h : ys.length = 20) : ∃ a : EthAddress, a.toBytes.data.toList = ys := by
  let val (ys : List UInt8) : Nat := ys.foldl (fun acc b => acc * 256 + b.toNat) 0
  have step (zs : List UInt8) (b : UInt8) : val (zs ++ [b]) = val zs * 256 + b.toNat := List.foldl_concat ..
  have key : ∀ n (ys acc : List UInt8), ys.length = n →
      val ys < 256 ^ n ∧ EthAddress.toBytes.go n (val ys) acc = ys ++ acc := by
    intro n
    induction n with
    | zero => intro ys acc h; obtain rfl := List.length_eq_zero_iff.1 h; exact ⟨by decide, rfl⟩
    | succ n ih =>
      intro ys acc h
      obtain ⟨zs, b, rfl⟩ := (List.eq_nil_or_concat ys).resolve_left (by rintro rfl; cases h)
      rw [List.concat_eq_append] at *
      have hb := b.toNat_lt
      obtain ⟨h1, h2⟩ := ih zs (b :: acc) (by simpa using h)
      rw [step]
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      rw [EthAddress.toBytes.go, show (val zs * 256 + b.toNat) / 256 = val zs by omega,
        show ((val zs * 256 + b.toNat) % 256).toUInt8 = b by
          rw [show (val zs * 256 + b.toNat) % 256 = b.toNat by omega]; exact UInt8.ofNat_toNat, h2, List.append_assoc]
      rfl
  obtain ⟨h1, h2⟩ := key 20 ys [] h
  exact ⟨⟨val ys, Nat.lt_of_lt_of_eq h1 (by unfold ethAddressBound; norm_num)⟩, h2.trans (List.append_nil _)⟩

/-- It is an address. -/
theorem Named.address (h : Named (0x61 :: cs) fs) :
    ∃ (a : EthAddress) (gs : List Field), fs = .address a.toBytes.data.toList :: gs ∧ Named cs gs := by
  obtain ⟨a, gs, rfl, h3, ha, hg⟩ := h.cons
  cases a with
  | address ys => obtain ⟨a, rfl⟩ := address_of ys ha; exact ⟨a, gs, rfl, hg⟩
  | _ => exact absurd h3 (by simp [Field.letter])

/-- The letters of a voting rule. -/
def ruleLetters : List UInt8 := [0x75, 0x75, 0x75, 0x75, 0x75, 0x75]

/-- They are a voting rule. -/
theorem Named.rule (h : Named (ruleLetters ++ cs) fs) : ∃ (r : VoteRule) (gs : List Field), fs = ruleFields r ++ gs ∧ Named cs gs := by
  obtain ⟨a1, _, rfl, g1⟩ := h.num
  obtain ⟨a2, _, rfl, g2⟩ := g1.num
  obtain ⟨a3, _, rfl, g3⟩ := g2.num
  obtain ⟨a4, _, rfl, g4⟩ := g3.num
  obtain ⟨a5, _, rfl, g5⟩ := g4.num
  obtain ⟨a6, _, rfl, g6⟩ := g5.num
  exact ⟨⟨a1, a2, a3, a4, a5, a6⟩, _, rfl, g6⟩

/-- They are the terms of a deal. -/
theorem Named.terms (h : Named (termsText ++ cs) fs) : ∃ (t : Deals.DealTerms) (gs : List Field), t.text.size = 32 ∧
    t.amount < 256 ^ 32 ∧ t.fallback < 256 ^ 32 ∧ t.minPay < 256 ^ 32 ∧ fs = termsFields t ++ gs ∧ Named cs gs := by
  obtain ⟨b, _, hb, rfl, q0⟩ := h.hash
  obtain ⟨a1, _, rfl, q1⟩ := q0.num
  obtain ⟨a2, _, rfl, q2⟩ := q1.num
  obtain ⟨a3, _, rfl, q3⟩ := q2.num
  obtain ⟨a4, _, rfl, q4⟩ := q3.num
  obtain ⟨a5, _, rfl, q5⟩ := q4.num
  obtain ⟨v1, _, h1, rfl, q6⟩ := q5.small
  obtain ⟨v2, _, h2, rfl, q7⟩ := q6.small
  obtain ⟨a6, _, rfl, q8⟩ := q7.num
  obtain ⟨v3, _, h3, rfl, q9⟩ := q8.small
  exact ⟨⟨b, a1, a2, a3, a4, a5, v1, v2, a6, v3⟩, _, hb, h1, h2, h3, rfl, q9⟩

/-- Where the amounts of terms stand. -/
theorem terms_at (t : Deals.DealTerms) (ht : t.text.size = 32) (h1 : t.amount < 256 ^ 32) (h2 : t.fallback < 256 ^ 32) (h3 : t.minPay < 256 ^ 32)
    (ys : List UInt8) : Tagged (Encodable.encode t ++ ys) 86 6 32 t.amount ∧ Tagged (Encodable.encode t ++ ys) 119 6 32 t.fallback ∧
      Tagged (Encodable.encode t ++ ys) 161 6 32 t.minPay := by
  have hl : (Encodable.encode t.text).length = 41 := by
    show (cborHeadEncode _ _ ++ t.text.data.toList).length = _
    rw [List.length_append, cborHeadEncode_length]; show 9 + t.text.size = 41; rw [ht]
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h3, ?_⟩⟩ <;> has

/-- **Terms fit** when the ledger can hold them. -/
theorem terms_fit {t : Deals.DealTerms} (ht : t.text.size = 32) (h1 : t.amount < 256 ^ 32) (h2 : t.fallback < 256 ^ 32) (h3 : t.minPay < 256 ^ 32)
    (ys : List UInt8) : Fit (Encodable.encode t ++ ys) ↔ DealTerms.fieldsBounded t := by
  obtain ⟨a, b, c⟩ := terms_at t ht h1 h2 h3 ys
  refine ⟨fun h => ⟨ht, h _ (by simp) _ a, h _ (by simp) _ b, h _ (by simp) _ c⟩, fun ⟨_, h1, h2, h3⟩ o ho n hn => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  obtain rfl | rfl | rfl := ho
  exacts [hn.inj a ▸ h1, hn.inj b ▸ h2, hn.inj c ▸ h3]

/-- They are an effect. -/
theorem Named.effect {e : Nat} (he : e < 7) (h : Named (effectText e ++ cs) fs) (ht : Tagged (fs.flatMap Field.bytes) 0 0 8 e)
    (hf : e = 3 → Fit ((fs.flatMap Field.bytes).drop 9)) :
    ∃ (x : Effect) (gs : List Field), Effect.fieldsBounded x ∧ fs = effectFields x ++ gs ∧ Named cs gs := by
  have tag {n : Nat} {gs : List Field} (hn : n < 2 ^ 64) (ht : Tagged ((Field.tag n :: gs).flatMap Field.bytes) 0 0 8 e) : n = e :=
    Tagged.inj (k := 8) (t := 0) ⟨hn, has_start (b := gs.flatMap Field.bytes) List.flatMap_cons⟩ ht
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by omega
  · obtain ⟨n, _, hn, rfl, g7⟩ := h.tag
    obtain rfl := tag hn ht
    obtain ⟨b, _, hb, rfl, g8⟩ := g7.hash
    obtain ⟨a, _, rfl, g9⟩ := g8.address
    obtain ⟨r, _, rfl, g10⟩ := Named.rule (cs := ruleLetters ++ cs) g9
    obtain ⟨r', _, rfl, g11⟩ := g10.rule
    exact ⟨.charter b a r r', _, hb, by simp only [effectFields, List.cons_append, List.append_assoc], g11⟩
  · obtain ⟨n, _, hn, rfl, g12⟩ := h.tag
    obtain rfl := tag hn ht
    obtain ⟨a, _, rfl, g13⟩ := g12.num
    obtain ⟨b, _, rfl, g14⟩ := g13.num
    exact ⟨.officers a b, _, trivial, rfl, g14⟩
  · obtain ⟨n, _, hn, rfl, g15⟩ := h.tag
    obtain rfl := tag hn ht
    obtain ⟨a, _, rfl, g16⟩ := g15.num
    obtain ⟨b, _, rfl, g17⟩ := g16.num
    obtain ⟨v, _, hv, rfl, g18⟩ := g17.amount
    exact ⟨.payout a b v, _, hv, rfl, g18⟩
  · obtain ⟨n, _, hn, rfl, g19⟩ := h.tag
    obtain rfl := tag hn ht
    obtain ⟨t, gs, h1, h2, h3, h4, rfl, g20⟩ := Named.terms (cs := cs) g19
    refine ⟨.deal t, _, (terms_fit h1 h2 h3 h4 (gs.flatMap Field.bytes)).1 ?_, rfl, g20⟩
    have := hf rfl
    rwa [List.flatMap_cons, List.drop_left' (by rfl), List.flatMap_append, ← terms_bytes h1] at this
  · obtain ⟨n, _, hn, rfl, g1⟩ := h.tag
    obtain rfl := tag hn ht
    obtain ⟨a, _, rfl, g2⟩ := g1.num
    obtain ⟨v1, _, h1, rfl, g3⟩ := g2.amount
    obtain ⟨v2, _, h2, rfl, g4⟩ := g3.amount
    obtain ⟨v3, _, h3, rfl, g5⟩ := g4.amount
    obtain ⟨v4, _, h4, rfl, g6⟩ := g5.amount
    obtain ⟨b, _, rfl, g7⟩ := g6.num
    exact ⟨.agent a ⟨v1, v2, v3, v4, b⟩, _, ⟨h1, h2, h3, h4⟩, rfl, g7⟩
  · obtain ⟨n, _, hn, rfl, g8⟩ := h.tag
    obtain rfl := tag hn ht
    obtain ⟨a, _, rfl, g9⟩ := g8.num
    obtain ⟨r, _, rfl, g10⟩ := g9.num
    obtain ⟨x, _, rfl, g11⟩ := g10.num
    obtain ⟨v1, _, h1, rfl, g12⟩ := g11.amount
    obtain ⟨v2, _, h2, rfl, g13⟩ := g12.amount
    obtain ⟨b, _, rfl, g14⟩ := g13.num
    obtain ⟨l, _, rfl, g15⟩ := g14.num
    exact ⟨.allowance a ⟨r, x, v1, v2, b, l⟩, _, ⟨h1, h2⟩, rfl, g15⟩
  · obtain ⟨n, _, hn, rfl, g16⟩ := h.tag
    obtain rfl := tag hn ht
    obtain ⟨r, _, rfl, g17⟩ := g16.num
    obtain ⟨v, _, hv, rfl, g18⟩ := g17.amount
    obtain ⟨a, _, rfl, g19⟩ := g18.num
    obtain ⟨b, _, rfl, g20⟩ := g19.num
    exact ⟨.shares r v a b, _, hv, rfl, g20⟩

/-- A room's fields. -/
def recordFields (r : Room) : List Field :=
  .num r.registrar.toNat :: .num r.steward.toNat :: .hash r.charterHash.data.toList :: .address r.exitAddress.toBytes.data.toList ::
    .num r.members.toNat :: (ruleFields r.charterRule ++ ruleFields r.payoutRule)

/-- A proposal's fields after its effect. -/
def tallyFields (p : Proposal) : List Field :=
  ruleFields p.rule ++ [.num p.opened.toNat, .num p.electorate.toNat, .num p.approve.toNat, .num p.reject.toNat,
    .num p.abstain.toNat, .third p.outcome.ctorIdx]

/-- A room's encoding is its fields. -/
theorem record_bytes {r : Room} (h : r.charterHash.size = 32) : Encodable.encode r = (recordFields r).flatMap Field.bytes := by
  simp only [recordFields, List.flatMap_cons, List.flatMap_append, ← rule_bytes, ← address_bytes, ← hash_bytes h]; rfl

/-- So is a proposal's. -/
theorem proposal_fields {p : Proposal} (h : Effect.fieldsBounded p.effect) :
    Encodable.encode p = (effectFields p.effect ++ tallyFields p).flatMap Field.bytes := by
  simp only [tallyFields, List.flatMap_append, ← effect_bytes h, ← rule_bytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

/-- They are a room. -/
theorem Named.room (h : Named roomLetters fs) : ∃ r : Room, r.charterHash.size = 32 ∧ fs = recordFields r := by
  obtain ⟨u1, _, rfl, g19⟩ := h.num
  obtain ⟨u2, _, rfl, g20⟩ := g19.num
  obtain ⟨b, _, hb, rfl, g21⟩ := g20.hash
  obtain ⟨a, _, rfl, g22⟩ := g21.address
  obtain ⟨u3, _, rfl, g23⟩ := g22.num
  obtain ⟨r, _, rfl, g24⟩ := Named.rule (cs := ruleLetters) g23
  obtain ⟨r', _, rfl, g25⟩ := Named.rule (cs := []) g24
  obtain rfl := g25.nil
  exact ⟨⟨u1, u2, b, a, u3, r, r'⟩, hb, by rw [List.append_nil]; rfl⟩

/-- A room's fields are of their types. -/
theorem room_named {r : Room} (h : r.charterHash.size = 32) : Named roomLetters (recordFields r) := by
  refine ⟨rfl, fun f hf => ?_⟩
  simp only [recordFields, List.mem_cons, List.mem_append] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | hf | hf
  · exact UInt64.toNat_lt _
  · exact UInt64.toNat_lt _
  · exact (Array.length_toList ..).trans h
  · exact (Array.length_toList ..).trans (EthAddress.toBytes_size _)
  · exact UInt64.toNat_lt _
  · exact rule_ok _ _ hf
  · exact rule_ok _ _ hf

/-- They are a proposal. -/
theorem Named.proposal {e : Nat} (he : e < 7) (h : Named (effectText e ++ tallyLetters) fs) (ht : Tagged (fs.flatMap Field.bytes) 0 0 8 e)
    (hf : e = 3 → Fit ((fs.flatMap Field.bytes).drop 9)) : ∃ p : Proposal, Effect.fieldsBounded p.effect ∧ fs = effectFields p.effect ++ tallyFields p := by
  obtain ⟨x, _, hx, rfl, g28⟩ := Named.effect he h ht hf
  obtain ⟨r, _, rfl, g29⟩ := Named.rule (cs := [0x75, 0x75, 0x75, 0x75, 0x75, 0x63]) g28
  obtain ⟨u1, _, rfl, g30⟩ := g29.num
  obtain ⟨u2, _, rfl, g31⟩ := g30.num
  obtain ⟨u3, _, rfl, g32⟩ := g31.num
  obtain ⟨u4, _, rfl, g33⟩ := g32.num
  obtain ⟨u5, _, rfl, g34⟩ := g33.num
  obtain ⟨n, _, hn, rfl, g35⟩ := g34.third
  obtain rfl := g35.nil
  obtain ⟨o, rfl⟩ : ∃ o : Governance.Outcome, o.ctorIdx = n := by
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    exacts [⟨.pending, rfl⟩, ⟨.enacted, rfl⟩, ⟨.cancelled, rfl⟩]
  exact ⟨⟨x, r, u1, u2, u3, u4, u5, o⟩, hx, rfl⟩

/-- **A room's cell** holds nothing or a room. -/
theorem stored_room : Stored 15 xs ↔ ∃ o : Option Room, (∀ r, o = some r → r.charterHash.size = 32) ∧ xs = cellBytes o := by
  constructor
  · rintro (rfl | ⟨fs, h⟩)
    · exact ⟨none, by simp, rfl⟩
    · obtain ⟨h1, h2, rfl⟩ := fielded_iff.1 h
      obtain ⟨r, hr, rfl⟩ := Named.room ⟨h1, h2⟩
      exact ⟨some r, fun _ e => by cases e; exact hr, (record_bytes hr).symm⟩
  · rintro ⟨o, h, rfl⟩
    cases o with
    | none => exact .inl rfl
    | some r =>
      have h := h r rfl
      exact .inr ⟨recordFields r, fielded_iff.2 ⟨(room_named h).1, (room_named h).2, record_bytes h⟩⟩

/-- **A role's cell** holds nothing or a turn. -/
theorem stored_role : Stored 16 xs ↔ ∃ o : Option Turn, xs = cellBytes o := by
  constructor
  · rintro (rfl | ⟨fs, h⟩)
    · exact ⟨none, rfl⟩
    · obtain ⟨h1, h2, rfl⟩ := fielded_iff.1 h
      obtain ⟨u, _, rfl, g26⟩ := Named.num (cs := []) ⟨h1, h2⟩
      obtain rfl := g26.nil
      exact ⟨some u, List.append_nil _⟩
  · rintro ⟨o, rfl⟩
    cases o with
    | none => exact .inl rfl
    | some u =>
      exact .inr ⟨[.num u.toNat], fielded_iff.2 ⟨rfl, by simp only [List.mem_singleton, forall_eq]; exact UInt64.toNat_lt _,
        (List.append_nil _).symm⟩⟩

/-- **A vote's cell** holds nothing or a choice. -/
theorem stored_vote : Stored 18 xs ↔ ∃ o : Option Choice, xs = cellBytes o := by
  constructor
  · rintro (rfl | ⟨fs, h⟩)
    · exact ⟨none, rfl⟩
    · obtain ⟨h1, h2, rfl⟩ := fielded_iff.1 h
      obtain ⟨n, _, hn, rfl, g27⟩ := Named.third (cs := []) ⟨h1, h2⟩
      obtain rfl := g27.nil
      obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      · exact ⟨some .approve, List.append_nil _⟩
      · exact ⟨some .reject, List.append_nil _⟩
      · exact ⟨some .abstain, List.append_nil _⟩
  · rintro ⟨o, rfl⟩
    cases o with
    | none => exact .inl rfl
    | some u =>
      exact .inr ⟨[.third u.ctorIdx], fielded_iff.2 ⟨rfl, by simp only [List.mem_singleton, forall_eq]; cases u <;> (show _ < 3; decide),
        (List.append_nil _).symm⟩⟩

/-- **A proposal's cell** holds nothing or a proposal. -/
theorem stored_proposal : Stored 17 xs ↔
    ∃ o : Option Proposal, (∀ p, o = some p → Effect.fieldsBounded p.effect) ∧ xs = cellBytes o := by
  constructor
  · rintro (rfl | ⟨e, he, ht, ⟨fs, h⟩, hfit⟩)
    · exact ⟨none, by simp, rfl⟩
    · obtain ⟨h1, h2, rfl⟩ := fielded_iff.1 h
      obtain ⟨p, hp, rfl⟩ := Named.proposal he ⟨h1, h2⟩ ht hfit
      exact ⟨some p, fun _ e => by cases e; exact hp, (proposal_fields hp).symm⟩
  · rintro ⟨o, h, rfl⟩
    cases o with
    | none => exact .inl rfl
    | some p =>
      have h := h p rfl
      have hb : cellBytes (some p) = _ := proposal_fields h
      have fin (e : Nat) (he : e < 7) (rest : List Field) (h1 : effectFields p.effect = .tag e :: rest)
          (h2 : (effectFields p.effect).map Field.letter = effectText e) (h3 : e = 3 → Fit ((cellBytes (some p)).drop 9)) :
          Stored 17 (cellBytes (some p)) := by
        refine .inr ⟨e, he, ⟨by omega, ?_⟩, ⟨effectFields p.effect ++ tallyFields p, fielded_iff.2 ⟨?_, fun f hf => ?_, hb⟩⟩, h3⟩
        · rw [hb, h1, List.cons_append, List.flatMap_cons]; exact has_start rfl
        · rw [List.map_append, h2]; rfl
        · rcases List.mem_append.1 hf with hf | hf
          · exact effect_ok h _ hf
          · simp only [tallyFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with hf | rfl | rfl | rfl | rfl | rfl | rfl
            · exact rule_ok _ _ hf
            all_goals first | exact UInt64.toNat_lt _ | (show p.outcome.ctorIdx < 3; cases p.outcome <;> decide)
      cases he : p.effect with
      | charter => exact fin 0 (by decide) _ (by rw [he]; rfl) (by rw [he]; rfl) nofun
      | officers => exact fin 1 (by decide) _ (by rw [he]; rfl) (by rw [he]; rfl) nofun
      | payout => exact fin 2 (by decide) _ (by rw [he]; rfl) (by rw [he]; rfl) nofun
      | agent => exact fin 4 (by decide) _ (by rw [he]; rfl) (by rw [he]; rfl) nofun
      | allowance => exact fin 5 (by decide) _ (by rw [he]; rfl) (by rw [he]; rfl) nofun
      | shares => exact fin 6 (by decide) _ (by rw [he]; rfl) (by rw [he]; rfl) nofun
      | deal t =>
        rw [he] at h
        have hs : Swaps.sizeLimit < 256 ^ 32 := by decide
        refine fin 3 (by decide) _ (by rw [he]; rfl) (by rw [he]; rfl) fun _ => ?_
        rw [hb, he, List.flatMap_append, effectFields, List.flatMap_cons, List.append_assoc, List.drop_left' (by rfl), ← terms_bytes h.1]
        exact (terms_fit h.1 (h.2.1.trans hs) (h.2.2.1.trans hs) (h.2.2.2.trans hs) _).2 h

end Knomosis.StepLaws
