-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.LawGate.Loop
import Knomosis.StepLaws.Law

/-!
Knomosis.LawGate.Stored: what the cells that the gate reads may hold, and the
words of their fields (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance LegalKernel.Agents LegalKernel.Authority
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code
open Knomosis.Opened hiding Holds mapM_some

/-- An agent's fields. -/
def agentFields (g : Agent) : List Field :=
  [.num g.account.toNat, .flag g.paused.toNat, .amount g.trades.mostEth, .amount g.trades.mostBold, .amount g.trades.keepEth,
    .amount g.trades.keepBold, .num g.trades.interval.toNat, .num g.traded.toNat]

/-- A budget's. -/
def allowanceFields (a : Allowance) : List Field :=
  [.num a.terms.resource.toNat, .num a.terms.recipient.toNat, .amount a.terms.perPayment, .amount a.terms.perPeriod, .num a.terms.period.toNat,
    .num a.terms.last.toNat, .num a.since.toNat, .num a.number.toNat, .amount a.spent]

/-- Those of a payment to all members. -/
def sharesFields (p : Shares) : List Field :=
  [.num p.number.toNat, .num p.resource.toNat, .amount p.each, .num p.opened.toNat, .num p.left.toNat, .num p.last.toNat]

/-- **The words of a record** that a law reads. -/
def recordWords : (k : RecordKey) → k.Value → List Field
  | .room _ => recordFields
  | .role _ _ => fun t : Turn => [.num t.toNat]
  | .proposal _ _ => fun p => tagless (effectFields p.effect ++ tallyFields p)
  | .vote _ _ _ => fun c : Choice => [.third c.ctorIdx]
  | .law (.agent _) => agentFields
  | .law (.allowance _ _) => allowanceFields
  | .law (.shares _) => sharesFields
  | .law (.lastShare _ _) => fun n : ProposalId => [.num n.toNat]
  | _ => fun _ => []

/-- A record's bytes, or none. -/
def recordBytes {k : RecordKey} (o : Option k.Value) : Bytes := o.elim [] k.codec.encode

/-- They are the cell's. -/
theorem record_value {k : RecordKey} (o : Option k.Value) : Records.bytes o = ⟨(recordBytes o).toArray⟩ := by
  cases o <;> rfl

/-- Nothing of a tag's letter goes away where there is none. -/
theorem tagless_self {fs : List Field} (h : 0x74 ∉ fs.map Field.letter) : tagless fs = fs :=
  List.filter_eq_self.2 fun f hf => decide_eq_true fun e => h (e ▸ List.mem_map_of_mem hf)

/-- A flag's byte. -/
theorem _root_.Knomosis.StepLaws.Named.flag {cs : Bytes} {fs : List Field} (h : Named (0x62 :: cs) fs) : ∃ (b : Bool) (gs : List Field), fs = .flag b.toNat :: gs ∧ Named cs gs := by
  obtain ⟨a, gs, rfl, h3, ha, hg⟩ := h.cons
  cases a with
  | flag n =>
    obtain rfl | rfl : n = 0 ∨ n = 1 := by have : n < 2 := ha; omega
    exacts [⟨false, gs, rfl, hg⟩, ⟨true, gs, rfl, hg⟩]
  | _ => exact absurd h3 (by simp [Field.letter])

/-- A cell of one shape: what its fields say is a record. -/
theorem said_of {k : RecordKey} {c : Bytes} {fields : k.Value → List Field} {xs : Bytes} {gs : List Field} (h17 : k.kind ≠ 17) (hc : cellText k.kind = c) (hw : recordWords k = fields)
    (ht : 0x74 ∉ c) (hne : c ≠ [])
    (to_ : ∀ fs, Named c fs → ∃ x, k.codec.Fits x ∧ fs = fields x) (names : ∀ x, k.codec.Fits x → Named c (fields x))
    (bytes : ∀ x, k.codec.Fits x → k.codec.encode x = (fields x).flatMap Field.bytes) :
    Said k.kind xs gs ↔ ∃ o : Option k.Value, (∀ x, o = some x → k.codec.Fits x) ∧ xs = recordBytes o ∧ gs = o.elim [] (recordWords k) := by
  subst hc hw
  unfold Said
  rw [ite_eq_right h17]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨-, fs, h, rfl⟩)
    · exact ⟨none, nofun, rfl, rfl⟩
    · obtain ⟨h1, h2, rfl⟩ := fielded_iff.1 h
      obtain ⟨x, hx, rfl⟩ := to_ fs ⟨h1, h2⟩
      exact ⟨some x, fun _ e => Option.some.inj e ▸ hx, (bytes x hx).symm, tagless_self (h1 ▸ ht)⟩
  · rintro ⟨_ | x, hx, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · have hx := hx x rfl
      obtain ⟨h1, h2⟩ := names x hx
      refine .inr ⟨fun e => ?_, _, fielded_iff.2 ⟨h1, h2, bytes x hx⟩, (tagless_self (h1 ▸ ht)).symm⟩
      have e : k.codec.encode x = [] := e
      rw [bytes x hx] at e
      cases hf : recordWords k x with
      | nil => rw [hf] at h1; exact hne h1.symm
      | cons a as => rw [hf] at e; exact absurd (List.append_eq_nil_iff.1 e).1 (bytes_ne a)

/-- An agent's encoding. -/
theorem agent_bytes {r : RoomId} (g : Agent) : recordBytes (k := .law (.agent r)) (some g) = (agentFields g).flatMap Field.bytes := by
  simp only [agentFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  cases g with | mk a b t d => cases b <;> rfl

/-- A budget's. -/
theorem allowance_bytes {r : RoomId} {n : ProposalId} (g : Allowance) : recordBytes (k := .law (.allowance r n)) (some g) = (allowanceFields g).flatMap Field.bytes := by
  simp only [allowanceFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

/-- That of a payment to all members. -/
theorem shares_bytes {r : RoomId} (g : Shares) : recordBytes (k := .law (.shares r)) (some g) = (sharesFields g).flatMap Field.bytes := by
  simp only [sharesFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

/-- **What a cell that a law reads may hold**, and its words. -/
theorem said_iff {k : RecordKey} (hk : k.kind ∈ cellKinds) {xs : Bytes} {gs : List Field} :
    Said k.kind xs gs ↔ ∃ o : Option k.Value, (∀ x, o = some x → k.codec.Fits x) ∧ xs = recordBytes o ∧ gs = o.elim [] (recordWords k) := by
  have num (u : UInt64) : (Field.num u.toNat).Ok := u.toNat_lt
  have flag (b : Bool) : (Field.flag b.toNat).Ok := by cases b <;> (show _ < 2; decide)
  cases k with
  | law k =>
    cases k with
    | agent r =>
      refine said_of (c := [0x75, 0x62, 0x6d, 0x6d, 0x6d, 0x6d, 0x75, 0x75]) (show _ ≠ 17 by simp [RecordKey.kind, LawKey.kind]) rfl rfl (by decide) (by decide) (fun fs h => ?_) (fun g h => ⟨rfl, ?_⟩) (fun g _ => ?_)
      · obtain ⟨a, _, rfl, k1⟩ := h.num
        obtain ⟨b, _, rfl, k2⟩ := k1.flag
        obtain ⟨v1, _, h1, rfl, k3⟩ := k2.amount
        obtain ⟨v2, _, h2, rfl, k4⟩ := k3.amount
        obtain ⟨v3, _, h3, rfl, k5⟩ := k4.amount
        obtain ⟨v4, _, h4, rfl, k6⟩ := k5.amount
        obtain ⟨c, _, rfl, k7⟩ := k6.num
        obtain ⟨d, _, rfl, k8⟩ := k7.num
        obtain rfl := k8.nil
        exact ⟨⟨a, b, ⟨v1, v2, v3, v4, c⟩, d⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
      · obtain ⟨h1, h2, h3, h4⟩ : TradeLimits.fieldsBounded g.trades := h
        simp only [recordWords, agentFields, List.forall_mem_cons]
        exact ⟨num _, flag _, h1, h2, h3, h4, num _, num _, nofun⟩
      · exact agent_bytes (r := r) g
    | allowance r n =>
      refine said_of (c := [0x75, 0x75, 0x6d, 0x6d, 0x75, 0x75, 0x75, 0x75, 0x6d]) (show _ ≠ 17 by simp [RecordKey.kind, LawKey.kind]) rfl rfl (by decide) (by decide) (fun fs h => ?_) (fun g h => ⟨rfl, ?_⟩) (fun g _ => ?_)
      · obtain ⟨a, _, rfl, k9⟩ := h.num
        obtain ⟨b, _, rfl, k10⟩ := k9.num
        obtain ⟨v1, _, h1, rfl, k11⟩ := k10.amount
        obtain ⟨v2, _, h2, rfl, k12⟩ := k11.amount
        obtain ⟨c, _, rfl, k13⟩ := k12.num
        obtain ⟨d, _, rfl, k14⟩ := k13.num
        obtain ⟨e, _, rfl, k15⟩ := k14.num
        obtain ⟨f, _, rfl, k16⟩ := k15.num
        obtain ⟨v3, _, h3, rfl, k17⟩ := k16.amount
        obtain rfl := k17.nil
        exact ⟨⟨⟨a, b, v1, v2, c, d⟩, e, f, v3⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      · obtain ⟨⟨h1, h2⟩, h3⟩ : AllowanceTerms.fieldsBounded g.terms ∧ g.spent < 256 ^ 32 := h
        simp only [recordWords, allowanceFields, List.forall_mem_cons]
        exact ⟨num _, num _, h1, h2, num _, num _, num _, num _, h3, nofun⟩
      · exact allowance_bytes (r := r) (n := n) g
    | shares r =>
      refine said_of (c := [0x75, 0x75, 0x6d, 0x75, 0x75, 0x75]) (show _ ≠ 17 by simp [RecordKey.kind, LawKey.kind]) rfl rfl (by decide) (by decide) (fun fs h => ?_) (fun g h => ⟨rfl, ?_⟩) (fun g _ => ?_)
      · obtain ⟨a, _, rfl, k18⟩ := h.num
        obtain ⟨b, _, rfl, k19⟩ := k18.num
        obtain ⟨v1, _, h1, rfl, k20⟩ := k19.amount
        obtain ⟨c, _, rfl, k21⟩ := k20.num
        obtain ⟨d, _, rfl, k22⟩ := k21.num
        obtain ⟨e, _, rfl, k23⟩ := k22.num
        obtain rfl := k23.nil
        exact ⟨⟨a, b, v1, c, d, e⟩, h1, rfl⟩
      · replace h : g.each < 256 ^ 32 := h
        simp only [recordWords, sharesFields, List.forall_mem_cons]
        exact ⟨num _, num _, h, num _, num _, num _, nofun⟩
      · exact shares_bytes (r := r) g
    | lastShare r n =>
      refine said_of (c := [0x75]) (show _ ≠ 17 by simp [RecordKey.kind, LawKey.kind]) rfl rfl (by decide) (by decide) (fun fs h => ?_) (fun g h => ⟨rfl, ?_⟩) (fun g _ => ?_)
      · obtain ⟨a, _, rfl, k24⟩ := h.num
        obtain rfl := k24.nil
        exact ⟨a, trivial, rfl⟩
      · simp only [recordWords, List.forall_mem_cons]
        exact ⟨num _, nofun⟩
      · exact (List.append_nil _).symm
  | room r =>
    exact said_of (c := roomLetters) (show _ ≠ 17 by simp [RecordKey.kind]) rfl rfl (by decide) (by decide) (fun fs h => Named.room h) (fun _ h => room_named h)
      fun _ h => record_bytes h
  | role r a =>
    refine said_of (c := [0x75]) (show _ ≠ 17 by simp [RecordKey.kind]) rfl rfl (by decide) (by decide) (fun fs h => ?_) (fun g h => ⟨rfl, ?_⟩) (fun g _ => ?_)
    · obtain ⟨a, _, rfl, k1⟩ := h.num
      obtain rfl := k1.nil
      exact ⟨a, trivial, rfl⟩
    · simp only [recordWords, List.forall_mem_cons]
      exact ⟨num _, nofun⟩
    · exact (List.append_nil _).symm
  | vote r k a =>
    refine said_of (c := [0x63]) (show _ ≠ 17 by simp [RecordKey.kind]) rfl rfl (by decide) (by decide) (fun fs h => ?_) (fun g h => ⟨rfl, ?_⟩) (fun g _ => ?_)
    · obtain ⟨n, _, hn, rfl, k1⟩ := h.third
      obtain rfl := k1.nil
      obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      exacts [⟨.approve, trivial, rfl⟩, ⟨.reject, trivial, rfl⟩, ⟨.abstain, trivial, rfl⟩]
    · simp only [recordWords, List.forall_mem_cons]
      exact ⟨by cases g <;> (show _ < 3; decide), nofun⟩
    · show _ = [Field.third g.ctorIdx].flatMap Field.bytes
      cases g <;> exact (List.append_nil _).symm
  | proposal r n =>
    have back {e : Nat} {fs : List Field} (he : e < 7) (ht : Tagged xs 0 0 8 e) (hf : e = 3 → Fit (xs.drop 9)) (h : Fielded xs 0 (effectText e ++ tallyLetters) fs) :
        ∃ p : Proposal, Effect.fieldsBounded p.effect ∧ xs = Encodable.encode p ∧ fs = effectFields p.effect ++ tallyFields p := by
      obtain ⟨h1, h2, rfl⟩ := fielded_iff.1 h
      obtain ⟨p, hp, rfl⟩ := Named.proposal he ⟨h1, h2⟩ ht hf
      exact ⟨p, hp, (proposal_fields hp).symm, rfl⟩
    unfold Said
    rw [ite_eq_left (show (RecordKey.proposal r n).kind = 17 from rfl)]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨-, e, he, ht, hf, fs, h, rfl⟩)
      · exact ⟨none, nofun, rfl, rfl⟩
      · obtain ⟨p, hp, e1, rfl⟩ := back he ht hf h
        exact ⟨some p, fun _ e => Option.some.inj e ▸ hp, e1, rfl⟩
    · rintro ⟨_ | p, hp, hx, rfl⟩
      · exact .inl ⟨hx, rfl⟩
      · have hp : Effect.fieldsBounded p.effect := hp p rfl
        have hx : xs = Encodable.encode p := hx
        have hne := coded_proposal.ne p
        rcases stored_proposal.2 ⟨some p, fun _ e => Option.some.inj e ▸ hp, hx⟩ with e | ⟨e, he, ht, ⟨fs, h⟩, hf⟩
        · exact absurd (hx.symm.trans e) hne
        · obtain ⟨p', hp', e1, rfl⟩ := back he ht hf h
          obtain rfl : p' = p := coded_proposal.inj hp' hp (e1.symm.trans hx)
          exact .inr ⟨hx ▸ hne, e, he, ht, hf, _, h, rfl⟩
  | _ => exact absurd hk (by simp [RecordKey.kind, cellKinds])

/-- **One value, one record.** -/
theorem record_inj {k : RecordKey} {o o' : Option k.Value} (h : ∀ x, o = some x → k.codec.Fits x) (h' : ∀ x, o' = some x → k.codec.Fits x)
    (e : recordBytes o = recordBytes o') : o = o' := by
  match o, o' with
  | none, none => rfl
  | none, some x => exact absurd e.symm (k.codec_ne_nil x)
  | some x, none => exact absurd e (k.codec_ne_nil x)
  | some x, some y => exact congrArg some (k.codec.injective (h x rfl) (h' y rfl) e)

/-- Its words, then. -/
theorem said_record {k : RecordKey} (hk : k.kind ∈ cellKinds) {o : Option k.Value} (ho : ∀ x, o = some x → k.codec.Fits x) {gs : List Field}
    (h : Said k.kind (recordBytes o) gs) : gs = o.elim [] (recordWords k) := by
  obtain ⟨o', ho', e, rfl⟩ := (said_iff hk).1 h
  rw [record_inj ho ho' e]

end Knomosis.LawGate
