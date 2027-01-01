-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.RoomLaw

/-!
Knomosis.StepLaws.Tally: a proposal's record in memory (MV.1e). After the
effect it is twelve numbers: the rule, when it opened, the electorate, the
three counts and the outcome.
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

variable {m : Memory} {f C : Nat} {P : Nat → Nat} {v : Nat → List UInt8} {E xs : List UInt8} {l : List Nat}

/-- Numbers, one after another. -/
def nums (l : List Nat) : List UInt8 := l.flatMap num

/-- Nine bytes each. -/
theorem nums_length (l : List Nat) : (nums l).length = 9 * l.length := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [nums, List.flatMap_cons, List.length_append, num_length, ← nums, ih, List.length_cons]; omega

/-- One of them, between the others. -/
theorem nums_split {i : Nat} (hi : i < l.length) (k : Nat) :
    nums (l.set i k) = nums (l.take i) ++ (num k ++ nums (l.drop (i + 1))) := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left hi]
  simp only [nums, List.flatMap_append, List.flatMap_cons]

/-- One of them, after the front part. -/
theorem nums_at {i : Nat} (hi : i < l.length) (hn : l[i] < 2 ^ 64) : Num (E ++ nums l) (E.length + 9 * i) l[i] := by
  have h := nums_split hi l[i]
  rw [List.set_getElem_self] at h
  rw [h, ← List.append_assoc]
  exact num_after (by rw [List.length_append, nums_length, List.length_take]; omega) hn

/-- **One of them changed in place.** -/
theorem Table.tally {j i q k : Nat} {w : U256} (h : Table m f C P v) (hj : j < 16) (hv : v j = E ++ nums l) (hi : i < l.length)
    (hq : q = P j + E.length + 9 * i + 33) (hk : k < 2 ^ 64)
    (hw : w = putWord k (m.wordAt q)) :
    Table ((m.extend q 32).write q w.toBytes) f C P (upd v j (E ++ nums (l.set i k))) := by
  have h' := nums_split hi l[i]
  rw [List.set_getElem_self] at h'
  rw [nums_split hi, ← List.append_assoc]
  exact h.count hj (by rw [hv, h', List.append_assoc]) (by rw [List.length_append, nums_length, List.length_take]; omega) hk hw

/-- **One of them changed** by `_put`. -/
theorem Table.tallied {m' : Memory} {j i k : Nat} (h : Table m f C P v) (hj : j < 16) (hv : v j = E ++ nums l) (hi : i < l.length)
    (hp : Puts m m' (P j + (E.length + 9 * i) + 33) k) : Table m' f C P (upd v j (E ++ nums (l.set i k))) := by
  have h' := nums_split hi l[i]
  rw [List.set_getElem_self] at h'
  rw [nums_split hi, ← List.append_assoc]
  exact h.put hj (by rw [hv, h', List.append_assoc]) (by
    rwa [List.length_append, nums_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)])

/-- A proposal's twelve numbers. -/
def tally (p : Proposal) : List Nat :=
  [p.rule.quorumBps.toNat, p.rule.thresholdBps.toNat, p.rule.minApprovals.toNat, p.rule.window.toNat, p.rule.delay.toNat,
    p.rule.grace.toNat, p.opened.toNat, p.electorate.toNat, p.approve.toNat, p.reject.toNat, p.abstain.toNat, p.outcome.ctorIdx]

/-- An effect's tag. -/
def effectTag : Effect → Nat
  | .charter .. => 0
  | .officers .. => 1
  | .payout .. => 2
  | .deal .. => 3
  | .agent .. => 4
  | .allowance .. => 5
  | .shares .. => 6

/-- A proposal's record. -/
theorem proposal_bytes (p : Proposal) : cellBytes (some p) = Encodable.encode p.effect ++ nums (tally p) := by
  change Encodable.encode p.effect ++ ((num _ ++ (num _ ++ (num _ ++ (num _ ++ (num _ ++ num _))))) ++
    (num _ ++ (num _ ++ (num _ ++ (num _ ++ (num _ ++ num _)))))) = _
  simp only [nums, tally, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Twelve. -/
theorem tally_length (p : Proposal) : (tally p).length = 12 := rfl

/-- A record's length. -/
theorem proposal_length (p : Proposal) : (cellBytes (some p)).length = (Encodable.encode p.effect).length + 108 := by
  rw [proposal_bytes, List.length_append, nums_length, tally_length]

/-- There are three outcomes. -/
theorem outcome_lt (o : Governance.Outcome) : o.ctorIdx < 3 := by cases o <;> decide

/-- The first one is that the proposal is open. -/
theorem outcome_zero {o : Governance.Outcome} : o.ctorIdx = 0 ↔ o = .pending := by cases o <;> decide

/-- All fit. -/
theorem tally_lt (p : Proposal) : ∀ n ∈ tally p, n < 2 ^ 64 := by
  have ho := outcome_lt p.outcome
  simp only [tally, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, UInt64.toNat_lt, true_and]
  omega

/-- There are seven. -/
theorem effectTag_lt (e : Effect) : effectTag e < 7 := by cases e <;> simp [effectTag]

/-- A steward may cancel all but one of them. -/
theorem effectTag_one {e : Effect} : effectTag e = 1 ↔ ¬ e.cancellable := by cases e <;> simp [effectTag, Effect.cancellable]

/-- An effect starts with its tag. -/
theorem effect_tag (e : Effect) : Num (Encodable.encode e) 0 (effectTag e) := by
  cases e <;> exact ⟨by simp only [effectTag]; omega, (has_start (List.append_nil _).symm).left⟩

/-- The length of terms. -/
theorem terms_length {t : Deals.DealTerms} (h : t.text.size = 32) : (Encodable.encode t).length = 194 := by
  have amount (n : Nat) : (encodeAmount n).length = 33 := cborAmountHeadEncode_length n
  change (Encodable.encode t.text ++ (num t.resource.toNat ++ (num t.payer.toNat ++ (num t.agent.toNat ++
    (num t.payee.toNat ++ (num t.pool.toNat ++ (encodeAmount t.amount ++ (encodeAmount t.fallback ++
      (num t.last.toNat ++ encodeAmount t.minPay))))))))).length = 194
  simp only [List.length_append, num_length, amount, bytes_length, h]

/-- An effect takes a few bytes. -/
theorem effect_length {e : Effect} (h : Effect.fieldsBounded e) : 27 ≤ (Encodable.encode e).length ∧ (Encodable.encode e).length ≤ 203 := by
  cases e with
  | charter c x r r' =>
    have h : c.size = 32 := h
    have : (Encodable.encode (Effect.charter c x r r')).length = (num 0 ++ (Encodable.encode c ++ (Encodable.encode x ++ (Encodable.encode r ++ Encodable.encode r')))).length := rfl
    simp only [List.length_append, num_length, bytes_length, address_length, rule_length, h] at this
    omega
  | officers r s =>
    have : (Encodable.encode (Effect.officers r s)).length = (num 1 ++ (num r.toNat ++ num s.toNat)).length := rfl
    simp only [List.length_append, num_length] at this
    omega
  | payout r a n =>
    have : (Encodable.encode (Effect.payout r a n)).length = (num 2 ++ (num r.toNat ++ (num a.toNat ++ encodeAmount n))).length := rfl
    simp only [List.length_append, num_length] at this
    have h2 : (encodeAmount n).length = 33 := cborAmountHeadEncode_length n
    omega
  | deal t =>
    have : (Encodable.encode (Effect.deal t)).length = (num 3).length + (Encodable.encode t).length := List.length_append
    simp only [num_length, terms_length (show DealTerms.fieldsBounded t from h).1] at this
    omega
  | agent a l =>
    have : (Encodable.encode (Effect.agent a l)).length = (num 4 ++ (num a.toNat ++ (encodeAmount l.mostEth ++ (encodeAmount l.mostBold ++
      (encodeAmount l.keepEth ++ (encodeAmount l.keepBold ++ num l.interval.toNat)))))).length := rfl
    have amount (n : Nat) : (encodeAmount n).length = 33 := cborAmountHeadEncode_length n
    simp only [List.length_append, num_length, amount] at this
    omega
  | allowance n l =>
    have : (Encodable.encode (Effect.allowance n l)).length = (num 5 ++ (num n.toNat ++ (num l.resource.toNat ++ (num l.recipient.toNat ++
      (encodeAmount l.perPayment ++ (encodeAmount l.perPeriod ++ (num l.period.toNat ++ num l.last.toNat))))))).length := rfl
    have amount (n : Nat) : (encodeAmount n).length = 33 := cborAmountHeadEncode_length n
    simp only [List.length_append, num_length, amount] at this
    omega
  | shares r a n w =>
    have : (Encodable.encode (Effect.shares r a n w)).length = (num 6 ++ (num r.toNat ++ (encodeAmount a ++ (num n.toNat ++ num w.toNat)))).length := rfl
    have amount (n : Nat) : (encodeAmount n).length = 33 := cborAmountHeadEncode_length n
    simp only [List.length_append, num_length, amount] at this
    omega

/-- A proposal's record is not empty. -/
theorem proposal_empty {o : Option Proposal} : (cellBytes o).length = 0 ↔ o = none := by
  cases o with
  | none => simp [cellBytes]
  | some p =>
    rw [proposal_bytes, List.length_append, nums_length]
    simp only [reduceCtorEq, tally, List.length_cons]

/-- One of a proposal's numbers, where the contract reads it. -/
theorem tally_at (p : Proposal) (i : Nat) (hi : i < 12) :
    Num (cellBytes (some p)) ((Encodable.encode p.effect).length + 9 * i) ((tally p)[i]'(by rw [tally_length]; exact hi)) := by
  rw [proposal_bytes]
  exact nums_at _ (tally_lt p _ (List.getElem_mem _))

/-- A choice's place among a proposal's numbers. -/
theorem choice_lt (o : Choice) : o.ctorIdx < 3 := by cases o <;> decide

/-- What stands there. -/
theorem tally_count (p : Proposal) (o : Choice) (h : 8 + o.ctorIdx < (tally p).length) : (tally p)[8 + o.ctorIdx] = p.count o := by
  cases o <;> rfl

/-- One more vote is one more there. -/
theorem tally_vote {p : Proposal} {o : Choice} (h : p.count o + 1 < 2 ^ 64) :
    tally (p.addVote o) = (tally p).set (8 + o.ctorIdx) (p.count o + 1) := by
  have key (n : UInt64) (h : n.toNat + 1 < 2 ^ 64) : (n + 1).toNat = n.toNat + 1 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by change _ + 1 < _; omega)]; rfl
  cases o with
  | approve => simp only [tally, Proposal.addVote, key _ h]; rfl
  | reject => simp only [tally, Proposal.addVote, key _ h]; rfl
  | abstain => simp only [tally, Proposal.addVote, key _ h]; rfl

/-- The record after one more vote. -/
theorem vote_bytes {p : Proposal} {o : Choice} (h : p.count o + 1 < 2 ^ 64) :
    cellBytes (some (p.addVote o)) = Encodable.encode p.effect ++ nums ((tally p).set (8 + o.ctorIdx) (p.count o + 1)) := by
  rw [proposal_bytes, tally_vote h]
  cases o <;> rfl

end Knomosis.StepLaws
