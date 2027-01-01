-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Rules
import Knomosis.StepVMRoot.Balances

/-!
Knomosis.StepLaws.RoomLaw: the law of a room action, on the four values that
its step opens (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

/-- What the cells of a room action hold. -/
structure RoomCells where
  /-- The room. -/
  room : Option Room
  /-- When the account in question joined. -/
  role : Option Turn
  /-- The proposal. -/
  proposal : Option Proposal
  /-- The signer's vote. -/
  vote : Option Choice
  /-- The jury pool of the deal that an enacted proposal opens. -/
  pool : Option Deals.JuryPool
  /-- That deal. -/
  deal : Option Deals.Deal
  /-- The values that a room's own law does not look at: those of the cells of the newer laws among them. -/
  rest : Nat → List UInt8

/-- A cell's value: empty where it holds nothing. -/
def cellBytes {α : Type} [Encodable α] : Option α → List UInt8
  | none => []
  | some a => Encodable.encode a

/-- The sixteen values of the contract; a room action opens the first four, and the cells of a deal and its pool, and of a
newer law. -/
def RoomCells.values (c : RoomCells) : Nat → List UInt8
  | 0 => cellBytes c.room
  | 1 => cellBytes c.role
  | 2 => cellBytes c.proposal
  | 3 => cellBytes c.vote
  | i + 4 => if i = 3 then cellBytes c.pool else if i = 6 then cellBytes c.deal else c.rest (i + 4)

/-- **A deal opened** with these terms, on its pool's cell and its own (`DealState.openDeal`). -/
def begunDeal (now : Turn) (p : Option Deals.JuryPool) (d : Option Deals.Deal) (t : Deals.DealTerms) : Option Deals.Deal := do
  let p ← p
  guard (t.valid ∧ now < t.last ∧ d = none ∧ t.resource = p.resource ∧ t.amount ≤ p.maxDeal)
  return ⟨t, now, p.places, false, none, none, 0, none, none⟩

/-- **The deal that a room opens**, if it pays (`nextDeals`). -/
def openedDeal (now : Turn) (room : RoomId) (p : Option Deals.JuryPool) (d : Option Deals.Deal) (terms : Deals.DealTerms) :
    Option Deals.Deal :=
  if terms.payer = treasuryOf room then begunDeal now p d terms else none

/-- What a room action does to the deal's cell, if it may; only an enacted deal changes it. -/
def roomDeal (now : Turn) (p : Option Deals.JuryPool) (d : Option Deals.Deal) : RoomAction → Option (Option Deals.Deal)
  | .enact room _ (.deal terms) => (openedDeal now room p d terms).map some
  | _ => some d

/-- **The law of a room action** (`RoomAction.apply`), on the cells that its step opens. -/
def roomLaw (now : Turn) (signer : ActorId) (c : RoomCells) : RoomAction → Option RoomCells
  | .openRoom room registrar steward charterHash exitAddress charterRule payoutRule => do
    guard (room < roomLimit ∧ c.room = none ∧ charterRule.valid ∧ payoutRule.valid)
    return { c with room := some { registrar, steward, charterHash, exitAddress, members := 0, charterRule, payoutRule } }
  | .setRole _ _ true => do
    let r ← c.room
    guard (signer = r.registrar ∧ c.role = none ∧ r.members.toNat + 1 < 2 ^ 64)
    return { c with room := some { r with members := r.members + 1 }, role := some now }
  | .setRole _ _ false => do
    let r ← c.room
    guard (signer = r.registrar ∧ c.role ≠ none)
    return { c with room := some { r with members := r.members - 1 }, role := none }
  | .propose _ _ effect => do
    let r ← c.room
    guard (c.role ≠ none ∧ c.proposal = none ∧ effect.valid r.members)
    return { c with proposal := some { effect, rule := r.ruleFor effect, opened := now, electorate := r.members,
                                       approve := 0, reject := 0, abstain := 0, outcome := .pending } }
  | .castVote _ _ choice => do
    let joined ← c.role
    let p ← c.proposal
    guard (joined < p.opened ∧ p.outcome = .pending ∧ now.toNat < p.closes ∧ c.vote = none ∧ p.count choice + 1 < 2 ^ 64)
    return { c with proposal := some (p.addVote choice), vote := some choice }
  | .cancelProposal _ _ => do
    let r ← c.room
    let p ← c.proposal
    guard (signer = r.steward ∧ p.outcome = .pending ∧ p.effect.cancellable)
    return { c with proposal := some { p with outcome := .cancelled } }
  | .enact _ _ effect => do
    let p ← c.proposal
    guard (p.effect = effect ∧ p.outcome = .pending ∧ p.passes ∧ p.enactable now)
    let c := { c with proposal := some { p with outcome := .enacted } }
    match effect with
    | .payout .. | .deal _ | .agent .. | .allowance .. | .shares .. => return c
    | .charter .. | .officers .. =>
      let r ← c.room
      return { c with room := some (r.enact effect) }

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}
  {f C : Nat} {P : Nat → Nat} {now : Turn} {signer : ActorId} {c : RoomCells} {a : RoomAction}

/-- The length of an empty value, and of one that is not. -/
theorem Table.length {i : Nat} {v : Nat → List UInt8} (t : Table m f C P v) (hi : i < 16) :
    m.wordAt (C + 32 * i) = (P i).toU256 ∧ m.wordAt (P i) = (v i).length.toU256 ∧ P i + 32 + (v i).length ≤ f ∧ 96 ≤ P i :=
  ⟨t.ptr i hi, (t.held i hi).str.1, (t.held i hi).high, (t.held i hi).low⟩

/-- It stays when memory is read. -/
theorem Table.extend {v : Nat → List UInt8} (t : Table m f C P v) {a n : Nat} : Table (m.extend a n) f C P v :=
  t.grown t.free.extend

/-- It is enough that memory still has the values. -/
theorem Table.enter {v : Nat → List UInt8} {k : Nat} {st : List U256} (t : Table m f C P v)
    (h : ∀ M, Table M f C P v → Enter prog ctx k ⟨st, M⟩ Q) : Enter prog ctx k ⟨st, m⟩ Q := h m t

/-- What the function of a law has to leave: `u` if it applies and 0 if not, and the values after it. -/
def LawfulAs (u : U256) (Q : Res → Prop) (s : List U256) (f C : Nat) (c : RoomCells) (o : Option RoomCells) : Prop :=
  ∀ m' f' P', Table m' f' C P' (o.getD c).values → f' ≤ f + 4096 → Q (.returned ⟨(if o.isSome = true then u else Nat.toU256 0) :: s, m'⟩)

/-- The same where nothing else can refuse the action. -/
abbrev Lawful : (Res → Prop) → List U256 → Nat → Nat → RoomCells → Option RoomCells → Prop := LawfulAs (Nat.toU256 1)

/-- A law that does not apply. -/
theorem LawfulAs.no {o : Option RoomCells} {u : U256} (h : LawfulAs u Q s f C c o) (ho : o = none) {f' : Nat} (t : Table m f' C P c.values)
    (hf : f' ≤ f + 4096) : Q (.returned ⟨Nat.toU256 0 :: s, m⟩) := by
  subst ho; exact h m f' P t hf

/-- A law that applies. -/
theorem LawfulAs.yes {o : Option RoomCells} {u : U256} (h : LawfulAs u Q s f C c o) {c' : RoomCells} (ho : o = some c') {f' : Nat}
    (t : Table m f' C P c'.values) (hf : f' ≤ f + 4096) : Q (.returned ⟨u :: s, m⟩) := by
  subst ho; exact h m f' P t hf

/-- A test for zero. -/
theorem zero_test {n : Nat} (hn : n < 2 ^ 256) : n.toU256.eqCheck 0 = StepVMRoot.yes (n = 0) := yes_eq (b := 0) hn (by omega)

/-- A hash's bytes. -/
theorem bytes_length (h : ByteArray) : (Encodable.encode h).length = 9 + h.size := by
  change (head h.size ++ h.data.toList).length = _
  rw [List.length_append]; rfl

/-- An address's bytes. -/
theorem address_length (e : LegalKernel.Bridge.EthAddress) : (Encodable.encode e).length = 29 := by
  change (Encodable.encode e.toBytes).length = _
  rw [bytes_length, LegalKernel.Bridge.EthAddress.toBytes_size]

/-- A room's record is not empty. -/
theorem room_empty {o : Option Room} : (cellBytes o).length = 0 ↔ o = none := by
  cases o with
  | none => simp [cellBytes]
  | some r =>
    have : (cellBytes (some r)).length = _ := List.length_append (as := num r.registrar.toNat)
    rw [num_length] at this
    simp only [reduceCtorEq, iff_false]; omega

/-- A role is a turn: it is not empty. -/
theorem role_empty {o : Option Turn} : (cellBytes o).length = 0 ↔ o = none := by
  cases o with
  | none => simp [cellBytes]
  | some n => simp only [cellBytes, reduceCtorEq, iff_false]; exact fun e => by have := e.symm.trans (num_length n.toNat); omega

/-- A vote is not empty. -/
theorem vote_empty {o : Option Choice} : (cellBytes o).length = 0 ↔ o = none := by
  cases o with
  | none => simp [cellBytes]
  | some n => simp only [cellBytes, reduceCtorEq, iff_false]; exact fun e => by have := e.symm.trans (num_length n.ctorIdx); omega

/-- A record that starts with its bytes. -/
theorem has_start {xs a b : List UInt8} (h : xs = a ++ b) : Has xs 0 a := by
  rw [Has, h, List.drop_zero, List.take_left]

/-- A room's record around the count of its members. -/
theorem room_split (r : Room) (hs : r.charterHash.size = 32) : ∃ A B : List UInt8, A.length = 88 ∧ B.length = 108 ∧
    Num A 0 r.registrar.toNat ∧ Num A 9 r.steward.toNat ∧
    ∀ n, cellBytes (some { r with members := n }) = A ++ (num n.toNat ++ B) := by
  refine ⟨Encodable.encode r.registrar ++ (Encodable.encode r.steward ++ (Encodable.encode r.charterHash ++ Encodable.encode r.exitAddress)),
    Encodable.encode r.charterRule ++ Encodable.encode r.payoutRule, ?_, ?_, ?_, ?_, fun n => ?_⟩
  · change (num _ ++ (num _ ++ (Encodable.encode r.charterHash ++ Encodable.encode r.exitAddress))).length = 88
    simp only [List.length_append, num_length, bytes_length, address_length, hs]
  · simp only [List.length_append, rule_length]
  · exact (num_of (has_start (List.append_nil _).symm)).1
  · exact (num_of (num_of (has_start (List.append_nil _).symm)).2).1
  · simp only [cellBytes, List.append_assoc]; rfl

/-- What follows a front part stands after it. -/
theorem has_after {a b : List UInt8} {o : Nat} (h : a.length = o) : Has (a ++ b) o b := by
  rw [Has, List.drop_left' h, List.take_length]

/-- A room's two rules. -/
theorem room_rules (r : Room) (hs : r.charterHash.size = 32) :
    RuleAt (cellBytes (some r)) 97 r.charterRule ∧ RuleAt (cellBytes (some r)) 151 r.payoutRule := by
  have h : cellBytes (some r) = (num r.registrar.toNat ++ (num r.steward.toNat ++ (Encodable.encode r.charterHash ++
      (Encodable.encode r.exitAddress ++ num r.members.toNat)))) ++ (Encodable.encode r.charterRule ++ (Encodable.encode r.payoutRule ++ [])) := by
    simp only [cellBytes, List.append_assoc, List.append_nil]; rfl
  have key : Has (cellBytes (some r)) 97 (Encodable.encode r.charterRule ++ (Encodable.encode r.payoutRule ++ [])) := by
    rw [h]
    exact has_after (by simp only [List.length_append, num_length, bytes_length, address_length, hs])
  obtain ⟨h1, h2⟩ := rule_of key
  exact ⟨h1, (rule_of h2).1⟩

/-- A number of the front part. -/
theorem num_front {A B : List UInt8} {o n : Nat} (h : Num A o n) : Num (A ++ B) o n := by
  refine ⟨h.1, ?_⟩
  have hl := h.2.length (by simp)
  have h2 := h.2
  unfold Has at h2 ⊢
  rw [List.length_cons, natToBytesLE_length] at hl h2 ⊢
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), h2]

/-- A number after a front part. -/
theorem num_after {A B : List UInt8} {o n : Nat} (hA : A.length = o) (hn : n < 2 ^ 64) : Num (A ++ (num n ++ B)) o n := by
  refine ⟨hn, ?_⟩
  unfold Has
  rw [List.drop_left' hA, ← num_eq, num_length, List.take_left' (num_length n)]

/-- A word less a literal, as the compiler writes it. -/
theorem sub_lit {n k : Nat} (h : k < n) (hn : n < 2 ^ 256) : n.toU256 + ~~~ Nat.toU256 k = (n - (k + 1)).toU256 := by
  refine eq_word ?_
  rw [U256.toNat_add, U256.toNat_complement, toNat_word hn, toNat_word (by omega), Nat.lowBits_eq]
  omega

/-- A word less a smaller one. -/
theorem word_sub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 256) : a.toU256 - b.toU256 = (a - b).toU256 := by
  refine eq_word ?_
  rw [U256.toNat_sub, toNat_word ha, toNat_word (by omega), Nat.lowBits_eq]; omega

/-- Reading what is not written. -/
theorem read_below {a b k : Nat} {zs : Bytes} (h : b + k ≤ a) : ((m.write a zs).read b k).1 = (m.read b k).1 := by
  rw [Memory.read_eq_map, Memory.read_eq_map]
  exact List.map_congr_left fun i hi => Memory.byteAt_write_of_lt (by have := List.mem_range.1 hi; omega)

/-- A word less a literal, as the compiler writes it. -/
theorem lit_sub' {n k : Nat} (h : k < n) (hn : n < 2 ^ 256) : ~~~ Nat.toU256 k + n.toU256 = (n - (k + 1)).toU256 := by
  rw [U256.add_comm, sub_lit h hn]

/-- **A number's record**, made in free memory. -/
theorem made_enter {f v : Nat} {ret : U256} (hf : Free m f) (hp : f + 128 < 2 ^ 64) (hv : v < 2 ^ 64)
    (hQ : ∀ M, Grown m M f (f + 64) → Held M (f + 64) f (num v) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 236 ⟨v.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨M, e, g, h⟩ := num_made hf (by omega) hv
  have r41 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 41) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  have hg : ¬ (Nat.toU256 v).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) ≠ 0 := by
    rw [ne_eq, not_not, gt_mask64, toNat_word (by omega)]; omega
  steps_mem [code 236, reverse_enter, hf.ptr, r41]
  rw [ite_eq_left (not_not.1 hg)]
  exact e ▸ hQ M g h

/-- The word that a number is written with, the other way round. -/
theorem putWord_comm (k : Nat) (w : U256) :
    ((Nat.toU256 1 <<< 192 - Nat.toU256 1).and w).or (reverse k.toU256) = putWord k w :=
  U256.toNat_inj _ _ (by rw [putWord, U256.toNat_or, U256.toNat_or, Nat.or_comm])

/-- **A number of a value changed in place**, as the compiler writes it. -/
theorem Table.count {f C i q n k : Nat} {w : U256} {P : Nat → Nat} {v : Nat → List UInt8} {a b : List UInt8} (h : Table m f C P v)
    (hi : i < 16) (hv : v i = a ++ (num n ++ b)) (hq : q = P i + a.length + 33) (hk : k < 2 ^ 64) (hw : w = putWord k (m.wordAt q)) :
    Table ((m.extend q 32).write q w.toBytes) f C P (upd v i (a ++ (num k ++ b))) := by
  refine (h.extend (a := q) (n := 32)).put hi hv ?_
  have h' := puts_write (m := m.extend q 32) (a := q) (v := k) hk
  rw [← hq, hw]
  rwa [wordAt_extend] at h'

/-- **A value emptied.** -/
theorem Table.clear {f C i : Nat} {P : Nat → Nat} {v : Nat → List UInt8} (h : Table m f C P v) (hi : i < 16) (hf : f + 32 < 2 ^ 64) :
    Table ((((m.extend 64 32).write 64 (f + 32).toU256.toBytes).write f (Nat.toU256 0).toBytes).write (C + 32 * i) f.toU256.toBytes)
      (f + 32) C (fun j => if j = i then f else P j) (upd v i []) := by
  have h0 := h.free.low
  refine h.make hi ?_ (fun i hi => absurd hi (Nat.not_lt_zero i)) (wordAt_same rfl) ?_ (Nat.le_refl _) hf
  · unwritten
  · simp (disch := omega) only [wordAt_other, wordAt_same]

/-- The test for the greatest number. -/
theorem top_test {v : Nat} (hv : v < 2 ^ 64) : v.toU256.eqCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = StepVMRoot.yes (v = 2 ^ 64 - 1) := by
  rw [show Nat.toU256 1 <<< 64 - Nat.toU256 1 = Nat.toU256 (2 ^ 64 - 1) by decide +kernel, yes_eq (by omega) (by omega)]

/-- **One more**, where a number has room for it. -/
theorem succ_enter {v : Nat} {ret : U256} (hv : v + 1 < 2 ^ 64) :
    Enter prog ctx 242 ⟨v.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(v + 1).toU256 :: s, m⟩) := by
  have hg : (Nat.toU256 (v + 1)).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]; omega
  steps [code 242, and_mask, and_mask', low64 (show v < 2 ^ 64 by omega), low64' (show v < 2 ^ 64 by omega), Nat.toU256_add_toU256, Nat.add_comm 1 v, hg, ite_true]

end Knomosis.StepLaws
