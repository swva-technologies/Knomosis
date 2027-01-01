/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.Nonce

/-!
# LegalKernel.Authority.Records — the records of all laws, by their keys

Genesis Plan §8.11 to §8.14.  Rooms, swap rounds and deals have a state of
their own each; newer laws share one map.  A `RecordKey` names any record of
them, and reads, writes and lists them alike.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Authority

open LegalKernel.Deals (PoolId DealId)
open LegalKernel.Governance (RoomId ProposalId)
open LegalKernel.Swaps (RoundId)

/-- The states of the families of laws that keep records. -/
structure Records where
  /-- Rooms, members, proposals and votes. -/
  governance : Governance.GovernanceState
  /-- The swap pool, its rounds and their orders. -/
  swaps : Swaps.SwapState
  /-- Jury pools, deals and ballots. -/
  deals : Deals.DealState
  /-- Everything else. -/
  laws : LawRecords

/-- The records of a state. -/
def ExtendedState.records (es : ExtendedState) : Records :=
  { governance := es.governance, swaps := es.swaps, deals := es.deals, laws := es.laws }

/-- The state with other records. -/
def ExtendedState.withRecords (es : ExtendedState) (s : Records) : ExtendedState :=
  { es with governance := s.governance, swaps := s.swaps, deals := s.deals, laws := s.laws }

/-! ## Keys -/

/-- Where a record lies. -/
inductive RecordKey
  /-- A room.  Cell kind 15. -/
  | room (room : RoomId)
  /-- The turn an account became a member of a room.  Cell kind 16. -/
  | role (room : RoomId) (actor : ActorId)
  /-- A proposal.  Cell kind 17. -/
  | proposal (room : RoomId) (number : ProposalId)
  /-- How an account voted on a proposal.  Cell kind 18. -/
  | vote (room : RoomId) (number : ProposalId) (voter : ActorId)
  /-- The swap pool.  Cell kind 19. -/
  | swapPool
  /-- A swap round with unpaid orders.  Cell kind 20. -/
  | swapRound (number : RoundId)
  /-- What an account paid into a round of one resource.  Cell kind 21. -/
  | swapOrder (number : RoundId) (fromResource : ResourceId) (actor : ActorId)
  /-- A jury pool.  Cell kind 22. -/
  | juryPool (pool : PoolId)
  /-- A place in a jury pool.  Cell kind 23. -/
  | juryPlace (pool : PoolId) (place : UInt64)
  /-- How many deals an account has opened.  Cell kind 24. -/
  | dealCount (payer : ActorId)
  /-- An open deal.  Cell kind 25. -/
  | deal (id : DealId)
  /-- How a juror voted in a deal.  Cell kind 26. -/
  | ballot (id : DealId) (juror : ActorId)
  /-- A record of one of the newer laws.  Cell kinds from 27 on. -/
  | law (key : LawKey)
  deriving Repr, DecidableEq

namespace RecordKey

/-- The cell kind of a key. -/
def kind : RecordKey → Nat
  | .room _          => 15
  | .role _ _        => 16
  | .proposal _ _    => 17
  | .vote _ _ _      => 18
  | .swapPool        => 19
  | .swapRound _     => 20
  | .swapOrder _ _ _ => 21
  | .juryPool _    => 22
  | .juryPlace _ _ => 23
  | .dealCount _   => 24
  | .deal _        => 25
  | .ballot _ _    => 26
  | .law k         => k.kind

/-- A key as the one or two words of its cell.  Two 8-byte numbers may share
    a word. -/
def parts : RecordKey → Nat × Nat
  | .room r          => (r.toNat, 0)
  | .role r a        => (r.toNat, a.toNat)
  | .proposal r n    => (r.toNat * 2 ^ 64 + n.toNat, 0)
  | .vote r n a      => (r.toNat * 2 ^ 64 + n.toNat, a.toNat)
  | .swapPool        => (0, 0)
  | .swapRound n     => (n.toNat, 0)
  | .swapOrder n r a => (n.toNat * 2 ^ 64 + r.toNat, a.toNat)
  | .juryPool p    => (p.toNat, 0)
  | .juryPlace p i => (p.toNat * 2 ^ 64 + i.toNat, 0)
  | .dealCount a   => (a.toNat, 0)
  | .deal d        => (d.1.toNat * 2 ^ 64 + d.2.toNat, 0)
  | .ballot d a    => (d.1.toNat * 2 ^ 64 + d.2.toNat, a.toNat)
  | .law k         => k.parts

/-- What lies at a key. -/
abbrev Value : RecordKey → Type
  | .room _          => Governance.Room
  | .role _ _        => Governance.Turn
  | .proposal _ _    => Governance.Proposal
  | .vote _ _ _      => Governance.Choice
  | .swapPool        => Swaps.Pool
  | .swapRound _     => Swaps.RoundRecord
  | .swapOrder _ _ _ => Swaps.Order
  | .juryPool _    => Deals.JuryPool
  | .juryPlace _ _ => Deals.Place
  | .dealCount _   => UInt64
  | .deal _        => Deals.Deal
  | .ballot _ _    => Deals.Side
  | .law k         => k.Value

/-- The kinds of record follow those of the other cells. -/
theorem kind_range (k : RecordKey) : 15 ≤ k.kind ∧ k.kind < 256 := by
  cases k
  case law k => have := k.kind_range; exact ⟨Nat.le_trans (by decide) this.1, this.2⟩
  all_goals simp [kind]

/-- A key's words hold it. -/
theorem parts_lt (k : RecordKey) : k.parts.1 < 256 ^ 32 ∧ k.parts.2 < 256 ^ 32 := by
  cases k <;> simp only [parts]
  case law k => exact k.parts_lt
  case room r => have := r.toNat_lt; omega
  case role r a => have := r.toNat_lt; have := a.toNat_lt; omega
  case proposal r n => have := r.toNat_lt; have := n.toNat_lt; omega
  case vote r n a => have := r.toNat_lt; have := n.toNat_lt; have := a.toNat_lt; omega
  case swapPool => decide
  case swapRound n => have := n.toNat_lt; omega
  case swapOrder n r a => have := n.toNat_lt; have := r.toNat_lt; have := a.toNat_lt; omega
  case juryPool p => have := p.toNat_lt; omega
  case juryPlace p i => have := p.toNat_lt; have := i.toNat_lt; omega
  case dealCount a => have := a.toNat_lt; omega
  case deal d => have := d.1.toNat_lt; have := d.2.toNat_lt; omega
  case ballot d a => have := d.1.toNat_lt; have := d.2.toNat_lt; have := a.toNat_lt; omega

/-- The kind and the words name the key. -/
theorem ext {k k' : RecordKey} (h : k.kind = k'.kind) (h' : k.parts = k'.parts) : k = k' := by
  cases k <;> cases k'
  case law.law => exact congrArg _ (LawKey.ext h h')
  case law.room k _ | law.role k _ _ | law.proposal k _ _ | law.vote k _ _ _ | law.swapPool k |
      law.swapRound k _ | law.swapOrder k _ _ _ | law.juryPool k _ | law.juryPlace k _ _ |
      law.dealCount k _ | law.deal k _ | law.ballot k _ _ =>
    have := k.kind_range; simp only [kind] at h; omega
  case room.law k | role.law k | proposal.law k | vote.law k | swapPool.law k | swapRound.law k |
      swapOrder.law k | juryPool.law k | juryPlace.law k | dealCount.law k | deal.law k | ballot.law k =>
    have := k.kind_range; simp only [kind] at h; omega
  all_goals simp_all [kind, parts, Prod.ext_iff, UInt64.toNat_inj, halves_inj]

end RecordKey

/-! ## The records of a state -/

namespace Records

/-- The record at a key. -/
def get (s : Records) : (k : RecordKey) → Option k.Value
  | .room r          => s.governance.rooms[r]?
  | .role r a        => s.governance.roles[(r, a)]?
  | .proposal r n    => s.governance.proposals[(r, n)]?
  | .vote r n a      => s.governance.votes[((r, n), a)]?
  | .swapPool        => s.swaps.pool
  | .swapRound n     => s.swaps.rounds[n]?
  | .swapOrder n r a => s.swaps.orders[((n, r), a)]?
  | .juryPool p    => s.deals.pools[p]?
  | .juryPlace p i => s.deals.places[(p, i)]?
  | .dealCount a   => s.deals.counts[a]?
  | .deal d        => s.deals.deals[d]?
  | .ballot d a    => s.deals.ballots[(d, a)]?
  | .law k         => s.laws.get? k

/-- Put an entry into a map, or take it out. -/
def put {κ α : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ α cmp) (k : κ) :
    Option α → Std.TreeMap κ α cmp
  | some v => m.insert k v
  | none   => m.erase k

/-- The records with another one, or none, at a key. -/
def set (s : Records) : (k : RecordKey) → Option k.Value → Records
  | .room r, v          => { s with governance.rooms := put s.governance.rooms r v }
  | .role r a, v        => { s with governance.roles := put s.governance.roles (r, a) v }
  | .proposal r n, v    => { s with governance.proposals := put s.governance.proposals (r, n) v }
  | .vote r n a, v      => { s with governance.votes := put s.governance.votes ((r, n), a) v }
  | .swapPool, v        => { s with swaps.pool := v }
  | .swapRound n, v     => { s with swaps.rounds := put s.swaps.rounds n v }
  | .swapOrder n r a, v => { s with swaps.orders := put s.swaps.orders ((n, r), a) v }
  | .juryPool p, v    => { s with deals.pools := put s.deals.pools p v }
  | .juryPlace p i, v => { s with deals.places := put s.deals.places (p, i) v }
  | .dealCount a, v   => { s with deals.counts := put s.deals.counts a v }
  | .deal d, v        => { s with deals.deals := put s.deals.deals d v }
  | .ballot d a, v    => { s with deals.ballots := put s.deals.ballots (d, a) v }
  | .law k, v         => { s with laws := s.laws.put k v }

/-- The keys at which a record lies. -/
def keys (s : Records) : List RecordKey :=
  s.governance.rooms.toList.map (.room ·.1) ++
  s.governance.roles.toList.map (fun e => .role e.1.1 e.1.2) ++
  s.governance.proposals.toList.map (fun e => .proposal e.1.1 e.1.2) ++
  s.governance.votes.toList.map (fun e => .vote e.1.1.1 e.1.1.2 e.1.2) ++
  s.swaps.pool.toList.map (fun _ => .swapPool) ++
  s.swaps.rounds.toList.map (.swapRound ·.1) ++
  s.swaps.orders.toList.map (fun e => .swapOrder e.1.1.1 e.1.1.2 e.1.2) ++
  s.deals.pools.toList.map (.juryPool ·.1) ++
  s.deals.places.toList.map (fun e => .juryPlace e.1.1 e.1.2) ++
  s.deals.counts.toList.map (.dealCount ·.1) ++
  s.deals.deals.toList.map (.deal ·.1) ++
  s.deals.ballots.toList.map (fun e => .ballot e.1.1 e.1.2) ++
  s.laws.keys.map .law

section
variable {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
  (m : Std.TreeMap κ α cmp)

/-- An entry reads back. -/
theorem put_self (k : κ) (v : Option α) : (put m k v)[k]? = v := by
  cases v <;> simp [put]

/-- And leaves the others alone. -/
theorem insert_ne {k k' : κ} (v : α) (h : k' ≠ k) : (m.insert k v)[k']? = m[k']? := by
  rw [Std.TreeMap.getElem?_insert, ite_eq_right fun he => h (Std.LawfulEqCmp.eq_of_compare he).symm]

/-- So does one that goes. -/
theorem erase_ne {k k' : κ} (h : k' ≠ k) : (m.erase k)[k']? = m[k']? := by
  rw [Std.TreeMap.getElem?_erase, ite_eq_right fun he => h (Std.LawfulEqCmp.eq_of_compare he).symm]

/-- So `put` leaves them alone. -/
theorem put_ne {k k' : κ} (v : Option α) (h : k' ≠ k) : (put m k v)[k']? = m[k']? :=
  match v with
  | some v => insert_ne m v h
  | none   => erase_ne m h

end

/-- **What was written is there.** -/
theorem get_set_self (s : Records) (k : RecordKey) (v : Option k.Value) :
    (s.set k v).get k = v := by
  cases k <;> first | rfl | exact put_self _ _ v | exact LawRecords.put_self _ _ v

/-- **And nothing else has moved.** -/
theorem get_set_ne (s : Records) {k k' : RecordKey} (v : Option k.Value) (h : k' ≠ k) :
    (s.set k v).get k' = s.get k' := by
  cases k <;> cases k' <;> first | rfl | exact absurd rfl h |
    exact put_ne _ v (by simpa [Prod.ext_iff] using h) | exact LawRecords.put_ne _ _ (by simpa using h)

/-- **The list has every key at which a record lies.** -/
theorem mem_keys (s : Records) {k : RecordKey} {v : k.Value} (h : s.get k = some v) :
    k ∈ s.keys := by
  have entry {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      {m : Std.TreeMap κ α cmp} {k : κ} {v : α} (f : κ → RecordKey) (h : m[k]? = some v) :
      f k ∈ m.toList.map (f ·.1) :=
    List.mem_map.mpr ⟨(k, v), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h, rfl⟩
  simp only [keys, List.mem_append]
  cases k
  case room => have := entry .room h; simp_all
  case role => have := entry (fun k => .role k.1 k.2) h; simp_all
  case proposal => have := entry (fun k => .proposal k.1 k.2) h; simp_all
  case vote => have := entry (fun k => .vote k.1.1 k.1.2 k.2) h; simp_all
  case swapPool => have h : s.swaps.pool = some v := h; simp [h]
  case swapRound => have := entry .swapRound h; simp_all
  case swapOrder => have := entry (fun k => .swapOrder k.1.1 k.1.2 k.2) h; simp_all
  case juryPool => have := entry .juryPool h; simp_all
  case juryPlace => have := entry (fun k => .juryPlace k.1 k.2) h; simp_all
  case dealCount => have := entry .dealCount h; simp_all
  case deal => have := entry .deal h; simp_all
  case ballot => have := entry (fun k => .ballot k.1 k.2) h; simp_all
  case law k =>
    have h : s.laws.get? k = some v := h
    have : k ∈ s.laws := by rw [Std.DTreeMap.mem_iff_isSome_get?, h]; rfl
    simp_all

/-- **And no key twice.** -/
theorem keys_nodup (s : Records) : s.keys.Nodup := by
  have entry {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      (m : Std.TreeMap κ α cmp) (f : κ → RecordKey) (hf : ∀ a b, f a = f b → a = b) :
      (m.toList.map (f ·.1)).Nodup :=
    List.Pairwise.map _ (fun a b h he => h (by rw [hf _ _ he]; exact Std.ReflCmp.compare_self))
      Std.TreeMap.distinct_keys_toList
  simp only [keys, List.nodup_append, List.mem_append, List.mem_map]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨entry _ _ (by simp),
    entry s.governance.roles (fun k => .role k.1 k.2) (by simp [Prod.ext_iff]), ?_⟩,
    entry s.governance.proposals (fun k => .proposal k.1 k.2) (by simp [Prod.ext_iff]), ?_⟩,
    entry s.governance.votes (fun k => .vote k.1.1 k.1.2 k.2) (by simp [Prod.ext_iff, and_assoc]), ?_⟩,
    by cases s.swaps.pool <;> simp, ?_⟩,
    entry _ _ (by simp), ?_⟩,
    entry s.swaps.orders (fun k => .swapOrder k.1.1 k.1.2 k.2) (by simp [Prod.ext_iff, and_assoc]), ?_⟩,
    entry _ _ (by simp), ?_⟩,
    entry s.deals.places (fun k => .juryPlace k.1 k.2) (by simp [Prod.ext_iff]), ?_⟩,
    entry _ _ (by simp), ?_⟩, entry _ _ (by simp), ?_⟩,
    entry s.deals.ballots (fun k => .ballot k.1 k.2) (by simp [Prod.ext_iff]), ?_⟩,
    List.Pairwise.map _ (fun _ _ h he => h (RecordKey.law.inj he)) Std.DTreeMap.nodup_keys, ?_⟩
  all_goals
    rintro _ h _ ⟨_, _, rfl⟩ rfl
    simp at h

end Records

end Authority
end LegalKernel
