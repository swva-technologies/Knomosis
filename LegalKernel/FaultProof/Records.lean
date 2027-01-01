/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.Nonce
import LegalKernel.Encoding.Deals

/-!
# LegalKernel.FaultProof.Records — what the laws keep on the ledger

Genesis Plan §12.1.4; design `docs/planning/agent_laws_design.md` §9.

A family of laws keeps records: each lies at a key, and a cell of the state
tree holds it.  `RecordKey` names the keys and says for each what lies there
and how it is encoded.  `Records.get` and `Records.set` read and write any of
them, and `Records.keys` lists those that are there.  The cells of the state,
their values and the proofs about them are written over these, once for all
kinds of record, so a new kind is one line in each definition here.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority (ExtendedState)
open LegalKernel.Encoding
open LegalKernel.Deals (PoolId DealId DealState)

/-! ## Keys -/

/-- Where a record lies. -/
inductive RecordKey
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
  deriving Repr, DecidableEq

/-- Two 8-byte halves of a word determine each other. -/
theorem halves_inj {a b c d : UInt64} :
    a.toNat * 18446744073709551616 + b.toNat = c.toNat * 18446744073709551616 + d.toNat ↔
      a = c ∧ b = d := by
  have := b.toNat_lt; have := d.toNat_lt
  rw [← UInt64.toNat_inj, ← UInt64.toNat_inj]
  omega

namespace RecordKey

/-- The cell kind of a key. -/
def kind : RecordKey → Nat
  | .juryPool _    => 22
  | .juryPlace _ _ => 23
  | .dealCount _   => 24
  | .deal _        => 25
  | .ballot _ _    => 26

/-- A key as the one or two words of its cell.  Two 8-byte numbers may share
    a word. -/
def parts : RecordKey → Nat × Nat
  | .juryPool p    => (p.toNat, 0)
  | .juryPlace p i => (p.toNat * 2 ^ 64 + i.toNat, 0)
  | .dealCount a   => (a.toNat, 0)
  | .deal d        => (d.1.toNat * 2 ^ 64 + d.2.toNat, 0)
  | .ballot d a    => (d.1.toNat * 2 ^ 64 + d.2.toNat, a.toNat)

/-- What lies at a key. -/
abbrev Value : RecordKey → Type
  | .juryPool _    => Deals.JuryPool
  | .juryPlace _ _ => Deals.Place
  | .dealCount _   => UInt64
  | .deal _        => Deals.Deal
  | .ballot _ _    => Deals.Side

/-- How it is written. -/
def codec : (k : RecordKey) → Codec k.Value
  | .juryPool _    => .juryPool
  | .juryPlace _ _ => .place
  | .dealCount _   => .word
  | .deal _        => .deal
  | .ballot _ _    => .side

/-- Whether a value can be written is decidable. -/
instance (k : RecordKey) (v : k.Value) : Decidable (k.codec.Fits v) := by
  cases k
  case juryPool => exact JuryPool.decidableFieldsBounded v
  case deal => exact Deal.decidableFieldsBounded v
  all_goals exact .isTrue trivial

/-- The kinds of record follow those of the other cells. -/
theorem kind_range (k : RecordKey) : 22 ≤ k.kind ∧ k.kind < 256 := by
  cases k <;> simp [kind]

/-- A key's words hold it. -/
theorem parts_lt (k : RecordKey) : k.parts.1 < 256 ^ 32 ∧ k.parts.2 < 256 ^ 32 := by
  cases k <;> simp only [parts]
  case juryPool p => have := p.toNat_lt; omega
  case juryPlace p i => have := p.toNat_lt; have := i.toNat_lt; omega
  case dealCount a => have := a.toNat_lt; omega
  case deal d => have := d.1.toNat_lt; have := d.2.toNat_lt; omega
  case ballot d a => have := d.1.toNat_lt; have := d.2.toNat_lt; have := a.toNat_lt; omega

/-- The kind and the words name the key. -/
theorem ext {k k' : RecordKey} (h : k.kind = k'.kind) (h' : k.parts = k'.parts) : k = k' := by
  cases k <;> cases k' <;>
    simp_all [kind, parts, Prod.ext_iff, UInt64.toNat_inj, halves_inj]

end RecordKey

/-! ## The records of a state -/

/-- The states of the families whose records lie here. -/
structure Records where
  /-- Jury pools, deals and ballots. -/
  deals : DealState

namespace Records

/-- The record at a key. -/
def get (s : Records) : (k : RecordKey) → Option k.Value
  | .juryPool p    => s.deals.pools[p]?
  | .juryPlace p i => s.deals.places[(p, i)]?
  | .dealCount a   => s.deals.counts[a]?
  | .deal d        => s.deals.deals[d]?
  | .ballot d a    => s.deals.ballots[(d, a)]?

/-- Put an entry into a map, or take it out. -/
def put {κ α : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ α cmp) (k : κ) :
    Option α → Std.TreeMap κ α cmp
  | some v => m.insert k v
  | none   => m.erase k

/-- The records with another one, or none, at a key. -/
def set (s : Records) : (k : RecordKey) → Option k.Value → Records
  | .juryPool p, v    => { s with deals.pools := put s.deals.pools p v }
  | .juryPlace p i, v => { s with deals.places := put s.deals.places (p, i) v }
  | .dealCount a, v   => { s with deals.counts := put s.deals.counts a v }
  | .deal d, v        => { s with deals.deals := put s.deals.deals d v }
  | .ballot d a, v    => { s with deals.ballots := put s.deals.ballots (d, a) v }

/-- The keys at which a record lies. -/
def keys (s : Records) : List RecordKey :=
  s.deals.pools.toList.map (.juryPool ·.1) ++
  s.deals.places.toList.map (fun e => .juryPlace e.1.1 e.1.2) ++
  s.deals.counts.toList.map (.dealCount ·.1) ++
  s.deals.deals.toList.map (.deal ·.1) ++
  s.deals.ballots.toList.map (fun e => .ballot e.1.1 e.1.2)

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
  cases k <;> exact put_self _ _ v

/-- **And nothing else has moved.** -/
theorem get_set_ne (s : Records) {k k' : RecordKey} (v : Option k.Value) (h : k' ≠ k) :
    (s.set k v).get k' = s.get k' := by
  cases k <;> cases k' <;> first | rfl | exact put_ne _ v (by simpa [Prod.ext_iff] using h)

/-- **The list has every key at which a record lies.** -/
theorem mem_keys (s : Records) {k : RecordKey} {v : k.Value} (h : s.get k = some v) :
    k ∈ s.keys := by
  have entry {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      {m : Std.TreeMap κ α cmp} {k : κ} {v : α} (f : κ → RecordKey) (h : m[k]? = some v) :
      f k ∈ m.toList.map (f ·.1) :=
    List.mem_map.mpr ⟨(k, v), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h, rfl⟩
  simp only [keys, List.mem_append]
  cases k
  case juryPool => exact .inl (.inl (.inl (.inl (entry _ h))))
  case juryPlace => exact .inl (.inl (.inl (.inr (entry (fun k => .juryPlace k.1 k.2) h))))
  case dealCount => exact .inl (.inl (.inr (entry _ h)))
  case deal => exact .inl (.inr (entry _ h))
  case ballot => exact .inr (entry (fun k => .ballot k.1 k.2) h)

/-- **And no key twice.** -/
theorem keys_nodup (s : Records) : s.keys.Nodup := by
  have entry {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      (m : Std.TreeMap κ α cmp) (f : κ → RecordKey) (hf : ∀ a b, f a = f b → a = b) :
      (m.toList.map (f ·.1)).Nodup :=
    List.Pairwise.map _ (fun a b h he => h (by rw [hf _ _ he]; exact Std.ReflCmp.compare_self))
      Std.TreeMap.distinct_keys_toList
  simp only [keys, List.nodup_append, List.mem_append, List.mem_map]
  refine ⟨⟨⟨⟨entry _ _ (by simp), entry s.deals.places (fun k => .juryPlace k.1 k.2) (by simp [Prod.ext_iff]), ?_⟩,
    entry _ _ (by simp), ?_⟩, entry _ _ (by simp), ?_⟩,
    entry s.deals.ballots (fun k => .ballot k.1 k.2) (by simp [Prod.ext_iff]), ?_⟩
  all_goals
    rintro _ h _ ⟨_, _, rfl⟩ rfl
    simp at h

/-! ## Rules -/

/-- **A rule that keeps to its records is a function of the cells it opens.**
    `n` and `n'` are what it makes of two states that agree at `cells`; `own`
    are the records it writes, `c` one of them.  If it leaves the others alone
    and the written ones come out the same, it is taken or refused in both
    states together and they agree at `cells` afterwards. -/
theorem getD_congr {s s' : Records} {n n' : Option Records} {cells : RecordKey → Prop}
    (h : ∀ k, cells k → s.get k = s'.get k) (own : List RecordKey) {c : RecordKey} (hc : c ∈ own)
    (h_own : ∀ t, n = some t → ∀ k, k ∉ own → t.get k = s.get k)
    (h_own' : ∀ t, n' = some t → ∀ k, k ∉ own → t.get k = s'.get k)
    (h_key : ∀ k ∈ own, n.map (·.get k) = n'.map (·.get k)) :
    n.isSome = n'.isSome ∧ ∀ k, cells k → (n.getD s).get k = (n'.getD s').get k := by
  refine ⟨by simpa using congrArg Option.isSome (h_key c hc), fun k hk => ?_⟩
  have h_c := h_key c hc
  cases n <;> cases n' <;> simp only [Option.map_some, Option.map_none, reduceCtorEq] at h_c
  · exact h k hk
  · by_cases hw : k ∈ own
    · exact Option.some.inj (h_key k hw)
    · exact (h_own _ rfl k hw).trans ((h k hk).trans (h_own' _ rfl k hw).symm)

/-! ## What a cell holds -/

/-- The bytes of a record; where there is none, none. -/
def bytes {k : RecordKey} (v : Option k.Value) : ByteArray :=
  v.elim .empty fun v => ⟨(k.codec.encode v).toArray⟩

/-- Write a record from its bytes: none removes it, and bytes that are not a
    value's change nothing. -/
def write (s : Records) (k : RecordKey) (value : ByteArray) : Records :=
  if value.size = 0 then s.set k none
  else match k.codec.decode value.data.toList with
    | .ok (v, _) => s.set k (some v)
    | .error _   => s

/-- Writing one record leaves the others alone. -/
theorem get_write_ne (s : Records) {k k' : RecordKey} (value : ByteArray) (h : k' ≠ k) :
    (s.write k value).get k' = s.get k' := by
  unfold write
  split
  · exact get_set_ne _ _ h
  · split
    · exact get_set_ne _ _ h
    · rfl

/-- A record written from its own bytes reads back, present or not. -/
theorem get_write_bytes (s : Records) {k : RecordKey} (v : Option k.Value)
    (h : ∀ x ∈ v, k.codec.Fits x) : (s.write k (bytes v)).get k = v := by
  cases v with
  | none => exact get_set_self s k none
  | some x =>
    have hn : ¬ (k.codec.encode x).length = 0 := by simpa using k.codec.ne_nil (by cases k <;> exact Nat.le_of_ble_eq_true rfl) x
    simp only [write, bytes, Option.elim_some, ByteArray.size, List.size_toArray, hn, ite_false,
      k.codec.decode_encode x (h x rfl)]
    exact get_set_self s k (some x)

/-- Every record fits its encoding. -/
def Fit (s : Records) : Prop := ∀ k ∈ s.keys, ∀ v ∈ s.get k, k.codec.Fits v

instance (s : Records) : Decidable s.Fit := by unfold Fit; infer_instance

/-- The bound of the record at a key. -/
theorem Fit.at {s : Records} (h : s.Fit) {k : RecordKey} : ∀ v ∈ s.get k, k.codec.Fits v :=
  fun v hv => h k (s.mem_keys hv) v hv

/-- Writing one that fits keeps it so. -/
theorem Fit.set {s : Records} (h : s.Fit) {k : RecordKey} {v : Option k.Value}
    (hv : ∀ x ∈ v, k.codec.Fits x) : (s.set k v).Fit := fun k' _ x hx => by
  by_cases he : k' = k
  · subst he; exact hv x (get_set_self s k' v ▸ hx)
  · exact h.at x (get_set_ne s v he ▸ hx)

/-- So does one put in its place.  The records after are named by an equation,
    so that no proof unfolds `Fit` to compare them. -/
theorem Fit.insert {s s' : Records} (h : s.Fit) (k : RecordKey) {x : k.Value}
    (he : s' = s.set k (some x)) (hx : k.codec.Fits x) : s'.Fit :=
  he ▸ h.set fun _ h => Option.some.inj h ▸ hx

end Records

/-- The records of a state. -/
def _root_.LegalKernel.Authority.ExtendedState.records (es : ExtendedState) : Records :=
  { deals := es.deals }

/-- The state with other records. -/
def _root_.LegalKernel.Authority.ExtendedState.withRecords (es : ExtendedState) (s : Records) :
    ExtendedState :=
  { es with deals := s.deals }

end FaultProof
end LegalKernel
