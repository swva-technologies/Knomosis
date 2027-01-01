/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.Records
import LegalKernel.Encoding.Agents
import LegalKernel.Encoding.Deals
import LegalKernel.Encoding.Governance
import LegalKernel.Encoding.Swaps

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
namespace Authority

open LegalKernel.Encoding

/-- How a record is written. -/
def RecordKey.codec : (k : RecordKey) → Codec k.Value
  | .room _          => .room
  | .role _ _        => .word
  | .proposal _ _    => .proposal
  | .vote _ _ _      => .vote
  | .swapPool        => .pool
  | .swapRound _     => .roundRecord
  | .swapOrder _ _ _ => .order
  | .juryPool _    => .juryPool
  | .juryPlace _ _ => .place
  | .dealCount _   => .word
  | .deal _        => .deal
  | .ballot _ _    => .side
  | .law k         => k.codec

/-- Whether a value can be written is decidable. -/
instance (k : RecordKey) (v : k.Value) : Decidable (k.codec.Fits v) := by
  cases k
  case law k => exact inferInstanceAs (Decidable (k.codec.Fits v))
  case juryPool => exact JuryPool.decidableFieldsBounded v
  case deal => exact Deal.decidableFieldsBounded v
  case room => exact inferInstanceAs (Decidable (Room.fieldsBounded v))
  case proposal => exact inferInstanceAs (Decidable (Effect.fieldsBounded v.effect))
  case swapPool => exact inferInstanceAs (Decidable (Round.fieldsBounded v.round ∧ v.owedX < 256 ^ 32 ∧ v.owedY < 256 ^ 32))
  case swapRound => exact inferInstanceAs (Decidable (Round.fieldsBounded v.round))
  case swapOrder => exact inferInstanceAs (Decidable (v.amount < Swaps.sizeLimit))
  all_goals exact .isTrue trivial

/-- Every record takes some bytes. -/
theorem RecordKey.codec_ne_nil (k : RecordKey) (v : k.Value) : k.codec.encode v ≠ [] :=
  k.codec.ne_nil (by cases k with | law k => cases k <;> exact Nat.le_of_ble_eq_true rfl | _ => exact Nat.le_of_ble_eq_true rfl) v

namespace Records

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
    have hn : ¬ (k.codec.encode x).length = 0 := by simpa using k.codec_ne_nil x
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
end Authority
end LegalKernel
