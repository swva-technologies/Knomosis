-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Room
import Knomosis.StepLaws.Opened
import Knomosis.StepLaws.Stored
import Knomosis.StepLaws.State

/-!
Knomosis.StepLaws.Law: from the opened cells of a step to the seven values of
`KnomosisStepLaws`, and from its answer to the specification's law (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open LegalKernel.Authority LegalKernel.Runtime
open Knomosis.StepVMRoot hiding prog code

variable {cs : Nat → Raw × Bytes} {n : Nat} {read : CellValueReader} {ts : List CellTag} {u : Nat → CellTag}

/-- **The cells of the call** are the opened ones, each with its value. -/
structure Opens (cs : Nat → Raw × Bytes) (n : Nat) (read : CellValueReader) (ts : List CellTag) (u : Nat → CellTag) : Prop where
  /-- What names each. -/
  name : ∀ i < n, (cs i).1 = rawOf (u i)
  /-- They are the step's. -/
  mem : ∀ i < n, u i ∈ ts
  /-- None is missing. -/
  all : ∀ t ∈ ts, ∃ i < n, u i = t
  /-- The value of each. -/
  value : ∀ i < n, read (u i) = some ⟨(cs i).2.toArray⟩

/-- A cell's kind, as the call has it. -/
theorem Opens.kind (h : Opens cs n read ts u) {i : Nat} (hi : i < n) : (cs i).1.1.toNat = (u i).kindIndex := by
  have := kindIndex_small (u i)
  rw [h.name i hi]
  exact toNat_word (by omega)

/-- **The seven values**, if the cells of each kind hold one. -/
theorem valuesOf_eq {w : Nat → List UInt8} (h : ∀ i < n, 15 ≤ (cs i).1.1.toNat → (cs i).2 = w ((cs i).1.1.toNat - 15))
    (h0 : ∀ m, (∀ i < n, (cs i).1.1.toNat ≠ 15 + m) → w m = []) : valuesOf cs n = w := by
  have step : ∀ i ≤ n, ∀ m, ((∃ l < i, (cs l).1.1.toNat = 15 + m) → valuesOf cs i m = w m) ∧
      ((∀ l < i, (cs l).1.1.toNat ≠ 15 + m) → valuesOf cs i m = []) := by
    intro i
    induction i with
    | zero => exact fun _ m => ⟨fun ⟨l, hl, _⟩ => absurd hl (Nat.not_lt_zero _), fun _ => rfl⟩
    | succ i ih =>
      intro hi m
      obtain ⟨h1, h2⟩ := ih (by omega) m
      by_cases e : (cs i).1.1.toNat = 15 + m
      · refine ⟨fun _ => ?_, fun hn => absurd e (hn i (by omega))⟩
        rw [valuesOf, ite_eq_left (by omega), upd, ite_eq_left (by omega), h i (by omega) (by omega)]
        congr 1; omega
      · have hs : valuesOf cs (i + 1) m = valuesOf cs i m := by
          rw [valuesOf]
          split
          · rw [upd, ite_eq_right (by omega)]
          · rfl
        rw [hs]
        refine ⟨fun ⟨l, hl, hk⟩ => h1 ⟨l, ?_, hk⟩, fun hn => h2 fun l hl => hn l (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
        · exact hl
        · exact absurd hk e
  funext m
  by_cases e : ∃ l < n, (cs l).1.1.toNat = 15 + m
  · exact (step n (Nat.le_refl _) m).1 e
  · have hn : ∀ i < n, (cs i).1.1.toNat ≠ 15 + m := fun l hl hk => e ⟨l, hl, hk⟩
    rw [(step n (Nat.le_refl _) m).2 hn, h0 m hn]

/-! ### Rooms -/

/-- A value, as a cell has it. -/
theorem entry_bytes {α : Type} [Encodable α] (o : Option α) : entryCellValue o = ⟨(cellBytes o).toArray⟩ := by
  cases o <;> rfl

/-- **What the cells of a room action hold in a state** is what the contract calls their values. -/
theorem room_values {st : LedgerAction} {a : RoomAction} (ha : st.action = .room a) (es : ExtendedState) :
    ∀ t ∈ admissionCells st, 15 ≤ t.kindIndex → t.kindIndex ≤ 18 ∧
      getCellValue es t = ⟨((roomCellsOf es.governance st.signer a).values (t.kindIndex - 15)).toArray⟩ := by
  intro t ht hk
  simp only [admissionCells, ha, Action.writeCells, Action.readCells] at ht
  cases a with
  | enact room k x =>
    cases x <;> simp only [RoomAction.writeCells, RoomAction.readCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      casesm* _ ∨ _ <;> subst_vars <;> first
        | exact ⟨by simp [CellTag.kindIndex], entry_bytes _⟩
        | exact absurd hk (by simp [CellTag.kindIndex])
  | _ =>
    simp only [RoomAction.writeCells, RoomAction.readCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    casesm* _ ∨ _ <;> subst_vars <;> first
      | exact ⟨by simp [CellTag.kindIndex], entry_bytes _⟩
      | exact absurd hk (by simp [CellTag.kindIndex])

/-- A value that no cell gives is empty. -/
theorem room_unnamed {st : LedgerAction} {a : RoomAction} (ha : st.action = .room a) (g : GovernanceState) {m : Nat}
    (h : ∀ t ∈ admissionCells st, t.kindIndex ≠ 15 + m) : (roomCellsOf g st.signer a).values m = [] := by
  simp only [admissionCells, ha, Action.writeCells, Action.readCells] at h
  match m with
  | 0 | 1 | 2 | 3 =>
    cases a with
    | enact room k x =>
      cases x <;> simp [RoomAction.writeCells, RoomAction.readCells, CellTag.kindIndex, roomCellsOf, RoomCells.values, cellBytes] at h ⊢
    | _ => simp [RoomAction.writeCells, RoomAction.readCells, CellTag.kindIndex, roomCellsOf, RoomCells.values, cellBytes] at h ⊢
  | m + 4 => rfl

/-- What a number was read from is its encoding. -/
theorem bytes_of_number {k : Nat} : ∀ {s r : Stream} {x : Nat}, natFromBytesLE s k = .ok (x, r) → s = natToBytesLE x k ++ r := by
  induction k with
  | zero => intro s r x h; simp only [natFromBytesLE, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2
  | succ k ih =>
    intro s r x h
    match s, h with
    | b :: s, h =>
      simp only [natFromBytesLE] at h
      split at h
      · next y t e =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hb := b.toNat_lt
        rw [ih e, natToBytesLE, show (b.toNat + 256 * y) % 256 = b.toNat by omega, show (b.toNat + 256 * y) / 256 = y by omega]
        simp
      · cases h

/-- A balance that can be read is its encoding. -/
theorem balance_canon {v : List UInt8} {x : Nat} (h : amountOf v = some x) : ∃ k < 256 ^ 32, (⟨v.toArray⟩ : ByteArray) = amountCellValue k := by
  unfold amountOf at h
  split at h
  · next k e =>
    have hk := amount_only e
    refine ⟨k, hk, ?_⟩
    unfold decodeAmount cborAmountHeadDecode at e
    split at e
    · cases e
    · next b s =>
      split at e
      · cases e
      · next hb =>
        rw [bytes_of_number e, show b = cbeTagAmount by simpa using hb, List.append_nil]
        rfl
  · cases h

/-- **A room cell that the contract lets pass** is one, and only those. -/
theorem stored_canon {t : CellTag} (h : 15 ≤ t.kindIndex) (h' : t.kindIndex ≤ 18) (v : List UInt8) :
    Stored t.kindIndex v ↔ Canon t ⟨v.toArray⟩ := by
  have e {α : Type} [Encodable α] (o : Option α) : v = cellBytes o ↔ (⟨v.toArray⟩ : ByteArray) = entryCellValue o := by
    rw [entry_bytes]
    exact ⟨fun h => by rw [h], fun h => by simpa using congrArg (fun b : ByteArray => b.data.toList) h⟩
  cases t with
  | room r => exact stored_room.trans (exists_congr fun o => and_congr Iff.rfl (e o))
  | role r a => exact stored_role.trans (exists_congr fun o => (e o).trans (iff_and_self.2 fun _ _ _ => trivial))
  | proposal r k => exact stored_proposal.trans (exists_congr fun o => and_congr Iff.rfl (e o))
  | vote r k a => exact stored_vote.trans (exists_congr fun o => (e o).trans (iff_and_self.2 fun _ _ _ => trivial))
  | _ => simp [CellTag.kindIndex] at h h'

/-- A state made of opened cells holds what can be encoded. -/
theorem opened_sound {es : ExtendedState} (h : openedState read ts = some es) : ∀ t, Sound es t := by
  obtain ⟨cells, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h; exact Sound.writes sound_empty cells
  · cases h

/-- What the laws need of a room action's cells. -/
theorem room_fits {es : ExtendedState} (hs : ∀ t, Sound es t) (signer : ActorId) (a : RoomAction)
    (hc : ∀ room k x, a = .enact room k x → ∀ p, es.governance.proposal? room k = some p →
      keccakBytes (Encodable.encode p.effect) = keccakBytes (Encodable.encode x) → Encodable.encode p.effect = Encodable.encode x) :
    (roomCellsOf es.governance signer a).Fits (enactedEffect a) := by
  have room (k : RoomId) : ∀ r, es.governance.room? k = some r → r.charterHash.size = 32 := hs (.room k)
  have proposal (k : RoomId) (j : ProposalId) : ∀ p, es.governance.proposal? k j = some p → Encoding.Effect.fieldsBounded p.effect :=
    hs (.proposal k j)
  have none {α : Type} {P : α → Prop} : ∀ x, (none : Option α) = some x → P x := fun _ h => nomatch h
  cases a with
  | enact k j x =>
    cases x <;> refine ⟨?_, proposal k j, fun p y hp hy => ?_⟩ <;>
      first
      | exact none
      | exact room k
      | (cases hy; exact hc _ _ _ rfl p hp)
  | openRoom k | setRole k => exact ⟨room k, none, fun _ _ h => nomatch h⟩
  | propose k j | cancelProposal k j => exact ⟨room k, proposal k j, fun _ _ _ h => nomatch h⟩
  | castVote k j => exact ⟨none, proposal k j, fun _ _ _ h => nomatch h⟩

/-- A cell of a room or a swap is one that has to be an encoding. -/
theorem isRead_of {t : CellTag} (h : 15 ≤ t.kindIndex) : t.isRead = true := by
  cases t <;> first
    | rfl
    | simp [CellTag.kindIndex] at h

/-- The others are the balances. -/
theorem read_cases {t : CellTag} (h : t.isRead = true) : (∃ r a, t = .balance r a) ∨ 15 ≤ t.kindIndex := by
  cases t <;> first
    | exact .inl ⟨_, _, rfl⟩
    | (cases h; done)
    | exact .inr (by simp [CellTag.kindIndex])

/-- Two values are one if their bytes are. -/
theorem bytes_inj {v w : List UInt8} (h : (⟨v.toArray⟩ : ByteArray) = ⟨w.toArray⟩) : v = w := by
  simpa using congrArg (fun b : ByteArray => b.data.toList) h

/-- **An answer that keeps to the specification**: whether the law applies, and what each cell of a room or a
swap then holds. -/
def Kept (read : CellValueReader) (st : LedgerAction) (position : Nat) (out : Bytes) : Prop :=
  ∃ (ok : Prop) (_ : Decidable ok) (rs : Nat → Bytes), out = reply ok rs ∧ out.length < 2 ^ 40 ∧ (ok ↔ recordsApply read st position) ∧
    ∀ t ∈ admissionCells st, 15 ≤ t.kindIndex → derivedCellValue read st position [] t = some ⟨(rs (t.kindIndex - 15)).toArray⟩

/-- **The contract's answers**: one that keeps to the specification, or none if the cells make no state. -/
def Answers (read : CellValueReader) (st : LedgerAction) (position : Nat) : Res → Prop
  | .finished out => Kept read st position out
  | .reverted _ => openedState read (admissionCells st) = none
  | _ => False

/-- **A room action, from the call to the answer.** -/
theorem room_answers {ctx : CallContext} {st : LedgerAction} {a : RoomAction} {position : Nat} (ha : st.action = .room a)
    (h : Question ctx a.tag (Encoding.RoomAction.encodeFields a) st.signer.toNat position cs n) (hv : ctx.value = 0) (hn : n ≤ 64)
    (hpos : position < 2 ^ 64) (hf : RoomAction.fieldsBounded a) (O : Opens cs n read (admissionCells st) u)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (hb : ∀ r x, .balance r x ∈ admissionCells st → ∀ v, read (.balance r x) = some v → Canon (.balance r x) v)
    (hc : ∀ room k x, a = .enact room k x → ∀ p : Proposal, read (.proposal room k) = some (entryCellValue (some p)) →
      keccakBytes (Encodable.encode p.effect) = keccakBytes (Encodable.encode x) → Encodable.encode p.effect = Encodable.encode x) :
    Enter prog ctx 0 ⟨[], .empty⟩ (Answers read st position) := by
  have small {i : Nat} (hi : i < n) : (cs i).1.1.toNat ≤ 18 := by
    rw [O.kind hi]
    by_cases h15 : 15 ≤ (u i).kindIndex
    · exact (room_values ha .empty _ (O.mem i hi) h15).1
    · omega
  refine room_run h hv hn hpos rfl hf (fun i hi => ⟨(cs i).1.1.toNat, small hi, eq_word rfl⟩) hlen ?_ ?_
  · intro i hi h15 hs z
    rw [O.kind hi] at h15 hs
    have h18 := small hi
    rw [O.kind hi] at h18
    refine Option.eq_none_iff_forall_ne_some.2 fun es he => hs ?_
    obtain ⟨v, h1, h2⟩ := opened_read he _ (O.mem i hi)
    obtain rfl := Option.some.inj ((O.value i hi).symm.trans h1)
    refine (stored_canon h15 h18 _).2 (h2 (isRead_of h15)).1
  · intro hs
    obtain ⟨es, he⟩ : ∃ es, openedState read (admissionCells st) = some es := by
      refine opened_of fun t ht => ?_
      obtain ⟨i, hi, rfl⟩ := O.all t ht
      refine ⟨_, O.value i hi, fun hr => ?_⟩
      obtain ⟨r, x, e⟩ | h15 := read_cases hr
      · rw [e] at ht ⊢
        exact hb r x ht _ (e ▸ O.value i hi)
      · have h18 := small hi
        have := hs i hi (by rwa [O.kind hi])
        rw [O.kind hi] at h18 this
        exact (stored_canon h15 h18 _).1 this
    have hv := opened_read he
    refine ⟨roomCellsOf es.governance st.signer a, ?_, room_fits (opened_sound he) _ _ ?_, ?_⟩
    · refine valuesOf_eq (fun i hi h15 => ?_) fun m hm => room_unnamed ha _ fun t ht => ?_
      · rw [O.kind hi] at h15 ⊢
        obtain ⟨v, h1, h2⟩ := hv _ (O.mem i hi)
        obtain rfl := Option.some.inj ((O.value i hi).symm.trans h1)
        exact bytes_inj ((h2 (isRead_of h15)).2.symm.trans (room_values ha es _ (O.mem i hi) h15).2)
      · obtain ⟨i, hi, rfl⟩ := O.all t ht
        rw [← O.kind hi]; exact hm i hi
    · intro room k x hx p hp
      obtain ⟨v, h1, h2⟩ := hv (.proposal room k) (by
        rw [admissionCells, ha, hx]; cases x <;> simp [Action.writeCells, RoomAction.writeCells])
      refine hc room k x hx p (h1.trans (congrArg some ?_))
      rw [← (h2 rfl).2, ← hp]; rfl
    · rintro o rfl hl
      refine ⟨_, inferInstance, _, rfl, hl, ?_, fun t ht h15 => ?_⟩
      · rw [recordsApply, ha, ← apply_cells, Option.isSome_map]
        simp only [he, Option.some.injEq, exists_eq_left']
      · have k := (room_values ha { es with
          governance := (a.apply (turnOf position) st.signer es.governance).getD es.governance } t ht h15)
        have e : ((roomLaw (turnOf position) st.signer (roomCellsOf es.governance st.signer a) a).getD (roomCellsOf es.governance st.signer a)) =
            roomCellsOf ((a.apply (turnOf position) st.signer es.governance).getD es.governance) st.signer a := by
          rw [← apply_cells]; cases a.apply (turnOf position) st.signer es.governance <;> rfl
        rw [e, ← k.2]
        have h18 := k.1
        cases t with
        | room | role | proposal | vote => simp only [derivedCellValue, he, ha, nextGovernance, Option.map_some]
        | _ => simp [CellTag.kindIndex] at h15 h18

end Knomosis.StepLaws
