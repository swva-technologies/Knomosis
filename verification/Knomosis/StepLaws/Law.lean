-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Room
import Knomosis.Opened
import Knomosis.StepLaws.Stored
import Knomosis.StepLaws.State
import Knomosis.StepVMRoot.Whole

/-!
Knomosis.StepLaws.Law: from the opened cells of a step to the sixteen values of
`KnomosisStepLaws`, and from its answer to the specification's law (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open LegalKernel.Authority LegalKernel.Deals LegalKernel.Runtime
open Knomosis.StepVMRoot hiding prog code
open Knomosis.Opened hiding Holds mapM_some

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
  /-- Each comes once. -/
  apart : ∀ i < n, ∀ i' < i, u i' ≠ u i

/-- A cell's kind, as the call has it. -/
theorem Opens.kind (h : Opens cs n read ts u) {i : Nat} (hi : i < n) : (cs i).1.1.toNat = (u i).kindIndex := by
  have := kindIndex_small (u i)
  rw [h.name i hi]
  exact toNat_word (by omega)

/-- **One of the sixteen values**: that of the cells of its kind, if they hold one. -/
theorem valuesOf_at {m : Nat} {w : List UInt8} (h : ∀ i < n, (cs i).1.1.toNat = 15 + m → (cs i).2 = w)
    (h0 : (∀ i < n, (cs i).1.1.toNat ≠ 15 + m) → w = []) : valuesOf cs n m = w := by
  have step : ∀ i ≤ n, ((∃ l < i, (cs l).1.1.toNat = 15 + m) → valuesOf cs i m = w) ∧
      ((∀ l < i, (cs l).1.1.toNat ≠ 15 + m) → valuesOf cs i m = []) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨fun ⟨l, hl, _⟩ => absurd hl (Nat.not_lt_zero _), fun _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      by_cases e : (cs i).1.1.toNat = 15 + m
      · refine ⟨fun _ => ?_, fun hn => absurd e (hn i (by omega))⟩
        rw [valuesOf, ite_eq_left (by omega), upd, ite_eq_left (by omega), h i (by omega) e]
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
  by_cases e : ∃ l < n, (cs l).1.1.toNat = 15 + m
  · exact (step n (Nat.le_refl _)).1 e
  · have hn : ∀ i < n, (cs i).1.1.toNat ≠ 15 + m := fun l hl hk => e ⟨l, hl, hk⟩
    rw [(step n (Nat.le_refl _)).2 hn, h0 hn]

/-! ### Rooms -/

/-- A value, as a cell has it. -/
theorem entry_bytes {α : Type} [Encodable α] (o : Option α) : entryCellValue o = ⟨(cellBytes o).toArray⟩ := by
  cases o <;> rfl

/-- **What the cells of a room action hold in a state** is what the contract calls their values. -/
theorem room_values {st : LedgerAction} {a : RoomAction} (ha : st.action = .room a) (es : ExtendedState) (w : Nat → List UInt8) :
    ∀ t ∈ admissionCells st, 15 ≤ t.kindIndex → t.kindIndex < 27 → (t.kindIndex ≤ 18 ∨ (t.kindIndex = 22 ∨ t.kindIndex = 25) ∧ a.tag = 31) ∧
      getCellValue es t = ⟨((roomCellsOf es.governance es.deals st.signer w a).values (t.kindIndex - 15)).toArray⟩ := by
  intro t ht hk hk'
  simp only [admissionCells, ha, Action.writeCells, Action.readCells] at ht
  cases a with
  | enact room k x =>
    cases x <;> simp only [RoomAction.writeCells, RoomAction.readCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      casesm* _ ∨ _ <;> subst_vars <;> first
        | (simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at hk'; done)
        | exact ⟨by simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind, RoomAction.tag], entry_bytes _⟩
        | exact absurd hk (by simp [CellTag.kindIndex])
  | _ =>
    simp only [RoomAction.writeCells, RoomAction.readCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    casesm* _ ∨ _ <;> subst_vars <;> first
      | exact ⟨by simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind], entry_bytes _⟩
      | exact absurd hk (by simp [CellTag.kindIndex])

/-- A value that no cell gives is empty. -/
theorem room_unnamed {st : LedgerAction} {a : RoomAction} (ha : st.action = .room a) (g : GovernanceState) (ds : DealState) (w : Nat → List UInt8)
    {m : Nat} (hm : m < 4 ∨ m = 7 ∨ m = 10) (h : ∀ t ∈ admissionCells st, t.kindIndex ≠ 15 + m) : (roomCellsOf g ds st.signer w a).values m = [] := by
  simp only [admissionCells, ha, Action.writeCells, Action.readCells] at h
  obtain rfl | rfl | rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 7 ∨ m = 10 := by omega
  all_goals
    cases a with
    | enact room k x =>
      cases x <;> simp [RoomAction.writeCells, RoomAction.readCells, CellTag.kindIndex, RecordKey.kind, LawKey.kind, roomCellsOf, RoomCells.values, cellBytes] at h ⊢
    | _ => simp [RoomAction.writeCells, RoomAction.readCells, CellTag.kindIndex, RecordKey.kind, LawKey.kind, roomCellsOf, RoomCells.values, cellBytes] at h ⊢

/-- The values that a room's own law does not look at are the others. -/
theorem room_rest {g : GovernanceState} {ds : DealState} {signer : ActorId} {w : Nat → List UInt8} {a : RoomAction} {m : Nat}
    (hm : ¬ (m < 4 ∨ m = 7 ∨ m = 10)) : (roomCellsOf g ds signer w a).values m = w m := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  show (if m = 3 then _ else if m = 6 then _ else (roomCellsOf g ds signer w a).rest (m + 4)) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

/-! ### Deals -/

/-- The cells of a deal action past its balances and its signer's own. -/
theorem deal_cell {st : LedgerAction} {a : DealAction} (ha : st.action = .deal a) {t : CellTag} (ht : t ∈ admissionCells st) (hk : 15 ≤ t.kindIndex) :
    t ∈ (DealAction.writes st.signer a).map CellTag.record ++ (DealAction.reads a).map CellTag.record := by
  have pay (h : t ∈ paymentCells (a.payment? st.signer)) : False := by
    obtain ⟨r, u, rfl⟩ : ∃ r u, t = .balance r u := by
      revert h
      match a.payment? st.signer with
      | none => exact nofun
      | some (r, u, cs) => intro h; obtain ⟨w, -, rfl⟩ := List.mem_map.1 h; exact ⟨_, _, rfl⟩
    exact absurd hk (by simp [CellTag.kindIndex])
  simp only [admissionCells, ha, Action.writeCells, Action.readCells, DealAction.writeCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
  rcases ht with (rfl | (h | h) | rfl | rfl) | rfl | rfl | h <;> first
    | exact (pay h).elim
    | exact .inl h
    | exact .inr h
    | exact absurd hk (by simp [CellTag.kindIndex])

/-- **What the cells of a deal action hold in a state**, likewise. -/
theorem deal_values {st : LedgerAction} {a : DealAction} (ha : st.action = .deal a) (es : ExtendedState) :
    ∀ t ∈ admissionCells st, 15 ≤ t.kindIndex → (22 ≤ t.kindIndex ∧ t.kindIndex < 27) ∧
      getCellValue es t = ⟨((dealCellsOf es.deals st.signer a).values (t.kindIndex - 15)).toArray⟩ := by
  intro t ht hk
  replace ht := deal_cell ha ht hk
  cases a <;>
    simp only [DealAction.writes, DealAction.reads, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
    (try casesm* _ ∨ _) <;> subst_vars <;> exact ⟨by simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind], entry_bytes _⟩

/-- A value that no cell gives is empty. -/
theorem deal_unnamed {st : LedgerAction} {a : DealAction} (ha : st.action = .deal a) (ds : DealState) {m : Nat}
    (h : ∀ t ∈ admissionCells st, t.kindIndex ≠ 15 + m) : (dealCellsOf ds st.signer a).values m = [] := by
  simp only [admissionCells, ha, Action.writeCells, Action.readCells, DealAction.writeCells, List.mem_append, List.mem_cons] at h
  by_cases hm : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11
  · obtain rfl | rfl | rfl | rfl | rfl := hm <;>
      cases a <;> simp [DealAction.writes, DealAction.reads, CellTag.kindIndex, RecordKey.kind, LawKey.kind, dealCellsOf, DealCells.values, cellBytes, or_imp, forall_and] at h ⊢
  · unfold DealCells.values; split <;> first | rfl | omega

/-- **The cells of a deal that one action names have kinds of their own.** -/
theorem deals_once {st : LedgerAction} (hs : (∃ a, st.action = .room a) ∨ ∃ a, st.action = .deal a) {t t' : CellTag}
    (h : t ∈ admissionCells st) (h' : t' ∈ admissionCells st) (e : t'.kindIndex = t.kindIndex) (hk : 22 ≤ t.kindIndex) : t' = t := by
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := hs
  · simp only [admissionCells, ha, Action.writeCells, Action.readCells] at h h'
    rcases a with _ | _ | _ | _ | _ | ⟨room, k, _ | _ | _ | _ | _ | _ | _⟩ <;>
      simp only [RoomAction.writeCells, RoomAction.readCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h h' <;>
      casesm* _ ∨ _ <;> subst_vars <;> first | rfl | (simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at hk e)
  · replace h := deal_cell ha h (by omega)
    replace h' := deal_cell ha h' (by omega)
    cases a <;> simp only [DealAction.writes, DealAction.reads, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h h' <;>
      (try casesm* _ ∨ _) <;> subst_vars <;> first | rfl | (simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at hk e)

/-- What a deal's cell may hold is what the contract reads from it. -/
theorem takes_canon {t : CellTag} (h : 22 ≤ t.kindIndex) (h' : t.kindIndex < 27) (v : List UInt8) (c : DealCells) :
    (∃ c', DealTakes t.kindIndex v c c') ↔ Canon t ⟨v.toArray⟩ := by
  have e {α : Type} [Encodable α] {P : α → Prop} (C : Coded P) {f : α → DealCells} :
      (∃ c', if v = [] then c' = c else ∃ x : α, P x ∧ v = Encodable.encode x ∧ c' = f x) ↔ Opened.Holds P ⟨v.toArray⟩ := by
    by_cases hv : v = []
    · subst hv
      exact iff_of_true ⟨c, by rw [ite_eq_left rfl]⟩ ⟨none, nofun, rfl⟩
    · simp only [hv, ite_false]
      constructor
      · rintro ⟨_, x, hx, rfl, -⟩; exact ⟨some x, fun _ e => Option.some.inj e ▸ hx, rfl⟩
      · rintro ⟨_ | x, hx, e⟩
        · exact absurd (by simpa [entryCellValue] using congrArg (fun b : ByteArray => b.data.toList) e) hv
        · exact ⟨_, x, hx x rfl, by simpa [entryCellValue] using congrArg (fun b : ByteArray => b.data.toList) e, rfl⟩
  cases t with
  | juryPool =>
    show _ ↔ Opened.Holds (JuryPool.fieldsBounded) _
    simpa [DealTakes, CellTag.kindIndex, RecordKey.kind, LawKey.kind] using e coded_juryPool (f := fun q => { c with pool := some q })
  | juryPlace =>
    show _ ↔ Opened.Holds (fun _ : Place => True) _
    simpa [DealTakes, CellTag.kindIndex, RecordKey.kind, LawKey.kind] using e coded_place (f := fun q => { c with place := some q })
  | dealCount =>
    show _ ↔ Opened.Holds (fun _ : Turn => True) _
    simpa [DealTakes, CellTag.kindIndex, RecordKey.kind, LawKey.kind] using e coded_turn (f := fun q => { c with count := some q })
  | deal =>
    show _ ↔ Opened.Holds (Deal.fieldsBounded) _
    simpa [DealTakes, CellTag.kindIndex, RecordKey.kind, LawKey.kind] using e coded_deal (f := fun q => { c with deal := some q })
  | ballot =>
    show _ ↔ Opened.Holds (fun _ : Side => True) _
    simpa [DealTakes, CellTag.kindIndex, RecordKey.kind, LawKey.kind] using e coded_side (f := fun q => { c with ballot := some q })
  | _ => simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at h h'

/-! ### What is read -/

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
    have hk := Codec.amount.fits e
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
  | _ => simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at h h'

/-- A state made of opened cells holds what can be encoded. -/
theorem opened_sound {es : ExtendedState} (h : openedState read ts = some es) : ∀ t, Sound es t := by
  obtain ⟨cells, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h; exact Sound.writes sound_empty cells
  · cases h

/-- What the laws need of a room action's cells. -/
theorem room_fits {es : ExtendedState} {w : Nat → List UInt8} (hs : ∀ t, Sound es t) (signer : ActorId) (a : RoomAction)
    (hc : ∀ room k x, a = .enact room k x → ∀ p, es.governance.proposal? room k = some p →
      keccakBytes (Encodable.encode p.effect) = keccakBytes (Encodable.encode x) → Encodable.encode p.effect = Encodable.encode x) :
    (roomCellsOf es.governance es.deals signer w a).Fits (enactedEffect a) := by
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
    | exact .inr (by simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind])

/-- Two values are one if their bytes are. -/
theorem bytes_inj {v w : List UInt8} (h : (⟨v.toArray⟩ : ByteArray) = ⟨w.toArray⟩) : v = w := by
  simpa using congrArg (fun b : ByteArray => b.data.toList) h

/-- One encoding, one value. -/
theorem _root_.Knomosis.Opened.Coded.inj {α : Type} [Encodable α] {P : α → Prop} (C : Coded P) {x y : α} (hx : P x) (hy : P y) (h : Encodable.encode x = Encodable.encode y) : x = y := by
  have := C.back x hx
  rw [h, C.back y hy] at this
  cases this; rfl

/-- An encoding tells its value. -/
theorem _root_.Knomosis.Opened.Coded.same {α : Type} [Encodable α] {P : α → Prop} (C : Coded P) {x : α} {o : Option α} (hx : P x) (ho : ∀ y, o = some y → P y)
    (h : Encodable.encode x = cellBytes o) : some x = o := by
  cases o with
  | none => exact absurd h (C.ne x)
  | some y => exact congrArg some (C.inj hx (ho y rfl) h)

/-- No encoding, no value. -/
theorem _root_.Knomosis.Opened.Coded.none {α : Type} [Encodable α] {P : α → Prop} (C : Coded P) {o : Option α} (h : cellBytes o = []) : o = .none := by
  cases o with
  | none => rfl
  | some x => exact absurd h (C.ne x)

/-- What a cell tells of the deals `D`, if it holds theirs: nothing of any other cell's. -/
theorem DealTakes.told {j : Nat} {v : List UInt8} {c c' D : DealCells} (h : DealTakes j v c c') (hv : 22 ≤ j → j < 27 → v = D.values (j - 15))
    (hD : (∀ d, D.deal = some d → Deal.fieldsBounded d) ∧ ∀ q, D.pool = some q → JuryPool.fieldsBounded q)
    (h1 : c.pool = D.pool ∨ c.pool = none) (h2 : c.place = D.place ∨ c.place = none) (h3 : c.count = D.count ∨ c.count = none)
    (h4 : c.deal = D.deal ∨ c.deal = none) (h5 : c.ballot = D.ballot ∨ c.ballot = none) :
    c' = ⟨if j = 22 then D.pool else c.pool, if j = 23 then D.place else c.place, if j = 24 then D.count else c.count,
      if j = 25 then D.deal else c.deal, if j = 26 then D.ballot else c.ballot⟩ := by
  unfold DealTakes at h
  by_cases h22 : j < 22 ∨ 26 < j
  · rw [ite_eq_left (by rw [← or_assoc]; exact .inl h22)] at h
    rw [h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  replace hv := hv (by omega) (by omega)
  obtain rfl | rfl | rfl | rfl | rfl : j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 := by omega
  · replace hv : v = cellBytes D.pool := hv
    by_cases e : v = []
    · have := coded_juryPool.none (hv.symm.trans e)
      simp only [e, or_true, ite_true] at h
      cases c; simp_all
    · simp only [e, or_false, Nat.lt_irrefl, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢
      obtain ⟨q, hq, e', h⟩ := h
      rw [h, coded_juryPool.same hq (hD.2) (e'.symm.trans hv)]
  · replace hv : v = cellBytes D.place := hv
    by_cases e : v = []
    · have := coded_place.none (hv.symm.trans e)
      simp only [e, or_true, ite_true] at h
      cases c; simp_all
    · simp only [e, or_false, Nat.reduceLT, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢
      obtain ⟨q, e', h⟩ := h
      rw [h, coded_place.same trivial (fun _ _ => trivial) (e'.symm.trans hv)]
  · replace hv : v = cellBytes D.count := hv
    by_cases e : v = []
    · have := coded_turn.none (hv.symm.trans e)
      simp only [e, or_true, ite_true] at h
      cases c; simp_all
    · simp only [e, or_false, Nat.reduceLT, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢
      obtain ⟨q, e', h⟩ := h
      rw [h, coded_turn.same trivial (fun _ _ => trivial) (e'.symm.trans hv)]
  · replace hv : v = cellBytes D.deal := hv
    by_cases e : v = []
    · have := coded_deal.none (hv.symm.trans e)
      simp only [e, or_true, ite_true] at h
      cases c; simp_all
    · simp only [e, or_false, Nat.reduceLT, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢
      obtain ⟨q, hq, e', h⟩ := h
      rw [h, coded_deal.same hq (hD.1) (e'.symm.trans hv)]
  · replace hv : v = cellBytes D.ballot := hv
    by_cases e : v = []
    · have := coded_side.none (hv.symm.trans e)
      simp only [e, or_true, ite_true] at h
      cases c; simp_all
    · simp only [e, or_false, Nat.reduceLT, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢
      obtain ⟨q, e', h⟩ := h
      rw [h, coded_side.same trivial (fun _ _ => trivial) (e'.symm.trans hv)]

/-- **What the cells tell of the deals** is what a state holds in them. -/
theorem DealDrew.told {D : DealCells} (hv : ∀ i < n, 22 ≤ (cs i).1.1.toNat → (cs i).1.1.toNat < 27 → (cs i).2 = D.values ((cs i).1.1.toNat - 15))
    (hD : (∀ d, D.deal = some d → Deal.fieldsBounded d) ∧ ∀ q, D.pool = some q → JuryPool.fieldsBounded q)
    (h0 : ∀ m, 7 ≤ m → (∀ i < n, (cs i).1.1.toNat ≠ 15 + m) → D.values m = []) {c : DealCells} (h : DealDrew cs n c) : c = D := by
  -- After some cells each field is the state's if a cell of its kind has come, and is empty if none has.
  classical
  have step : ∀ i ≤ n, ∀ c, DealDrew cs i c → c =
      ⟨if ∃ l < i, (cs l).1.1.toNat = 22 then D.pool else none, if ∃ l < i, (cs l).1.1.toNat = 23 then D.place else none,
        if ∃ l < i, (cs l).1.1.toNat = 24 then D.count else none, if ∃ l < i, (cs l).1.1.toNat = 25 then D.deal else none,
        if ∃ l < i, (cs l).1.1.toNat = 26 then D.ballot else none⟩ := by
    intro i
    induction i with
    | zero => rintro _ c rfl; simp [DealCells.empty]
    | succ i ih =>
      rintro hi c ⟨c1, h1, ht⟩
      have e1 := ih (by omega) c1 h1
      have pick {α : Type} {p : Prop} [Decidable p] {x : Option α} : (if p then x else none) = x ∨ (if p then x else none) = none := by
        split
        · exact .inl rfl
        · exact .inr rfl
      rw [ht.told (hv i (by omega)) hD (by rw [e1]; exact pick) (by rw [e1]; exact pick) (by rw [e1]; exact pick)
        (by rw [e1]; exact pick) (by rw [e1]; exact pick), e1]
      have next (m : Nat) : (∃ l < i + 1, (cs l).1.1.toNat = m) ↔ (cs i).1.1.toNat = m ∨ ∃ l < i, (cs l).1.1.toNat = m := by
        constructor
        · rintro ⟨l, hl, e⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
          · exact .inr ⟨l, hl, e⟩
          · exact .inl e
        · rintro (e | ⟨l, hl, e⟩)
          · exact ⟨i, Nat.lt_succ_self i, e⟩
          · exact ⟨l, by omega, e⟩
      have both {α : Type} {p q : Prop} [Decidable p] [Decidable q] [Decidable (p ∨ q)] {x y : Option α} : (if p then x else if q then x else y) = if p ∨ q then x else y := by
        by_cases p <;> by_cases q <;> simp [*]
      simp only [next, both]
  have all {m : Nat} {α : Type} [Encodable α] {P : α → Prop} (C : Coded P) {o : Option α} (hm : 7 ≤ m) (e : D.values m = cellBytes o) :
      (if ∃ l < n, (cs l).1.1.toNat = 15 + m then o else none) = o := by
    split
    · rfl
    · next hn => exact (C.none (e.symm.trans (h0 m hm fun i hi h => hn ⟨i, hi, h⟩))).symm
  rw [step n (Nat.le_refl _) c h, all (m := 7) coded_juryPool (by decide) rfl, all (m := 8) coded_place (by decide) rfl,
    all (m := 9) coded_turn (by decide) rfl, all (m := 10) coded_deal (by decide) rfl, all (m := 11) coded_side (by decide) rfl]

/-- Each cell told something. -/
theorem DealDrew.taken {i : Nat} (hi : i < n) {c : DealCells} (h : DealDrew cs n c) : ∃ c1 c2, DealTakes (cs i).1.1.toNat (cs i).2 c1 c2 := by
  induction n generalizing c with
  | zero => cases hi
  | succ n ih =>
    obtain ⟨c1, h1, ht⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih hi h1
    · exact ⟨_, _, ht⟩

/-! ### The state of the cells -/

/-- **A state of the cells**, when those of the kinds `G` of records hold encodings: the one that the opened cells make, if
they make one. -/
theorem state_of {G : Nat → Prop} (O : Opens cs n read ts u) (hs : ∀ i < n, 15 ≤ (u i).kindIndex → G (u i).kindIndex → Canon (u i) ⟨(cs i).2.toArray⟩) :
    ∃ es, (∀ es', openedState read ts = some es' → es' = es) ∧ (∀ t, Sound es t) ∧
      (∀ i < n, 15 ≤ (u i).kindIndex → G (u i).kindIndex → getCellValue es (u i) = ⟨(cs i).2.toArray⟩) ∧
        ∀ i < n, ∀ r x, u i = .balance r x → Canon (u i) ⟨(cs i).2.toArray⟩ → getCellValue es (u i) = ⟨(cs i).2.toArray⟩ := by
  classical
  by_cases he : ∃ es, openedState read ts = some es
  · obtain ⟨es, he⟩ := he
    refine ⟨es, fun es' h => Option.some.inj (h.symm.trans he), opened_sound he, ?_⟩
    have same {i : Nat} (hi : i < n) (hr : (u i).isRead = true) : getCellValue es (u i) = ⟨(cs i).2.toArray⟩ := by
      obtain ⟨v, h1, h2⟩ := opened_read he _ (O.mem i hi)
      rw [O.value i hi] at h1
      exact (h2 hr).2.trans (Option.some.inj h1).symm
    exact ⟨fun i hi h15 _ => same hi (isRead_of h15), fun i hi r x e _ => same hi (by rw [e]; rfl)⟩
  · -- The cells that hold no encoding are taken for empty ones.
    let read' : CellValueReader := fun t => (read t).map fun v => if Canon t v then v else getCellValue .empty t
    obtain ⟨es, he'⟩ : ∃ es, openedState read' ts = some es := opened_of fun t ht => by
      obtain ⟨i, hi, rfl⟩ := O.all t ht
      refine ⟨_, congrArg (Option.map _) (O.value i hi), fun _ => ?_⟩
      dsimp only
      split
      · assumption
      · exact (sound_empty _).canon
    refine ⟨es, fun es' h => absurd ⟨es', h⟩ he, opened_sound he', ?_⟩
    have same {i : Nat} (hi : i < n) (hr : (u i).isRead = true) (hc : Canon (u i) ⟨(cs i).2.toArray⟩) : getCellValue es (u i) = ⟨(cs i).2.toArray⟩ := by
      obtain ⟨v, h1, h2⟩ := opened_read he' _ (O.mem i hi)
      have e := (congrArg (Option.map _) (O.value i hi)).symm.trans h1
      rw [Option.map_some, ite_eq_left hc] at e
      exact (h2 hr).2.trans (Option.some.inj e).symm
    exact ⟨fun i hi h15 h27 => same hi (isRead_of h15) (hs i hi h15 h27), fun i hi r x e hc => same hi (by rw [e]; rfl) hc⟩

/-- There is no state if one of those cells holds no encoding. -/
theorem no_state (O : Opens cs n read ts u) {i : Nat} (hi : i < n) (h15 : 15 ≤ (u i).kindIndex) (h : ¬ Canon (u i) ⟨(cs i).2.toArray⟩) :
    openedState read ts = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun es he => h ?_
  obtain ⟨v, h1, h2⟩ := opened_read he _ (O.mem i hi)
  obtain rfl := Option.some.inj ((O.value i hi).symm.trans h1)
  exact (h2 (isRead_of h15)).1

/-- One of the sixteen values is a state's. -/
theorem Opens.values {es : ExtendedState} {w : Nat → List UInt8} (O : Opens cs n read ts u)
    (hv : ∀ i < n, 15 ≤ (u i).kindIndex → (u i).kindIndex < 27 → getCellValue es (u i) = ⟨(cs i).2.toArray⟩)
    (hw : ∀ t ∈ ts, 15 ≤ t.kindIndex → t.kindIndex < 27 → getCellValue es t = ⟨(w (t.kindIndex - 15)).toArray⟩) {m : Nat} (hm : m < 12)
    (h0 : (∀ t ∈ ts, t.kindIndex ≠ 15 + m) → w m = []) : valuesOf cs n m = w m := by
  refine valuesOf_at (fun i hi e => ?_) fun hm => h0 fun t ht => ?_
  · rw [O.kind hi] at e
    have := (hv i hi (by omega) (by omega)).symm.trans (hw _ (O.mem i hi) (by omega) (by omega))
    rw [e, Nat.add_sub_cancel_left] at this
    exact bytes_inj this
  · obtain ⟨i, hi, rfl⟩ := O.all t ht
    rw [← O.kind hi]; exact hm i hi

/-- **An answer that keeps to the specification**, asked with `V` whether everything else fits: whether the action's own
amounts fit too, whether the law applies, and what each cell of a room, a swap or a deal then holds.  `B` says that the
balances among the cells hold encodings; the others then do too. -/
def Kept (V B : Prop) (read : CellValueReader) (st : LedgerAction) (position : Nat) (out : Bytes) : Prop :=
  ∃ (E ok : Prop) (_ : Decidable E) (_ : Decidable ok) (rs : Nat → Bytes), out = reply E ok rs ∧ out.length < 2 ^ 40 ∧ (E ↔ V ∧ Holdable st.action) ∧
    (E → B → (∀ t ∈ admissionCells st, t.isRead = true → t.kindIndex < 27 → ∃ v, read t = some v ∧ Canon t v) ∧
      ∀ es, openedState read (admissionCells st) = some es → (ok ↔ OlderTake st position es) ∧
        ∀ t ∈ admissionCells st, 15 ≤ t.kindIndex → t.kindIndex < 27 → derivedCellValue read st position [] t = some ⟨(rs (t.kindIndex - 15)).toArray⟩)

/-- **The contract's answers**: one that keeps to the specification, or none if the cells make no state.  `B` says
that the balances among them hold encodings. -/
def Answers (V B : Prop) (read : CellValueReader) (st : LedgerAction) (position : Nat) : Res → Prop
  | .finished out => Kept V B read st position out
  | .reverted _ => (V ∧ Holdable st.action) ∧ (B → openedState read (admissionCells st) = none)
  | _ => False

/-- An answer that nothing fits. -/
theorem kept_unfit {V B : Prop} {st : LedgerAction} {position : Nat} (h : ¬ (V ∧ Holdable st.action))
    (hl : (reply False False fun _ => []).length < 2 ^ 40) : Kept V B read st position (reply False False fun _ => []) :=
  ⟨False, False, inferInstance, inferInstance, _, rfl, hl, iff_of_false id h, False.elim⟩

/-- Each cell of a balance, a room, a swap or a deal holds what it may. -/
theorem Opens.canon {B : Prop} (O : Opens cs n read ts u)
    (hb : B → ∀ r x, .balance r x ∈ ts → ∀ v, read (.balance r x) = some v → Canon (.balance r x) v)
    (hs : ∀ i < n, 15 ≤ (u i).kindIndex → (u i).kindIndex < 27 → Canon (u i) ⟨(cs i).2.toArray⟩) (hB : B) :
    ∀ t ∈ ts, t.isRead = true → t.kindIndex < 27 → ∃ v, read t = some v ∧ Canon t v := by
  intro t ht hr h27
  obtain ⟨i, hi, rfl⟩ := O.all t ht
  refine ⟨_, O.value i hi, ?_⟩
  obtain ⟨r, x, e⟩ | h15 := read_cases hr
  · have h := O.value i hi
    rw [e] at ht h ⊢
    exact hb hB r x ht _ h
  · exact hs i hi h15 h27

/-- **A room action, from the call to the answer.** -/
theorem room_answers {ctx : Env} {V B : Prop} [Decidable V] {st : LedgerAction} {a : RoomAction} {position : Nat} (ha : st.action = .room a)
    (h : Question ctx.toCallContext a.tag (Encoding.Codec.roomAction.encodeFields a) st.signer.toNat position cs n V) (hv : ctx.value = 0) (hn : n ≤ 64)
    (hpos : position < 2 ^ 64) (hf : RoomAction.fieldsBounded a) (O : Opens cs n read (admissionCells st) u)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (hb : B → ∀ r x, .balance r x ∈ admissionCells st → ∀ v, read (.balance r x) = some v → Canon (.balance r x) v)
    (hc : ∀ room k x, a = .enact room k x → ∀ p : Proposal, read (.proposal room k) = some (Records.bytes (k := .proposal room k) (some p)) →
      keccakBytes (Encodable.encode p.effect) = keccakBytes (Encodable.encode x) → Encodable.encode p.effect = Encodable.encode x) :
    Enter prog ctx 0 ⟨[], .empty⟩ (Answers V B read st position) := by
  have hold : Holdable st.action := by rw [ha]; trivial
  have kinds {i : Nat} (hi : i < n) (h15 : 15 ≤ (u i).kindIndex) (h27 : (u i).kindIndex < 27) := (room_values ha .empty (fun _ => []) _ (O.mem i hi) h15 h27).1
  refine room_run h hv hn hpos rfl hf (fun i hi => ⟨(cs i).1.1.toNat, ?_, eq_word rfl⟩) hlen (fun i hi i' hi' e => ?_) ?_ ?_
    (fun hV => kept_unfit fun h => hV h.1) ?_
  · rw [O.kind hi]
    cases u i <;> simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind]
  · rw [O.kind hi, O.kind (by omega)] at e
    rw [O.kind hi]
    exact Nat.lt_of_not_le fun hk => O.apart i hi i' hi' (deals_once (.inl ⟨a, ha⟩) (O.mem i hi) (O.mem i' (by omega)) e hk)
  · intro hV i hi h15 h19 hs z
    rw [O.kind hi] at h15 h19 hs
    exact ⟨⟨hV, hold⟩, fun _ => no_state O hi h15 fun hc => hs ((stored_canon h15 (by omega) _).2 hc)⟩
  · intro hV ht i hi c hs z
    rw [O.kind hi] at hs
    obtain ⟨h22, h27⟩ : 22 ≤ (u i).kindIndex ∧ (u i).kindIndex < 27 := by
      refine ⟨Nat.le_of_not_lt fun h => ?_, Nat.lt_of_not_le fun h => ?_⟩ <;> exact hs c (by rw [DealTakes, ite_eq_left (by omega)])
    exact ⟨⟨hV, hold⟩, fun _ => no_state O hi (by omega) fun hc => let ⟨c', h⟩ := (takes_canon h22 h27 _ c).2 hc; hs c' h⟩
  · intro hV hs hd
    have canon : ∀ i < n, 15 ≤ (u i).kindIndex → (u i).kindIndex < 27 → Canon (u i) ⟨(cs i).2.toArray⟩ := fun i hi h15 h27 => by
      obtain h18 | ⟨h22, h31⟩ := kinds hi h15 h27
      · have := hs i hi (by rwa [O.kind hi]) (by rw [O.kind hi]; omega)
        rw [O.kind hi] at this
        exact (stored_canon h15 h18 _).1 this
      · obtain ⟨c, hd⟩ := hd h31
        obtain ⟨c1, c2, ht⟩ := hd.taken hi
        rw [O.kind hi] at ht
        exact (takes_canon (by omega) h27 _ c1).1 ⟨c2, ht⟩
    obtain ⟨es, he, sound, hv, -⟩ := state_of (G := (· < 27)) O canon
    refine ⟨roomCellsOf es.governance es.deals st.signer (valuesOf cs n) a, funext fun m => ?_, room_fits sound _ _ ?_, fun h31 D hD => ?_, ?_⟩
    · by_cases hm : m < 4 ∨ m = 7 ∨ m = 10
      · exact O.values hv (fun t ht h h' => (room_values ha es _ t ht h h').2) (by omega) (room_unnamed ha _ _ _ hm)
      · exact (room_rest hm).symm
    · intro room k x hx p hp
      have hm : CellTag.proposal room k ∈ admissionCells st := by
        rw [admissionCells, ha, hx]; cases x <;> simp [Action.writeCells, RoomAction.writeCells]
      obtain ⟨i, hi, e⟩ := O.all _ hm
      have h1 := hv i hi (by rw [e]; simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind]) (by rw [e]; simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind])
      rw [e] at h1
      refine hc room k x hx p ((e ▸ O.value i hi).trans (congrArg some ?_))
      rw [← h1, ← hp]; rfl
    · -- What the cells tell of the pool is what the state holds.
      let R := roomCellsOf es.governance es.deals st.signer (valuesOf cs n) a
      have same (m : Nat) (h : m = 7 ∨ m = 10) : DealCells.values ⟨R.pool, none, none, R.deal, none⟩ m = R.values m := by
        obtain rfl | rfl := h <;> rfl
      refine congrArg DealCells.pool (hD.told (D := ⟨R.pool, none, none, R.deal, none⟩) (fun i hi h22 h27 => ?_) ?_ fun m hm hne => ?_)
      · rw [O.kind hi] at h22 h27 ⊢
        rw [same _ (by have := kinds hi (by omega) h27; omega)]
        exact bytes_inj ((hv i hi (by omega) h27).symm.trans (room_values ha es _ _ (O.mem i hi) (by omega) h27).2)
      · constructor
        all_goals
          cases a with
          | enact _ _ x => cases x <;> intro x hx <;> first | exact sound (.deal _) x hx | exact sound (.juryPool _) x hx | exact nomatch hx
          | _ => intro x hx; exact nomatch hx
      · by_cases h : m = 7 ∨ m = 10
        · rw [same _ h]
          refine room_unnamed ha _ _ _ (by omega) fun t ht => ?_
          obtain ⟨i, hi, rfl⟩ := O.all t ht
          rw [← O.kind hi]; exact hne i hi
        · show DealCells.values _ m = []
          unfold DealCells.values
          split <;> first | rfl | omega
    · intro ok _ hok hl
      have h2 := deal_cells (w := valuesOf cs n) (now := turnOf position) (signer := st.signer) (g := es.governance) (ds := es.deals) a
      have some2 := congrArg Option.isSome h2
      rw [Option.isSome_map, Option.isSome_map] at some2
      refine ⟨True, ok, inferInstance, inferInstance, _, rfl, hl, iff_of_true trivial ⟨hV, hold⟩,
        fun _ hB => ⟨O.canon hb canon hB, fun es' he' => ?_⟩⟩
      obtain rfl := he es' he'
      refine ⟨?_, fun t ht h15 h27 => ?_⟩
      · rw [hok, OlderTake, ← apply_cells, ← some2, Option.isSome_map]
        simp only [ha, nextSwaps, Action.swap?, Option.isSome_some, true_and]
        exact and_congr_left fun _ => ⟨fun h _ e => by cases e; exact h, fun h => h a rfl⟩
      · have k := (room_values ha { es' with
          governance := (a.apply (turnOf position) st.signer es'.governance).getD es'.governance
          deals := (nextDeals (turnOf position) (.room a) st.signer es'.deals).getD es'.deals } (valuesOf cs n) t ht h15 h27)
        have e : roomAfter (turnOf position) st.signer (roomCellsOf es'.governance es'.deals st.signer (valuesOf cs n) a) a =
            roomCellsOf ((a.apply (turnOf position) st.signer es'.governance).getD es'.governance)
              ((nextDeals (turnOf position) (.room a) st.signer es'.deals).getD es'.deals) st.signer (valuesOf cs n) a := by
          have h1 := apply_cells (now := turnOf position) (signer := st.signer) (g := es'.governance) (ds := es'.deals) (w := valuesOf cs n) a
          rw [roomAfter, ← h1]
          cases hn : nextDeals (turnOf position) (.room a) st.signer es'.deals with
          | none =>
            rw [hn] at h2
            rw [Option.map_eq_none_iff.1 h2.symm]
            cases a.apply (turnOf position) st.signer es'.governance <;> rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> rfl
          | some ds =>
            rw [hn] at h2
            obtain ⟨d, hd, hp⟩ := Option.map_eq_some_iff.1 h2.symm
            obtain ⟨hp, rfl⟩ := Prod.mk.inj hp
            rw [hd]
            cases a.apply (turnOf position) st.signer es'.governance <;> rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> first
              | rfl
              | exact congrArg (RoomCells.mk none none _ none · _ _) (congrArg Prod.fst hp)
        rw [e, ← k.2]
        have h18 := k.1
        cases t using CellTag.casesOn with
        | record key =>
          simp only [derivedCellValue, he', ha, Option.map_some]
          cases key with
          | law lk => cases lk <;> simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at h27
          | _ => rfl
        | _ => simp [CellTag.kindIndex] at h15

/-- An action that is not a room's leaves the rooms alone, whether their rule takes it or not. -/
theorem rooms_kept {now : Turn} {a : Action} {signer : ActorId} {g : GovernanceState} (ha : ∀ x, a ≠ .room x) :
    (nextGovernance now a signer g).getD g = g := by
  unfold nextGovernance
  split
  · exact absurd rfl (ha _)
  · rfl
  · split <;> rfl

/-- **A deal action, from the call to the answer.** -/
theorem deal_answers {ctx : Env} {V B : Prop} [Decidable V] {st : LedgerAction} {a : DealAction} {position : Nat} (ha : st.action = .deal a)
    (h : Question ctx.toCallContext a.tag (Codec.dealAction.encodeFields a) st.signer.toNat position cs n V) (hv : ctx.value = 0) (hn : n ≤ 64)
    (hpos : position < 2 ^ 64) (hf : InWords (.deal a)) (O : Opens cs n read (admissionCells st) u)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (hb : B → ∀ r x, .balance r x ∈ admissionCells st → ∀ v, read (.balance r x) = some v → Canon (.balance r x) v)
    (hh : DrawAgrees a) :
    Enter prog ctx 0 ⟨[], .empty⟩ (Answers V B read st position) := by
  have small {i : Nat} (hi : i < n) : (cs i).1.1.toNat ≤ 30 := by rw [O.kind hi]; cases u i <;> simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind]
  have kinds {i : Nat} (hi : i < n) (h15 : 15 ≤ (u i).kindIndex) := (deal_values ha .empty _ (O.mem i hi) h15).1
  have canon {c : DealCells} (hd : DealDrew cs n c) : ∀ i < n, 15 ≤ (u i).kindIndex → (u i).kindIndex < 27 → Canon (u i) ⟨(cs i).2.toArray⟩ := fun i hi h15 h27 => by
    obtain ⟨c1, c2, ht⟩ := hd.taken hi
    rw [O.kind hi] at ht
    exact (takes_canon (kinds hi h15).1 h27 _ c1).1 ⟨c2, ht⟩
  have told {c : DealCells} {es : ExtendedState} (hd : DealDrew cs n c) (sound : ∀ t, Sound es t)
      (hv : ∀ i < n, 15 ≤ (u i).kindIndex → (u i).kindIndex < 27 → getCellValue es (u i) = ⟨(cs i).2.toArray⟩) :
      c = dealCellsOf es.deals st.signer a ∧ valuesOf cs n = (dealCellsOf es.deals st.signer a).values := by
    have hw : valuesOf cs n = (dealCellsOf es.deals st.signer a).values := funext fun m => by
      by_cases hm : m < 12
      · exact O.values hv (fun t ht h _ => (deal_values ha es t ht h).2) hm (deal_unnamed ha _)
      · refine valuesOf_at (fun i hi e => ?_) fun hm => deal_unnamed ha _ fun t ht => ?_
        · rw [O.kind hi] at e
          have := (kinds hi (by omega)).2
          omega
        · obtain ⟨i, hi, rfl⟩ := O.all t ht
          rw [← O.kind hi]; exact hm i hi
    refine ⟨hd.told (fun i hi h22 h27 => ?_) ?_ (fun m _ hm => deal_unnamed ha _ fun t ht => ?_), hw⟩
    · rw [O.kind hi] at h22 h27 ⊢
      exact bytes_inj ((hv i hi (by omega) h27).symm.trans (deal_values ha es _ (O.mem i hi) (by omega)).2)
    · constructor <;> cases a <;> intro x hx <;> first | exact sound (.deal _) x hx | exact sound (.juryPool _) x hx | simp [dealCellsOf] at hx
    · obtain ⟨i, hi, rfl⟩ := O.all t ht
      rw [← O.kind hi]; exact hm i hi
  rw [← ha] at hf
  refine deal_run h hv hn hpos rfl (ha ▸ hf) (fun hd => ?_) hh (fun i hi => ⟨(cs i).1.1.toNat, by have := small hi; omega, eq_word rfl⟩) hlen
    (fun i hi i' hi' e => ?_) ?_ ?_ (fun hV => kept_unfit (by rwa [ha])) (fun c hd => ?_) ?_
  · rw [ha] at hf
    cases a <;> first | exact hf | exact hd | exact ⟨hf.1, hd⟩
  · rw [O.kind hi, O.kind (by omega)] at e
    rw [O.kind hi]
    exact Nat.lt_of_not_le fun hk => O.apart i hi i' hi' (deals_once (.inr ⟨a, ha⟩) (O.mem i hi) (O.mem i' (by omega)) e hk)
  · intro hV i hi h15 h19 hs z
    rw [O.kind hi] at h15 h19
    have := (kinds hi h15).1; omega
  · intro hV i hi c hs z
    rw [O.kind hi] at hs
    obtain ⟨h22, h27⟩ : 22 ≤ (u i).kindIndex ∧ (u i).kindIndex < 27 := by
      refine ⟨Nat.le_of_not_lt fun h => ?_, Nat.lt_of_not_le fun h => ?_⟩ <;> exact hs c (by rw [DealTakes, ite_eq_left (by omega)])
    exact ⟨by rwa [ha], fun _ => no_state O hi (by omega) fun hc => let ⟨c', h⟩ := (takes_canon h22 h27 _ c).2 hc; hs c' h⟩
  · obtain ⟨es, -, sound, hv, -⟩ := state_of (G := (· < 27)) O (canon hd)
    obtain ⟨e, h⟩ := told hd sound hv
    rw [e, h]
  · intro hV c hd ok _ hok hl
    obtain ⟨es, he, sound, hv, -⟩ := state_of (G := (· < 27)) O (canon hd)
    obtain ⟨rfl, -⟩ := told hd sound hv
    refine ⟨True, ok, inferInstance, inferInstance, _, rfl, hl, iff_of_true trivial (by rwa [ha]),
      fun _ hB => ⟨O.canon hb (canon hd) hB, fun es' he' => ?_⟩⟩
    obtain rfl := he es' he'
    refine ⟨?_, fun t ht h15 h27 => ?_⟩
    · rw [hok, OlderTake, ← apply_dealCells, Option.isSome_map]
      simp [ha, nextSwaps, Action.swap?, nextDeals]
    · have k := (deal_values ha { es' with deals := (a.apply (turnOf position) st.signer es'.deals).getD es'.deals } t ht h15)
      have e : ((dealLaw (turnOf position) st.signer (dealCellsOf es'.deals st.signer a) a).getD (dealCellsOf es'.deals st.signer a)) =
          dealCellsOf ((a.apply (turnOf position) st.signer es'.deals).getD es'.deals) st.signer a := by
        rw [← apply_dealCells]; cases a.apply (turnOf position) st.signer es'.deals <;> rfl
      rw [e, ← k.2]
      have h22 := k.1
      cases t using CellTag.casesOn with
      | record k =>
        simp only [derivedCellValue, he', ha, Option.map_some, Records.after, ExtendedState.records, rooms_kept (a := .deal a) nofun]
        rfl
      | _ => simp [CellTag.kindIndex] at h22

end Knomosis.StepLaws
