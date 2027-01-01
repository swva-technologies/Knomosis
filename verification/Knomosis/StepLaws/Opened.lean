-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Stored

/-!
Knomosis.StepLaws.Opened: when the opened cells of a step make a state, and
what that state holds (MV.1e).
-/

namespace Knomosis.StepLaws

open LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance LegalKernel.Swaps
open LegalKernel.Deals (JuryPool Place JuryRound Deal DealTerms Side)
open LegalKernel.Authority (ExtendedState Records)

/-! ### One entry -/

/-- The bytes of a record that may be absent (`Records.bytes`), by what it is. -/
def entryCellValue {α : Type} [Encodable α] (o : Option α) : ByteArray :=
  o.elim .empty fun x => ⟨(Encodable.encode x).toArray⟩

/-- A value that encodes nothing, or something that satisfies `P`. -/
def Holds {α : Type} [Encodable α] (P : α → Prop) (v : ByteArray) : Prop :=
  ∃ o : Option α, (∀ x, o = some x → P x) ∧ v = entryCellValue o

/-- An encoding that reads back, that is never empty, and that is read only as what satisfies `P`. -/
structure Coded {α : Type} [Encodable α] (P : α → Prop) : Prop where
  /-- It is not empty. -/
  ne : ∀ x : α, Encodable.encode x ≠ []
  /-- It reads back. -/
  back : ∀ x : α, P x → Encodable.decode (Encodable.encode x) = .ok (x, [])
  /-- What is read satisfies `P`. -/
  only : ∀ (l r : Stream) (x : α), Encodable.decode l = .ok (x, r) → P x

/-! ### The encodings of rooms, swaps and deals -/

export Encoding.Codec (read_bind)

/-- What a codec has to satisfy is what it was built with. -/
theorem Coded.of {α : Type} (c : Codec α) (h : 0 < c.minLength := by decide) : @Coded α c.toEncodable c.Fits :=
  @Coded.mk α c.toEncodable _ (c.ne_nil h) c.decode_encode fun _ _ _ => c.fits

/-- A room. -/
theorem coded_room : Coded Encoding.Room.fieldsBounded := .of Codec.room

/-- A turn. -/
theorem coded_turn : Coded fun _ : Turn => True where
  ne x := by simp [Encodable.encode, cborHeadEncode]
  back x _ := by simpa using uInt64_roundtrip x []
  only _ _ _ _ := trivial

/-- A choice. -/
theorem coded_choice : Coded fun _ : Choice => True := .of Codec.vote

/-- A proposal. -/
theorem coded_proposal : Coded fun p : Proposal => Encoding.Effect.fieldsBounded p.effect := .of Codec.proposal

/-- The pool. -/
theorem coded_pool : Coded Encoding.Pool.fieldsBounded := .of Codec.pool

/-- A round's record. -/
theorem coded_round : Coded fun r : RoundRecord => Encoding.Round.fieldsBounded r.round := .of Codec.roundRecord

/-- An order. -/
theorem coded_order : Coded fun o : Order => o.amount < sizeLimit := .of Codec.order

/-- A jury pool. -/
theorem coded_juryPool : Coded JuryPool.fieldsBounded := .of Codec.juryPool

/-- A juror's place. -/
theorem coded_place : Coded fun _ : Place => True := .of Codec.place

/-- A side. -/
theorem coded_side : Coded fun _ : Side => True := .of Codec.side

/-- A deal. -/
theorem coded_deal : Coded Deal.fieldsBounded := .of Codec.deal

/-! ### A cell -/

/-- A value that a cell of a room, a swap, a deal or a balance may hold. -/
def Canon : CellTag → ByteArray → Prop
  | .balance _ _ => fun v => ∃ n < 256 ^ 32, v = amountCellValue n
  | .record k => fun v => ∃ o : Option k.Value, (∀ x, o = some x → k.codec.Fits x) ∧ v = Records.bytes o
  | _ => fun _ => True

/-- What is written to such a cell is read. -/
theorem cell_self {t : CellTag} {v : ByteArray} (ht : t.isRead = true) (h : Canon t v) (es : ExtendedState) :
    getCellValue (setCell es t v) t = v := by
  cases t using CellTag.casesOn with
  | balance r a =>
    obtain ⟨n, hn, rfl⟩ := h
    have : decodeAmount (amountCellValue n).data.toList = .ok (n, []) := by
      simpa [amountCellValue] using amount_roundtrip_empty n hn
    rw [getCellValue_balance]
    simp only [setCell, this, LegalKernel.getBalance_setBalance_same]
  | record k =>
    obtain ⟨o, ho, rfl⟩ := h
    exact congrArg Records.bytes (es.records.get_write_bytes o ho)
  | _ => cases ht

/-- A state whose rooms, swaps, deals and balances can be encoded. -/
def Sound (es : ExtendedState) : CellTag → Prop
  | .balance r a => getBalance es.base r a < 256 ^ 32
  | .record k => ∀ x, es.records.get k = some x → k.codec.Fits x
  | _ => True

/-- Its cells may hold what they hold. -/
theorem Sound.canon {es : ExtendedState} {t : CellTag} (h : Sound es t) : Canon t (getCellValue es t) := by
  cases t using CellTag.casesOn with
  | balance r a => exact ⟨_, h, getCellValue_balance ..⟩
  | record k => exact ⟨_, h, rfl⟩
  | _ => trivial

/-- What a state holds depends on its cell alone. -/
theorem sound_iff (es es' : ExtendedState) (t : CellTag) (h : cellDatum es t = cellDatum es' t) : Sound es t ↔ Sound es' t := by
  cases t using CellTag.casesOn <;>
    simp only [cellDatum, CellDatum.amount.injEq, CellDatum.record.injEq, heq_eq_eq, true_and] at h <;> simp only [Sound, h]

/-- It stays when a cell is written. -/
theorem Sound.set {es : ExtendedState} (h : ∀ t, Sound es t) (t : CellTag) (v : ByteArray) : ∀ u, Sound (setCell es t v) u := by
  intro u
  by_cases e : u = t
  · subst e
    have hc := h u
    cases u using CellTag.casesOn with
    | balance r a =>
      simp only [setCell]
      split
      · next n _ hd => simp only [Sound, LegalKernel.getBalance_setBalance_same]; exact Codec.amount.fits hd
      · exact hc
    | record k =>
      intro x
      show (es.records.write k v).get k = some x → _
      unfold Records.write
      split
      · rw [Records.get_set_self]; exact nofun
      · split
        · next hd => rw [Records.get_set_self]; rintro ⟨⟩; exact k.codec.fits hd
        · exact hc x
    | _ => trivial
  · exact (sound_iff _ _ _ (cellDatum_setCell_ne _ _ _ _ e)).2 (h u)

/-- The empty state is such a state. -/
theorem sound_empty (t : CellTag) : Sound .empty t := by
  cases t using CellTag.casesOn with
  | balance r a => exact (by decide : 0 < 256 ^ 32)
  | record k => cases k <;> exact nofun
  | _ => trivial

/-! ### The state -/

/-- It stays when cells are written. -/
theorem Sound.writes {es : ExtendedState} (h : ∀ t, Sound es t) (cells : List CellWrite) : ∀ t, Sound (applyCellWrites es cells) t := by
  induction cells generalizing es with
  | nil => exact h
  | cons c cells ih => exact ih (Sound.set h c.1 c.2)

/-- A cell that several writes give one value has it. -/
theorem writes_self {read : CellValueReader} {t : CellTag} {v : ByteArray} (ht : t.isRead = true) (hv : read t = some v) (hc : Canon t v) :
    ∀ (cells : List CellWrite) (es : ExtendedState), (∀ c ∈ cells, read c.1 = some c.2) →
      (t ∈ cells.map Prod.fst ∨ getCellValue es t = v) → getCellValue (applyCellWrites es cells) t = v := by
  intro cells
  induction cells with
  | nil => intro es _ h; exact h.resolve_left List.not_mem_nil
  | cons c cells ih =>
    obtain ⟨u, w⟩ := c
    intro es hr h
    refine ih _ (fun c hc => hr c (List.mem_cons_of_mem _ hc)) ?_
    by_cases e : t = u
    · subst e
      obtain rfl : w = v := Option.some.inj ((hr (t, w) List.mem_cons_self).symm.trans hv)
      exact .inr (cell_self ht hc es)
    · refine h.imp (fun h => (List.mem_cons.1 h).resolve_left e) fun h => ?_
      rw [getCellValue_setCell_ne _ _ _ _ e, h]

/-- The cells, read. -/
theorem mapM_some {read : CellValueReader} {ts : List CellTag} {cells : List CellWrite}
    (h : ts.mapM (fun t => (read t).map (t, ·)) = some cells) : cells.map Prod.fst = ts ∧ ∀ c ∈ cells, read c.1 = some c.2 := by
  induction ts generalizing cells with
  | nil => cases h; exact ⟨rfl, nofun⟩
  | cons t ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨c, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨cs, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨v, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨h4, h5⟩ := ih h2
    exact ⟨by rw [List.map_cons, h4], List.forall_mem_cons.2 ⟨h3, h5⟩⟩

/-- They can be read when each is there. -/
theorem mapM_of {read : CellValueReader} {ts : List CellTag} (h : ∀ t ∈ ts, ∃ v, read t = some v) :
    ∃ cells : List CellWrite, ts.mapM (fun t => (read t).map (t, ·)) = some cells := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
    obtain ⟨v, hv⟩ := h t List.mem_cons_self
    obtain ⟨cs, hcs⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    exact ⟨(t, v) :: cs, by rw [List.mapM_cons, hv, hcs]; rfl⟩

/-- **What the state holds** is what was read. -/
theorem opened_read {read : CellValueReader} {ts : List CellTag} {es : ExtendedState} (h : openedState read ts = some es) :
    ∀ t ∈ ts, ∃ v, read t = some v ∧ (t.isRead = true → Canon t v ∧ getCellValue es t = v) := by
  obtain ⟨cells, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨h2, h3⟩ := mapM_some h1
  dsimp only at h
  split at h
  · next ha =>
    cases h
    intro t ht
    obtain ⟨⟨u, v⟩, hc, rfl⟩ := List.mem_map.1 (h2 ▸ ht)
    refine ⟨v, h3 _ hc, fun hr => ?_⟩
    have := List.all_eq_true.1 ha _ hc
    simp only [show u.isRead = true from hr, Bool.not_true, Bool.false_or, beq_iff_eq] at this
    exact ⟨this ▸ (Sound.writes sound_empty cells _).canon, this⟩
  · cases h

/-- **The opened cells make a state** when each is there, and those of rooms, swaps, deals and balances hold encodings. -/
theorem opened_of {read : CellValueReader} {ts : List CellTag} (h : ∀ t ∈ ts, ∃ v, read t = some v ∧ (t.isRead = true → Canon t v)) :
    ∃ es, openedState read ts = some es := by
  obtain ⟨cells, hc⟩ := mapM_of fun t ht => (h t ht).imp fun _ h => h.1
  obtain ⟨h2, h3⟩ := mapM_some hc
  refine ⟨applyCellWrites .empty cells, ?_⟩
  unfold openedState
  rw [hc]
  refine ite_eq_left (List.all_eq_true.2 fun ⟨t, v⟩ hm => ?_)
  by_cases hr : t.isRead = true
  · have ht : t ∈ cells.map Prod.fst := List.mem_map.2 ⟨_, hm, rfl⟩
    obtain ⟨w, hw, hcw⟩ := h t (h2 ▸ ht)
    obtain rfl : v = w := Option.some.inj ((h3 _ hm).symm.trans hw)
    simp only [hr, Bool.not_true, Bool.false_or, beq_iff_eq]
    exact writes_self hr hw (hcw hr) cells .empty h3 (.inl ht)
  · simp [hr]

end Knomosis.StepLaws
