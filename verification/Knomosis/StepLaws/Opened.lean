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
open LegalKernel.Authority (ExtendedState)

/-! ### One entry -/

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

section Entry
variable {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Encodable α] {P : α → Prop}

/-- An encoding is not empty. -/
theorem Coded.size (C : Coded P) (x : α) : ¬ (ByteArray.mk (Encodable.encode x).toArray).size = 0 := by
  intro h
  simp only [ByteArray.size, List.size_toArray, List.length_eq_zero_iff] at h
  exact C.ne x h

/-- What is written is read. -/
theorem Coded.entry_self (C : Coded P) (m : Std.TreeMap κ α cmp) (k : κ) {v : ByteArray} (h : Holds P v) :
    entryCellValue (writeEntry m k v)[k]? = v := by
  obtain ⟨o, ho, rfl⟩ := h
  cases o with
  | none => simp [writeEntry, entryCellValue, Std.TreeMap.getElem?_erase_self]
  | some x =>
    unfold writeEntry entryCellValue
    simp only [C.size x, ite_false, C.back x (ho x rfl), Std.TreeMap.getElem?_insert_self]

/-- What a map holds still satisfies `P`. -/
theorem Coded.entry_holds (C : Coded P) (m : Std.TreeMap κ α cmp) (k : κ) (v : ByteArray) (h : ∀ x, m[k]? = some x → P x) :
    ∀ x, (writeEntry m k v)[k]? = some x → P x := by
  intro x
  unfold writeEntry
  split
  · rw [Std.TreeMap.getElem?_erase_self]; exact nofun
  · split
    · next hd => rw [Std.TreeMap.getElem?_insert_self]; rintro ⟨⟩; exact C.only _ _ _ hd
    · exact h x

/-- The one entry without a key. -/
theorem Coded.option_self (C : Coded P) (o' : Option α) {v : ByteArray} (h : Holds P v) : entryCellValue (writeOption o' v) = v := by
  obtain ⟨o, ho, rfl⟩ := h
  cases o with
  | none => simp [writeOption, entryCellValue]
  | some x =>
    unfold writeOption entryCellValue
    simp only [C.size x, ite_false, C.back x (ho x rfl)]

/-- It still satisfies `P`. -/
theorem Coded.option_holds (C : Coded P) (o' : Option α) (v : ByteArray) (h : ∀ x, o' = some x → P x) :
    ∀ x, writeOption o' v = some x → P x := by
  intro x
  unfold writeOption
  split
  · exact nofun
  · split
    · next hd => rintro ⟨⟩; exact C.only _ _ _ hd
    · exact h x

end Entry

/-! ### The encodings of rooms, swaps and deals -/

/-- The parts of a reading that succeeded. -/
theorem read_bind {α β : Type} {x : Except DecodeError α} {f : α → Except DecodeError β} {y : β} (h : x.bind f = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A hash that was read is a hash. -/
theorem hash_only {l r : Stream} {x : ByteArray} (h : decodeHash l = .ok (x, r)) : x.size = 32 := by
  obtain ⟨⟨b, s⟩, -, h⟩ := read_bind h
  dsimp only at h
  split at h
  · cases h; assumption
  · cases h

/-- An amount that was read is one. -/
theorem amount_only {l r : Stream} {x : Nat} (h : decodeAmount l = .ok (x, r)) : x < 256 ^ 32 := by
  unfold decodeAmount cborAmountHeadDecode at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact natFromBytesLE_lt 32 _ _ _ h

/-- A small amount that was read is one. -/
theorem small_only {l r : Stream} {x : Nat} (h : decodeSmallAmount l = .ok (x, r)) : x < sizeLimit := by
  obtain ⟨⟨b, s⟩, -, h⟩ := read_bind h
  dsimp only at h
  split at h
  · cases h; assumption
  · cases h

/-- A room. -/
theorem coded_room : Coded Encoding.Room.fieldsBounded where
  ne x := by simp [Encodable.encode, cborHeadEncode]
  back x h := by simpa using room_roundtrip x [] h
  only l r x h := by
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    cases h
    exact hash_only h1

/-- A turn. -/
theorem coded_turn : Coded fun _ : Turn => True where
  ne x := by simp [Encodable.encode, cborHeadEncode]
  back x _ := by simpa using uInt64_roundtrip x []
  only _ _ _ _ := trivial

/-- A choice. -/
theorem coded_choice : Coded fun _ : Choice => True where
  ne x := by simp [Encodable.encode, cborHeadEncode]
  back x _ := by simpa using choice_roundtrip x []
  only _ _ _ _ := trivial

/-- Terms that were read are ones. -/
theorem terms_only {l r : Stream} {x : DealTerms} (h : Encodable.decode l = .ok (x, r)) : DealTerms.fieldsBounded x := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, h2, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, h3, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, h4, h⟩ := read_bind h
  cases h
  exact ⟨hash_only h1, small_only h2, small_only h3, small_only h4⟩

/-- An effect that was read is one. -/
theorem effect_only {l r : Stream} {x : Effect} (h : Encodable.decode l = .ok (x, r)) : Encoding.Effect.fieldsBounded x := by
  obtain ⟨⟨n, _⟩, -, h⟩ := read_bind h
  dsimp only at h
  split at h
  · obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    cases h
    exact hash_only h1
  · obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    cases h
    trivial
  · obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
    cases h
    exact amount_only h1
  · obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
    cases h
    exact terms_only h1
  · cases h

/-- A proposal. -/
theorem coded_proposal : Coded fun p : Proposal => Encoding.Effect.fieldsBounded p.effect where
  ne x := by cases x with | mk e => cases e <;> simp [Encodable.encode, cborHeadEncode]
  back x h := by simpa using proposal_roundtrip x [] h
  only l r x h := by
    obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    cases h
    exact effect_only h1

/-- A round's four amounts that were read are small. -/
theorem round_only {l r : Stream} {x : Round} (h : Encodable.decode l = .ok (x, r)) : Encoding.Round.fieldsBounded x := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, h2, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, h3, h⟩ := read_bind h
  obtain ⟨⟨_, _⟩, h4, h⟩ := read_bind h
  cases h
  exact ⟨small_only h1, small_only h2, small_only h3, small_only h4⟩

/-- The pool. -/
theorem coded_pool : Coded Encoding.Pool.fieldsBounded where
  ne x := by simp [Encodable.encode, cborHeadEncode]
  back x h := by simpa using pool_roundtrip x [] h
  only l r x h := by
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, h2, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, h3, h⟩ := read_bind h
    cases h
    exact ⟨round_only h1, amount_only h2, amount_only h3⟩

/-- A round's record. -/
theorem coded_round : Coded fun r : RoundRecord => Encoding.Round.fieldsBounded r.round where
  ne x := by simp [Encodable.encode, encodeAmount, cborAmountHeadEncode]
  back x h := by simpa using roundRecord_roundtrip x [] h
  only l r x h := by
    obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    cases h
    exact round_only h1

/-- An order. -/
theorem coded_order : Coded fun o : Order => o.amount < sizeLimit where
  ne x := by simp [Encodable.encode, encodeAmount, cborAmountHeadEncode]
  back x h := by simpa using order_roundtrip x [] h
  only l r x h := by
    obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
    cases h
    exact small_only h1

/-- A jury pool. -/
theorem coded_juryPool : Coded JuryPool.fieldsBounded where
  ne x := by simp [Encodable.encode, cborHeadEncode]
  back x h := by simpa using juryPool_roundtrip x [] h
  only l r x h := by
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, h2, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, h3, h⟩ := read_bind h
    cases h
    exact ⟨small_only h1, small_only h2, small_only h3⟩

/-- A juror's place. -/
theorem coded_place : Coded fun _ : Place => True where
  ne x := by simp [Encodable.encode, cborHeadEncode]
  back x _ := by simpa using place_roundtrip x []
  only _ _ _ _ := trivial

/-- A side. -/
theorem coded_side : Coded fun _ : Side => True where
  ne x := by simp [Encodable.encode, cborHeadEncode]
  back x _ := by simpa using side_roundtrip x []
  only _ _ _ _ := trivial

/-- An offer that was read is small. -/
theorem offer_only {l r : Stream} {x : Option Nat} (h : decodeOffer l = .ok (x, r)) : ∀ a ∈ x, a < sizeLimit := by
  obtain ⟨⟨n, s⟩, -, h⟩ := read_bind h
  dsimp only at h
  split at h
  · cases h; exact nofun
  · split at h
    · next h0 h1 =>
      cases h; rintro a ⟨⟩; omega
    · cases h

/-- A deal. -/
theorem coded_deal : Coded Deal.fieldsBounded where
  ne x := by simp [Encodable.encode, cborHeadEncode]
  back x h := by simpa using deal_roundtrip x [] h
  only l r x h := by
    obtain ⟨⟨_, _⟩, h1, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, h2, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, h3, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    obtain ⟨⟨_, _⟩, -, h⟩ := read_bind h
    cases h
    exact ⟨terms_only h1, offer_only h2, offer_only h3⟩

/-! ### A cell -/

/-- A value that a cell of a room, a swap, a deal or a balance may hold. -/
def Canon : CellTag → ByteArray → Prop
  | .balance _ _ => fun v => ∃ n < 256 ^ 32, v = amountCellValue n
  | .room _ => Holds Encoding.Room.fieldsBounded
  | .role _ _ => Holds fun _ : Turn => True
  | .proposal _ _ => Holds fun p : Proposal => Encoding.Effect.fieldsBounded p.effect
  | .vote _ _ _ => Holds fun _ : Choice => True
  | .swapPool => Holds Encoding.Pool.fieldsBounded
  | .swapRound _ => Holds fun r : RoundRecord => Encoding.Round.fieldsBounded r.round
  | .swapOrder _ _ _ => Holds fun o : Order => o.amount < sizeLimit
  | .juryPool _ => Holds JuryPool.fieldsBounded
  | .juryPlace _ _ => Holds fun _ : Place => True
  | .dealCount _ => Holds fun _ : Turn => True
  | .deal _ => Holds Deal.fieldsBounded
  | .ballot _ _ => Holds fun _ : Side => True
  | _ => fun _ => True

/-- What is written to such a cell is read. -/
theorem cell_self {t : CellTag} {v : ByteArray} (ht : t.isRead = true) (h : Canon t v) (es : ExtendedState) :
    getCellValue (setCell es t v) t = v := by
  cases t with
  | balance r a =>
    obtain ⟨n, hn, rfl⟩ := h
    have : decodeAmount (amountCellValue n).data.toList = .ok (n, []) := by
      simpa [amountCellValue] using amount_roundtrip_empty n hn
    rw [getCellValue_balance]
    simp only [setCell, this, LegalKernel.getBalance_setBalance_same]
  | room => exact coded_room.entry_self _ _ h
  | role => exact coded_turn.entry_self _ _ h
  | proposal => exact coded_proposal.entry_self _ _ h
  | vote => exact coded_choice.entry_self _ _ h
  | swapPool => exact coded_pool.option_self _ h
  | swapRound => exact coded_round.entry_self _ _ h
  | swapOrder => exact coded_order.entry_self _ _ h
  | juryPool => exact coded_juryPool.entry_self _ _ h
  | juryPlace => exact coded_place.entry_self _ _ h
  | dealCount => exact coded_turn.entry_self _ _ h
  | deal => exact coded_deal.entry_self _ _ h
  | ballot => exact coded_side.entry_self _ _ h
  | _ => cases ht

/-- A state whose rooms, swaps, deals and balances can be encoded. -/
def Sound (es : ExtendedState) : CellTag → Prop
  | .balance r a => getBalance es.base r a < 256 ^ 32
  | .room r => ∀ x, es.governance.room? r = some x → Encoding.Room.fieldsBounded x
  | .proposal r n => ∀ x, es.governance.proposal? r n = some x → Encoding.Effect.fieldsBounded x.effect
  | .swapPool => ∀ x, es.swaps.pool = some x → Encoding.Pool.fieldsBounded x
  | .swapRound n => ∀ x, es.swaps.round? n = some x → Encoding.Round.fieldsBounded x.round
  | .swapOrder n r a => ∀ x, es.swaps.order? n r a = some x → x.amount < sizeLimit
  | .juryPool p => ∀ x, es.deals.pool? p = some x → JuryPool.fieldsBounded x
  | .deal d => ∀ x, es.deals.deal? d = some x → Deal.fieldsBounded x
  | _ => True

/-- Its cells may hold what they hold. -/
theorem Sound.canon {es : ExtendedState} {t : CellTag} (h : Sound es t) : Canon t (getCellValue es t) := by
  cases t with
  | balance r a => exact ⟨_, h, getCellValue_balance ..⟩
  | room | proposal | swapPool | swapRound | swapOrder | juryPool | deal => exact ⟨_, h, rfl⟩
  | role | vote | juryPlace | dealCount | ballot => exact ⟨_, fun _ _ => trivial, rfl⟩
  | _ => trivial

/-- What a state holds depends on its cell alone. -/
theorem sound_iff (es es' : ExtendedState) (t : CellTag) (h : cellDatum es t = cellDatum es' t) : Sound es t ↔ Sound es' t := by
  cases t <;> simp only [cellDatum, CellDatum.amount.injEq, CellDatum.room.injEq, CellDatum.proposal.injEq, CellDatum.pool.injEq,
    CellDatum.round.injEq, CellDatum.order.injEq, CellDatum.juryPool.injEq, CellDatum.deal.injEq] at h <;> simp only [Sound, h]

/-- It stays when a cell is written. -/
theorem Sound.set {es : ExtendedState} (h : ∀ t, Sound es t) (t : CellTag) (v : ByteArray) : ∀ u, Sound (setCell es t v) u := by
  intro u
  by_cases e : u = t
  · subst e
    have hc := h u
    cases u with
    | balance r a =>
      simp only [setCell]
      split
      · next n _ hd => simp only [Sound, LegalKernel.getBalance_setBalance_same]; exact amount_only hd
      · exact hc
    | room => exact coded_room.entry_holds _ _ _ hc
    | proposal => exact coded_proposal.entry_holds _ _ _ hc
    | swapPool => exact coded_pool.option_holds _ _ hc
    | swapRound => exact coded_round.entry_holds _ _ _ hc
    | swapOrder => exact coded_order.entry_holds _ _ _ hc
    | juryPool => exact coded_juryPool.entry_holds _ _ _ hc
    | deal => exact coded_deal.entry_holds _ _ _ hc
    | _ => trivial
  · exact (sound_iff _ _ _ (cellDatum_setCell_ne _ _ _ _ e)).2 (h u)

/-- The empty state is such a state. -/
theorem sound_empty (t : CellTag) : Sound .empty t := by
  cases t with
  | balance r a => exact (by decide : 0 < 256 ^ 32)
  | room | proposal | swapPool | swapRound | swapOrder | juryPool | deal =>
    simp [Sound, ExtendedState.empty, GovernanceState.room?, GovernanceState.proposal?, SwapState.round?, SwapState.order?,
      GovernanceState.empty, SwapState.empty, Deals.DealState.pool?, Deals.DealState.deal?, Deals.DealState.empty]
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
