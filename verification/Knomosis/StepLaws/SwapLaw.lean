-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.OrderLaw
import Knomosis.StepLaws.SwapRules

/-!
Knomosis.StepLaws.SwapLaw: a swap action, from the opened cells of a step to an
answer that keeps to the specification (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Swaps
open LegalKernel.Authority LegalKernel.Runtime LegalKernel.Bridge LegalKernel.FaultProof.StepVMCoherence
open Knomosis.StepVMRoot hiding prog code

variable {cs : Nat → Raw × Bytes} {n : Nat} {read : CellValueReader} {ts : List CellTag} {u : Nat → CellTag}

/-- What an action opens of the swaps: the pool, its round and its order. -/
def openedOf (s : SwapState) (signer : ActorId) : SwapAction → Option Pool × Option RoundRecord × Option Order
  | .order number source _ _ => (s.pool, s.round? number, s.order? number source signer)
  | .settle number source account _ => (s.pool, s.round? number, s.order? number source account)

/-- The sixteen values of the contract; a swap action opens the last three. -/
def swapValues (d : Option Pool × Option RoundRecord × Option Order) : Nat → List UInt8
  | 4 => cellBytes d.1
  | 5 => cellBytes d.2.1
  | 6 => cellBytes d.2.2
  | _ => []

/-- **What the cells of a swap action hold in a state** is what the contract calls their values. -/
theorem swap_values {st : LedgerAction} {a : SwapAction} (ha : st.action = .swap a) (es : ExtendedState) :
    ∀ t ∈ admissionCells st, 15 ≤ t.kindIndex → 19 ≤ t.kindIndex ∧ t.kindIndex ≤ 21 ∧
      getCellValue es t = ⟨(swapValues (openedOf es.swaps st.signer a) (t.kindIndex - 15)).toArray⟩ := by
  intro t ht hk
  simp only [admissionCells, ha, Action.writeCells, Action.readCells] at ht
  cases a <;>
    simp only [SwapAction.writeCells, SwapAction.readCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
    casesm* _ ∨ _ <;> subst_vars <;> first
      | exact ⟨by simp [CellTag.kindIndex, RecordKey.kind], by simp [CellTag.kindIndex, RecordKey.kind], entry_bytes _⟩
      | exact absurd hk (by simp [CellTag.kindIndex])

/-- A value that no cell gives is empty. -/
theorem swap_unnamed {st : LedgerAction} {a : SwapAction} (ha : st.action = .swap a) (s : SwapState) {m : Nat}
    (h : ∀ t ∈ admissionCells st, t.kindIndex ≠ 15 + m) : swapValues (openedOf s st.signer a) m = [] := by
  simp only [admissionCells, ha, Action.writeCells, Action.readCells] at h
  match m with
  | 4 | 5 | 6 =>
    cases a <;> simp [SwapAction.writeCells, SwapAction.readCells, CellTag.kindIndex, RecordKey.kind] at h
  | 0 | 1 | 2 | 3 => rfl
  | m + 7 => rfl

/-- **A swap cell that the contract lets pass** is one, and only those. -/
theorem draft_canon {t : CellTag} (h : 19 ≤ t.kindIndex) (h' : t.kindIndex ≤ 21) (v : List UInt8) (d : Pool × RoundRecord × Nat) :
    (∃ d', Takes t.kindIndex v d d') ↔ Canon t ⟨v.toArray⟩ := by
  have e {α : Type} [Encodable α] (o : Option α) : v = cellBytes o ↔ (⟨v.toArray⟩ : ByteArray) = entryCellValue o := by
    rw [entry_bytes]
    exact ⟨fun h => by rw [h], fun h => bytes_inj h⟩
  have held {α : Type} [Encodable α] {P : α → Prop} : Holds P ⟨v.toArray⟩ ↔ v = [] ∨ ∃ x, P x ∧ v = Encodable.encode x := by
    constructor
    · rintro ⟨o, ho, hv⟩
      cases o with
      | none => exact .inl ((e none).2 hv)
      | some x => exact .inr ⟨x, ho x rfl, (e (some x)).2 hv⟩
    · rintro (h | ⟨x, hx, h⟩)
      · exact ⟨none, nofun, (e none).1 h⟩
      · exact ⟨some x, fun y hy => Option.some.inj hy ▸ hx, (e (some x)).1 h⟩
  by_cases hv : v = []
  · refine ⟨fun _ => ?_, fun _ => ⟨d, by unfold Takes; rw [ite_eq_left (.inr hv)]⟩⟩
    cases t <;> first
      | exact held.2 (.inl hv)
      | simp [CellTag.kindIndex, RecordKey.kind] at h
  · cases t with
    | swapPool | swapRound | swapOrder =>
      first
        | refine Iff.trans ?_ (held (P := Encoding.Pool.fieldsBounded)).symm
        | refine Iff.trans ?_ (held (P := fun r : RoundRecord => Encoding.Round.fieldsBounded r.round)).symm
        | refine Iff.trans ?_ (held (P := fun o : Order => o.amount < sizeLimit)).symm
      simp only [Takes, CellTag.kindIndex, RecordKey.kind, hv, false_or, or_false, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false]
      exact ⟨fun ⟨_, x, h1, h2, _⟩ => ⟨x, h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨_, x, h1, h2, rfl⟩⟩
    | _ => simp [CellTag.kindIndex, RecordKey.kind] at h h'

/-- What the opened things have to be. -/
structure Bounded (d : Option Pool × Option RoundRecord × Option Order) : Prop where
  /-- The pool. -/
  pool : ∀ x, d.1 = some x → Encoding.Pool.fieldsBounded x
  /-- The round. -/
  round : ∀ x, d.2.1 = some x → Encoding.Round.fieldsBounded x.round
  /-- The order. -/
  order : ∀ x, d.2.2 = some x → x.amount < sizeLimit

/-- **What the contract has drawn** after the first `i` cells: each part is the state's, or no cell has given it yet. -/
theorem drew_part {d : Option Pool × Option RoundRecord × Option Order} (hb : Bounded d) (h : ∀ i < n, 19 ≤ (cs i).1.1.toNat → (cs i).1.1.toNat ≤ 21 ∧
    (cs i).2 = swapValues d ((cs i).1.1.toNat - 15)) : ∀ i ≤ n, ∀ e, Drew cs i e →
      (e.1 = poolOf d.1 ∨ e.1 = poolOf none ∧ ∀ l < i, (cs l).1.1.toNat ≠ 19) ∧ (e.2.1 = recordOf d.2.1 ∨ e.2.1 = recordOf none ∧ ∀ l < i, (cs l).1.1.toNat ≠ 20) ∧
        (e.2.2 = paidOf d.2.2 ∨ e.2.2 = paidOf none ∧ ∀ l < i, (cs l).1.1.toNat ≠ 21) := by
  obtain ⟨o1, o2, o3⟩ := d
  obtain ⟨b1, b2, b3⟩ := hb
  have more {A B : Prop} {k i : Nat} (h1 : (cs i).1.1.toNat ≠ k) (h : A ∨ B ∧ ∀ l < i, (cs l).1.1.toNat ≠ k) : A ∨ B ∧ ∀ l < i + 1, (cs l).1.1.toNat ≠ k :=
    h.imp_right fun ⟨h, h2⟩ => ⟨h, fun l hl => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · exact h2 l hl
      · exact h1⟩
  intro i
  induction i with
  | zero => rintro - e rfl; exact ⟨.inr ⟨rfl, nofun⟩, .inr ⟨rfl, nofun⟩, .inr ⟨rfl, nofun⟩⟩
  | succ i ih =>
    rintro hi e' ⟨e, he, ht⟩
    obtain ⟨i1, i2, i3⟩ := ih (by omega) e he
    by_cases h19 : 19 ≤ (cs i).1.1.toNat
    · obtain ⟨h21, hv⟩ := h i (by omega) h19
      obtain hk | hk | hk : (cs i).1.1.toNat = 19 ∨ (cs i).1.1.toNat = 20 ∨ (cs i).1.1.toNat = 21 := by omega
      · rw [hk] at hv ht
        have n2 := more (k := 20) (by omega) i2
        have n3 := more (k := 21) (by omega) i3
        have hv : (cs i).2 = cellBytes o1 := hv
        cases o1 with
        | none =>
          rw [Takes, ite_eq_left (.inr hv)] at ht
          subst ht
          exact ⟨.inl (i1.elim id (·.1)), n2, n3⟩
        | some x =>
          rw [Takes, ite_eq_right (by rw [hv]; exact fun h => h.elim (by decide) (coded_pool.ne x)), ite_eq_left rfl] at ht
          obtain ⟨y, hy, hxy, rfl⟩ := ht
          exact ⟨.inl (coded_pool.inj hy (b1 x rfl) (hxy.symm.trans hv)), n2, n3⟩
      · rw [hk] at hv ht
        have n1 := more (k := 19) (by omega) i1
        have n3 := more (k := 21) (by omega) i3
        have hv : (cs i).2 = cellBytes o2 := hv
        cases o2 with
        | none =>
          rw [Takes, ite_eq_left (.inr hv)] at ht
          subst ht
          exact ⟨n1, .inl (i2.elim id (·.1)), n3⟩
        | some x =>
          rw [Takes, ite_eq_right (by rw [hv]; exact fun h => h.elim (by decide) (coded_round.ne x)), ite_eq_right (by decide), ite_eq_left rfl] at ht
          obtain ⟨y, hy, hxy, rfl⟩ := ht
          exact ⟨n1, .inl (coded_round.inj hy (b2 x rfl) (hxy.symm.trans hv)), n3⟩
      · rw [hk] at hv ht
        have n1 := more (k := 19) (by omega) i1
        have n2 := more (k := 20) (by omega) i2
        have hv : (cs i).2 = cellBytes o3 := hv
        cases o3 with
        | none =>
          rw [Takes, ite_eq_left (.inr hv)] at ht
          subst ht
          exact ⟨n1, n2, .inl (i3.elim id (·.1))⟩
        | some x =>
          rw [Takes, ite_eq_right (by rw [hv]; exact fun h => h.elim (by decide) (coded_order.ne x)), ite_eq_right (by decide), ite_eq_right (by decide)] at ht
          obtain ⟨y, hy, hxy, rfl⟩ := ht
          exact ⟨n1, n2, .inl (congrArg Order.amount (coded_order.inj hy (b3 x rfl) (hxy.symm.trans hv)))⟩
    · rw [Takes, ite_eq_left (.inl (by omega))] at ht
      subst ht
      exact ⟨more (k := 19) (by omega) i1, more (k := 20) (by omega) i2,
        more (k := 21) (by omega) i3⟩

/-- Every cell that was read could be. -/
theorem Drew.takes : ∀ {i : Nat} {e : Pool × RoundRecord × Nat}, Drew cs i e → ∀ l < i, ∃ d d', Takes (cs l).1.1.toNat (cs l).2 d d'
  | 0, _, _, _, hl => absurd hl (Nat.not_lt_zero _)
  | i + 1, _, ⟨d, hd, ht⟩, l, hl => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · exact hd.takes l hl
    · exact ⟨d, _, ht⟩

/-- A cell that is there is there a first time. -/
theorem first_one {p : Nat → Prop} : ∀ {i : Nat}, p i → ∃ j ≤ i, p j ∧ ∀ l < j, ¬ p l := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro h
    by_cases e : ∃ l < i, p l
    · obtain ⟨l, hl, hp⟩ := e
      obtain ⟨j, h1, h2⟩ := ih l hl hp
      exact ⟨j, by omega, h2⟩
    · exact ⟨i, Nat.le_refl _, h, fun l hl hp => e ⟨l, hl, hp⟩⟩

/-- The encoding of a balance reads back. -/
theorem amountOf_self {k : Nat} (h : k < 256 ^ 32) : amountOf (encodeAmount k) = some k := by
  have := amount_roundtrip k [] h
  rw [List.append_nil] at this
  rw [amountOf, this]

section Action
variable {st : LedgerAction} {a : SwapAction} {position : Nat}

/-- The kind of a cell of the swaps. -/
theorem swap_kind (ha : st.action = .swap a) (O : Opens cs n read (admissionCells st) u) {i : Nat} (hi : i < n) (h : 15 ≤ (cs i).1.1.toNat) :
    19 ≤ (u i).kindIndex ∧ (u i).kindIndex ≤ 21 := by
  rw [O.kind hi] at h
  obtain ⟨h1, h2, -⟩ := swap_values ha .empty _ (O.mem i hi) h
  exact ⟨h1, h2⟩

/-- **No state** if a balance cannot be read. -/
theorem swap_bad (O : Opens cs n read (admissionCells st) u) {i : Nat} (hi : i < n) (h0 : (cs i).1.1.toNat = 0) (h : amountOf (cs i).2 = none) :
    openedState read (admissionCells st) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun es he => ?_
  obtain ⟨v, h1, h2⟩ := opened_read he _ (O.mem i hi)
  obtain rfl := Option.some.inj ((O.value i hi).symm.trans h1)
  rw [O.kind hi] at h0
  cases hu : u i with
  | balance r x =>
    rw [hu] at h2
    obtain ⟨k, hk, e⟩ := (h2 rfl).1
    rw [bytes_inj e, amountOf_self hk] at h
    cases h
  | _ => rw [hu] at h0; simp [CellTag.kindIndex, RecordKey.kind] at h0

/-- Nor if the pool, the round or the order cannot. -/
theorem swap_no (ha : st.action = .swap a) (O : Opens cs n read (admissionCells st) u) {i : Nat} (hi : i < n) {d : Pool × RoundRecord × Nat}
    (h : ∀ d', ¬ Takes (cs i).1.1.toNat (cs i).2 d d') : openedState read (admissionCells st) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun es he => ?_
  by_cases h15 : 15 ≤ (cs i).1.1.toNat
  · have h19 := swap_kind ha O hi h15
    obtain ⟨v, h1, h2⟩ := opened_read he _ (O.mem i hi)
    obtain rfl := Option.some.inj ((O.value i hi).symm.trans h1)
    rw [O.kind hi] at h
    obtain ⟨d', hd⟩ := (draft_canon h19.1 h19.2 _ d).2 (h2 (isRead_of (by omega))).1
    exact h d' hd
  · exact h d (by rw [Takes, ite_eq_left (.inl (by omega))])

/-- **A state** if they all can. -/
theorem swap_state (ha : st.action = .swap a) (O : Opens cs n read (admissionCells st) u) (hb : ∀ i < n, (cs i).1.1.toNat = 0 → ∃ v, amountOf (cs i).2 = some v)
    {e : Pool × RoundRecord × Nat} (hd : Drew cs n e) : ∃ es, openedState read (admissionCells st) = some es := by
  refine opened_of fun t ht => ?_
  obtain ⟨i, hi, rfl⟩ := O.all t ht
  refine ⟨_, O.value i hi, fun hr => ?_⟩
  obtain ⟨r, x, e⟩ | h15 := read_cases hr
  · obtain ⟨v, hv⟩ := hb i hi (by rw [O.kind hi, e]; rfl)
    rw [e]
    exact balance_canon hv
  · obtain ⟨d, h⟩ := hd.takes i hi
    rw [O.kind hi] at h
    have h19 := swap_kind ha O hi (by rwa [O.kind hi])
    exact (draft_canon h19.1 h19.2 _ d).1 h

variable {es : ExtendedState}

/-- **The sixteen values** are the state's. -/
theorem swap_valuesOf (ha : st.action = .swap a) (O : Opens cs n read (admissionCells st) u) (he : openedState read (admissionCells st) = some es) :
    (∀ i < n, 15 ≤ (cs i).1.1.toNat → (cs i).2 = swapValues (openedOf es.swaps st.signer a) ((cs i).1.1.toNat - 15)) ∧
      valuesOf cs n = swapValues (openedOf es.swaps st.signer a) := by
  have each : ∀ i < n, 15 ≤ (cs i).1.1.toNat → (cs i).2 = swapValues (openedOf es.swaps st.signer a) ((cs i).1.1.toNat - 15) := fun i hi h15 => by
    rw [O.kind hi] at h15 ⊢
    obtain ⟨v, h1, h2⟩ := opened_read he _ (O.mem i hi)
    obtain rfl := Option.some.inj ((O.value i hi).symm.trans h1)
    exact bytes_inj ((h2 (isRead_of h15)).2.symm.trans (swap_values ha es _ (O.mem i hi) h15).2.2)
  refine ⟨each, valuesOf_eq each fun m hm => swap_unnamed ha _ fun t ht => ?_⟩
  obtain ⟨i, hi, rfl⟩ := O.all t ht
  rw [← O.kind hi]; exact hm i hi

/-- The state's pool, round and order are such as can be written down. -/
theorem swap_bounded (he : openedState read ts = some es) (signer : ActorId) : Bounded (openedOf es.swaps signer a) := by
  have hs := opened_sound he
  cases a with
  | order k r => exact ⟨hs .swapPool, hs (.swapRound k), hs (.swapOrder k r signer)⟩
  | settle k r x => exact ⟨hs .swapPool, hs (.swapRound k), hs (.swapOrder k r x)⟩

/-- **What the contract draws** from the cells is the state's. -/
theorem swap_drew (ha : st.action = .swap a) (O : Opens cs n read (admissionCells st) u) (he : openedState read (admissionCells st) = some es)
    {q : Pool} {r : RoundRecord} {x : Nat} (hd : Drew cs n (q, r, x)) :
    let d := openedOf es.swaps st.signer a; q = poolOf d.1 ∧ r = recordOf d.2.1 ∧ x = paidOf d.2.2 := by
  intro d
  have hv := swap_valuesOf ha O he
  have key := drew_part (d := d) (swap_bounded he _) (fun i hi h => ⟨by have := swap_kind ha O hi (by omega); rw [O.kind hi]; exact this.2, hv.1 i hi (by omega)⟩)
    n (Nat.le_refl _) _ hd
  have there : ∀ k, k = 19 ∨ k = 20 ∨ k = 21 → ∃ i < n, (cs i).1.1.toNat = k := fun k hk => by
    have : ∃ t ∈ admissionCells st, t.kindIndex = k := by
      simp only [admissionCells, ha, Action.writeCells, Action.readCells]
      cases a <;> rcases hk with rfl | rfl | rfl <;> simp [SwapAction.writeCells, SwapAction.readCells, CellTag.kindIndex, RecordKey.kind]
    obtain ⟨t, ht, hk⟩ := this
    obtain ⟨i, hi, rfl⟩ := O.all t ht
    exact ⟨i, hi, (O.kind hi).trans hk⟩
  have give {A B : Prop} (k : Nat) (hk : k = 19 ∨ k = 20 ∨ k = 21) (h : A ∨ B ∧ ∀ l < n, (cs l).1.1.toNat ≠ k) : A :=
    h.elim id fun h => by obtain ⟨i, hi, e⟩ := there k hk; exact absurd e (h.2 i hi)
  exact ⟨give 19 (by decide) key.1, give 20 (by decide) key.2.1, give 21 (by decide) key.2.2⟩

/-- **The reserve's balance**, as the contract finds it. -/
theorem swap_owns (O : Opens cs n read (admissionCells st) u) (he : openedState read (admissionCells st) = some es) {r : ResourceId}
    (hr : .balance r ammReserveActor ∈ admissionCells st) : Owns cs n r.toNat (reserveOf es.base r) := by
  obtain ⟨i, hi, hu⟩ := O.all _ hr
  have hi' : Reserved cs r.toNat i := by rw [Reserved, O.name i hi, hu]; exact ⟨show ((0 : Nat).toU256).toNat = 0 by decide, rfl, show ammReserveActor.toNat.toU256 = _ by decide⟩
  obtain ⟨j, hj, h1, h2⟩ := first_one hi'
  have hj' : j < n := by omega
  refine ⟨j, hj', h1, h2, ?_⟩
  obtain ⟨v, e1, e2⟩ := opened_read he _ (O.mem j hj')
  obtain rfl := Option.some.inj ((O.value j hj').symm.trans e1)
  have huj : u j = .balance r ammReserveActor := by
    obtain ⟨g1, g2, g3⟩ := h1
    rw [O.kind hj'] at g1
    rw [O.name j hj'] at g2 g3
    cases hx : u j with
    | balance r' x' =>
      rw [hx] at g2 g3
      have := r.toNat_lt; have := r'.toNat_lt; have := x'.toNat_lt
      have e1 : r'.toNat = r.toNat := (StepVMRoot.word_inj (by omega) (by omega)).1 g2
      have e2 : x'.toNat = 3 := (StepVMRoot.word_inj (by omega) (by omega)).1 g3
      rw [UInt64.toNat_inj.1 e1, UInt64.toNat_inj.1 (e2.trans (by decide : 3 = ammReserveActor.toNat))]
    | _ => rw [hx] at g1; simp [CellTag.kindIndex, RecordKey.kind] at g1
  rw [huj] at e2
  rw [bytes_inj ((e2 rfl).2.symm.trans rfl : (⟨(cs j).2.toArray⟩ : ByteArray) = ⟨(encodeAmount (getBalance es.base r ammReserveActor)).toArray⟩)]
  exact amountOf_self (opened_sound he (.balance r ammReserveActor))

/-- **An answer keeps to the specification** when its flag and its values are the ledger's. -/
theorem swap_kept (ha : st.action = .swap a) (he : openedState read (admissionCells st) = some es) {ok : Prop} [Decidable ok] {w : Nat → List UInt8}
    {o : Option SwapState} (ho : a.apply (Governance.turnOf position) st.signer (reserveOf es.base) es.swaps = o) (hok : ok ↔ o.isSome)
    {V B : Prop} (hV : V)
    (hw : w = swapValues (openedOf (o.getD es.swaps) st.signer a)) (hl : (reply True ok w).length < 2 ^ 40) : Kept V B read st position (reply True ok w) := by
  subst ho hw
  refine ⟨True, ok, inferInstance, inferInstance, _, rfl, hl, iff_of_true trivial ⟨hV, by rw [ha]; trivial⟩, fun _ _ => ⟨?_, fun t ht h15 => ?_⟩⟩
  · rw [recordsApply, ha, hok]
    simp only [he, Option.some.injEq, exists_eq_left']
  · have k := swap_values ha { es with
      swaps := (a.apply (Governance.turnOf position) st.signer (reserveOf es.base) es.swaps).getD es.swaps } t ht h15
    rw [← k.2.2]
    have k1 := k.1
    cases t using CellTag.casesOn with
    | record k =>
      simp only [derivedCellValue, he, ha, Option.map_some, Records.after, ExtendedState.records, rooms_kept (a := .swap a) nofun]
      rfl
    | _ => simp [CellTag.kindIndex] at k1

end Action

/-- The values are no longer than the cells'. -/
theorem valuesOf_short {k : Nat} (h0 : 0 < k) (h : ∀ i < n, (cs i).2.length < k) : ∀ i ≤ n, ∀ m, (valuesOf cs i m).length < k := by
  intro i
  induction i with
  | zero => exact fun _ _ => h0
  | succ i ih =>
    intro hi m
    rw [valuesOf]
    split
    · rw [upd]; split
      · exact h i (by omega)
      · exact ih (by omega) m
    · exact ih (by omega) m

/-- The fields of an order are where the contract reads them. -/
theorem order_fields (number : RoundId) (source : ResourceId) (paid least : Amount) :
    OrderFields (fieldsOf (.swap (.order number source paid least))) number.toNat source.toNat paid least := by
  have e : fieldsOf (.swap (.order number source paid least)) = (uint64BE number.toNat).data.toList ++ ((uint64BE source.toNat).data.toList ++
      ((uint256BE paid).data.toList ++ (uint256BE least).data.toList)) := by
    simp [fieldsOf, actionFieldsForL1, ByteArray.data_append]
  rw [e]
  exact ⟨has_head .., has_skip8 (o := 0) (has_head ..), has_skip8 (o := 8) (has_skip8 (o := 0) (has_head ..)),
    has_skip8 (o := 40) (has_skip8 (o := 32) (has_skip32 (o := 0) (has_self _))), rfl⟩

/-- So are those of a settlement. -/
theorem settle_fields (number : RoundId) (source : ResourceId) (account : ActorId) (out : Amount) :
    SettleFields (fieldsOf (.swap (.settle number source account out))) number.toNat source.toNat account.toNat out := by
  have e : fieldsOf (.swap (.settle number source account out)) = (uint64BE number.toNat).data.toList ++ ((uint64BE source.toNat).data.toList ++
      ((uint64BE account.toNat).data.toList ++ (uint256BE out).data.toList)) := by
    simp [fieldsOf, actionFieldsForL1, ByteArray.data_append]
  rw [e]
  exact ⟨has_head .., has_skip8 (o := 0) (has_head ..), has_skip8 (o := 8) (has_skip8 (o := 0) (has_head ..)),
    has_skip8 (o := 16) (has_skip8 (o := 8) (has_skip8 (o := 0) (has_self _))), rfl⟩

/-- What the contract draws can be written down. -/
theorem drawn_bounded {d : Option Pool × Option RoundRecord × Option Order} (h : Bounded d) :
    Encoding.Pool.fieldsBounded (poolOf d.1) ∧ Encoding.Round.fieldsBounded (recordOf d.2.1).round ∧ paidOf d.2.2 < sizeLimit := by
  obtain ⟨o1, o2, o3⟩ := d
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · cases o1 with
    | none => exact ⟨Encoding.Round.zero_fieldsBounded, (by decide : (0 : Nat) < 256 ^ 32), (by decide : (0 : Nat) < 256 ^ 32)⟩
    | some x => exact h1 x rfl
  · cases o2 with
    | none => exact Encoding.Round.zero_fieldsBounded
    | some x => exact h2 x rfl
  · cases o3 with
    | none => exact Nat.two_pow_pos _
    | some x => exact h3 x rfl

/-- What the reserve holds, if the cells make a state. -/
theorem held_reserve (o : Option ExtendedState) (r : ResourceId) : ∃ x, ∀ es, o = some es → x = reserveOf es.base r := by
  cases o with
  | none => exact ⟨0, nofun⟩
  | some es => exact ⟨reserveOf es.base r, fun _ h => by rw [Option.some.inj h]⟩

/-- The three values changed are all of them. -/
theorem three_values (d d' : Option Pool × Option RoundRecord × Option Order) :
    upd (upd (upd (swapValues d) 4 (cellBytes d'.1)) 5 (cellBytes d'.2.1)) 6 (cellBytes d'.2.2) = swapValues d' := by
  funext m
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | m + 7 => simp [upd, swapValues]

section Answer
variable {ctx : Env} {st : LedgerAction} {position : Nat} {V B : Prop} [Decidable V]

/-- The kinds of the cells are those of cells. -/
theorem swap_kinds {a : SwapAction} (ha : st.action = .swap a) (O : Opens cs n read (admissionCells st) u) :
    ∀ i < n, ∃ j < 27, (cs i).1.1 = j.toU256 ∧ (j < 15 ∨ 19 ≤ j) := fun i hi => by
  refine ⟨(cs i).1.1.toNat, ?_, eq_word rfl, ?_⟩ <;>
    (by_cases h15 : 15 ≤ (cs i).1.1.toNat
     · have := swap_kind ha O hi h15
       rw [O.kind hi]; omega
     · omega)

set_option maxRecDepth 4000 in
/-- **An order, from the call to the answer.** -/
theorem order_answers {number : RoundId} {source : ResourceId} {paid least : Amount} (ha : st.action = .swap (.order number source paid least))
    (h : Question ctx.toCallContext 33 (fieldsOf st.action) st.signer.toNat position cs n V) (hv : ctx.value = 0) (hn : n ≤ 64)
    (hpos : position < 2 ^ 64) (hp : paid < 2 ^ 256) (hl : least < 2 ^ 256) (O : Opens cs n read (admissionCells st) u)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25) :
    Enter prog ctx 0 ⟨[], .empty⟩ (Answers V B read st position) := by
  rw [ha] at h
  have balance : source.toNat ≤ 1 → .balance 0 ammReserveActor ∈ admissionCells st ∧ .balance 1 ammReserveActor ∈ admissionCells st := fun hs => by
    obtain rfl | rfl : source = 0 ∨ source = 1 := by
      rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl]; omega
    all_goals simp [admissionCells, ha, Action.writeCells, Action.readCells, SwapAction.writeCells, SwapAction.readCells, paidIn]
  obtain ⟨X, hX⟩ := held_reserve (openedState read (admissionCells st)) 0
  obtain ⟨Y, hY⟩ := held_reserve (openedState read (admissionCells st)) 1
  refine order_answer (X := X) (Y := Y) h hv st.signer.toNat_lt hn hpos (swap_kinds ha O) hlen
    (fun i _ => Nat.lt_trans (valuesOf_short (by decide) hlen n (Nat.le_refl _) i) (by decide)) (order_fields ..) number.toNat_lt hp hl
    (fun hV i hi h0 h _ => ⟨⟨hV, by rw [ha]; trivial⟩, fun _ => swap_bad O hi h0 h⟩) (fun hV i hi d h _ => ⟨⟨hV, by rw [ha]; trivial⟩, fun _ => swap_no ha O hi h⟩)
    (fun hV => kept_unfit fun h => hV h.1) (fun _ hb ⟨_, hd⟩ => ?_) (fun _ hb q r x hd => ?_) (fun hV q r x hd hno hb hl => ?_)
    (fun hV q r x q' hd o hb w hw' hl => ?_)
  · obtain ⟨es, he⟩ := swap_state ha O hb hd
    have hs := opened_sound he
    rw [hX es he, hY es he]
    exact ⟨fun hs => ⟨swap_owns (r := 0) O he (balance hs).1, swap_owns (r := 1) O he (balance hs).2⟩, hs (.balance 0 ammReserveActor), hs (.balance 1 ammReserveActor)⟩
  · obtain ⟨es, he⟩ := swap_state ha O hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O he hd
    obtain ⟨b1, -, b2⟩ := drawn_bounded (swap_bounded (a := .order number source paid least) he st.signer)
    exact ⟨b1, b2⟩
  · obtain ⟨es, he⟩ := swap_state ha O hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O he hd
    obtain rfl := hX es he
    obtain rfl := hY es he
    have hvs := (swap_valuesOf ha O he).2
    have hap := order_apply_none (reserve := reserveOf es.base) (by rw [hvs]; rfl) (swap_bounded (a := .order number source paid least) he st.signer).pool hno
    refine swap_kept ha he hap ?_ hV hvs hl
    exact ⟨False.elim, fun h => by cases h⟩
  · obtain ⟨es, he⟩ := swap_state ha O hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O he hd
    obtain rfl := hX es he
    obtain rfl := hY es he
    have hvs := (swap_valuesOf ha O he).2
    have hap := order_apply (reserve := reserveOf es.base) (by rw [hvs]; rfl) (swap_bounded (a := .order number source paid least) he st.signer).pool o
    refine swap_kept ha he hap (by simp) hV ?_ hl
    have hsome : (valuesOf cs n 6).length = 0 ↔ ¬ (es.swaps.order? number source st.signer).isSome = true := by
      rw [hvs, Option.not_isSome_iff_eq_none]; exact cell_none coded_order.ne _
    have hr : (if (valuesOf cs n 6).length = 0 then (recordOf (es.swaps.round? number)).orders + 1 else (recordOf (es.swaps.round? number)).orders) =
        if (es.swaps.order? number source st.signer).isSome = true then (recordOf (es.swaps.round? number)).orders else (recordOf (es.swaps.round? number)).orders + 1 := by
      by_cases hc : (es.swaps.order? number source st.signer).isSome = true
      · rw [ite_eq_left hc, ite_eq_right (hsome.not.2 (not_not.2 hc))]
      · rw [ite_eq_right hc, ite_eq_left (hsome.2 hc)]
    rw [hw', show (openedOf es.swaps st.signer (.order number source paid least)).2.1 = es.swaps.round? number from rfl, hr, hvs]
    refine (three_values _ (some { q' with round := q'.round.payIn source paid }, some ⟨q'.round.payIn source paid,
      if (es.swaps.order? number source st.signer).isSome then (recordOf (es.swaps.round? number)).orders else (recordOf (es.swaps.round? number)).orders + 1⟩,
      some ⟨paidOf (es.swaps.order? number source st.signer) + paid⟩)).trans (congrArg swapValues (Prod.ext rfl (Prod.ext ?_ ?_)))
    · exact Std.TreeMap.getElem?_insert_self.symm
    · exact Std.TreeMap.getElem?_insert_self.symm

set_option maxRecDepth 4000 in
/-- **A settlement, from the call to the answer.** -/
theorem settle_answers {number : RoundId} {source : ResourceId} {account : ActorId} {out : Amount} (ha : st.action = .swap (.settle number source account out))
    (h : Question ctx.toCallContext 34 (fieldsOf st.action) st.signer.toNat position cs n V) (hv : ctx.value = 0) (hn : n ≤ 64)
    (hpos : position < 2 ^ 64) (ho : out < 2 ^ 256) (O : Opens cs n read (admissionCells st) u)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25) :
    Enter prog ctx 0 ⟨[], .empty⟩ (Answers V B read st position) := by
  rw [ha] at h
  refine settle_answer h hv st.signer.toNat_lt hn hpos (swap_kinds ha O) hlen
    (fun i _ => Nat.lt_trans (valuesOf_short (by decide) hlen n (Nat.le_refl _) i) (by decide)) (settle_fields ..) number.toNat_lt account.toNat_lt ho
    (fun hV i hi h0 h _ => ⟨⟨hV, by rw [ha]; trivial⟩, fun _ => swap_bad O hi h0 h⟩) (fun hV i hi d h _ => ⟨⟨hV, by rw [ha]; trivial⟩, fun _ => swap_no ha O hi h⟩)
    (fun hV => kept_unfit fun h => hV h.1) (fun _ hb q r x hd => ?_) (fun hV q r x hd hno hb hl => ?_)
    (fun hV q r x q' hd o hb w hw' hl => ?_)
  · obtain ⟨es, he⟩ := swap_state ha O hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O he hd
    exact drawn_bounded (swap_bounded he st.signer)
  · obtain ⟨es, he⟩ := swap_state ha O hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O he hd
    have hvs := (swap_valuesOf ha O he).2
    have hap := settle_apply_none (signer := st.signer) (reserve := reserveOf es.base) (by rw [hvs]; rfl) (by rw [hvs]; rfl) (by rw [hvs]; rfl) hno
    refine swap_kept ha he hap ?_ hV hvs hl
    exact ⟨False.elim, fun h => by cases h⟩
  · obtain ⟨es, he⟩ := swap_state ha O hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O he hd
    have hvs := (swap_valuesOf ha O he).2
    have hap := (settle_apply (signer := st.signer) (reserve := reserveOf es.base) (by rw [hvs]; rfl) (by rw [hvs]; rfl) (by rw [hvs]; rfl)).1 o
    refine swap_kept ha he hap (by simp) hV ?_ hl
    have hr : (if (recordOf (es.swaps.round? number)).orders = 1 then [] else Encodable.encode ({ round := (recordOf (es.swaps.round? number)).round, orders := (recordOf (es.swaps.round? number)).orders - 1 } : RoundRecord)) =
        cellBytes (if (recordOf (es.swaps.round? number)).orders = 1 then none
          else some ({ round := (recordOf (es.swaps.round? number)).round, orders := (recordOf (es.swaps.round? number)).orders - 1 } : RoundRecord)) := by split <;> rfl
    rw [hw', show (openedOf es.swaps st.signer (.settle number source account out)).2.1 = es.swaps.round? number from rfl, hr, hvs]
    refine (three_values _ (some q', if (recordOf (es.swaps.round? number)).orders = 1 then none
      else some { recordOf (es.swaps.round? number) with orders := (recordOf (es.swaps.round? number)).orders - 1 }, none)).trans (congrArg swapValues (Prod.ext rfl (Prod.ext ?_ ?_)))
    · show _ = SwapState.round? _ number
      unfold SwapState.round?
      split
      · exact Std.TreeMap.getElem?_erase_self.symm
      · exact Std.TreeMap.getElem?_insert_self.symm
    · exact Std.TreeMap.getElem?_erase_self.symm

/-- **A swap action, from the call to the answer.** -/
theorem swap_answers {a : SwapAction} (ha : st.action = .swap a)
    (h : Question ctx.toCallContext a.tag (fieldsOf st.action) st.signer.toNat position cs n V) (hv : ctx.value = 0) (hn : n ≤ 64)
    (hpos : position < 2 ^ 64) (hw : SwapAction.fieldsBounded a) (O : Opens cs n read (admissionCells st) u)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25) :
    Enter prog ctx 0 ⟨[], .empty⟩ (Answers V B read st position) := by
  cases a with
  | order => exact order_answers ha h hv hn hpos hw.1 hw.2 O hlen
  | settle => exact settle_answers ha h hv hn hpos hw O hlen

end Answer

end Knomosis.StepLaws
