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
open Knomosis.Opened hiding Holds mapM_some

variable {cs : Nat → Raw × Bytes} {n : Nat} {read : CellValueReader} {ts : List CellTag} {u : Nat → CellTag}

/-- **Two actions change the swaps**: a swap action, and the trade of a room's agent, which is the treasury's order. -/
theorem swap_cases {act : Action} {signer z : ActorId} {a : SwapAction} (h : act.swap? signer = some (z, a)) :
    (act = .swap a ∧ signer = z) ∨
      ∃ room number source paid least, act = .agent (.trade room number source paid least) ∧ z = Governance.treasuryOf room ∧ a = .order number source paid least := by
  unfold Action.swap? at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · cases h; exact .inr ⟨_, _, _, _, _, rfl, rfl, rfl⟩
  · cases h

/-- Neither of them is a room's action or a deal's, and its amounts fit. -/
theorem swap_apart {act : Action} {signer z : ActorId} {a : SwapAction} (h : act.swap? signer = some (z, a)) :
    (∀ x, act ≠ .room x) ∧ (∀ x, act ≠ .deal x) ∧ Holdable act := by
  rcases swap_cases h with ⟨rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ <;> exact ⟨nofun, nofun, trivial⟩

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
theorem swap_values {st : LedgerAction} {z : ActorId} {a : SwapAction} (ha : st.action.swap? st.signer = some (z, a)) (es : ExtendedState) :
    ∀ t ∈ admissionCells st, 15 ≤ t.kindIndex → t.kindIndex < 27 → (19 ≤ t.kindIndex ∧ t.kindIndex ≤ 21) ∧
      getCellValue es t = ⟨(swapValues (openedOf es.swaps z a) (t.kindIndex - 15)).toArray⟩ := by
  intro t ht hk h27
  rcases swap_cases ha with ⟨he, rfl⟩ | ⟨_, _, _, _, _, he, rfl, rfl⟩
  on_goal 1 => cases a
  all_goals
    simp only [admissionCells, he, Action.writeCells, Action.readCells, AgentAction.writeCells, AgentAction.readCells,
      SwapAction.writeCells, SwapAction.readCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    casesm* _ ∨ _ <;> subst_vars <;> first
      | exact ⟨⟨by simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind], by simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind]⟩, entry_bytes _⟩
      | (simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at hk h27; done)

/-- The pool, the round and the order are among them. -/
theorem swap_there {st : LedgerAction} {z : ActorId} {a : SwapAction} (ha : st.action.swap? st.signer = some (z, a)) {k : Nat} (hk : k = 19 ∨ k = 20 ∨ k = 21) :
    ∃ t ∈ admissionCells st, t.kindIndex = k := by
  rcases swap_cases ha with ⟨he, rfl⟩ | ⟨_, _, _, _, _, he, rfl, rfl⟩
  on_goal 1 => cases a
  all_goals
    simp only [admissionCells, he, Action.writeCells, Action.readCells, AgentAction.writeCells, AgentAction.readCells]
    rcases hk with rfl | rfl | rfl <;> simp [SwapAction.writeCells, SwapAction.readCells, CellTag.kindIndex, RecordKey.kind, LawKey.kind]

/-- A value that no cell gives is empty. -/
theorem swap_unnamed {st : LedgerAction} {z : ActorId} {a : SwapAction} (ha : st.action.swap? st.signer = some (z, a)) (s : SwapState) {m : Nat}
    (h : ∀ t ∈ admissionCells st, t.kindIndex ≠ 15 + m) : swapValues (openedOf s z a) m = [] := by
  match m with
  | 4 => obtain ⟨t, ht, e⟩ := swap_there ha (k := 19) (by decide); exact absurd e (h t ht)
  | 5 => obtain ⟨t, ht, e⟩ := swap_there ha (k := 20) (by decide); exact absurd e (h t ht)
  | 6 => obtain ⟨t, ht, e⟩ := swap_there ha (k := 21) (by decide); exact absurd e (h t ht)
  | 0 | 1 | 2 | 3 => rfl
  | m + 7 => rfl

/-- **A swap cell that the contract lets pass** is one, and only those. -/
theorem draft_canon {t : CellTag} (h : 19 ≤ t.kindIndex) (h' : t.kindIndex ≤ 21) (v : List UInt8) (d : Pool × RoundRecord × Nat) :
    (∃ d', Takes t.kindIndex v d d') ↔ Canon t ⟨v.toArray⟩ := by
  have e {α : Type} [Encodable α] (o : Option α) : v = cellBytes o ↔ (⟨v.toArray⟩ : ByteArray) = entryCellValue o := by
    rw [entry_bytes]
    exact ⟨fun h => by rw [h], fun h => bytes_inj h⟩
  have held {α : Type} [Encodable α] {P : α → Prop} : Opened.Holds P ⟨v.toArray⟩ ↔ v = [] ∨ ∃ x, P x ∧ v = Encodable.encode x := by
    constructor
    · rintro ⟨o, ho, hv⟩
      cases o with
      | none => exact .inl ((e none).2 hv)
      | some x => exact .inr ⟨x, ho x rfl, (e (some x)).2 hv⟩
    · rintro (h | ⟨x, hx, h⟩)
      · exact ⟨none, nofun, (e none).1 h⟩
      · exact ⟨some x, fun y hy => Option.some.inj hy ▸ hx, (e (some x)).1 h⟩
  by_cases hv : v = []
  · refine ⟨fun _ => ?_, fun _ => ⟨d, by unfold Takes; rw [ite_eq_left (.inr (.inr hv))]⟩⟩
    cases t <;> first
      | exact held.2 (.inl hv)
      | simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at h h'
  · cases t with
    | swapPool | swapRound | swapOrder =>
      first
        | refine Iff.trans ?_ (held (P := Encoding.Pool.fieldsBounded)).symm
        | refine Iff.trans ?_ (held (P := fun r : RoundRecord => Encoding.Round.fieldsBounded r.round)).symm
        | refine Iff.trans ?_ (held (P := fun o : Order => o.amount < sizeLimit)).symm
      simp only [Takes, CellTag.kindIndex, RecordKey.kind, hv, false_or, or_false, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false]
      exact ⟨fun ⟨_, x, h1, h2, _⟩ => ⟨x, h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨_, x, h1, h2, rfl⟩⟩
    | _ => simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at h h'

/-- What the opened things have to be. -/
structure Bounded (d : Option Pool × Option RoundRecord × Option Order) : Prop where
  /-- The pool. -/
  pool : ∀ x, d.1 = some x → Encoding.Pool.fieldsBounded x
  /-- The round. -/
  round : ∀ x, d.2.1 = some x → Encoding.Round.fieldsBounded x.round
  /-- The order. -/
  order : ∀ x, d.2.2 = some x → x.amount < sizeLimit

/-- **What the contract has drawn** after the first `i` cells: each part is the state's, or no cell has given it yet. -/
theorem drew_part {d : Option Pool × Option RoundRecord × Option Order} (hb : Bounded d) (h : ∀ i < n, 19 ≤ (cs i).1.1.toNat → (cs i).1.1.toNat ≤ 21 →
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
    by_cases h19 : 19 ≤ (cs i).1.1.toNat ∧ (cs i).1.1.toNat ≤ 21
    · have hv := h i (by omega) h19.1 h19.2
      obtain hk | hk | hk : (cs i).1.1.toNat = 19 ∨ (cs i).1.1.toNat = 20 ∨ (cs i).1.1.toNat = 21 := by omega
      · rw [hk] at hv ht
        have n2 := more (k := 20) (by omega) i2
        have n3 := more (k := 21) (by omega) i3
        have hv : (cs i).2 = cellBytes o1 := hv
        cases o1 with
        | none =>
          rw [Takes, ite_eq_left (.inr (.inr hv))] at ht
          subst ht
          exact ⟨.inl (i1.elim id (·.1)), n2, n3⟩
        | some x =>
          rw [Takes, ite_eq_right (by rw [hv]; exact fun h => h.elim (by decide) (·.elim (by decide) (coded_pool.ne x))), ite_eq_left rfl] at ht
          obtain ⟨y, hy, hxy, rfl⟩ := ht
          exact ⟨.inl (coded_pool.inj hy (b1 x rfl) (hxy.symm.trans hv)), n2, n3⟩
      · rw [hk] at hv ht
        have n1 := more (k := 19) (by omega) i1
        have n3 := more (k := 21) (by omega) i3
        have hv : (cs i).2 = cellBytes o2 := hv
        cases o2 with
        | none =>
          rw [Takes, ite_eq_left (.inr (.inr hv))] at ht
          subst ht
          exact ⟨n1, .inl (i2.elim id (·.1)), n3⟩
        | some x =>
          rw [Takes, ite_eq_right (by rw [hv]; exact fun h => h.elim (by decide) (·.elim (by decide) (coded_round.ne x))), ite_eq_right (by decide), ite_eq_left rfl] at ht
          obtain ⟨y, hy, hxy, rfl⟩ := ht
          exact ⟨n1, .inl (coded_round.inj hy (b2 x rfl) (hxy.symm.trans hv)), n3⟩
      · rw [hk] at hv ht
        have n1 := more (k := 19) (by omega) i1
        have n2 := more (k := 20) (by omega) i2
        have hv : (cs i).2 = cellBytes o3 := hv
        cases o3 with
        | none =>
          rw [Takes, ite_eq_left (.inr (.inr hv))] at ht
          subst ht
          exact ⟨n1, n2, .inl (i3.elim id (·.1))⟩
        | some x =>
          rw [Takes, ite_eq_right (by rw [hv]; exact fun h => h.elim (by decide) (·.elim (by decide) (coded_order.ne x))), ite_eq_right (by decide), ite_eq_right (by decide)] at ht
          obtain ⟨y, hy, hxy, rfl⟩ := ht
          exact ⟨n1, n2, .inl (congrArg Order.amount (coded_order.inj hy (b3 x rfl) (hxy.symm.trans hv)))⟩
    · rw [Takes, ite_eq_left (by rw [← or_assoc]; exact .inl (by omega))] at ht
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
variable {st : LedgerAction} {z : ActorId} {a : SwapAction} {position : Nat}

/-- The kind of a cell of the swaps. -/
theorem swap_kind (ha : st.action.swap? st.signer = some (z, a)) (O : Opens cs n read (admissionCells st) u) {i : Nat} (hi : i < n) (h : 15 ≤ (u i).kindIndex)
    (h' : (u i).kindIndex < 27) : 19 ≤ (u i).kindIndex ∧ (u i).kindIndex ≤ 21 := (swap_values ha .empty _ (O.mem i hi) h h').1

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
  | _ => rw [hu] at h0; simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at h0

/-- Nor if the pool, the round or the order cannot. -/
theorem swap_no (O : Opens cs n read (admissionCells st) u) {i : Nat} (hi : i < n) {d : Pool × RoundRecord × Nat}
    (h : ∀ d', ¬ Takes (cs i).1.1.toNat (cs i).2 d d') : openedState read (admissionCells st) = none := by
  by_cases h19 : 19 ≤ (u i).kindIndex ∧ (u i).kindIndex ≤ 21
  · refine no_state O hi (by omega) fun hc => ?_
    obtain ⟨d', hd⟩ := (draft_canon h19.1 h19.2 _ d).2 hc
    exact h d' (by rwa [O.kind hi])
  · exact absurd (by rw [Takes, ite_eq_left]; rw [O.kind hi, ← or_assoc]; exact .inl (by omega)) (h d)

/-- **The state that the cells of the swaps make**, whatever a cell of another law holds: the opened one, if there is one. -/
structure Stands (cs : Nat → Raw × Bytes) (n : Nat) (read : CellValueReader) (ts : List CellTag) (u : Nat → CellTag) (es : ExtendedState) : Prop where
  /-- It is the opened one. -/
  opened : ∀ es', openedState read ts = some es' → es' = es
  /-- It can be written down. -/
  sound : ∀ t, Sound es t
  /-- It holds what the cells of the older laws do. -/
  values : ∀ i < n, 15 ≤ (u i).kindIndex → (u i).kindIndex < 27 → getCellValue es (u i) = ⟨(cs i).2.toArray⟩
  /-- And what those of the balances do. -/
  balances : ∀ i < n, ∀ r x, u i = .balance r x → getCellValue es (u i) = ⟨(cs i).2.toArray⟩
  /-- All of them hold encodings. -/
  canon : ∀ t ∈ ts, t.isRead = true → t.kindIndex < 27 → ∃ v, read t = some v ∧ Canon t v

/-- **There is one** if the contract can read them all. -/
theorem swap_state (ha : st.action.swap? st.signer = some (z, a)) (O : Opens cs n read (admissionCells st) u)
    (hb : ∀ i < n, (cs i).1.1.toNat = 0 → ∃ v, amountOf (cs i).2 = some v) {e : Pool × RoundRecord × Nat} (hd : Drew cs n e) :
    ∃ es, Stands cs n read (admissionCells st) u es := by
  have hc : ∀ i < n, 15 ≤ (u i).kindIndex → (u i).kindIndex < 27 → Canon (u i) ⟨(cs i).2.toArray⟩ := fun i hi h15 h27 => by
    obtain ⟨d, h⟩ := hd.takes i hi
    rw [O.kind hi] at h
    have h19 := swap_kind ha O hi h15 h27
    exact (draft_canon h19.1 h19.2 _ d).1 h
  have hr : ∀ i < n, ∀ r x, u i = .balance r x → Canon (u i) ⟨(cs i).2.toArray⟩ := fun i hi r x e => by
    obtain ⟨v, hv⟩ := hb i hi (by rw [O.kind hi, e]; rfl)
    rw [e]
    exact balance_canon hv
  obtain ⟨es, h1, h2, h3, h4⟩ := state_of (G := (· < 27)) O hc
  refine ⟨es, h1, h2, h3, fun i hi r x e => h4 i hi r x e (hr i hi r x e), fun t ht hread h27 => ?_⟩
  obtain ⟨i, hi, rfl⟩ := O.all t ht
  refine ⟨_, O.value i hi, ?_⟩
  obtain ⟨r, x, e⟩ | h15 := read_cases hread
  · exact hr i hi r x e
  · exact hc i hi h15 h27

variable {es : ExtendedState}

/-- **The sixteen values** of the older laws are the state's. -/
theorem swap_valuesOf (ha : st.action.swap? st.signer = some (z, a)) (O : Opens cs n read (admissionCells st) u) (S : Stands cs n read (admissionCells st) u es) :
    ∀ m < 12, valuesOf cs n m = swapValues (openedOf es.swaps z a) m := fun m hm =>
  O.values S.values (fun t ht h h' => (swap_values ha es t ht h h').2) hm (swap_unnamed ha _)

/-- The state's pool, round and order are such as can be written down. -/
theorem swap_bounded (hs : ∀ t, Sound es t) (signer : ActorId) : Bounded (openedOf es.swaps signer a) := by
  cases a with
  | order k r => exact ⟨hs .swapPool, hs (.swapRound k), hs (.swapOrder k r signer)⟩
  | settle k r x => exact ⟨hs .swapPool, hs (.swapRound k), hs (.swapOrder k r x)⟩

/-- **What the contract draws** from the cells is the state's. -/
theorem swap_drew (ha : st.action.swap? st.signer = some (z, a)) (O : Opens cs n read (admissionCells st) u) (S : Stands cs n read (admissionCells st) u es)
    {q : Pool} {r : RoundRecord} {x : Nat} (hd : Drew cs n (q, r, x)) :
    let d := openedOf es.swaps z a; q = poolOf d.1 ∧ r = recordOf d.2.1 ∧ x = paidOf d.2.2 := by
  intro d
  have key := drew_part (d := d) (swap_bounded S.sound _) (fun i hi h h' => by
    rw [O.kind hi] at h h' ⊢
    exact bytes_inj ((S.values i hi (by omega) (by omega)).symm.trans (swap_values ha es _ (O.mem i hi) (by omega) (by omega)).2)) n (Nat.le_refl _) _ hd
  have give {A B : Prop} (k : Nat) (hk : k = 19 ∨ k = 20 ∨ k = 21) (h : A ∨ B ∧ ∀ l < n, (cs l).1.1.toNat ≠ k) : A :=
    h.elim id fun h => by
      obtain ⟨t, ht, e⟩ := swap_there ha hk
      obtain ⟨i, hi, rfl⟩ := O.all t ht
      exact absurd ((O.kind hi).trans e) (h.2 i hi)
  exact ⟨give 19 (by decide) key.1, give 20 (by decide) key.2.1, give 21 (by decide) key.2.2⟩

/-- **The reserve's balance**, as the contract finds it. -/
theorem swap_owns (O : Opens cs n read (admissionCells st) u) (S : Stands cs n read (admissionCells st) u es) {r : ResourceId}
    (hr : .balance r ammReserveActor ∈ admissionCells st) : Owns cs n r.toNat (reserveOf es.base r) := by
  obtain ⟨i, hi, hu⟩ := O.all _ hr
  have hi' : Reserved cs r.toNat i := by rw [Reserved, O.name i hi, hu]; exact ⟨show ((0 : Nat).toU256).toNat = 0 by decide, rfl, show ammReserveActor.toNat.toU256 = _ by decide⟩
  obtain ⟨j, hj, h1, h2⟩ := first_one hi'
  have hj' : j < n := by omega
  refine ⟨j, hj', h1, h2, ?_⟩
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
    | _ => rw [hx] at g1; simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at g1
  have e2 := S.balances j hj' _ _ huj
  rw [huj] at e2
  rw [bytes_inj (e2.symm.trans rfl : (⟨(cs j).2.toArray⟩ : ByteArray) = ⟨(encodeAmount (getBalance es.base r ammReserveActor)).toArray⟩)]
  exact amountOf_self (S.sound (.balance r ammReserveActor))

/-- **An answer keeps to the specification** when its flag and its values are the ledger's. -/
theorem swap_kept (ha : st.action.swap? st.signer = some (z, a)) (S : Stands cs n read (admissionCells st) u es) {ok : Prop} [Decidable ok] {w : Nat → List UInt8}
    {o : Option SwapState} (ho : a.apply (Governance.turnOf position) z (reserveOf es.base) es.swaps = o) (hok : ok ↔ o.isSome)
    {V B : Prop} (hV : V)
    (hw : ∀ m < 12, w m = swapValues (openedOf (o.getD es.swaps) z a) m) (hl : (reply True ok w).length < 2 ^ 40) : Kept V B read st position (reply True ok w) := by
  obtain ⟨n1, n2, hH⟩ := swap_apart ha
  have hn : nextSwaps (Governance.turnOf position) st.action st.signer es.base es.swaps = o := by simp only [nextSwaps, ha, ho]
  have hd : nextDeals (Governance.turnOf position) st.action st.signer es.deals = some es.deals := by
    unfold nextDeals
    split <;> first | rfl | exact absurd ‹_› (n1 _) | exact absurd ‹_› (n2 _)
  refine ⟨True, ok, inferInstance, inferInstance, _, rfl, hl, iff_of_true trivial ⟨hV, hH⟩, fun _ _ => ⟨S.canon, fun es' he => ?_⟩⟩
  obtain rfl := S.opened es' he
  refine ⟨?_, fun t ht h15 h27 => ?_⟩
  · rw [OlderTake, hn, hok]
    exact ⟨fun h => ⟨fun x e => absurd e (n1 x), h, by rw [hd]; rfl⟩, fun h => h.2.1⟩
  · have k := swap_values ha { es' with swaps := o.getD es'.swaps } t ht h15 h27
    rw [hw _ (by omega), ← k.2]
    have k1 := k.1
    cases t using CellTag.casesOn with
    | record key =>
      simp only [derivedCellValue, he, Option.map_some, Records.after, ExtendedState.records, rooms_kept n1, hn, hd, Option.getD_some]
      cases key with
      | law lk => cases lk <;> simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at k1
      | _ => rfl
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

/-- The three values changed are all of them. -/
theorem three_values {w : Nat → List UInt8} {d : Option Pool × Option RoundRecord × Option Order} (h : ∀ m < 12, w m = swapValues d m)
    (d' : Option Pool × Option RoundRecord × Option Order) :
    ∀ m < 12, upd (upd (upd w 4 (cellBytes d'.1)) 5 (cellBytes d'.2.1)) 6 (cellBytes d'.2.2) m = swapValues d' m := by
  intro m hm
  match m with
  | 4 | 5 | 6 => rfl
  | 0 | 1 | 2 | 3 => exact h _ hm
  | m + 7 => simpa [upd, swapValues] using h _ hm

section Answer
variable {ctx : Env} {st : LedgerAction} {z : ActorId} {position k : Nat} {xs : Bytes} {V B : Prop} [Decidable V]

/-- The kinds of the cells are those of cells. -/
theorem swap_kinds {a : SwapAction} (ha : st.action.swap? st.signer = some (z, a)) (O : Opens cs n read (admissionCells st) u) :
    ∀ i < n, ∃ j < 31, (cs i).1.1 = j.toU256 ∧ (j < 15 ∨ 19 ≤ j) := fun i hi => by
  refine ⟨(cs i).1.1.toNat, ?_, eq_word rfl, ?_⟩ <;> rw [O.kind hi]
  · cases u i <;> simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind]
  · by_cases h : 15 ≤ (u i).kindIndex ∧ (u i).kindIndex < 27
    · have := swap_kind ha O hi h.1 h.2; omega
    · omega

/-- A state that the cells make, if they make one. -/
theorem a_state : ∃ es, (∃ es, Stands cs n read ts u es) → Stands cs n read ts u es := by
  by_cases h : ∃ es, Stands cs n read ts u es
  · exact h.imp fun _ h _ => h
  · exact ⟨.empty, fun h' => absurd h' h⟩

set_option maxRecDepth 4000 in
/-- **An order, from the call to the answer**: a signer's, or the treasury's. -/
theorem order_answers {number : RoundId} {source : ResourceId} {paid least : Amount} (ha : st.action.swap? st.signer = some (z, .order number source paid least))
    (h : Question ctx.toCallContext k xs st.signer.toNat position cs n V) (hk : k = 33 ∨ k = 44)
    (A : Asking ctx k xs st.signer.toNat True ⟨number.toNat, source.toNat, z.toNat, paid, least⟩) (hv : ctx.value = 0) (hn : n ≤ 64)
    (hpos : position < 2 ^ 64) (hp : paid < 2 ^ 256) (hl : least < 2 ^ 256) (O : Opens cs n read (admissionCells st) u)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25) :
    Enter prog ctx 0 ⟨[], .empty⟩ (Answers V B read st position) := by
  have hH := (swap_apart ha).2.2
  have balance : source.toNat ≤ 1 → .balance 0 ammReserveActor ∈ admissionCells st ∧ .balance 1 ammReserveActor ∈ admissionCells st := fun hs => by
    obtain rfl | rfl : source = 0 ∨ source = 1 := by
      rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl]; omega
    all_goals
      rcases swap_cases ha with ⟨he, rfl⟩ | ⟨_, _, _, _, _, he, rfl, e⟩
      · simp [admissionCells, he, Action.writeCells, Action.readCells, SwapAction.writeCells, SwapAction.readCells, paidIn]
      · cases e
        simp [admissionCells, he, Action.writeCells, Action.readCells, AgentAction.writeCells, AgentAction.readCells, SwapAction.writeCells, SwapAction.readCells, paidIn]
  obtain ⟨es, hS⟩ := a_state (cs := cs) (n := n) (read := read) (ts := admissionCells st) (u := u)
  have S hb {e} (hd : Drew cs n e) := hS (swap_state ha O hb hd)
  have bounded := fun S : Stands cs n read (admissionCells st) u es => swap_bounded (a := .order number source paid least) S.sound z
  refine order_answer (X := reserveOf es.base 0) (Y := reserveOf es.base 1) h hv st.signer.toNat_lt hn hpos (swap_kinds ha O) hlen
    (fun i _ => Nat.lt_trans (valuesOf_short (by decide) hlen n (Nat.le_refl _) i) (by decide)) hk A number.toNat_lt z.toNat_lt hp hl
    (fun hV i hi h0 h _ => ⟨⟨hV.1, hH⟩, fun _ => swap_bad O hi h0 h⟩) (fun hV i hi d h _ => ⟨⟨hV.1, hH⟩, fun _ => swap_no O hi h⟩)
    (fun hV => kept_unfit fun h => hV ⟨h.1, trivial⟩) (fun _ hb ⟨_, hd⟩ => ?_) (fun _ hb q r x hd => ?_) (fun hV q r x hd hno hb hl => ?_)
    (fun hV q r x q' hd o hb w hw' hl => ?_)
  · have S := S hb hd
    exact ⟨fun hs => ⟨swap_owns (r := 0) O S (balance hs).1, swap_owns (r := 1) O S (balance hs).2⟩, S.sound (.balance 0 ammReserveActor), S.sound (.balance 1 ammReserveActor)⟩
  · have S := S hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O S hd
    obtain ⟨b1, -, b2⟩ := drawn_bounded (bounded S)
    exact ⟨b1, b2⟩
  · have S := S hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O S hd
    have hvs := swap_valuesOf ha O S
    have hap := order_apply_none (reserve := reserveOf es.base) (hvs 4 (by decide)) (bounded S).pool hno
    refine swap_kept ha S hap ?_ hV.1 hvs hl
    exact ⟨False.elim, fun h => by cases h⟩
  · have S := S hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O S hd
    have hvs := swap_valuesOf ha O S
    have hap := order_apply (reserve := reserveOf es.base) (hvs 4 (by decide)) (bounded S).pool o
    refine swap_kept ha S hap (by simp) hV.1 ?_ hl
    have hsome : (valuesOf cs n 6).length = 0 ↔ ¬ (es.swaps.order? number source z).isSome = true := by
      rw [hvs 6 (by decide), Option.not_isSome_iff_eq_none]; exact cell_none coded_order.ne _
    have hr : (if (valuesOf cs n 6).length = 0 then (recordOf (es.swaps.round? number)).orders + 1 else (recordOf (es.swaps.round? number)).orders) =
        if (es.swaps.order? number source z).isSome = true then (recordOf (es.swaps.round? number)).orders else (recordOf (es.swaps.round? number)).orders + 1 := by
      by_cases hc : (es.swaps.order? number source z).isSome = true
      · rw [ite_eq_left hc, ite_eq_right (hsome.not.2 (not_not.2 hc))]
      · rw [ite_eq_right hc, ite_eq_left (hsome.2 hc)]
    rw [hw', show (openedOf es.swaps z (.order number source paid least)).2.1 = es.swaps.round? number from rfl, hr]
    refine fun m hm => (three_values hvs (some { q' with round := q'.round.payIn source paid }, some ⟨q'.round.payIn source paid,
      if (es.swaps.order? number source z).isSome then (recordOf (es.swaps.round? number)).orders else (recordOf (es.swaps.round? number)).orders + 1⟩,
      some ⟨paidOf (es.swaps.order? number source z) + paid⟩) m hm).trans (congrArg (swapValues · m) (Prod.ext rfl (Prod.ext ?_ ?_)))
    · exact Std.TreeMap.getElem?_insert_self.symm
    · exact Std.TreeMap.getElem?_insert_self.symm

set_option maxRecDepth 4000 in
/-- **A settlement, from the call to the answer.** -/
theorem settle_answers {number : RoundId} {source : ResourceId} {account : ActorId} {out : Amount}
    (ha : st.action.swap? st.signer = some (z, .settle number source account out))
    (h : Question ctx.toCallContext 34 xs st.signer.toNat position cs n V)
    (A : Asking ctx 34 xs st.signer.toNat True ⟨number.toNat, source.toNat, account.toNat, out, 0⟩) (hv : ctx.value = 0) (hn : n ≤ 64)
    (hpos : position < 2 ^ 64) (ho : out < 2 ^ 256) (O : Opens cs n read (admissionCells st) u)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25) :
    Enter prog ctx 0 ⟨[], .empty⟩ (Answers V B read st position) := by
  have hH := (swap_apart ha).2.2
  refine settle_answer h hv st.signer.toNat_lt hn hpos (swap_kinds ha O) hlen
    (fun i _ => Nat.lt_trans (valuesOf_short (by decide) hlen n (Nat.le_refl _) i) (by decide)) A number.toNat_lt account.toNat_lt ho
    (fun hV i hi h0 h _ => ⟨⟨hV, hH⟩, fun _ => swap_bad O hi h0 h⟩) (fun hV i hi d h _ => ⟨⟨hV, hH⟩, fun _ => swap_no O hi h⟩)
    (fun hV => kept_unfit fun h => hV h.1) (fun _ hb q r x hd => ?_) (fun hV q r x hd hno hb hl => ?_)
    (fun hV q r x q' hd o hb w hw' hl => ?_)
  · obtain ⟨es, S⟩ := swap_state ha O hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O S hd
    exact drawn_bounded (swap_bounded S.sound z)
  · obtain ⟨es, S⟩ := swap_state ha O hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O S hd
    have hvs := swap_valuesOf ha O S
    have hap := settle_apply_none (signer := z) (reserve := reserveOf es.base) (hvs 4 (by decide)) (hvs 5 (by decide)) (hvs 6 (by decide)) hno
    refine swap_kept ha S hap ?_ hV hvs hl
    exact ⟨False.elim, fun h => by cases h⟩
  · obtain ⟨es, S⟩ := swap_state ha O hb hd
    obtain ⟨rfl, rfl, rfl⟩ := swap_drew ha O S hd
    have hvs := swap_valuesOf ha O S
    have hap := (settle_apply (signer := z) (reserve := reserveOf es.base) (hvs 4 (by decide)) (hvs 5 (by decide)) (hvs 6 (by decide))).1 o
    refine swap_kept ha S hap (by simp) hV ?_ hl
    have hr : (if (recordOf (es.swaps.round? number)).orders = 1 then [] else Encodable.encode ({ round := (recordOf (es.swaps.round? number)).round, orders := (recordOf (es.swaps.round? number)).orders - 1 } : RoundRecord)) =
        cellBytes (if (recordOf (es.swaps.round? number)).orders = 1 then none
          else some ({ round := (recordOf (es.swaps.round? number)).round, orders := (recordOf (es.swaps.round? number)).orders - 1 } : RoundRecord)) := by split <;> rfl
    rw [hw', show (openedOf es.swaps z (.settle number source account out)).2.1 = es.swaps.round? number from rfl, hr]
    refine fun m hm => (three_values hvs (some q', if (recordOf (es.swaps.round? number)).orders = 1 then none
      else some { recordOf (es.swaps.round? number) with orders := (recordOf (es.swaps.round? number)).orders - 1 }, none) m hm).trans
        (congrArg (swapValues · m) (Prod.ext rfl (Prod.ext ?_ ?_)))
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
  have hs : st.action.swap? st.signer = some (st.signer, a) := by rw [ha]; rfl
  rw [ha] at h
  cases a with
  | order number source paid least =>
    exact order_answers hs h (.inl rfl) ⟨fun h => absurd (.inl rfl) h, fun _ => trivial, fun m q f hf hff _ =>
      request_order h.bytes (order_fields ..) (UInt64.toNat_lt _) (UInt64.toNat_lt _) (UInt64.toNat_lt _) hw.1 hw.2 hf (by omega)⟩ hv hn hpos hw.1 hw.2 O hlen
  | settle number source account out =>
    exact settle_answers hs h ⟨fun h => absurd (.inr rfl) h, fun _ => trivial, fun m q f hf hff _ =>
      request_settle h.bytes (settle_fields ..) (UInt64.toNat_lt _) (UInt64.toNat_lt _) (UInt64.toNat_lt _) hw hf (by omega)⟩ hv hn hpos hw O hlen

/-- **The trade of a room's agent, from the call to the answer**: the treasury's order.  Whether the agent may trade is asked elsewhere. -/
theorem trade_answers {room : Governance.RoomId} {number : RoundId} {source : ResourceId} {paid least : Amount}
    (ha : st.action = .agent (.trade room number source paid least))
    (h : Question ctx.toCallContext 44 (Codec.agentAction.encodeFields (.trade room number source paid least)) st.signer.toNat position cs n V) (hv : ctx.value = 0) (hn : n ≤ 64)
    (hpos : position < 2 ^ 64) (hp : paid < 2 ^ 256) (hl : least < 2 ^ 256) (O : Opens cs n read (admissionCells st) u)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25) :
    Enter prog ctx 0 ⟨[], .empty⟩ (Answers V B read st position) := by
  obtain ⟨F, R⟩ := trade_readable rfl hp hl
  exact order_answers (by rw [ha]; rfl) h (.inr rfl) ⟨fun _ => R, fun h => absurd h (by decide), fun m q f hf hff W => request_trade F W hf hff⟩
    hv hn hpos hp hl O hlen

end Answer

end Knomosis.StepLaws
