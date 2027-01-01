-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealReads
import Knomosis.StepLaws.Pools

/-!
Knomosis.StepLaws.DealRead: how `DealSteps` reads the deal, the jury pool, the
place, the count and the ballot from the opened cells of a step (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.Deals
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {d ret : U256} {v : List UInt8} {o : Nat}

/-- What a cell of kind `j` and value `v` adds to what is known of the deals. -/
def DealTakes (j : Nat) (v : List UInt8) (c c' : DealCells) : Prop :=
  if j < 22 ∨ 26 < j ∨ v = [] then c' = c
  else if j = 22 then ∃ q : JuryPool, JuryPool.fieldsBounded q ∧ v = Encodable.encode q ∧ c' = { c with pool := some q }
  else if j = 23 then ∃ l : Place, v = Encodable.encode l ∧ c' = { c with place := some l }
  else if j = 24 then ∃ n : UInt64, v = Encodable.encode n ∧ c' = { c with count := some n }
  else if j = 25 then ∃ d : Deal, Deal.fieldsBounded d ∧ v = Encodable.encode d ∧ c' = { c with deal := some d }
  else ∃ b : Side, v = Encodable.encode b ∧ c' = { c with ballot := some b }

/-- Nothing is known yet of what a cell of kind `j` holds. -/
def Unread (j : Nat) (c : DealCells) : Prop := (j = 23 → c.place = none) ∧ (j = 25 → c.deal = none)

/-- The stack between two cells: what is read lies at `o`, and the next cell is `i`. -/
def turned (o i : Nat) (off n ret : U256) (s : List U256) : List U256 :=
  i.toU256 :: o.toU256 :: (o + 96).toU256 :: (o + 64).toU256 :: (o + 32).toU256 :: off :: n :: ret :: o.toU256 :: s

variable {i : Nat} {off n : U256} {c : DealCells}

/-- The next cell. -/
theorem turn_next {i : Nat} : Enter prog ctx 80 ⟨i.toU256 :: Nat.toU256 1 :: (turned o i off n ret s).tail, m⟩ Q ↔
    Enter prog ctx 259 ⟨turned o (i + 1) off n ret s, m⟩ Q := by
  have at_ {q : St} : Ends prog ctx t_258d_c259 q Q ↔ Enter prog ctx 259 q Q := (code 259).symm
  steps [code 80, turned, List.tail_cons, ↓at_, Nat.toU256_add_toU256]

set_option maxRecDepth 8000 in
/-- **The jury pool's cell**, or no answer. -/
theorem poolCell_enter (hv : BytesIn ctx d v) (hv0 : v ≠ []) (ho : o + 1408 < 2 ^ 64) (hm : OpenedAt m o c)
    (no : (∀ c', ¬ DealTakes 22 v c c') → ∀ z, Q (.reverted z))
    (hQ : ∀ m' c', DealTakes 22 v c c' → OpenedAt m' o c' → (∀ a n, a + n ≤ o ∨ o + 1408 ≤ a → Same m m' a n) →
      Enter prog ctx 259 ⟨turned o (i + 1) off n ret s, m'⟩ Q) :
    Enter prog ctx 79 ⟨Nat.toU256 0 :: Nat.toU256 22 :: d :: i.toU256 :: v.length.toU256 :: (turned o i off n ret s).tail, m⟩ Q := by
  have at_ {q : St} : Ends prog ctx t_258d_c259 q Q ↔ Enter prog ctx 259 q Q := (code 259).symm
  have hskip : ¬ (22 < 22 ∨ 26 < 22 ∨ v = []) := by simpa using hv0
  have bad (hc : ¬ ∃ q : JuryPool, JuryPool.fieldsBounded q ∧ v = Encodable.encode q) (z : Bytes) : Q (.reverted z) := no (fun c' h => hc (by
    rw [DealTakes, ite_eq_right hskip, ite_eq_left rfl] at h
    obtain ⟨q, h1, h2, -⟩ := h
    exact ⟨q, h1, h2⟩)) z
  have hs := hv.short
  have hh := hv.high
  have w : m.wordAt (o + 32) = (o + 1088).toU256 := hm.head 1 (by simp)
  have he {M M' : Memory} {q : JuryPool} (hs : ∀ a n, a + n ≤ o + 1088 ∨ o + 1216 ≤ a → Same M M' a n) (hM : OpenedAt M o c)
      (h : Row M' (o + 1088) (poolWords (some q))) : OpenedAt M' o { c with pool := some q } :=
    ⟨hM.head.same (hs _ _ (by simp)), hM.deal.same (hs _ _ (by omega)) (hs _ _ (by omega)) (hs _ _ (by omega)), h,
      hM.place.same (hs _ _ (by omega))⟩
  steps_mem [code 79, turned, List.tail_cons, w]
  refine readUint0_enter hv (fun hc => ?_) fun k hk => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc ⟨_, (juryPool_place.1 h).1⟩
  obtain ⟨keeper, rfl⟩ := uint64_of hk.1
  have l1 := hk.le
  steps_mem [low64' hk.1]
  refine readUint_enter hv (by omega) (fun hc => ?_) fun k hp => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc ⟨_, (juryPool_place.1 h).2.1⟩
  obtain ⟨places, rfl⟩ := uint64_of hp.1
  have l2 := hp.le
  steps_mem [low64' hp.1]
  refine readUint_enter hv (by omega) (fun hc => ?_) fun k hr => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc ⟨_, (juryPool_place.1 h).2.2.1⟩
  obtain ⟨resource, rfl⟩ := uint64_of hr.1
  have l3 := hr.le
  steps_mem [low64' hr.1]
  refine readCapped_enter hv (by omega) (fun hc => ?_) fun maxDeal hd => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc ⟨_, (juryPool_place.1 h).2.2.2.1⟩
  have l4 := hd.1.le
  steps_mem []
  refine consumed_enter (by omega) (by omega) (fun hc => ?_) fun hc => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc (juryPool_place.1 h).2.2.2.2
  have hq := juryPool_place (q := ⟨keeper, places, resource, maxDeal⟩).2 ⟨hk, hp, hr, hd, hc⟩
  steps [↓at_, Nat.toU256_add_toU256]
  refine hQ _ { c with pool := some _ } (by rw [DealTakes, ite_eq_right hskip, ite_eq_left rfl]; exact ⟨_, hq.1, hq.2, rfl⟩)
    (he (fun a n _ => by same_mem) hm ?_) fun a n _ => by same_mem
  exact (((hm.pool.extend.set 0 rfl).set 1 rfl).set 2 rfl).set 3 (Nat.add_comm ..) |>.to (by cases c.pool <;> rfl)

/-- The bytes that an option adds to its head. -/
def markLength (x : Option UInt64) : Nat := x.elim 0 fun _ => 9

/-- A place's bytes, by its two numbers, when its juror left and when it was removed. -/
theorem left_place {l : Place} : v = Encodable.encode l ↔ Tagged v 0 0 8 l.actor.toNat ∧ Tagged v 9 0 8 l.since.toNat ∧
    Tagged v 18 4 8 (flagWord l.left.isSome) ∧ (∀ y, l.left = some y → Tagged v 27 0 8 y.toNat) ∧
    Tagged v (27 + markLength l.left) 4 8 (flagWord l.removed.isSome) ∧
    (∀ y, l.removed = some y → Tagged v (27 + markLength l.left + 9) 0 8 y.toNat) ∧
    27 + markLength l.left + 9 + markLength l.removed = v.length := by
  have e (x : Option UInt64) : (Encodable.encode x).length = 9 + markLength x := by cases x <;> rfl
  rw [place_place, e, e, ← present_iff, ← present_iff]
  simp only [number_iff, and_assoc, ← Nat.add_assoc, Nat.reduceAdd]

set_option maxRecDepth 8000 in
/-- **The place's cell**, or no answer. -/
theorem placeCell_enter (hv : BytesIn ctx d v) (hv0 : v ≠ []) (ho : o + 1408 < 2 ^ 64) (hm : OpenedAt m o c)
    (hn : c.place = none)
    (no : (∀ c', ¬ DealTakes 23 v c c') → ∀ z, Q (.reverted z))
    (hQ : ∀ m' c', DealTakes 23 v c c' → OpenedAt m' o c' → (∀ a n, a + n ≤ o ∨ o + 1408 ≤ a → Same m m' a n) →
      Enter prog ctx 259 ⟨turned o (i + 1) off n ret s, m'⟩ Q) :
    Enter prog ctx 79 ⟨Nat.toU256 0 :: Nat.toU256 23 :: d :: i.toU256 :: v.length.toU256 :: (turned o i off n ret s).tail, m⟩ Q := by
  have at_ {q : St} : Ends prog ctx t_258d_c259 q Q ↔ Enter prog ctx 259 q Q := (code 259).symm
  have hskip : ¬ (23 < 22 ∨ 26 < 23 ∨ v = []) := by simpa using hv0
  have bad (hc : ¬ ∃ l : Place, v = Encodable.encode l) (z : Bytes) : Q (.reverted z) := no (fun c' h => hc (by
    rw [DealTakes, ite_eq_right hskip, ite_eq_right (by decide), ite_eq_left rfl] at h
    obtain ⟨q, h1, -⟩ := h
    exact ⟨q, h1⟩)) z
  have hs := hv.short
  have hh := hv.high
  have w : m.wordAt (o + 64) = (o + 1216).toU256 := hm.head 2 (by simp)
  have h0 : Row m (o + 1216) (placeWords none) := hn ▸ hm.place
  have he {M' : Memory} {l : Place} (hs : ∀ a n, a + n ≤ o + 1216 ∨ o + 1408 ≤ a → Same m M' a n)
      (h : Row M' (o + 1216) (placeWords (some l))) (hl : v = Encodable.encode l) : Enter prog ctx 259 ⟨turned o (i + 1) off n ret s, M'⟩ Q :=
    hQ M' { c with place := some l } (by rw [DealTakes, ite_eq_right hskip, ite_eq_right (by decide), ite_eq_left rfl]; exact ⟨_, hl, rfl⟩)
      ⟨hm.head.same (hs _ _ (by simp)), hm.deal.same (hs _ _ (by omega)) (hs _ _ (by omega)) (hs _ _ (by omega)),
        hm.pool.same (hs _ _ (by rw [poolWords_length]; omega)), h⟩ fun a n h => hs a n (by omega)
  steps_mem [code 79, turned, List.tail_cons, w]
  refine readUint0_enter hv (fun hc => ?_) fun k hk => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc ⟨_, (left_place.1 h).1⟩
  obtain ⟨actor, rfl⟩ := uint64_of hk.1
  have l1 := hk.le
  steps_mem [low64' hk.1]
  refine readUint_enter hv (by omega) (fun hc => ?_) fun k hp => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc ⟨_, (left_place.1 h).2.1⟩
  obtain ⟨since, rfl⟩ := uint64_of hp.1
  have l2 := hp.le
  steps_mem [low64' hp.1]
  refine readPresent_enter hv (by omega) (fun hc => ?_) fun b hb => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc ⟨_, by cases q.left <;> simp [flagWord], (left_place.1 h).2.2.1⟩
  have l3 := hb.le
  have at59 {q : St} : Ends prog ctx t_269c_c81 q Q ↔ Enter prog ctx 81 q Q := (code 81).symm
  have second {M : Memory} {left : Option UInt64} {w : U256} (hl : Tagged v 18 4 8 (flagWord left.isSome))
      (hl' : ∀ y, left = some y → Tagged v 27 0 8 y.toNat) (hk' : 27 + markLength left ≤ v.length) (hL : markLength left ≤ 9)
      (hs' : ∀ a n, a + n ≤ o + 1216 ∨ o + 1408 ≤ a → Same m M a n)
      (hr : Row M (o + 1216) (placeWords (some ⟨actor, since, left, none⟩))) :
      Enter prog ctx 81 ⟨w :: (27 + markLength left).toU256 :: Nat.toU256 9892 :: d :: v.length.toU256 :: (o + 1216).toU256 ::
        Nat.toU256 9792 :: i.toU256 :: Nat.toU256 1 :: (turned o i off n ret s).tail, M⟩ Q := by
    have same {q : Place} (h : v = Encodable.encode q) : q.left = left := by
      obtain ⟨-, -, h3, h4, -⟩ := left_place.1 h
      have e := h3.inj hl
      cases hq : q.left with
      | none => cases hx : left with
        | none => rfl
        | some y => rw [hq, hx] at e; cases e
      | some x => cases hx : left with
        | none => rw [hq, hx] at e; cases e
        | some y => exact congrArg some (UInt64.toNat_inj.1 ((h4 x hq).inj (hl' y hx)))
    steps [code 81, turned, List.tail_cons]
    refine readPresent_enter hv hk' (fun hc => ?_) fun b hd => ?_
    · steps []
      refine bad fun ⟨q, h⟩ => ?_
      obtain ⟨-, -, -, -, h5, -⟩ := left_place.1 h
      rw [same h] at h5
      exact hc ⟨_, by cases q.removed <;> simp [flagWord], h5⟩
    have l4 := hd.le
    cases b with
    | false =>
      have e : ((yes (false = true)).eqCheck 0).eqCheck 0 = Nat.toU256 0 := by decide +kernel
      have e' : (Nat.toU256 0).eqCheck 0 = Nat.toU256 1 := by decide +kernel
      steps_mem [e, e']
      refine consumed_enter (by omega) (by omega) (fun hc => ?_) fun hc => ?_
      · steps []
        refine bad fun ⟨q, h⟩ => ?_
        obtain ⟨-, -, -, -, h5, -, h7⟩ := left_place.1 h
        rw [same h] at h5 h7
        cases hx : q.removed with
        | none => rw [hx] at h7; exact hc h7
        | some y => rw [hx] at h5; exact absurd (h5.inj hd) (by simp [flagWord])
      steps [↓at_, Nat.toU256_add_toU256]
      exact he (l := ⟨actor, since, left, none⟩) (fun a n h => (hs' a n h).trans (by same_mem)) ((hr.set 4 rfl).to rfl)
        (left_place.2 ⟨hk, hp, hl, hl', hd, (fun _ hy => nomatch hy), hc⟩)
    | true =>
      have e : ((yes True).eqCheck 0).eqCheck 0 = Nat.toU256 1 := by decide +kernel
      have e' : (Nat.toU256 1).eqCheck 0 = Nat.toU256 0 := by decide +kernel
      have e0 : ¬ Nat.toU256 0 = Nat.toU256 1 := by decide +kernel
      steps_mem [e, e']
      refine readUint_enter hv (by omega) (fun hc => ?_) fun k hq => ?_
      · steps []
        refine bad fun ⟨q, h⟩ => ?_
        obtain ⟨-, -, -, -, h5, h6, -⟩ := left_place.1 h
        rw [same h] at h5 h6
        cases hx : q.removed with
        | none => rw [hx] at h5; exact absurd (h5.inj hd) (by decide)
        | some y => exact hc ⟨_, h6 y hx⟩
      obtain ⟨removed, rfl⟩ := uint64_of hq.1
      have l5 := hq.le
      steps_mem [low64' hq.1, code 260]
      refine consumed_enter (by omega) (by omega) (fun hc => ?_) fun hc => ?_
      · steps []
        refine bad fun ⟨q, h⟩ => ?_
        obtain ⟨-, -, -, -, h5, -, h7⟩ := left_place.1 h
        rw [same h] at h5 h7
        cases hx : q.removed with
        | none => rw [hx] at h5; exact absurd (h5.inj hd) (by decide)
        | some y => rw [hx] at h7; exact hc h7
      steps [↓at_, Nat.toU256_add_toU256]
      exact he (l := ⟨actor, since, left, some removed⟩) (fun a n h => (hs' a n h).trans (by same_mem)) (((hr.set 4 rfl).set 5 rfl).to rfl)
        (left_place.2 ⟨hk, hp, hl, hl', hd, fun _ hy => Option.some.inj hy ▸ hq, hc⟩)
  cases b with
  | false =>
    have e : ((yes (false = true)).eqCheck 0).eqCheck 0 = Nat.toU256 0 := by decide +kernel
    have e' : (Nat.toU256 0).eqCheck 0 = Nat.toU256 1 := by decide +kernel
    steps_mem [e, e', ↓at59]
    exact second (left := none) hb (fun _ hy => nomatch hy) (by simpa [markLength] using l3) (by simp [markLength])
      (fun a n _ => by same_mem) ((((h0.extend.set 0 rfl).set 1 rfl).set 2 rfl).to rfl)
  | true =>
    have e : ((yes True).eqCheck 0).eqCheck 0 = Nat.toU256 1 := by decide +kernel
    have e' : (Nat.toU256 1).eqCheck 0 = Nat.toU256 0 := by decide +kernel
    have e0 : ¬ Nat.toU256 0 = Nat.toU256 1 := by decide +kernel
    steps_mem [e, e']
    refine readUint_enter hv (by omega) (fun hc => ?_) fun k hq => ?_
    · steps []
      refine bad fun ⟨q, h⟩ => ?_
      obtain ⟨-, -, h3, h4, -⟩ := left_place.1 h
      cases hl : q.left with
      | none => rw [hl] at h3; exact absurd (h3.inj hb) (by decide)
      | some y => exact hc ⟨_, h4 y hl⟩
    obtain ⟨left, rfl⟩ := uint64_of hq.1
    have l4 := hq.le
    steps_mem [low64' hq.1, ↓at59]
    exact second (left := some left) hb (fun _ hy => Option.some.inj hy ▸ hq) (by simpa [markLength] using l4) (by simp [markLength])
      (fun a n _ => by same_mem) (((((h0.extend.set 0 rfl).set 1 rfl).set 2 rfl).set 3 rfl).to rfl)

/-- A count's bytes. -/
theorem count_place {n : UInt64} : v = Encodable.encode n ↔ Tagged v 0 0 8 n.toNat ∧ 9 = v.length := by rw [has_all, number_iff, number_length]

/-- **The count's cell**, or no answer. -/
theorem countCell_enter (hv : BytesIn ctx d v) (hv0 : v ≠ []) (ho : o + 1408 < 2 ^ 64) (hm : OpenedAt m o c)
    (no : (∀ c', ¬ DealTakes 24 v c c') → ∀ z, Q (.reverted z))
    (hQ : ∀ m' c', DealTakes 24 v c c' → OpenedAt m' o c' → (∀ a n, a + n ≤ o ∨ o + 1408 ≤ a → Same m m' a n) →
      Enter prog ctx 259 ⟨turned o (i + 1) off n ret s, m'⟩ Q) :
    Enter prog ctx 79 ⟨Nat.toU256 0 :: Nat.toU256 24 :: d :: i.toU256 :: v.length.toU256 :: (turned o i off n ret s).tail, m⟩ Q := by
  have at_ {q : St} : Ends prog ctx t_258d_c259 q Q ↔ Enter prog ctx 259 q Q := (code 259).symm
  have hskip : ¬ (24 < 22 ∨ 26 < 24 ∨ v = []) := by simpa using hv0
  have bad (hc : ¬ ∃ n : UInt64, v = Encodable.encode n) (z : Bytes) : Q (.reverted z) := no (fun c' h => hc (by
    rw [DealTakes, ite_eq_right hskip, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at h
    obtain ⟨q, h1, -⟩ := h
    exact ⟨q, h1⟩)) z
  have hs := hv.short
  have hh := hv.high
  steps_mem [code 79, turned, List.tail_cons]
  refine readUint0_enter hv (fun hc => ?_) fun k hk => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc ⟨_, (count_place.1 h).1⟩
  obtain ⟨count, rfl⟩ := uint64_of hk.1
  steps_mem [low64' hk.1]
  refine consumed_enter (by omega) (by omega) (fun hc => ?_) fun hc => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc (count_place.1 h).2
  steps [↓at_, Nat.toU256_add_toU256]
  refine hQ _ { c with count := some count } (by
      rw [DealTakes, ite_eq_right hskip, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      exact ⟨_, count_place.2 ⟨hk, hc⟩, rfl⟩) ⟨hm.head.set 3 rfl, ?_, ?_, ?_⟩ fun a n _ => by same_mem
  · exact hm.deal.same (by same_mem) (by same_mem) (by same_mem)
  · exact hm.pool.same (by rw [poolWords_length]; same_mem)
  · exact hm.place.same (by rw [placeWords_length]; same_mem)

/-- A ballot's bytes. -/
theorem side_place {b : Side} : v = Encodable.encode b ↔ Tagged v 0 0 8 (sideWord b - 1) ∧ 9 = v.length := by rw [has_all, side_iff, side_length]

/-- **The ballot's cell**, or no answer. The contract only checks it. -/
theorem ballotCell_enter (hv : BytesIn ctx d v) (hv0 : v ≠ []) (hm : OpenedAt m o c)
    (no : (∀ c', ¬ DealTakes 26 v c c') → ∀ z, Q (.reverted z))
    (hQ : ∀ m' c', DealTakes 26 v c c' → OpenedAt m' o c' → (∀ a n, a + n ≤ o ∨ o + 1408 ≤ a → Same m m' a n) →
      Enter prog ctx 259 ⟨turned o (i + 1) off n ret s, m'⟩ Q) :
    Enter prog ctx 79 ⟨Nat.toU256 0 :: Nat.toU256 26 :: d :: i.toU256 :: v.length.toU256 :: (turned o i off n ret s).tail, m⟩ Q := by
  have at_ {q : St} : Ends prog ctx t_258d_c259 q Q ↔ Enter prog ctx 259 q Q := (code 259).symm
  have hskip : ¬ (26 < 22 ∨ 26 < 26 ∨ v = []) := by simpa using hv0
  have bad (hc : ¬ ∃ b : Side, v = Encodable.encode b) (z : Bytes) : Q (.reverted z) := no (fun c' h => hc (by
    rw [DealTakes, ite_eq_right hskip, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
    obtain ⟨q, h1, -⟩ := h
    exact ⟨q, h1⟩)) z
  have hs := hv.short
  have hh := hv.high
  steps_mem [code 79, turned, List.tail_cons]
  refine readUint_enter hv (by omega) (fun hc => ?_) fun k hk => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc ⟨_, (side_place.1 h).1⟩
  have hk1 := hk.1
  steps_mem [low64' hk.1, code 255]
  refine check (gt_zero (by omega) (by omega)) (fun hc => bad (fun ⟨b, h⟩ => hc ?_) _) fun h1 => ?_
  · rw [hk.inj (side_place.1 h).1]; cases b <;> decide
  obtain ⟨b, rfl⟩ : ∃ b : Side, k = sideWord b - 1 := by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [⟨.payer, rfl⟩, ⟨.payee, rfl⟩]
  rw [ite_self]
  refine consumed_enter (by omega) (by omega) (fun hc => ?_) fun hc => ?_
  · steps []
    exact bad fun ⟨q, h⟩ => hc (side_place.1 h).2
  steps [↓at_, Nat.toU256_add_toU256]
  exact hQ _ { c with ballot := some b } (by
      rw [DealTakes, ite_eq_right hskip, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      exact ⟨_, side_place.2 ⟨hk, hc⟩, rfl⟩) ⟨hm.head, hm.deal, hm.pool, hm.place⟩ fun _ _ _ => .refl

/-- A flag's bytes. -/
theorem flag_iff {b : Bool} : Tagged v o 0 8 (flagWord b) ↔ Has v o (Encodable.encode b) := by
  cases b <;> exact ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

/-- An offer's bytes. -/
theorem offer_iff {x : Option LegalKernel.Amount} : Tagged v o 6 32 (offerWord x) ∧ offerWord x ≤ sizeLimit ↔ (∀ a ∈ x, a < sizeLimit) ∧ Has v o (Codec.offer.encode x) := by
  have e : offerWord x ≤ sizeLimit ↔ ∀ a ∈ x, a < sizeLimit := by
    cases x with
    | none => exact ⟨(fun _ _ h => nomatch h), fun _ => Nat.zero_le _⟩
    | some a => simp [offerWord, Nat.add_one_le_iff]
  rw [← e]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Nat.lt_of_le_of_lt h.1 (by decide), h.2⟩, h.1⟩⟩

/-- Every number is an offer's word. -/
theorem offer_of (n : Nat) : ∃ x, offerWord x = n := by
  cases n with
  | zero => exact ⟨none, rfl⟩
  | succ n => exact ⟨some n, rfl⟩

/-- An encoding lies within the bytes. -/
theorem _root_.Knomosis.StepVMRoot.Has.within {ys : List UInt8} (h : Has v o ys) (hy : 0 < ys.length) : o + ys.length ≤ v.length := h.length (List.ne_nil_of_length_pos hy)

set_option maxRecDepth 8000 in
/-- **The deal's cell**, or no answer. -/
theorem dealCell_enter (hv : BytesIn ctx d v) (hv0 : v ≠ []) (ho : o + 1408 < 2 ^ 64) (hm : OpenedAt m o c)
    (hn : c.deal = none)
    (no : (∀ c', ¬ DealTakes 25 v c c') → ∀ z, Q (.reverted z))
    (hQ : ∀ m' c', DealTakes 25 v c c' → OpenedAt m' o c' → (∀ a n, a + n ≤ o ∨ o + 1408 ≤ a → Same m m' a n) →
      Enter prog ctx 259 ⟨turned o (i + 1) off n ret s, m'⟩ Q) :
    Enter prog ctx 79 ⟨Nat.toU256 0 :: Nat.toU256 25 :: d :: i.toU256 :: v.length.toU256 :: (turned o i off n ret s).tail, m⟩ Q := by
  have at_ {q : St} : Ends prog ctx t_2640_c80 q Q ↔ Enter prog ctx 80 q Q := (code 80).symm
  have hskip : ¬ (25 < 22 ∨ 26 < 25 ∨ v = []) := by simpa using hv0
  have bad (hc : ¬ ∃ x : Deal, Deal.fieldsBounded x ∧ v = Encodable.encode x) (z : Bytes) : Q (.reverted z) := no (fun c' h => hc (by
    rw [DealTakes, ite_eq_right hskip, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at h
    obtain ⟨q, h1, h2, -⟩ := h
    exact ⟨q, h1, h2⟩)) z
  have hs := hv.short
  have hh := hv.high
  have h0 : DealAt m (o + 128) (o + 704) (o + 896) none := hn ▸ hm.deal
  have h01 : Row m (o + 704) (roundWords 0 none) := h0.first.elim fun _ h => h
  have h02 : Row m (o + 896) (roundWords 0 none) := h0.appeal.elim fun _ h => h
  have w : m.wordAt o = (o + 128).toU256 := hm.head 0 (by simp)
  have hw : Nat.toU256 1 <<< 112 = sizeLimit.toU256 := by decide +kernel
  steps_mem [code 79, turned, List.tail_cons, w]
  refine readTerms_enter hv (by omega) (h0.own.extend) (fun hc => ?_) fun terms m1 b1 g1 l1 r1 s1 => ?_
  · steps []
    exact bad fun ⟨x, h, h'⟩ => hc ⟨_, h.1, ((deal_place h.1.1).1 h').1⟩
  steps_mem []
  refine readUint_enter hv (by omega) (fun hc => ?_) fun k g2 => ?_
  · steps []
    exact bad fun ⟨x, h, h'⟩ => hc ⟨_, number_iff.2 ((deal_place h.1.1).1 h').2.1⟩
  have k2 := g2.le
  obtain ⟨began, rfl⟩ := uint64_of g2.1
  have w1 : m1.wordAt o = (o + 128).toU256 := by rw [(s1 o 32 (by omega)).wordAt (by omega) (by omega), wordAt_extend, w]
  steps_mem [low64' g2.1, w1]
  refine readUint_enter hv (by omega) (fun hc => ?_) fun k gp => ?_
  · steps []
    exact bad fun ⟨x, h, h'⟩ => hc ⟨_, number_iff.2 ((deal_place h.1.1).1 h').2.2.1⟩
  have kp := gp.le
  obtain ⟨places, rfl⟩ := uint64_of gp.1
  steps_mem [low64' gp.1, w1]
  refine readUint_enter hv (by omega) (fun hc => ?_) fun k gf => ?_
  · steps []
    exact bad fun ⟨x, h, h'⟩ => hc ⟨_, flag_iff.2 ((deal_place h.1.1).1 h').2.2.2.1⟩
  have l2 := gf.le
  have gf' := gf.1
  steps_mem [low64' gf.1, w1]
  refine check (gt_zero (by omega) (by omega)) (fun hc => bad (fun ⟨x, h, h'⟩ => hc ?_) _) fun h1 => ?_
  · rw [gf.inj (flag_iff.2 ((deal_place h.1.1).1 h').2.2.2.1)]; cases x.accepted <;> decide
  obtain ⟨accepted, rfl⟩ : ∃ b : Bool, k = flagWord b := by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have e1 : (if 1 = flagWord accepted then 1 else 0) = flagWord accepted := by cases accepted <;> rfl
  have w2 : m1.wordAt (o + 128 + 480) = (o + 704).toU256 := r1 15 (by simp [termWords])
  have w3 : m1.wordAt (o + 128 + 512) = (o + 896).toU256 := r1 16 (by simp [termWords])
  steps_mem [e1]
  refine readAmount_enter hv (by omega) (fun hc => ?_) fun k g3 => ?_
  · steps []
    exact bad fun ⟨x, h, h'⟩ => hc ⟨_, (offer_iff.2 ⟨h.2.1, ((deal_place h.1.1).1 h').2.2.2.2.1⟩).1⟩
  have l3 := g3.le
  have g3' := g3.1
  obtain ⟨byPayer, rfl⟩ := offer_of k
  have w1' : ∀ {a b c : Nat}, (((m1.write (o + 128 + 288) a.toU256.toBytes).write (o + 128 + 320) b.toU256.toBytes).write (o + 128 + 352) c.toU256.toBytes).wordAt o =
      (o + 128).toU256 := by intros; rw [wordAt_other (by omega), wordAt_other (by omega), wordAt_other (by omega), w1]
  steps_mem [hw, w1, w1']
  refine check (gt_zero (by omega) (by decide)) (fun hc => bad (fun ⟨x, h, h'⟩ => hc ?_) _) fun h2 => ?_
  · have := offer_iff.2 ⟨h.2.1, ((deal_place h.1.1).1 h').2.2.2.2.1⟩
    rw [g3.inj this.1]; exact this.2
  refine readAmount_enter hv (by omega) (fun hc => ?_) fun k g4 => ?_
  · steps []
    exact bad fun ⟨x, h, h'⟩ => hc ⟨_, (offer_iff.2 ⟨h.2.2, ((deal_place h.1.1).1 h').2.2.2.2.2.1⟩).1⟩
  have l4 := g4.le
  have g4' := g4.1
  obtain ⟨byPayee, rfl⟩ := offer_of k
  steps_mem [hw, w1, w1']
  refine check (gt_zero (by omega) (by decide)) (fun hc => bad (fun ⟨x, h, h'⟩ => hc ?_) _) fun h3 => ?_
  · have := offer_iff.2 ⟨h.2.2, ((deal_place h.1.1).1 h').2.2.2.2.2.1⟩
    rw [g4.inj this.1]; exact this.2
  refine readUint_enter hv (by omega) (fun hc => ?_) fun k g5 => ?_
  · steps []
    exact bad fun ⟨x, h, h'⟩ => hc ⟨_, number_iff.2 ((deal_place h.1.1).1 h').2.2.2.2.2.2.1⟩
  have l5 := g5.le
  obtain ⟨offered, rfl⟩ := uint64_of g5.1
  steps_mem [low64' g5.1, w1, w2, w3]
  have r2 := ((((((r1.set 9 (v := began.toNat) rfl).set 10 (v := places.toNat) rfl).set 11 (v := flagWord accepted) rfl).set 12
    (v := offerWord byPayer) rfl).set 13 (v := offerWord byPayee) rfl).set 14 (v := offered.toNat) rfl).extend (a := o + 128 + 480) (n := 32)
  have s2 (a k : Nat) (hk : a + k ≤ o + 128 ∨ o + 704 ≤ a) : Same m _ a k := .trans (.trans (by same_mem) (s1 a k (by omega)))
    (show Same m1 (((((((m1.write (o + 128 + 32 * 9) began.toNat.toU256.toBytes).write (o + 128 + 32 * 10) places.toNat.toU256.toBytes).write
      (o + 128 + 32 * 11) (flagWord accepted).toU256.toBytes).write (o + 128 + 32 * 12) (offerWord byPayer).toU256.toBytes).write
      (o + 128 + 32 * 13) (offerWord byPayee).toU256.toBytes).write (o + 128 + 32 * 14) offered.toNat.toU256.toBytes).extend (o + 128 + 480) 32) a k
      by same_mem)
  simp only [Nat.reduceMul] at r2 s2
  revert r2 s2
  generalize ((((((m1.write (o + 128 + 288) _).write (o + 128 + 320) _).write (o + 128 + 352) _).write (o + 128 + 384) _).write (o + 128 + 416) _).write
    (o + 128 + 448) _).extend _ _ = m2
  intro r2 s2
  refine readJury_enter hv (by omega) (by omega) (h01.same (s2 _ _ (by omega))) (fun hc => ?_) fun first m3 g6 r3 s3 => ?_
  · steps []
    exact bad fun ⟨x, h, h'⟩ => hc ⟨_, ((deal_place h.1.1).1 h').2.2.2.2.2.2.2.1⟩
  have w4 : m3.wordAt o = (o + 128).toU256 := by
    rw [(s3 o 32 (by omega)).wordAt (by omega) (by omega), (s2 o 32 (by omega)).wordAt (by omega) (by omega), w]
  have w5 : m3.wordAt (o + 128 + 512) = (o + 896).toU256 := by
    rw [(s3 (o + 128 + 512) 32 (by omega)).wordAt (by omega) (by omega)]; exact r2 16 (by simp [termWords])
  have n6 := jury_length first
  have l6 := g6.within (by omega)
  steps_mem [w4, w5]
  refine readJury_enter hv l6 (by omega) ((h02.same (s2 _ _ (by omega))).same (s3 _ _ (by omega))).extend
    (fun hc => ?_) fun again m4 g7 r4 s4 => ?_
  · steps []
    refine bad fun ⟨x, h, h'⟩ => ?_
    obtain ⟨-, -, -, -, -, -, -, k6, k7, -⟩ := (deal_place h.1.1).1 h'
    rw [round_unique k6 g6] at k7
    exact hc ⟨_, k7⟩
  replace s4 (a k : Nat) (hk : a + k ≤ o + 896 ∨ o + 1088 ≤ a) : Same m3 m4 a k := .trans .extend (s4 a k (by omega))
  have w6 : m4.wordAt o = (o + 128).toU256 := by rw [(s4 o 32 (by omega)).wordAt (by omega) (by omega), w4]
  have w7 : m4.wordAt (o + 128 + 512) = (o + 896).toU256 := by
    rw [(s4 (o + 128 + 512) 32 (by omega)).wordAt (by omega) (by omega), w5]
  have n7 := jury_length again
  have l7 := g7.within (by omega)
  have w8 : m4.wordAt (o + 896) = (flagWord again.isSome).toU256 := (r4 0 (by rw [roundWords_length]; omega)).trans (by cases again <;> rfl)
  have r5 := (r2.same (s3 _ _ (by simp [termWords]))).same (s4 _ _ (by simp [termWords]))
  have r6 : Row m4 (o + 704) (roundWords 0 first) := r3.same (s4 _ _ (by rw [roundWords_length]; omega))
  have s6 (a k : Nat) (hk : a + k ≤ o + 128 ∨ o + 1088 ≤ a) : Same m m4 a k := ((s2 a k (by omega)).trans (s3 a k (by omega))).trans (s4 a k (by omega))
  have done {M : Memory} {by_ : LegalKernel.ActorId} (hs : ∀ a k, a + k ≤ o + 672 ∨ o + 704 ≤ a → Same m4 M a k)
      (hM : again.isSome = true → M.wordAt (o + 672) = by_.toNat.toU256) (hM' : again = none → M.wordAt (o + 672) = m4.wordAt (o + 672))
      (hl : 296 + (Encodable.encode first).length + (Encodable.encode again).length + (if again.isSome then 9 else 0) = v.length)
      (hb : again.isSome = true → Tagged v (296 + (Encodable.encode first).length + (Encodable.encode again).length) 0 8 by_.toNat) :
      Enter prog ctx 259 ⟨turned o (i + 1) off n ret s, M⟩ Q := by
    have f : Deal.fieldsBounded ⟨terms, began, places, accepted, byPayer, byPayee, offered, first, again.map (·, by_)⟩ :=
      ⟨b1, (offer_iff.1 ⟨g3, h2⟩).1, (offer_iff.1 ⟨g4, h3⟩).1⟩
    have e : (again.map (·, by_)).map (·.1) = again := by cases again <;> rfl
    refine hQ M { c with deal := some _ } (by
      rw [DealTakes, ite_eq_right hskip, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      refine ⟨_, f, (deal_place b1.1).2 ⟨g1, number_iff.1 g2, number_iff.1 gp, flag_iff.1 gf, (offer_iff.1 ⟨g3, h2⟩).2, (offer_iff.1 ⟨g4, h3⟩).2, number_iff.1 g5, g6, ?_, ?_, ?_⟩, rfl⟩
      · rw [e]; exact g7
      · rw [e]
        cases again with
        | none => rfl
        | some r => exact number_iff.1 (hb rfl)
      · rw [e, ← hl]
        cases again with
        | none => rfl
        | some r => exact congrArg _ (number_length by_))
      ⟨hm.head.same ((s6 _ _ (by simp)).trans (hs _ _ (by simp))), ⟨fun j hj => ?_, ?_, ?_⟩,
        hm.pool.same ((s6 _ _ (by omega)).trans (hs _ _ (by omega))), hm.place.same ((s6 _ _ (by omega)).trans (hs _ _ (by omega)))⟩
      fun a k hk => (s6 a k (by omega)).trans (hs a k (by omega))
    · generalize hT : dealWords (o + 704) (o + 896) _ = T at hj ⊢
      have r5' : Row m4 (o + 128) (T.set 17 0) := r5.to (by rw [← hT]; rfl)
      have hj' : j < 18 := by rw [← hT, dealWords_length] at hj; exact hj
      have h5 := r5' j (by rwa [List.length_set])
      by_cases e17 : j = 17
      · subst e17
        subst hT
        cases again with
        | none => exact (hM' rfl).trans h5
        | some r => exact hM rfl
      · rw [List.getElem_set_ne (Ne.symm e17)] at h5
        rw [(hs (o + 128 + 32 * j) 32 (by omega)).wordAt (by omega) (by omega), h5]
    · refine ⟨0, ?_⟩
      show Row M (o + 704) (roundWords 0 first)
      exact r6.same (hs _ _ (by rw [roundWords_length]; omega))
    · refine ⟨0, ?_⟩
      show Row M (o + 896) (roundWords 0 ((again.map (·, by_)).map (·.1)))
      rw [e]
      exact r4.same (hs _ _ (by rw [roundWords_length]; omega))
  steps_mem [w6, w7, w8]
  cases again with
  | none =>
    rw [ite_eq_left (by rfl)]
    refine consumed_enter (by omega) (by omega) (fun hc => ?_) fun hc => ?_
    · steps []
      refine bad fun ⟨x, h, h'⟩ => ?_
      obtain ⟨-, -, -, -, -, -, -, k6, k7, -, k9⟩ := (deal_place h.1.1).1 h'
      obtain rfl := round_unique k6 g6
      have := round_unique k7 g7
      cases ha : x.appeal with
      | none => rw [ha] at k9; exact hc k9
      | some y => rw [ha] at this; cases this
    steps [↓at_]
    refine turn_next.2 (done (by_ := 0) (fun a k _ => by same_mem) nofun (fun _ => ?_) hc nofun)
    rw [wordAt_extend, wordAt_extend]
  | some r =>
    rw [ite_eq_right (show ¬ (flagWord (some r).isSome).toU256 = 0 by show ¬ Nat.toU256 1 = 0; decide +kernel)]
    have bad' (hc : ¬ ∃ y : LegalKernel.ActorId, Tagged v (296 + (Encodable.encode first).length + (Encodable.encode (some r)).length) 0 8 y.toNat ∧
        296 + (Encodable.encode first).length + (Encodable.encode (some r)).length + 9 = v.length) := bad fun ⟨x, h, h'⟩ => by
      obtain ⟨-, -, -, -, -, -, -, k6, k7, k8, k9⟩ := (deal_place h.1.1).1 h'
      obtain rfl := round_unique k6 g6
      have hr := round_unique k7 g7
      cases ha : x.appeal with
      | none => rw [ha] at hr; cases hr
      | some y => rw [ha] at k8 k9; rw [ha] at hr; rw [hr] at k8 k9; exact hc ⟨y.2, number_iff.2 k8, by rw [← k9]; exact congrArg _ (number_length y.2).symm⟩
    refine readUint_enter hv (by omega) (fun hc => ?_) fun k g8 => ?_
    · steps []
      exact bad' fun ⟨y, h, _⟩ => hc ⟨_, h⟩
    obtain ⟨by_, rfl⟩ := uint64_of g8.1
    have l8 := g8.le
    steps_mem [low64' g8.1, code 258]
    refine consumed_enter (by omega) (by omega) (fun hc => ?_) fun hc => ?_
    · steps []
      exact bad' fun ⟨y, _, h⟩ => hc h
    steps [↓at_]
    exact turn_next.2 (done (by_ := by_) (fun a k _ => by same_mem) (fun _ => wordAt_same rfl) nofun hc fun _ => g8)

/-! ### The loop -/

variable {k signer pos l N : Nat} {xs : Bytes} {cs : Nat → Raw × Bytes} {room : Prop} [Decidable room]

/-- **A cell**: what it adds, or no answer. -/
theorem dealTurn_enter {j : Nat} (h : Question ctx k xs signer pos cs N room) (hl : l = xs.length) (hi : i < N) (hj : (cs i).1.1 = j.toU256) (hj' : j ≤ 30)
    (ho : o + 1408 < 2 ^ 64) (hm : OpenedAt m o c) (hu : Unread j c) (no : (∀ c', ¬ DealTakes j (cs i).2 c c') → ∀ z, Q (.reverted z))
    (hQ : ∀ m' c', DealTakes j (cs i).2 c c' → OpenedAt m' o c' → (∀ a n, a + n ≤ o ∨ o + 1408 ≤ a → Same m m' a n) →
      Enter prog ctx 259 ⟨turned o (i + 1) (cellsAt l).toU256 N.toU256 ret s, m'⟩ Q) :
    Enter prog ctx 259 ⟨turned o i (cellsAt l).toU256 N.toU256 ret s, m⟩ Q := by
  subst hl
  have hs := h.short
  have hc := h.places
  have hin := h.high i hi
  have hO : cellsAt xs.length ≤ cellPlace xs.length cs N i := by unfold cellPlace; omega
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 N) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  have kind {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := byte_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
    ((h.cellKind i hi).trans hj) (by omega) (show j < 256 by omega)
  have at_ {q : St} : Ends prog ctx t_25cb_c78 q Q ↔ Enter prog ctx 78 q Q := (code 78).symm
  have e : j.toU256.and (Nat.toU256 255) = j.toU256 := kind_byte' (by omega)
  have e' : (Nat.toU256 255).and j.toU256 = j.toU256 := kind_byte (by omega)
  have hv := h.held i hi
  refine (code 259).2 ?_
  steps [turned]
  rw [ite_eq_right hlt]
  steps [h.opened hi, kind, Nat.toU256_add_toU256, h.string hi, e, e', ↓at_]
  have hlt : j.toU256.ltCheck (Nat.toU256 22) = yes (j < 22) := yes_lt (by omega) (by omega)
  have hn : ((cs i).2.length.toU256).eqCheck 0 = yes ((cs i).2 = []) := by
    rw [zero_test (by omega)]; exact yes_congr List.length_eq_zero_iff
  have skip (hs : j < 22 ∨ 26 < j ∨ (cs i).2 = []) {w a b d : U256} (hw : ¬ w = 0) :
      Enter prog ctx 79 ⟨w :: a :: b :: i.toU256 :: d :: (turned o i (cellsAt xs.length).toU256 N.toU256 ret s).tail, m⟩ Q := by
    have at_ {q : St} : Ends prog ctx t_2640_c80 q Q ↔ Enter prog ctx 80 q Q := (code 80).symm
    refine (code 79).2 ?_
    steps [turned, List.tail_cons]
    rw [ite_eq_right hw]
    exact turn_next.2 (hQ m _ (by rw [DealTakes, ite_eq_left hs]) hm fun _ _ _ => .refl)
  have skip' (hs : j < 22 ∨ 26 < j) {w a b d : U256} (hw : ¬ w = 0) :
      Enter prog ctx 78 ⟨w :: a :: b :: i.toU256 :: d :: (turned o i (cellsAt xs.length).toU256 N.toU256 ret s).tail, m⟩ Q := by
    have at_ {q : St} : Ends prog ctx t_25d2_c79 q Q ↔ Enter prog ctx 79 q Q := (code 79).symm
    refine (code 78).2 ?_
    steps [turned, List.tail_cons, ↓at_]
    rw [ite_eq_left (U256.eqCheck_eq_zero_iff.2 hw)]
    exact skip (hs.imp_right .inl) hw
  rw [hlt, yes_not]
  by_cases h22 : j < 22
  · rw [ite_eq_left (by rw [yes_eq_zero]; exact not_not.2 h22)]
    exact skip' (.inl h22) (by rw [yes_eq_zero]; exact not_not.2 h22)
  rw [ite_eq_right (by rw [yes_eq_zero, not_not]; exact h22)]
  rw [show j.toU256.ltCheck (Nat.toU256 27) = yes (j < 27) from yes_lt (by omega) (by omega), yes_not]
  by_cases h27 : j < 27
  on_goal 2 => exact skip' (.inr (by omega)) (by rw [yes_eq_zero]; exact not_not.2 h27)
  have at_ {q : St} : Ends prog ctx t_25d2_c79 q Q ↔ Enter prog ctx 79 q Q := (code 79).symm
  refine (code 78).2 ?_
  steps [turned, ↓at_]
  rw [ite_eq_right (by rw [yes_not, yes_eq_zero, not_not]; exact not_not.2 h27), hn]
  by_cases h0 : (cs i).2 = []
  · exact skip (.inr (.inr h0)) (by rw [yes_eq_zero]; exact not_not.2 h0)
  rw [show yes ((cs i).2 = []) = Nat.toU256 0 by unfold yes; rw [ite_eq_right h0]]
  obtain rfl | rfl | rfl | rfl | rfl : j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 := by omega
  · exact poolCell_enter hv h0 ho hm no hQ
  · exact placeCell_enter hv h0 ho hm (hu.1 rfl) no hQ
  · exact countCell_enter hv h0 ho hm no hQ
  · exact dealCell_enter hv h0 ho hm (hu.2 rfl) no hQ
  · exact ballotCell_enter hv h0 hm no hQ

/-- What the first cells tell of the deals. -/
def DealDrew (cs : Nat → Raw × Bytes) : Nat → DealCells → Prop
  | 0, c => c = .empty
  | i + 1, c' => ∃ c, DealDrew cs i c ∧ DealTakes (cs i).1.1.toNat (cs i).2 c c'

/-- What the cells tell keeps its bounds. -/
theorem DealDrew.bounded : ∀ {i : Nat} {c : DealCells}, DealDrew cs i c → (∀ d ∈ c.deal, Deal.fieldsBounded d) ∧ ∀ q ∈ c.pool, JuryPool.fieldsBounded q := by
  intro i
  induction i with
  | zero => rintro c rfl; exact ⟨nofun, nofun⟩
  | succ i ih =>
    rintro c' ⟨c, h, ht⟩
    have hc := ih h
    unfold DealTakes at ht
    split at ht
    · subst ht; exact hc
    split at ht
    · obtain ⟨q, hq, -, rfl⟩ := ht
      exact ⟨hc.1, fun _ e => Option.some.inj e ▸ hq⟩
    split at ht
    · obtain ⟨_, -, rfl⟩ := ht; exact hc
    split at ht
    · obtain ⟨_, -, rfl⟩ := ht; exact hc
    split at ht
    · obtain ⟨d, hd, -, rfl⟩ := ht
      exact ⟨fun _ e => Option.some.inj e ▸ hd, hc.2⟩
    · obtain ⟨_, -, rfl⟩ := ht; exact hc

/-- What no cell has told is not known. -/
theorem DealDrew.unread {j : Nat} : ∀ {i : Nat} {c : DealCells}, DealDrew cs i c → (∀ i' < i, (cs i').1.1.toNat = j → j < 22) → Unread j c := by
  intro i
  induction i with
  | zero => rintro c rfl _; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ i ih =>
    rintro c' ⟨c, h, ht⟩ hj
    have hc := ih h fun i' hi => hj i' (by omega)
    have h1 := hj i (by omega)
    unfold DealTakes at ht
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e
    · have := hc.1 rfl
      (repeat' split at ht) <;> first
        | (subst ht; exact this)
        | (obtain ⟨_, _, _, rfl⟩ := ht; exact this)
        | (obtain ⟨_, _, rfl⟩ := ht; omega)
    · have := hc.2 rfl
      (repeat' split at ht) <;> first
        | (subst ht; exact this)
        | (obtain ⟨_, _, rfl⟩ := ht; exact this)
        | (obtain ⟨_, _, _, rfl⟩ := ht; omega)

/-- **The loop over the cells.** -/
theorem dealTurns_enter (h : Question ctx k xs signer pos cs N room) (hl : l = xs.length) (hk : ∀ i < N, (cs i).1.1.toNat ≤ 30)
    (once : ∀ i < N, ∀ i' < i, (cs i').1.1.toNat = (cs i).1.1.toNat → (cs i).1.1.toNat < 22) (ho : o + 1408 < 2 ^ 64)
    (no : ∀ i < N, ∀ c, (∀ c', ¬ DealTakes (cs i).1.1.toNat (cs i).2 c c') → ∀ z, Q (.reverted z))
    (hQ : ∀ m' c, DealDrew cs N c → OpenedAt m' o c → (∀ a n, a + n ≤ o ∨ o + 1408 ≤ a → Same m m' a n) → Q (.returned ⟨o.toU256 :: s, m'⟩)) :
    ∀ (left i : Nat) (c : DealCells) (M : Memory), left + i = N → DealDrew cs i c → OpenedAt M o c →
      (∀ a n, a + n ≤ o ∨ o + 1408 ≤ a → Same m M a n) → Enter prog ctx 259 ⟨turned o i (cellsAt l).toU256 N.toU256 ret s, M⟩ Q := by
  intro left
  induction left with
  | zero =>
    intro i c M hi hc hM hs
    obtain rfl : i = N := by omega
    have := h.places
    have := h.short
    steps [code 259, turned]
    rw [ite_eq_left (by rw [lt_zero (by omega) (by omega)])]
    exact hQ M c hc hM hs
  | succ left ih =>
    intro i c M hi hc hM hs
    have hi' : i < N := by omega
    exact dealTurn_enter h hl hi' (eq_word rfl) (hk i hi') ho hM (hc.unread (once i hi')) (no i hi' c) fun m' c' ht hm' hs' =>
      ih (i + 1) c' m' (by omega) ⟨c, hc, ht⟩ hm' fun a n ha => (hs a n ha).trans (hs' a n ha)

end Knomosis.StepLaws
