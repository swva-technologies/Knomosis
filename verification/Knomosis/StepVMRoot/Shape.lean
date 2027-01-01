-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Rooms
import Knomosis.StepVMRoot.Merge

/-!
Knomosis.StepVMRoot.Shape: the contract asks that the opened cells are the
action's, each once (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof

variable {ctx : Env} {Q : Res → Prop} {m m' m₀ : Memory} {s : List U256}
  {f q : Nat} {cells : List Raw}

/-- **A list of cells** at `q`, all of whose kinds are one byte. -/
structure ListAt (m : Memory) (f q : Nat) (cells : List Raw) : Prop where
  /-- Free memory. -/
  free : Free m f
  /-- The array. -/
  array : CellsAt m f q (cells.map some)
  /-- Each kind. -/
  small : ∀ c ∈ cells, c.1.toNat < 256

/-- It stays. -/
theorem ListAt.grown {f' : Nat} (h : ListAt m f q cells) (g : Grown m m' f f') :
    ListAt m' f' q cells := ⟨g.free, h.array.grown g, h.small⟩

/-- A kind is its last byte. -/
theorem kind_word {k : U256} (h : k.toNat < 256) : k.and (Nat.toU256 255) = k :=
  U256.toNat_inj _ _ (by
    rw [U256.toNat_and, toNat_word (by omega), show 255 = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)])

/-- **One item of it**: its place, and the words there. -/
theorem ListAt.item {i : Nat} (h : ListAt m f q cells) (hi : i < cells.length) :
    ∃ c : Nat, c + 96 ≤ f ∧
      (q + 32 + 32 * i).toU256.toNat = q + 32 + 32 * i ∧
      m.wordAt (q + 32 + 32 * i) = c.toU256 ∧ c.toU256.toNat = c ∧
      (c + 32).toU256.toNat = c + 32 ∧ (c + 64).toU256.toNat = c + 64 ∧
      m.wordAt c = cells[i].1 ∧ m.wordAt (c + 32) = cells[i].2.1 ∧
      m.wordAt (c + 64) = cells[i].2.2 ∧
      ∀ {ctx : Env} {M : Memory} {r : U256} {s : List U256} {Q : Res → Prop},
        (∀ a, M.wordAt a = m.wordAt a) →
        (Enter prog ctx 137 ⟨q.toU256 :: i.toU256 :: r :: s, M⟩ Q ↔
          Q (.returned ⟨(q + 32 + 32 * i).toU256 :: s, M.extend q 32⟩)) := by
  have ht := h.free.top
  have hh := h.array.high
  obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := h.array.cells i (by rw [List.length_map]; exact hi) cells[i]
    (by rw [List.getElem?_map, List.getElem?_eq_getElem]; rfl)
  rw [List.length_map] at hh
  refine ⟨c, h3, toNat_word (by omega), h1, toNat_word (by omega), toNat_word (by omega),
    toNat_word (by omega), h4, h5, h6, fun hM => ?_⟩
  exact item_enter (by omega) hi ((hM q).trans (by rw [h.array.len, List.length_map]))

/-- The first place of `c` among the first `n` cells, or `n`. -/
def firstAt (cells : List Raw) (n : Nat) (c : Raw) : Nat := (cells.take n).idxOf c

/-- What a cell is, asked in the contract's order. -/
theorem raw_ne {c d : Raw} : c ≠ d ↔ c.1 ≠ d.1 ∨ c.2.1 ≠ d.2.1 ∨ c.2.2 ≠ d.2.2 := by
  obtain ⟨a, b, e⟩ := c
  obtain ⟨a', b', e'⟩ := d
  simp only [ne_eq, Prod.mk.injEq]
  tauto

/-- Growing memory uses no more of it. -/
theorem Grown.extend {a n : Nat} (h : Grown m m' f f) : Grown m (m'.extend a n) f f :=
  ⟨⟨(wordAt_extend ..).trans h.free.ptr, h.free.low, h.free.top,
    (wordAt_extend ..).trans h.free.zero⟩, Nat.le_refl _, h.same.trans Same.extend⟩

/-- One more, as the compiler does. -/
theorem next_enter {i : Nat} {ret : U256} (h : i + 1 < 2 ^ 256) :
    Enter prog ctx 140 ⟨i.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(i + 1).toU256 :: s, m⟩) := by
  have hn : i.toU256.eqCheck (~~~ Nat.toU256 0) = 0 := U256.eqCheck_eq_zero_iff.mpr fun e => by
    have e := congrArg U256.toNat e
    rw [toNat_word (by omega), show (~~~ Nat.toU256 0).toNat = 2 ^ 256 - 1 by decide +kernel] at e
    omega
  steps [code 140, hn, ite_true, Nat.toU256_add_toU256, Nat.add_comm 1 i]

/-- The place it is. -/
theorem firstAt_eq {n i : Nat} {c : Raw} (hn : i < n) (hi : i < cells.length) (e : cells[i] = c)
    (hno : ∀ j (hj : j < cells.length), j < i → cells[j] ≠ c) : firstAt cells n c = i := by
  have hl : i < (cells.take n).length := by rw [List.length_take]; omega
  have hm : (cells.take n)[i] = c := by rw [List.getElem_take]; exact e
  have hx : c ∈ cells.take n := hm ▸ List.getElem_mem hl
  have h1 := List.idxOf_lt_length_iff.2 hx
  have h2 : (cells.take n)[(cells.take n).idxOf c] = c := List.getElem_idxOf h1
  rw [firstAt]
  rcases Nat.lt_trichotomy ((cells.take n).idxOf c) i with h | h | h
  · rw [List.getElem_take] at h2
    exact absurd h2 (hno _ (by omega) h)
  · exact h
  · exact absurd hm (by
      have := List.not_of_lt_findIdx h
      simpa using this)

/-- The loop of `_firstIndex`. -/
theorem firstIndex_loop {n : Nat} {c : Raw} {ret : U256} (h : ListAt m f q cells)
    (hn : n ≤ cells.length) (hc : c.1.toNat < 256)
    (hQ : ∀ m', Grown m m' f f → Q (.returned ⟨(firstAt cells n c).toU256 :: s, m'⟩)) :
    ∀ (k i : Nat) (m' : Memory), i + k = n → Grown m m' f f → (∀ j (hj : j < cells.length), j < i → cells[j] ≠ c) →
      Enter prog ctx 215 ⟨i.toU256 :: n.toU256 :: c.2.2 :: c.2.1 :: c.1 :: ret :: q.toU256 :: s,
        m'⟩ Q := by
  have ht := h.free.top
  have hh := h.array.high
  rw [List.length_map] at hh
  intro k
  induction k with
  | zero =>
    intro i m' hi g hno
    obtain rfl : i = n := by omega
    have hf : firstAt cells i c = i := by
      rw [firstAt, List.idxOf_eq_length (fun hm => ?_), List.length_take, Nat.min_eq_left hn]
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
      rw [List.length_take] at hj
      rw [List.getElem_take] at e
      exact hno j (by omega) (by omega) e
    have := hQ m' g
    rw [hf] at this
    steps_lit [code 215, lt_len (show i < 2 ^ 256 by omega) (show i < 2 ^ 256 by omega) (Nat.le_refl _)]
    exact this
  | succ k ih =>
    intro i m' hi g hno
    have hi' : i < cells.length := by omega
    have hlt : ¬ i.toU256.ltCheck n.toU256 = 0 := U256.ltCheck_ne_zero_of_toNat_lt (by
      rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    obtain ⟨p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := (h.grown g).item hi'
    have hs := kind_word (h.small _ (List.getElem_mem hi'))
    steps [code 215, code 69, hlt, ↓reduceIte, h10, implies_true, h2, wordAt_extend, h3, h4, h7, hs, kind_word hc,
      Nat.toU256_add_toU256, h5, h6, h8, h9]
    have go {M : Memory} {w : U256} (g' : Grown m M f f) (hw : w = 0 ↔ cells[i] = c) :
        Enter prog ctx 68 ⟨w :: i.toU256 :: n.toU256 :: c.2.2 :: c.2.1 :: c.1 :: ret ::
          q.toU256 :: s, M⟩ Q := by
      by_cases hw0 : w = 0
      · subst hw0
        have hz : ¬ (0 : U256).eqCheck 0 = 0 := by decide +kernel
        have hf : firstAt cells n c = i := firstAt_eq (by omega) hi' (hw.1 rfl) hno
        have := hQ M g'
        rw [hf] at this
        steps [code 68, hz, ↓reduceIte]
        exact this
      · have hz : w.eqCheck 0 = 0 := U256.eqCheck_eq_zero_iff.mpr hw0
        steps [code 68, hz, ite_true, next_enter (show i + 1 < 2 ^ 256 by omega)]
        refine ih (i + 1) M (by omega) g' fun j hj hji => ?_
        by_cases e : j = i
        · subst e; exact fun e => hw0 (hw.2 e)
        · exact hno j hj (by omega)
    split_ifs <;>
    · refine go ?_ ?_
      · repeat refine Grown.extend ?_
        exact g
      simp only [U256.eqCheck_eq_zero_iff, ne_eq, not_not] at *
      rw [← not_iff_not, ← ne_eq (cells[i]), raw_ne]
      tauto

/-- **`_firstIndex`**: the first place of `c` among the first `n` cells, or `n`. -/
theorem firstIndex_enter {n : Nat} {c : Raw} {ret : U256} (h : ListAt m₀ f q cells)
    (hn : n ≤ cells.length) (hc : c.1.toNat < 256) (g : Grown m₀ m f f)
    (hQ : ∀ m', Grown m₀ m' f f → Q (.returned ⟨(firstAt cells n c).toU256 :: s, m'⟩)) :
    Enter prog ctx 139 ⟨q.toU256 :: n.toU256 :: c.1 :: c.2.1 :: c.2.2 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_2d21_c139 q Q ↔ Enter prog ctx 215 q Q :=
    (Enter.of (show prog[215]? = some t_2d21_c139 from rfl)).symm
  steps [code 139, ↓at_loop]
  exact firstIndex_loop h hn hc hQ n 0 m (by omega) g
    fun j _ hj => absurd hj (by omega)

/-- A cell is new after the first `n` if `_firstIndex` finds none before it. -/
theorem firstAt_new {n : Nat} {c : Raw} (hn : n ≤ cells.length) :
    firstAt cells n c = n ↔ c ∉ cells.take n := by
  rw [firstAt, ← List.idxOf_eq_length_iff, List.length_take, Nat.min_eq_left hn]

set_option maxRecDepth 4000 in
/-- Where the search for each cell begins. -/
theorem at_find {q : St} : Ends prog ctx t_0465_c153 q Q ↔ Enter prog ctx 142 q Q :=
  (Enter.of (show prog[142]? = some t_0465_c153 from rfl)).symm

/-- The loop of `_frontierSize`: how many of the cells are different. -/
theorem count_loop {a1 a2 a3 a4 b act z w : U256} {n : Nat}
    (h : ListAt m f q cells) (hn : wordOf ctx (Nat.toU256 4 + a2).toNat = n.toU256)
    (hn' : n < 2 ^ 64) (hr : cells.toFinset.card ≠ n → ∀ o, Q (.reverted o))
    (hQ : ∀ m', Grown m m' f f → cells.toFinset.card = n →
      Enter prog ctx 142 ⟨Nat.toU256 0 :: a4 :: a3 :: b :: act :: a1 :: a2 :: q.toU256 :: w :: a4 ::
        q.toU256 :: b :: q.toU256 :: z :: s, m'⟩ Q) :
    ∀ (k i : Nat) (m' : Memory), i + k = cells.length → Grown m m' f f →
      Enter prog ctx 153 ⟨i.toU256 :: a3 :: b :: act :: a1 :: a2 :: w ::
        ((cells.take i).toFinset.card).toU256 :: a4 :: q.toU256 :: b :: q.toU256 :: z :: s, m'⟩ Q := by
  have ht := h.free.top
  have hh := h.array.high
  rw [List.length_map] at hh
  intro k
  induction k with
  | zero =>
    intro i m' hi g
    have hl := (h.grown g).array.len
    rw [List.length_map] at hl
    obtain rfl : i = cells.length := by omega
    have hz : ¬ (cells.length.toU256.ltCheck cells.length.toU256).eqCheck 0 = 0 := by
      rw [lt_len (show cells.length < 2 ^ 256 by omega) (by omega) (Nat.le_refl _)]
      decide +kernel
    have hc : cells.toFinset.card ≤ cells.length := List.toFinset_card_le _
    have hd : n.toU256 - cells.toFinset.card.toU256 = 0 ↔ cells.toFinset.card = n := by
      rw [sub_eq_zero_iff]
      refine ⟨fun e => ?_, fun e => by rw [e]⟩
      have e := congrArg U256.toNat e
      rw [toNat_word (by omega), toNat_word (by omega)] at e
      exact e.symm
    rw [List.take_length]
    steps [code 153, toNat_word (show q < 2 ^ 256 by omega), hl, hz, ↓reduceIte, hn, hd, ↓at_find]
    split
    · next e => exact hQ _ g.extend e
    · next e => exact hr e _
  | succ k ih =>
    intro i m' hi g
    have hl := (h.grown g).array.len
    rw [List.length_map] at hl
    have hi' : i < cells.length := by omega
    have hz : (i.toU256.ltCheck cells.length.toU256).eqCheck 0 = 0 :=
      U256.eqCheck_eq_zero_iff.mpr (U256.ltCheck_ne_zero_of_toNat_lt (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega))
    obtain ⟨p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := (h.grown g).item hi'
    have hs := h.small _ (List.getElem_mem hi')
    steps [code 153, toNat_word (show q < 2 ^ 256 by omega), hl, hz, ite_true, h10, implies_true, h2,
      wordAt_extend, h3, h4, h7, kind_word hs, Nat.toU256_add_toU256, h5, h6, h8, h9]
    refine firstIndex_enter h (by omega) hs ?_ fun m2 g2 => ?_
    · repeat refine Grown.extend ?_
      exact g
    have hcard : (cells.take (i + 1)).toFinset.card = if cells[i] ∈ cells.take i then
        (cells.take i).toFinset.card else (cells.take i).toFinset.card + 1 := by
      rw [List.take_succ_eq_append_getElem hi', List.toFinset_append, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.union_comm, ← Finset.insert_eq]
      split
      · next hm => rw [Finset.insert_eq_of_mem (List.mem_toFinset.2 hm)]
      · next hm => rw [Finset.card_insert_of_notMem (fun h => hm (List.mem_toFinset.1 h))]
    have hle : (cells.take i).toFinset.card ≤ i :=
      Nat.le_trans (List.toFinset_card_le _) (by rw [List.length_take]; omega)
    have hfl : firstAt cells i cells[i] ≤ i :=
      Nat.le_trans List.idxOf_le_length (by rw [List.length_take]; omega)
    by_cases hm : cells[i] ∈ cells.take i
    · have hne : ¬ firstAt cells i cells[i] = i := fun e => (firstAt_new (by omega)).1 e hm
      have he : (firstAt cells i cells[i]).toU256.eqCheck i.toU256 = 0 :=
        U256.eqCheck_eq_zero_iff.mpr fun e => hne (by
          have e := congrArg U256.toNat e
          rwa [toNat_word (by omega), toNat_word (by omega)] at e)
      rw [ite_eq_left hm] at hcard
      steps [he, ite_true, code 4, Nat.toU256_add_toU256, Nat.add_comm 1 i]
      rw [← hcard]
      exact ih (i + 1) m2 (by omega) g2
    · have hne : firstAt cells i cells[i] = i := (firstAt_new (by omega)).2 hm
      have he : ¬ i.toU256.eqCheck i.toU256 = 0 := fun e => U256.eqCheck_eq_zero_iff.1 e rfl
      rw [ite_eq_right hm] at hcard
      rw [hne]
      steps [he, ↓reduceIte, code 4, Nat.toU256_add_toU256, Nat.add_comm 1 i,
        next_enter (show (cells.take i).toFinset.card + 1 < 2 ^ 256 by omega)]
      rw [← hcard]
      exact ih (i + 1) m2 (by omega) g2

/-- **The opened cells are the action's**: each of them is there, and there are as many as there are
different ones. -/
structure Opens (ctx : CallContext) (o : U256) (n : Nat) (cells : List Raw) : Prop where
  /-- As many. -/
  count : cells.toFinset.card = n
  /-- Each of them. -/
  each : ∀ c ∈ cells, ∃ i < n, Is ctx o c.1 c.2.1 c.2.2 i

/-- What the contract keeps in storage: the address of the laws' contract. -/
def lawsWord (ctx : Env) : U256 := (ctx.slots (Nat.toU256 0)).getD 0

/-- And the address of the gate's. -/
def gateWord (ctx : Env) : U256 := (ctx.slots (Nat.toU256 1)).getD 0

/-- A word of storage that is there. -/
theorem slot_kept {ctx : Env} {k : U256} (h : (ctx.slots k).isSome) :
    ctx.slots k = some ((ctx.slots k).getD 0) := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h; rw [e]; rfl

/-- **What comes next**: the plan of the step. -/
def AtPlan (ctx : Env) (Q : Res → Prop) (m : Memory) (q n : Nat) (act' o : U256)
    (s : List U256) : Prop :=
  Enter prog ctx 143 ⟨(Nat.toU256 1 <<< 160 - Nat.toU256 1).and (lawsWord ctx) ::
    (Nat.toU256 1 <<< 160 - Nat.toU256 1).and (gateWord ctx) :: act' :: wordOf ctx 0x44 ::
    q.toU256 :: o :: n.toU256 :: Nat.toU256 0x508 :: s, m⟩ (Then prog ctx t_0508_c142 Q)

/-- The loop of `_requireFrontier`: each cell is among the opened ones. -/
theorem require_loop {a1 a2 a3 a4 b act z w : U256} {n : Nat} (h : ListAt m f q cells) (hs : (ctx.slots (Nat.toU256 0)).isSome)
    (hg : (ctx.slots (Nat.toU256 1)).isSome)
    (hn : wordOf ctx (Nat.toU256 4 + a2).toNat = n.toU256)
    (hn' : n < 2 ^ 64) (hcount : cells.toFinset.card = n)
    (hf' : (¬ ∀ i < n, Fine ctx (a2 + Nat.toU256 36) i) → ∀ o, Q (.reverted o))
    (hr : ¬ Opens ctx (a2 + Nat.toU256 36) n cells → ∀ o, Q (.reverted o))
    (hQ : ∀ m', Grown m m' f f → Opens ctx (a2 + Nat.toU256 36) n cells → AtPlan ctx Q m' q n
      (Nat.toU256 4 + act) (a2 + Nat.toU256 36) (a2 :: act :: a4 :: a3 :: b :: w ::
        a1 :: q.toU256 :: q.toU256 :: w :: a4 :: q.toU256 :: b :: q.toU256 :: z :: s)) :
    ∀ (k i : Nat) (m' : Memory), i + k = cells.length → Grown m m' f f →
      (∀ c ∈ cells.take i, ∃ i < n, Is ctx (a2 + Nat.toU256 36) c.1 c.2.1 c.2.2 i) →
      Enter prog ctx 142 ⟨i.toU256 :: a4 :: a3 :: b :: act :: a1 :: a2 :: q.toU256 :: w :: a4 ::
        q.toU256 :: b :: q.toU256 :: z :: s, m'⟩ Q := by
  have ht := h.free.top
  have hh := h.array.high
  rw [List.length_map] at hh
  have hkept : ctx.slots (Nat.toU256 0) = some (lawsWord ctx) := slot_kept hs
  have hkept' : ctx.slots (Nat.toU256 1) = some (gateWord ctx) := slot_kept hg
  intro k
  induction k with
  | zero =>
    intro i m' hi g hsofar
    have hl := (h.grown g).array.len
    rw [List.length_map] at hl
    obtain rfl : i = cells.length := by omega
    have hz : ¬ (cells.length.toU256.ltCheck cells.length.toU256).eqCheck 0 = 0 := by
      rw [lt_len (show cells.length < 2 ^ 256 by omega) (by omega) (Nat.le_refl _)]
      decide +kernel
    rw [List.take_length] at hsofar
    have := hQ _ (g.extend (a := q) (n := 32)) ⟨hcount, hsofar⟩
    rw [AtPlan] at this
    have eo : a2 + Nat.toU256 4 = Nat.toU256 4 + a2 := U256.add_comm
    have ea : act + Nat.toU256 4 = Nat.toU256 4 + act := U256.add_comm
    steps [code 142, toNat_word (show q < 2 ^ 256 by omega), hl, hz, ↓reduceIte, hn, ends_sload hkept,
      ends_sload hkept', eo, ea, hn]
    exact this
  | succ k ih =>
    intro i m' hi g hsofar
    have hl := (h.grown g).array.len
    rw [List.length_map] at hl
    have hi' : i < cells.length := by omega
    have hz : (i.toU256.ltCheck cells.length.toU256).eqCheck 0 = 0 :=
      U256.eqCheck_eq_zero_iff.mpr (U256.ltCheck_ne_zero_of_toNat_lt (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega))
    obtain ⟨p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := (h.grown g).item hi'
    have hs := h.small _ (List.getElem_mem hi')
    steps [code 142, toNat_word (show q < 2 ^ 256 by omega), hl, hz, ite_true, h10, implies_true, h2,
      wordAt_extend, h3, h4, h7, kind_word hs, Nat.toU256_add_toU256, h5, h6, h8, h9, hn]
    refine find_enter hn' hs (fun hf => ?_) (fun j hj his _ => ?_) (fun hno => ?_)
    · steps []; exact hf' hf
    · have hne : j.toU256.eqCheck (~~~ Nat.toU256 0) = 0 := U256.eqCheck_eq_zero_iff.mpr fun e => by
        have e := congrArg U256.toNat e
        rw [toNat_word (by omega), show (~~~ Nat.toU256 0).toNat = 2 ^ 256 - 1 by decide +kernel] at e
        omega
      steps [hne, ite_true, Nat.toU256_add_toU256, Nat.add_comm 1 i]
      refine ih (i + 1) _ (by omega) ?_ fun c hc => ?_
      · repeat refine Grown.extend ?_
        exact g
      rw [List.take_succ_eq_append_getElem hi', List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hsofar c hc
      · exact ⟨j, hj, his⟩
    · have he : ¬ (~~~ Nat.toU256 0 : U256).eqCheck (~~~ Nat.toU256 0) = 0 :=
        fun e => U256.eqCheck_eq_zero_iff.1 e rfl
      steps [he, ↓reduceIte]
      refine hr (fun ho => ?_) _
      obtain ⟨j, hj, hc⟩ := ho.each _ (List.getElem_mem hi')
      exact hno j hj hc

/-- **`_requireFrontier`**: both loops, from the merged list on. -/
theorem shape_enter {a1 a2 a3 a4 b act z w : U256} {n : Nat} (h : ListAt m f q cells) (hs : (ctx.slots (Nat.toU256 0)).isSome)
    (hg : (ctx.slots (Nat.toU256 1)).isSome)
    (hn : wordOf ctx (Nat.toU256 4 + a2).toNat = n.toU256) (hn' : n < 2 ^ 64)
    (hf' : (¬ ∀ i < n, Fine ctx (a2 + Nat.toU256 36) i) → ∀ o, Q (.reverted o))
    (hr : ¬ Opens ctx (a2 + Nat.toU256 36) n cells → ∀ o, Q (.reverted o))
    (hQ : ∀ m', Grown m m' f f → Opens ctx (a2 + Nat.toU256 36) n cells → AtPlan ctx Q m' q n
      (Nat.toU256 4 + act) (a2 + Nat.toU256 36) (a2 :: act :: a4 :: a3 :: b :: w ::
        a1 :: q.toU256 :: q.toU256 :: w :: a4 :: q.toU256 :: b :: q.toU256 :: z :: s)) :
    Enter prog ctx 153 ⟨Nat.toU256 0 :: a3 :: b :: act :: a1 :: a2 :: w :: Nat.toU256 0 ::
      a4 :: q.toU256 :: b :: q.toU256 :: z :: s, m⟩ Q :=
  count_loop h hn hn' (fun e => hr fun ho => e ho.count)
    (fun m1 g1 hc => require_loop h hs hg hn hn' hc hf' hr hQ cells.length 0 m1 (by omega) g1
      fun c hc => absurd hc (by simp))
    cells.length 0 m (by omega) ⟨h.free, Nat.le_refl _, fun _ _ _ => rfl⟩

end Knomosis.StepVMRoot
