-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Alloc
import Knomosis.StepVMRoot.Walk

/-!
Knomosis.StepVMRoot.Sort: `SmtMultiVerifier._sorted` puts the cells in path
order and refuses two with one path (MV.1b).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot

variable {e5 e8 e9 : U256}

/-! ### The sort -/

/-- A cell, and where it is in memory. -/
abbrev Placed := Nat × Cell

/-- `c` among cells in order: `R` the ones to look at, last first, and `B` the ones after it. -/
def place (c : Placed) : List Placed → List Placed → Option (List Placed)
  | [], B => some (c :: B)
  | a :: R, B =>
    if c.2.path < a.2.path then place c R (a :: B)
    else if a.2.path = c.2.path then none else some (R.reverse ++ a :: c :: B)

/-- The cells put in place one after the other. -/
def sortCells : List Placed → List Placed → Option (List Placed)
  | [], S => some S
  | c :: cs, S => (place c S.reverse []).bind (sortCells cs)

/-- In path order, each path once. -/
def Ordered (l : List Placed) : Prop := l.Pairwise fun a b => a.2.path.toNat < b.2.path.toNat

/-- **Putting one in place** keeps the order, or finds its path there already. -/
theorem place_spec (c : Placed) : ∀ (R B : List Placed), Ordered (R.reverse ++ B) →
    (∀ b ∈ B, c.2.path.toNat < b.2.path.toNat) →
    match place c R B with
    | some T => Ordered T ∧ T.Perm (c :: (R.reverse ++ B))
    | none => ∃ a ∈ R, a.2.path = c.2.path := by
  intro R
  induction R with
  | nil =>
    intro B hB hc
    exact ⟨List.pairwise_cons.2 ⟨hc, hB⟩, .refl _⟩
  | cons a R ih =>
    intro B hB hc
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hB ⊢
    obtain ⟨h1, h2, h3⟩ := List.pairwise_append.1 hB
    rw [place]
    by_cases hlt : c.2.path < a.2.path
    · rw [ite_eq_left hlt]
      have := ih (a :: B) hB (by
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact U256.lt_iff_toNat_lt_toNat.1 hlt
        · exact hc b hb)
      split at this
      · exact this
      · obtain ⟨x, hx, e⟩ := this; exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
    · rw [ite_eq_right hlt]
      by_cases he : a.2.path = c.2.path
      · rw [ite_eq_left he]; exact ⟨a, List.mem_cons_self, he⟩
      · rw [ite_eq_right he]
        have hac : a.2.path.toNat < c.2.path.toNat := by
          rw [U256.lt_iff_toNat_lt_toNat] at hlt
          have hne : a.2.path.toNat ≠ c.2.path.toNat := fun h => he (U256.toNat_inj _ _ h)
          omega
        refine ⟨List.pairwise_append.2 ⟨h1, ?_, ?_⟩, ?_⟩
        · refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨hc, (List.pairwise_cons.1 h2).2⟩⟩
          intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact hac
          · exact (List.pairwise_cons.1 h2).1 b hb
        · intro x hx b hb
          have hxa := h3 x hx a List.mem_cons_self
          rcases List.mem_cons.1 hb with rfl | hb
          · exact hxa
          rcases List.mem_cons.1 hb with rfl | hb
          · exact hxa.trans hac
          · exact h3 x hx b (List.mem_cons_of_mem _ hb)
        · exact ((List.Perm.swap c a B).append_left _).trans List.perm_middle

/-- Whatever the order was, no cell is lost. -/
theorem place_perm {c : Placed} : ∀ {R B T : List Placed}, place c R B = some T →
    T.Perm (c :: (R.reverse ++ B)) := by
  intro R
  induction R with
  | nil => rintro B T h; cases h; exact .refl _
  | cons a R ih =>
    intro B T h
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [place] at h
    split at h
    · exact ih h
    · split at h
      · cases h
      · cases h; exact ((List.Perm.swap c a B).append_left _).trans List.perm_middle

/-- **The sort** gives its cells in path order, or two of them have one path. -/
theorem sortCells_spec : ∀ (cs S : List Placed), Ordered S →
    match sortCells cs S with
    | some T => Ordered T ∧ T.Perm (S ++ cs)
    | none => ¬ ((S ++ cs).map fun c => c.2.path).Nodup := by
  intro cs
  induction cs with
  | nil => intro S hS; exact ⟨hS, by rw [List.append_nil]⟩
  | cons c cs ih =>
    intro S hS
    have h := place_spec c S.reverse [] (by simpa using hS) (by simp)
    rw [sortCells]
    cases hp : place c S.reverse [] with
    | none =>
      rw [hp] at h
      obtain ⟨a, ha, e⟩ := h
      simp only [Option.bind_none]
      intro hn
      rw [List.map_append, List.nodup_append] at hn
      exact hn.2.2 _ (List.mem_map_of_mem (List.mem_reverse.1 ha)) _
        (List.mem_map_of_mem List.mem_cons_self) e
    | some T =>
      rw [hp] at h
      simp only [List.append_nil, List.reverse_reverse] at h
      have hT : (T ++ cs).Perm (S ++ c :: cs) := (h.2.append_right cs).trans List.perm_middle.symm
      have h' := ih T h.1
      simp only [Option.bind_some]
      split at h'
      · exact ⟨h'.1, h'.2.trans hT⟩
      · exact fun hn => h' ((hT.map _).nodup_iff.2 hn)

/-! ### The code -/

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {base n : Nat}

/-- The array's places from `i` on name these cells. -/
def Names (m : Memory) (base i : Nat) (l : List Placed) : Prop :=
  ∀ j (h : j < l.length), m.wordAt (base + 32 + 32 * (i + j)) = l[j].1.toU256

/-- A place outside the array. -/
def Beside (base n q : Nat) : Prop :=
  96 ≤ q ∧ q + 96 < 2 ^ 64 ∧ (q + 96 ≤ base ∨ base + 32 + 32 * n ≤ q)

/-- The cell is in memory, outside the array. -/
def Kept₁ (m : Memory) (base n : Nat) (c : Placed) : Prop :=
  Beside base n c.1 ∧ Holds m c.1 c.2.path c.2.pre c.2.post

/-- Only the array's places changed. -/
def Moved (base n : Nat) (m m' : Memory) : Prop :=
  ∀ a, (a < base + 32 ∨ base + 32 + 32 * n ≤ a) → m'.byteAt a = m.byteAt a

theorem Kept₁.moved {c : Placed} (h : Kept₁ m base n c) (hm : Moved base n m m') :
    Kept₁ m' base n c :=
  ⟨h.1, h.2.same fun a h1 h2 => hm a (by have := h.1.2.2; omega)⟩

theorem Names.cons {i : Nat} {a : Placed} {l : List Placed} :
    Names m base i (a :: l) ↔
      m.wordAt (base + 32 + 32 * i) = a.1.toU256 ∧ Names m base (i + 1) l := by
  constructor
  · refine fun h => ⟨h 0 (by simp), fun j hj => ?_⟩
    have := h (j + 1) (by simpa using hj)
    rwa [show i + (j + 1) = i + 1 + j by omega] at this
  · rintro ⟨h1, h2⟩ j hj
    cases j with
    | zero => exact h1
    | succ j =>
      have := h2 j (by simpa using hj)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this

theorem Names.append {i : Nat} {l l' : List Placed} :
    Names m base i (l ++ l') ↔ Names m base i l ∧ Names m base (i + l.length) l' := by
  induction l generalizing i with
  | nil => exact ⟨fun h => ⟨fun _ h => absurd h (by simp), h⟩, fun h => h.2⟩
  | cons a l ih =>
    rw [List.cons_append, Names.cons, Names.cons, ih, List.length_cons, and_assoc,
      show i + 1 + l.length = i + (l.length + 1) by omega]

/-- One word is put at `p`, and the rest stays. -/
def Put (m m' : Memory) (p : Nat) (w : U256) : Prop :=
  m'.wordAt p = w ∧ ∀ a, (a < p ∨ p + 32 ≤ a) → m'.byteAt a = m.byteAt a

/-- What the code's write of a word does, in memory that has only grown. -/
theorem Put.of {M : Memory} {p : Nat} {w : U256} (hM : ∀ a, M.byteAt a = m.byteAt a) (b l : Nat) :
    Put m ((M.write p w.toBytes).extend b l) p w := by
  refine ⟨by read_word, fun x h => ?_⟩
  rw [Memory.byteAt_extend]
  rcases h with h | h
  · rw [Memory.byteAt_write_of_lt (by omega), hM]
  · rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega), hM]

theorem Put.wordAt {p a : Nat} {w : U256} (h : Put m m' p w) (ha : a + 32 ≤ p ∨ p + 32 ≤ a) :
    m'.wordAt a = m.wordAt a :=
  Memory.wordAt_eq_of_agreeOn fun j _ _ => h.2 j (by omega)

/-- Places other than `k` name what they did when `k` is written. -/
theorem Names.put {i k : Nat} {l : List Placed} {w : U256} (h : Names m base i l)
    (hp : Put m m' (base + 32 + 32 * k) w) (hk : k < i ∨ i + l.length ≤ k) :
    Names m' base i l := fun j hj => by
  rw [← h j hj]; exact hp.wordAt (by omega)

/-- One of the array's places is written. -/
theorem Put.moved {k : Nat} {w : U256} (h : Put m m' (base + 32 + 32 * k) w) (hk : k < n) :
    Moved base n m m' := fun a ha => h.2 a (by omega)

theorem Moved.trans {m'' : Memory} (h : Moved base n m m') (h' : Moved base n m' m'') :
    Moved base n m m'' := fun a ha => (h' a ha).trans (h a ha)

theorem Moved.wordAt {a : Nat} (h : Moved base n m m')
    (ha : a + 32 ≤ base + 32 ∨ base + 32 + 32 * n ≤ a) : m'.wordAt a = m.wordAt a :=
  Memory.wordAt_eq_of_agreeOn fun j _ _ => h j (by omega)

/-- The loop that looks for a cell's place. -/
abbrev placeLoop : Nat := 158

/-- The loop over the cells to put in place. -/
abbrev sortLoop : Nat := 159

/-- **The cell goes in** at the array's place `j`, and the next one follows. -/
theorem put_enter {q j i : Nat} {x4 x5 x6 x7 x8 : U256} {s : List U256}
    (hb : base + 32 + 32 * n < 2 ^ 64) (hj : j < n)
    (hn : m.wordAt base = n.toU256) :
    ∃ m', Put m m' (base + 32 + 32 * j) q.toU256 ∧
      (Enter prog ctx 9 ⟨0 :: q.toU256 :: j.toU256 :: i.toU256 :: x6 :: x7 :: x4 :: x5 :: e5 :: e9 :: x8 :: e8 :: base.toU256 :: s, m⟩ Q ↔
      Enter prog ctx sortLoop ⟨x4 :: x5 :: x6 :: (i + 1).toU256 :: x7 :: e5 :: base.toU256 :: x8 :: e8 :: e9 :: s, m'⟩ Q) := by
  have it {M : Memory} {ret : U256} {s' : List U256} {Q' : Res → Prop}
      (hM : M.wordAt base = n.toU256) := item_enter (ctx := ctx) (ret := ret) (s := s') (Q := Q')
        hb hj hM
  have hw : ((m.extend base 32).write (base + 32 + 32 * j) q.toU256.toBytes).wordAt base =
      n.toU256 := by read_word; exact hn
  steps [code 9, ite_true, wordAt_extend, hn, it, hw, Nat.toU256_add_toU256,
    toNat_word (show base + 32 + 32 * j < 2 ^ 256 by omega)]
  exact ⟨_, .of (fun _ => Memory.byteAt_extend ..) base 32, Iff.rfl⟩

/-- **The cell before moves up** to the array's place `j + 1`. -/
theorem shift_enter {j : Nat} {w : U256} {s : List U256}
    (hb : base + 32 + 32 * n < 2 ^ 64) (hj : j + 1 < n) (hn : m.wordAt base = n.toU256)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} (hw : w ≠ 0) :
    ∃ m', Put m m' (base + 32 + 32 * (j + 1)) (m.wordAt (base + 32 + 32 * j)) ∧
      (Enter prog ctx 8 ⟨w :: (j + 1).toU256 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: base.toU256 :: s, m⟩ Q ↔
      Enter prog ctx placeLoop ⟨j.toU256 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: base.toU256 :: s, m'⟩ Q) := by
  have it {M : Memory} {ret : U256} {s' : List U256} {Q' : Res → Prop} {k : Nat} (hk : k < n)
      (hM : M.wordAt base = n.toU256) := item_enter (ctx := ctx) (ret := ret) (s := s') (Q := Q')
        hb hk hM
  have h1 := toNat_word (show base + 32 + 32 * j < 2 ^ 256 by omega)
  have h2 := toNat_word (show base + 32 + 32 * (j + 1) < 2 ^ 256 by omega)
  have hw' (v : U256) : ((((m.extend base 32).extend (base + 32 + 32 * j) 32).extend base 32).write
      (base + 32 + 32 * (j + 1)) v.toBytes).wordAt base = n.toU256 := by read_word; exact hn
  steps [code 8, U256.eqCheck_eq_zero_iff, ne_eq, hw, not_false_eq_true, ite_true, word_pred,
    word_pred', it (show j < n by omega), it hj, wordAt_extend, hn, h1, h2, hw']
  exact ⟨_, .of (fun _ => by simp only [Memory.byteAt_extend]) base 32, Iff.rfl⟩

/-- The part that puts the cell in, by its number. -/
theorem at_put {q : St} : Ends prog ctx t_08c1_c9 q Q ↔ Enter prog ctx 9 q Q :=
  (Enter.of rfl).symm

/-- The part that moves the cell before it up, by its number. -/
theorem at_shift {q : St} : Ends prog ctx t_0883_c8 q Q ↔ Enter prog ctx 8 q Q :=
  (Enter.of rfl).symm

/-- **The place of `c`**: the code moves the cells after it up and puts it in, or reverts. -/
theorem place_loop {q i : Nat} {c : Cell} {x4 x5 x6 x7 x8 : U256} {s : List U256}
    (hb : base + 32 + 32 * n < 2 ^ 64) (h0 : 96 ≤ base) (hi : i < n) :
    ∀ (R B : List Placed) (m : Memory), R.length + B.length = i →
    m.wordAt base = n.toU256 → Kept₁ m base n (q, c) → (∀ a ∈ R, Kept₁ m base n a) →
    Names m base 0 R.reverse → Names m base (R.length + 1) B →
    (place (q, c) R B = none → ∀ out, Q (.reverted out)) →
    (∀ T, place (q, c) R B = some T → ∀ m', Moved base n m m' → Names m' base 0 T →
      Enter prog ctx sortLoop ⟨x4 :: x5 :: x6 :: (i + 1).toU256 :: x7 :: e5 :: base.toU256 :: x8 :: e8 :: e9 :: s, m'⟩ Q) →
    Enter prog ctx placeLoop ⟨R.length.toU256 :: x7 :: x4 :: x5 :: e5 :: e9 :: x8 :: e8 :: x6 :: i.toU256 :: base.toU256 :: q.toU256 :: s, m⟩ Q := by
  intro R
  induction R with
  | nil =>
    intro B m hl hn hc hR h1 h2 hnone hsome
    obtain ⟨m', hp, he⟩ := put_enter (ctx := ctx) (Q := Q) (m := m) (q := q) (i := i) (x4 := x4)
      (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (s := s) (j := 0) hb
      (by omega) hn
    have z : ((Nat.toU256 0).eqCheck 0).eqCheck 0 = 0 := by decide +kernel
    have z' : ¬ (0 : U256).eqCheck 0 = 0 := by decide +kernel
    steps [code placeLoop, ↓at_put, List.length_nil, z, z', ite_true, ite_false]
    rw [he]
    refine hsome _ rfl m' (hp.moved (by omega)) (Names.cons.2 ⟨hp.1, h2.put hp (by simp)⟩)
  | cons a R ih =>
    intro B m hl hn hc hR h1 h2 hnone hsome
    rw [List.length_cons] at hl h2 ⊢
    rw [List.reverse_cons, Names.append, List.length_reverse, Names.cons, Nat.zero_add] at h1
    obtain ⟨h1, ha, -⟩ := h1
    have hq := hc.1.2.1; have hq' := hc.2.1
    have haq := (hR a List.mem_cons_self).1.2.1; have ha' := (hR a List.mem_cons_self).2.1
    have hj : ¬ (Nat.toU256 (R.length + 1)).eqCheck 0 ≠ 0 := by
      rw [U256.eqCheck_ne_zero_iff, ← word_zero]
      intro h
      have := congrArg U256.toNat h
      rw [toNat_word (by omega), toNat_word (by omega)] at this
      omega
    have it {M : Memory} {ret : U256} {s' : List U256} {Q' : Res → Prop}
        (hM : M.wordAt base = n.toU256) := item_enter (ctx := ctx) (ret := ret) (s := s')
          (Q := Q') hb (show R.length < n by omega) hM
    simp only [not_not] at hj
    have z' : ¬ (0 : U256).eqCheck 0 = 0 := by decide +kernel
    have r1 := toNat_word (show base + 32 + 32 * R.length < 2 ^ 256 by omega)
    have r2 := toNat_word (show q < 2 ^ 256 by omega)
    have r3 := toNat_word (show a.1 < 2 ^ 256 by omega)
    simp only at hq hq'
    steps [code placeLoop, ↓at_shift, hj, z', ite_false, word_pred', it hn, wordAt_extend, r1, r2,
      r3, ha, hq', ha']
    have grown : ∀ x, ((((m.extend base 32).extend (base + 32 + 32 * R.length) 32).extend a.1
        32).extend q 32).byteAt x = m.byteAt x := fun x => by simp only [Memory.byteAt_extend]
    generalize (((m.extend base 32).extend (base + 32 + 32 * R.length) 32).extend a.1 32).extend q
      32 = M at grown ⊢
    have gw (x : Nat) : M.wordAt x = m.wordAt x := Memory.wordAt_eq_of_agreeOn fun j _ _ => grown j
    have gm : Moved base n m M := fun x _ => grown x
    have hnM := (gw base).trans hn
    rw [place] at hnone hsome
    by_cases hlt : c.path < a.2.path
    · -- the cell before comes after `c`: it moves up
      rw [ite_eq_left hlt] at hnone hsome
      obtain ⟨m', hp, he⟩ := shift_enter (ctx := ctx) (Q := Q) (m := M) (s := q.toU256 :: s)
        (j := R.length) hb (by omega) hnM (x0 := x7) (x1 := x4) (x2 := x5) (x3 := e5) (x4 := e9)
        (x5 := x8) (x6 := e8) (x7 := x6) (x8 := i.toU256) (w := c.path.ltCheck a.2.path)
        (U256.ltCheck_ne_zero_of_toNat_lt (U256.lt_iff_toNat_lt_toNat.1 hlt))
      rw [he]
      rw [gw, ha] at hp
      have hm := gm.trans (hp.moved (n := n) (by omega))
      refine ih (a :: B) m' (by rw [List.length_cons]; omega) ((hm.wordAt (by omega)).trans hn)
        (hc.moved hm) (fun x hx => (hR x (List.mem_cons_of_mem _ hx)).moved hm)
        ((show Names M base 0 R.reverse from fun j h => (gw _).trans (h1 j h)).put hp
          (by rw [List.length_reverse]; omega))
        (Names.cons.2 ⟨hp.1, (show Names M base _ B from fun j h => (gw _).trans (h2 j h)).put hp
          (by omega)⟩) hnone fun T hT m2 hm2 hn2 => hsome T hT m2 (hm.trans hm2) hn2
    · -- it comes before, or has the same path
      rw [ite_eq_right hlt] at hnone hsome
      have hw : c.path.ltCheck a.2.path = 0 :=
        U256.ltCheck_eq_zero_of_toNat_le (by rw [U256.lt_iff_toNat_lt_toNat] at hlt; omega)
      have hcM := hq'
      rw [← gw] at hcM
      have haM := ha'
      rw [← gw] at haM
      have hiM := ha
      rw [← gw] at hiM
      steps [code 8, ↓at_put, hw, z', ite_true, ite_false, hj, word_pred', it hnM, wordAt_extend,
        r1, r2, r3, hiM, hcM, haM]
      have gN : ∀ x, ((((M.extend base 32).extend (base + 32 + 32 * R.length) 32).extend a.1
          32).extend q 32).byteAt x = m.byteAt x :=
        fun x => by simp only [Memory.byteAt_extend, grown]
      generalize (((M.extend base 32).extend (base + 32 + 32 * R.length) 32).extend a.1 32).extend q
        32 = N at gN ⊢
      have nw (x : Nat) : N.wordAt x = m.wordAt x := Memory.wordAt_eq_of_agreeOn fun j _ _ => gN j
      by_cases he : a.2.path = c.path
      · rw [ite_eq_left he] at hnone
        have hne : ¬ c.path.eqCheck a.2.path = 0 := by
          rw [U256.eqCheck_eq_zero_iff, not_not]; exact he.symm
        steps [code 9, hne, ite_false]
        exact hnone rfl _
      · rw [ite_eq_right he] at hsome
        obtain ⟨m', hp, hiff⟩ := put_enter (ctx := ctx) (Q := Q) (m := N) (q := q) (i := i)
          (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (s := s)
          (j := R.length + 1) hb (by omega) ((nw base).trans hn)
        rw [U256.eqCheck_eq_zero_iff.2 (fun h => he h.symm), hiff]
        refine hsome _ rfl m' (Moved.trans (fun x _ => gN x) (hp.moved (by omega))) ?_
        rw [Names.append, Names.cons, Names.cons, List.length_reverse, Nat.zero_add]
        refine ⟨(show Names N base 0 R.reverse from fun j h => (nw _).trans (h1 j h)).put hp
          (by rw [List.length_reverse]; omega), ?_, hp.1,
          (show Names N base _ B from fun j h => (nw _).trans (h2 j h)).put hp (by omega)⟩
        rw [hp.wordAt (by omega), nw, ha]

end Knomosis.StepVMRoot
