-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.LawGate.Cells

/-!
Knomosis.LawGate.Entry: the call of `run` is read: the words of the action's
fields, the value of each cell that a law reads, and the words of that
(MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret d : U256} {f f' p : Nat}
  {k signer pos n q : Nat} {xs : Bytes} {cs : Nat → Raw × Bytes} {room : Prop} [Decidable room]

/-! ### The readers of the call -/

/-- A byte. -/
theorem byte_enter {a k : Nat} (h : wordOf ctx a = k.toU256) (ha : a < 2 ^ 256) (hk : k < 256) :
    Enter prog ctx 60 ⟨a.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨k.toU256 :: s, m⟩) :=
  Iff.trans as_laws (StepLaws.byte_enter h ha hk)

/-- **The place of cell** `i` of a question. -/
theorem cell_opened {i : Nat} (h : Question ctx k xs signer pos cs n room) (hi : i < n) :
    Enter prog ctx 64 ⟨(cellsAt xs.length).toU256 :: n.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(cellPlace xs.length cs n i).toU256 :: s, m⟩) :=
  Iff.trans as_laws (h.opened hi)

/-- **The string of its value**. -/
theorem cell_string {i : Nat} (h : Question ctx k xs signer pos cs n room) (hi : i < n) :
    Enter prog ctx 61 ⟨(cellPlace xs.length cs n i).toU256 :: (cellPlace xs.length cs n i + 96).toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(cs i).2.length.toU256 :: (cellPlace xs.length cs n i + 160).toU256 :: s, m⟩) :=
  Iff.trans as_laws (h.string hi)

/-- **The string of the action's fields**. -/
theorem action_string (h : Question ctx k xs signer pos cs n room) :
    Enter prog ctx 61 ⟨Nat.toU256 132 :: Nat.toU256 164 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨xs.length.toU256 :: Nat.toU256 420 :: s, m⟩) :=
  Iff.trans as_laws (string_enter (b := 132) (a := 164) (o := 256) h.short h.fields (by omega) h.size h.inside)

/-- **A string copied** from the call data. -/
theorem copy_enter {a n e : Nat} (hf : Free m f) (hn : n < 2 ^ 32) (hp : f + n + 256 < 2 ^ 64) (ha : a + n ≤ e) (he : e < 2 ^ 64)
    (hQ : ∀ M, Grown m M f (f + 32 + (n + 31) / 32 * 32) →
      Held M (f + 32 + (n + 31) / 32 * 32) f (ctx.calldata.sliceD a n 0) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 67 ⟨a.toU256 :: n.toU256 :: e.toU256 :: ret :: s, m⟩ Q :=
  Iff.mpr as_laws (StepLaws.copy_enter hf hn hp ha he hQ)

/-! ### What the fields say -/

/-- The kinds of the actions that are decided here. -/
def gateKinds : List Nat := [31, 43, 44, 45, 46, 47]

set_option maxRecDepth 8000 in
/-- **`actionFields`** gives the letters of the kind. -/
theorem actionText_enter (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hk : k ∈ gateKinds)
    (hQ : ∀ m' p', Grown m m' p p' → p' ≤ p + 64 → p + 32 + (actionText k).length ≤ p' → Text m' p (actionText k) → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx 96 ⟨k.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  have lit {cs : List UInt8} {n : Nat} {w : U256} :=
    Text.lit (m := m) (p := p) (cs := cs) (n := n) (w := w) hf (by omega)
  simp only [gateKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    steps_mem [code 96, code 21, code 80, code 109, hf.ptr, hroom]
    try rw [ite_eq_left (by decide +kernel)]
    try rw [ite_eq_right (by decide +kernel)]
    refine (fun gt => hQ _ (p + 64) gt.1 (by omega) (by simp [actionText]) gt.2) (lit ?_ ?_ ?_)
    · rfl
    · decide
    · decide +kernel

/-- **The action's fields** are what its letters name: `e` is the tag of the effect that an enactment ends with. -/
structure Readable (k e : Nat) (xs : Bytes) (fs : List Field) : Prop where
  /-- The kind is decided here. -/
  kind : k ∈ gateKinds
  /-- There is such an effect. -/
  tag : e < 7
  /-- It is there. -/
  effect : k = 31 → Tagged xs 18 0 8 e
  /-- The fields. -/
  fields : Fielded xs 0 (actionText k ++ restText k e) fs

/-- **The words of the action's fields** are at `q`. -/
theorem Words.grown {a b b' q : Nat} {gs : List Field} (h : Words m a b q gs) (g : Same m m' 96 (b - 96)) (hb : b ≤ b') (ha : 96 ≤ a) (hab : 128 ≤ b) : Words m' a b' q gs := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases h3 with ⟨rfl, rfl⟩ | ⟨h3, h4⟩
  · exact ⟨nofun, (g.wordAt (by omega) (by omega)).trans h2, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨h1.same g (by omega) (by omega), (g.wordAt (by omega) (by omega)).trans h2, .inr ⟨h3, by omega⟩⟩

/-! ### The entry -/

/-- What stands on the stack while the cells are read: the words of the fields are at `q`, those of the cells in the array at `W`. -/
def asked (l n pos W q : Nat) (ret : U256) (s : List U256) : List U256 :=
  pos.toU256 :: n.toU256 :: Nat.toU256 164 :: W.toU256 :: (cellsAt l).toU256 :: Nat.toU256 132 :: Nat.toU256 128 :: ret :: q.toU256 :: s

/-- **The words of sixteen cells' fields**, in arrays whose places are at `W`. -/
structure Rows (m : Memory) (f W : Nat) (R : Nat → Nat) (gs : Nat → List Field) : Prop where
  /-- The array is past the values'. -/
  low : 640 ≤ W
  /-- It is in use. -/
  high : W + 512 ≤ f
  /-- The places. -/
  ptr : ∀ i < 16, m.wordAt (W + 32 * i) = (R i).toU256
  /-- The words. -/
  words : ∀ i < 16, Words m (W + 512) f (R i) (gs i)

/-- They stay when memory grows. -/
theorem Rows.same {W : Nat} {R : Nat → Nat} {gs : Nat → List Field} (h : Rows m f W R gs) (g : Same m m' 640 (f - 640)) (hz : m'.wordAt 96 = m.wordAt 96) (hf : f ≤ f') : Rows m' f' W R gs where
  low := h.low
  high := Nat.le_trans h.high hf
  ptr i hi := (g.wordAt (by have := h.low; omega) (by have := h.high; omega)).trans (h.ptr i hi)
  words i hi := by
    have hl := h.low; have hh := h.high
    obtain ⟨h1, h2, h3⟩ := h.words i hi
    rcases h3 with ⟨e, e'⟩ | ⟨h3, h4⟩
    · rw [e, e'] at h2 ⊢
      exact ⟨nofun, hz.trans h2, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨h1.same g (by omega) (by omega), (g.wordAt (by omega) (by omega)).trans h2, .inr ⟨h3, by omega⟩⟩

/-- **The words of the action's fields** stand at `q`, below `f`. -/
def Given (k : Nat) (xs : Bytes) (m : Memory) (q f : Nat) : Prop :=
  ∃ e fs, Readable k e xs fs ∧ Words m 640 f q (tagless fs)

/-- They stay. -/
theorem Given.same {q : Nat} (h : Given k xs m q f) (g : Same m m' 640 (f - 640)) (hz : m'.wordAt 96 = m.wordAt 96) (hf : f ≤ f') : Given k xs m' q f' := by
  obtain ⟨e, fs, R, h1, h2, h3⟩ := h
  refine ⟨e, fs, R, ?_⟩
  rcases h3 with ⟨e, e'⟩ | ⟨h3, h4⟩
  · rw [e, e'] at h2 ⊢
    exact ⟨nofun, hz.trans h2, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨h1.same g (by omega) (by omega), (g.wordAt (by omega) (by omega)).trans h2, .inr ⟨h3, by omega⟩⟩

/-- **Everything that has been read** of the first `i` cells: the values `v` and the words `gs` that they say. -/
structure Got (k : Nat) (xs : Bytes) (m : Memory) (f W q : Nat) (P R : Nat → Nat) (v : Nat → Bytes) (gs : Nat → List Field) : Prop where
  /-- The values. -/
  values : Table m f 128 P v
  /-- Their words. -/
  rows : Rows m f W R gs
  /-- They are what the values say. -/
  said : ∀ i < 16, Said (i + 15) (v i) (gs i)
  /-- No value stands in the array of the words. -/
  past : ∀ i < 16, P i = 96 ∨ W + 512 ≤ P i
  /-- The action's fields. -/
  given : Given k xs m q W

set_option maxRecDepth 8000 in
/-- The array for the words is filled with empty ones. -/
theorem rows_enter {W : Nat} (hf : W + 512 < 2 ^ 63) (t : Table m (W + 512) 128 (fun _ => 96) (fun _ => [])) (g : Given k xs m q W) (hW : 640 ≤ W)
    (hQ : ∀ M, Got k xs M (W + 512) W q (fun _ => 96) (fun _ => 96) (fun _ => []) (fun _ => []) → Enter prog ctx 70 ⟨Nat.toU256 0 :: asked xs.length n pos W q ret s, M⟩ Q) :
    ∀ (r j : Nat) (M : Memory), r + j = 16 → Same m M 96 (W - 96) → M.wordAt 64 = m.wordAt 64 → (∀ i < j, M.wordAt (W + 32 * i) = Nat.toU256 96) →
      Enter prog ctx 65 ⟨(32 * j).toU256 :: Nat.toU256 512 :: asked xs.length n pos W q ret s, M⟩ Q := by
  intro r
  have h96 {M : Memory} (hs : Same m M 96 (W - 96)) : M.wordAt 96 = m.wordAt 96 := hs.wordAt (by omega) (by omega)
  induction r with
  | zero =>
    intro j M hj hs hp hm
    obtain rfl : j = 16 := by omega
    have e : t_02e2_c65 = t_02e2_c70 := rfl
    have at71 {q : St} : Ends prog ctx t_02e2_c65 q Q ↔ Enter prog ctx 70 q Q := e ▸ (code 70).symm
    have hf' : Free M (W + 512) := ⟨hp.trans t.free.ptr, by omega, by omega, (h96 hs).trans t.free.zero⟩
    refine (code 65).2 ?_
    steps [asked, ↓at71]
    rw [ite_eq_left (by decide +kernel)]
    refine hQ M ⟨⟨hf', by omega, by omega, fun i hi => (hs.wordAt (by omega) (by omega)).trans (t.ptr i hi),
      fun i hi => ⟨⟨hf'.zero, nofun⟩, by omega, by simp⟩, fun _ _ => .inl ⟨rfl, rfl⟩, fun _ _ _ _ _ => .inl rfl⟩,
      ⟨hW, Nat.le_refl _, hm, fun i hi => ⟨nofun, hf'.zero, .inl ⟨rfl, rfl⟩⟩⟩, fun i hi => .inl ⟨rfl, rfl⟩, fun _ _ => .inl rfl,
      g.same (hs.part (by omega) (by omega)) (h96 hs) (by omega)⟩
  | succ r ih =>
    intro j M hj hs hp hm
    have hlt : ¬ (Nat.toU256 (32 * j)).ltCheck (Nat.toU256 512) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have := ih (j + 1) (M.write (32 * j + W) (Nat.toU256 96).toBytes) (by omega) (hs.trans (Same.word (.inl (by omega))))
      ((wordAt_other (by omega)).trans hp) (fun i hi => by
        by_cases e : i = j
        · subst e; exact wordAt_same (by omega)
        · rw [wordAt_other (by omega)]; exact hm i (by omega))
    refine (code 65).2 ?_
    steps [asked, Nat.toU256_add_toU256, toNat_word (show 32 * j + W < 2 ^ 256 by omega)]
    rw [ite_eq_right hlt, show 32 + 32 * j = 32 * (j + 1) by omega]
    exact this

/-- What stands on the stack while the action's fields are read. -/
def asking (l n pos : Nat) (ret : U256) (s : List U256) : List U256 :=
  Nat.toU256 420 :: Nat.toU256 128 :: pos.toU256 :: n.toU256 :: Nat.toU256 164 :: Nat.toU256 512 :: (cellsAt l).toU256 :: Nat.toU256 132 :: Nat.toU256 128 :: ret :: s

set_option maxRecDepth 8000 in
/-- **The words of the fields**, and an array for those of the cells where everything fits. -/
theorem words_then {e L : Nat} {fs : List Field} (h : Question ctx k xs signer pos cs n room) (R : Readable k e xs fs) (hf : Free m p) (hp0 : 640 ≤ p) (hp : p < 2 ^ 20)
    (t : Table m p 128 (fun _ => 96) (fun _ => [])) (hL : 128 ≤ L) (T : Text m L (actionText k ++ restText k e)) (hLp : L + 32 + (actionText k ++ restText k e).length ≤ p)
    (unfit : ¬ room → ∀ M f, Table M f 128 (fun _ => 96) (fun _ => []) → f < 2 ^ 21 → Q (.returned ⟨Nat.toU256 128 :: yes False :: yes False :: s, M⟩))
    (hQ : room → ∀ M W q, W < 2 ^ 21 → Got k xs M (W + 512) W q (fun _ => 96) (fun _ => 96) (fun _ => []) (fun _ => []) →
      Enter prog ctx 70 ⟨Nat.toU256 0 :: asked xs.length n pos W q ret s, M⟩ Q) :
    Enter prog ctx 2 ⟨xs.length.toU256 :: L.toU256 :: asking xs.length n pos ret (yes room :: s), m⟩ Q := by
  obtain ⟨len, inl⟩ : (actionText k ++ restText k e).length ≤ 32 ∧ ∀ c ∈ actionText k ++ restText k e, c ∈ letters := by
    have : ∀ k ∈ gateKinds, ∀ e < 7, (actionText k ++ restText k e).length ≤ 32 ∧ ∀ c ∈ actionText k ++ restText k e, c ∈ letters := by decide
    exact this k R.kind e R.tag
  have e1 : t_02d7_c2 = t_02d7_c65 := rfl
  have at66 {q : St} : Ends prog ctx t_02d7_c2 q Q ↔ Enter prog ctx 65 q Q := e1 ▸ (code 65).symm
  have z : yes False = Nat.toU256 0 := yes_isnt id
  steps_mem [code 2, asking]
  refine words_enter h.bytes hf hL hLp (by omega) (by omega) T.len
      (fun i hi => (T.byte i hi).trans (List.getD_eq_getElem _ _ hi)) inl (fun hn => absurd ⟨fs, R.fields⟩ hn) fun fs' hfs' M2 p2 g2 hp3 hp2 hl hw => ?_
  by_cases hr : room
  · have hr' {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      room_enter (ctx := ctx) (m := M) (n := 512) (ret := r) (s := s') (Q := Q') (p := p2) (by omega)
    rw [show p2 + (512 + 31) / 32 * 32 = p2 + 512 by omega] at hr'
    steps_mem [yes_is hr, g2.free.ptr, hr', ↓at66]
    have R' : Readable k e xs fs' := ⟨R.kind, R.tag, R.effect, hfs'⟩
    have lt : (tagless fs').length ≤ (actionText k ++ restText k e).length := by
      rw [← hfs'.1, List.length_map]; exact List.length_filter_le ..
    have f2 : Free ((M2.extend 64 32).write 64 (p2 + 512).toU256.toBytes) (p2 + 512) :=
      ⟨wordAt_same rfl, by omega, by omega, by rw [wordAt_other (.inl (by omega)), wordAt_extend]; exact g2.free.zero⟩
    have s2 : Same M2 ((M2.extend 64 32).write 64 (p2 + 512).toU256.toBytes) 96 (p2 - 96) := Same.extend.trans (Same.word (.inr (by omega)))
    refine rows_enter (m := (M2.extend 64 32).write 64 (p2 + 512).toU256.toBytes) (by omega) (t.grown (g2.trans hf ⟨f2, by omega, s2⟩))
      ⟨e, fs', R', hl.same s2 (by omega) (by omega), (s2.wordAt (by omega) (by omega)).trans hw, .inr ⟨by omega, by omega⟩⟩
      (by omega) (hQ hr · p2 p (by omega)) 16 0 _ rfl .refl rfl fun _ h => absurd h (Nat.not_lt_zero _)
  · have := unfit hr M2 p2 (t.grown g2) (by omega)
    rw [z] at this
    steps_mem [yes_isnt hr]
    exact this

set_option maxRecDepth 8000 in
/-- **The letters of the fields** are put together. -/
theorem letters_enter {e : Nat} {v : U256} {fs : List Field} (h : Question ctx k xs signer pos cs n room) (R : Readable k e xs fs) (t : Table m 640 128 (fun _ => 96) (fun _ => []))
    {L : Nat} (g : Grown m m' 640 p) (hp : p ≤ 2 ^ 12) (hL : 128 ≤ L) (T : Text m' L (actionText k)) (hLp : L + 32 + (actionText k).length ≤ p)
    (hQ : ∀ M p L, Table M p 128 (fun _ => 96) (fun _ => []) → 640 ≤ p → p < 2 ^ 20 → 128 ≤ L → Text M L (actionText k ++ restText k e) → L + 32 + (actionText k ++ restText k e).length ≤ p →
      Enter prog ctx 2 ⟨xs.length.toU256 :: L.toU256 :: asking xs.length n pos ret (yes room :: s), M⟩ Q) :
    Enter prog ctx 1 ⟨v :: yes (k = 31) :: xs.length.toU256 :: L.toU256 :: asking xs.length n pos ret (yes room :: s), m'⟩ Q := by
  have at2 {q : St} : Ends prog ctx t_02b7_c2 q Q ↔ Enter prog ctx 2 q Q := (code 2).symm
  have hs := h.short
  have hf := t.free
  have h0 := hf.low
  have h1 := g.le
  have len : (actionText k).length ≤ 32 := by
    have : ∀ k ∈ gateKinds, (actionText k).length ≤ 32 := by decide
    exact this k R.kind
  have kinds : k = 31 ∨ ¬ (k = 28 ∨ k = 31) := by
    have := R.kind
    simp only [gateKinds, List.mem_cons, List.not_mem_nil, or_false] at this; omega
  rcases kinds with hE | hE
  · have he7 := R.tag
    have he64 : e < 2 ^ 64 := by omega
    steps_mem [code 1, asking, yes_is hE]
    refine Iff.mpr as_laws ((readUint_at h.bytes (R.effect hE)).2 ?_)
    steps_mem []
    have hr : restText k e = effectText e := ite_eq_left (.inr hE)
    have hne : 0 < (effectText e).length := by clear * - he7; revert e; decide
    have le : (effectText e).length ≤ 15 := by clear * - he7; revert e; decide
    rw [hr] at hQ
    refine effectText_enter g.free (by omega) he64 fun m2 p2 g2 hp2 hl2 T2 => ?_
    have h2 := g2.le
    steps_mem [T2.len]
    rw [ite_eq_left (by rw [ite_eq_right (by omega)]; rfl)]
    have x2 := (Grown.refl g2.free).extend (a := p) (n := 32)
    refine concat_enter x2.free (by omega) ((T.same g2.same hL hLp).same Same.extend hL (by omega)) (T2.same Same.extend (by omega) hl2) hL (by omega) (by omega) hl2 fun m3 p3 g3 hp3 hl3 T3 => ?_
    steps_mem [↓at2]
    exact hQ m3 p3 p2 (t.grown (((g.trans hf g2).trans hf x2).trans hf g3)) (by omega) (by omega) (by omega) T3 (by rw [List.length_append]; omega)
  · steps_mem [code 1, asking, yes_isnt (show ¬ k = 31 by omega), ↓at2]
    have hr : restText k e = [] := ite_eq_right hE
    rw [hr, List.append_nil] at hQ
    exact hQ m' p L (t.grown g) h1 (by omega) hL T hLp

set_option maxRecDepth 8000 in
/-- The rest of the sixteen places filled, and the action's kind read. -/
theorem fill_enter {e : Nat} {fs : List Field} (h : Question ctx k xs signer pos cs n room) (R : Readable k e xs fs)
    (hQ : ∀ M p L, Table M p 128 (fun _ => 96) (fun _ => []) → 640 ≤ p → p < 2 ^ 20 → 128 ≤ L → Text M L (actionText k ++ restText k e) → L + 32 + (actionText k ++ restText k e).length ≤ p →
      Enter prog ctx 2 ⟨xs.length.toU256 :: L.toU256 :: asking xs.length n pos ret (yes room :: s), M⟩ Q) :
    ∀ (r j : Nat) (M : Memory), r + j = 16 → Free M 640 → (∀ i < j, M.wordAt (128 + 32 * i) = Nat.toU256 96) →
      Enter prog ctx 97 ⟨(32 * j).toU256 :: n.toU256 :: Nat.toU256 128 :: Nat.toU256 512 :: (cellsAt xs.length).toU256 :: Nat.toU256 132 :: pos.toU256 :: ret :: yes room :: s, M⟩ Q := by
  have hk : k < 256 := by
    have := R.kind
    simp only [gateKinds, List.mem_cons, List.not_mem_nil, or_false] at this; omega
  have hk28 : k ≠ 28 := by
    have := R.kind
    simp only [gateKinds, List.mem_cons, List.not_mem_nil, or_false] at this; omega
  intro r
  induction r with
  | zero =>
    intro j M hj hf hm
    obtain rfl : j = 16 := by omega
    have t : Table M 640 128 (fun _ => 96) (fun _ => []) := by
      refine ⟨hf, by decide, by decide, hm, fun i hi => ⟨⟨hf.zero, nofun⟩, by decide, by simp⟩, fun _ _ => .inl ⟨rfl, rfl⟩, fun _ _ _ _ _ => .inl rfl⟩
    have e : k &&& 255 = k := by rw [Nat.and_two_pow_sub_one_eq_mod k 8]; exact Nat.mod_eq_of_lt hk
    have at1 {q : St} : Ends prog ctx t_02b1_c1 q Q ↔ Enter prog ctx 1 q Q := (code 1).symm
    steps_mem [code 97, byte_enter h.kind (by decide) hk, action_string h]
    refine actionText_enter hf (by omega) R.kind fun m1 p1 g1 hp1 hl1 T1 => ?_
    steps_mem [e, yes_eq (show k < 2 ^ 256 by omega) (show 31 < 2 ^ 256 by omega),
      yes_eq (show k < 2 ^ 256 by omega) (show 28 < 2 ^ 256 by omega), yes_isnt hk28, ↓at1]
    exact letters_enter h R t g1 (by omega) (by omega) T1 hl1 hQ
  | succ r ih =>
    intro j M hj hf hm
    have hlt : ¬ (Nat.toU256 (32 * j)).ltCheck (Nat.toU256 512) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have := ih (j + 1) (M.write (32 * j + 128) (Nat.toU256 96).toBytes) (by omega)
      ⟨(wordAt_other (by omega)).trans hf.ptr, hf.low, hf.top, (wordAt_other (by omega)).trans hf.zero⟩ (fun i hi => by
        by_cases e : i = j
        · subst e; exact wordAt_same (by omega)
        · rw [wordAt_other (by omega)]; exact hm i (by omega))
    refine (code 97).2 ?_
    steps [Nat.toU256_add_toU256, toNat_word (show 32 * j + 128 < 2 ^ 256 by omega)]
    rw [ite_eq_right hlt, show 32 + 32 * j = 32 * (j + 1) by omega]
    exact this

set_option maxRecDepth 8000 in
/-- **The entry**: the call is understood, the words of the fields stand in memory, and where everything fits the cells come next. -/
theorem entry_enter {e : Nat} {fs : List Field} (h : Question ctx k xs signer pos cs n room) (hv : ctx.value = 0) (R : Readable k e xs fs)
    (unfit : ¬ room → ∀ M f, Table M f 128 (fun _ => 96) (fun _ => []) → f < 2 ^ 21 → Then prog ctx t_00b4_c0 Q (.returned ⟨[Nat.toU256 128, yes False, yes False], M⟩))
    (hQ : room → ∀ M W q, W < 2 ^ 21 → Got k xs M (W + 512) W q (fun _ => 96) (fun _ => 96) (fun _ => []) (fun _ => []) →
      Enter prog ctx 70 ⟨Nat.toU256 0 :: asked xs.length n pos W q (Nat.toU256 180) [], M⟩ (Then prog ctx t_00b4_c0 Q)) :
    Enter prog ctx 0 ⟨[], .empty⟩ Q := by
  have hs := h.short
  have hc := h.places
  have hO : 452 ≤ cellsAt xs.length := by unfold cellsAt; omega
  have hin := h.inside
  have hi : 420 + (xs.length + 31) / 32 * 32 ≤ ctx.calldata.length := by unfold cellsAt at hc; omega
  have e1 : ~~~ Nat.toU256 3 + ctx.calldata.length.toU256 = (ctx.calldata.length - 4).toU256 := lit_sub' (by omega) (by omega)
  have e2 : ctx.calldata.length.toU256 - Nat.toU256 128 + ~~~ Nat.toU256 3 = (ctx.calldata.length - 132).toU256 := by
    refine eq_word ?_
    rw [U256.toNat_add, U256.toNat_sub, show (~~~ Nat.toU256 3).toNat = 2 ^ 256 - 4 by decide, toNat_word (by omega), toNat_word (by omega),
      Nat.lowBits_eq, Nat.lowBits_eq]; omega
  have e3 : (Nat.toU256 (4 + (cellsAt xs.length - 36))).toNat = cellsAt xs.length - 32 := by rw [toNat_word (by omega)]; omega
  have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 512) (ret := r) (s := s') (Q := Q') (p := 128) (by omega)
  steps [code 0, h.selector, hv, h.action, h.cells, h.fits, e1, e2, Nat.toU256_add_toU256, Nat.reduceAdd, e3, h.count,
    word_shl (show n * 2 ^ 5 < 2 ^ 256 by omega), h.index]
  rw [ite_eq_right (by rw [gt_zero (by omega) (by omega)]; omega),
    ite_eq_right (by decide), ite_eq_left (by trivial), ite_eq_left ((small_slt (by omega) (by omega)).2 (by omega)), ite_eq_left (by decide +kernel),
    ite_eq_left ((small_slt (by omega) (by omega)).2 (by omega)),
    ite_eq_left (by rw [gt_mask64, toNat_word (by omega)]; omega),
    ite_eq_left (by rw [U256.eqCheck_eq_zero_iff, ne_eq, small_slt (by omega) (by omega)]; omega),
    ite_eq_left (by rw [gt_mask64, toNat_word (by omega)]; omega),
    ite_eq_left (by rw [gt_zero (by omega) (by omega)]; omega),
    ite_eq_left (by by_cases hr : room <;> simp only [yes_is, yes_isnt, hr, not_false_eq_true] <;> decide +kernel)]
  have hz : Memory.empty.wordAt 96 = 0 := by decide +kernel
  have w1 : (Memory.empty.write 64 (Nat.toU256 128).toBytes).wordAt 64 = Nat.toU256 128 := wordAt_same rfl
  have w2 {M : Memory} {w : U256} : ((M.write 64 w.toBytes).wordAt 64) = w := wordAt_same rfl
  refine (code 53).2 ?_
  steps [w1, hr]
  have f0 : Free (((Memory.empty.write 64 (Nat.toU256 128).toBytes).extend 64 32).write 64 (Nat.toU256 (128 + (512 + 31) / 32 * 32)).toBytes) 640 :=
    ⟨wordAt_same rfl, by omega, by omega, by rw [wordAt_other (.inl (by omega)), wordAt_extend, wordAt_other (.inl (by omega)), hz]⟩
  rw [ite_eq_right (by decide +kernel), Nat.sub_add_cancel (by omega)]
  exact fill_enter h R (fun M p L t h1 h2 h3 T h4 => words_then h R t.free h1 h2 t h3 T h4 unfit hQ) 15 1 _ rfl
    ⟨(wordAt_other (.inr (by decide +kernel))).trans f0.ptr, f0.low, f0.top, (wordAt_other (.inr (by decide +kernel))).trans f0.zero⟩
    fun i hi => by obtain rfl : i = 0 := (by omega); exact wordAt_same rfl

end Knomosis.LawGate
