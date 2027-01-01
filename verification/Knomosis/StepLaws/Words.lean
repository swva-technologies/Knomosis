-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Fields

/-!
Knomosis.StepLaws.Words: `RoomFields._words` ends exactly on the encodings of
the fields that a list names (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256}
variable {off N i j w L p : Nat} {d ret : U256} {xs : List UInt8} {c : UInt8}

/-- The letters that a list may hold. -/
def letters : List UInt8 := [0x75, 0x68, 0x61, 0x63, 0x74, 0x6d, 0x6c, 0x73, 0x62]

/-- **`RoomFields._word`**, whatever the letter. -/
theorem word_enter (hcs : c ∈ letters) (h : BytesIn ctx d xs) (hf : Free m p) (hp : p + 128 < 2 ^ 64) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off c fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off c fld → Worded m p off s Q fld) :
    Enter prog ctx 325 ⟨d :: xs.length.toU256 :: off.toU256 :: c.toU256 <<< 248 :: ret :: s, m⟩ Q := by
  simp only [letters, List.mem_cons, List.not_mem_nil, or_false] at hcs
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hcs
  · exact word_num h hf hp hx no yes_
  · exact word_hash h hf hp hx no yes_
  · exact word_address h hf hp hx no yes_
  · exact word_third h hf hp hx no yes_
  · exact word_tag h hf hp hx no yes_
  · exact word_amount h hf hp hx no yes_
  · exact word_small h hf hp hx no yes_
  · exact word_side h hf hp hx no yes_
  · exact word_flag h hf hp hx no yes_

/-- The first byte of a word, alone. -/
theorem first_byte' (m : Memory) (a : Nat) :
    (m.wordAt a).and (~~~ (Nat.toU256 1 <<< 248 - Nat.toU256 1)) = (m.byteAt a).toU256 <<< 248 := by
  rw [word_and_comm, first_byte]

/-- The test for an effect's tag. -/
theorem is_tag (hcs : c ∈ letters) : c.toU256 <<< 248 - Nat.toU256 29 <<< 250 = 0 ↔ c = 0x74 := by
  revert c; decide +kernel

/-- The rest of a value is the fields that the letters name. -/
def Fielded (xs : List UInt8) (off : Nat) (cs : List UInt8) (fs : List Field) : Prop :=
  fs.map Field.letter = cs ∧ (∀ fld ∈ fs, fld.Ok) ∧ Has xs off (fs.flatMap Field.bytes) ∧
    off + (fs.flatMap Field.bytes).length = xs.length

/-- A field is not empty. -/
theorem bytes_ne (fld : Field) : fld.bytes ≠ [] := by
  cases fld <;> simp [Field.bytes, head, Encodable.encode, encodeAmount, cborAmountHeadEncode, cborHeadEncode]

/-- A letter has one field at a place. -/
theorem FieldAt.inj {a b : Field} (ha : FieldAt xs off c a) (hb : FieldAt xs off c b) : a = b := by
  obtain ⟨h1, h2, h3⟩ := ha
  obtain ⟨h4, h5, h6⟩ := hb
  have hash {k : Nat} {ys zs : List UInt8} (hy : ys.length = k) (hz : zs.length = k)
      (h : Has xs off (head k ++ ys)) (h' : Has xs off (head k ++ zs)) : ys = zs := by
    unfold Has at h h'
    rw [List.length_append, hy] at h
    rw [List.length_append, hz] at h'
    exact List.append_cancel_left (h.symm.trans h')
  have num {n n' : Nat} (hn : n < 2 ^ 64) (hn' : n' < 2 ^ 64) (h : Has xs off (Field.num n).bytes)
      (h' : Has xs off (Field.num n').bytes) : n = n' :=
    Tagged.inj (k := 8) (t := 0) ⟨hn, h⟩ ⟨hn', h'⟩
  cases a <;> cases b <;> first
    | (exfalso; subst h1; revert h4; simp [Field.letter]; done)
    | exact congrArg _ (num h2 h5 h3 h6)
    | exact congrArg _ (num (Nat.lt_trans h2 (by decide)) (Nat.lt_trans h5 (by decide)) h3 h6)
    | exact congrArg _ (Tagged.inj (k := 32) (t := 6) ⟨h2, h3⟩ ⟨h5, h6⟩)
    | exact congrArg _ (hash h2 h5 h3 h6)

/-- The first field, and the rest. -/
theorem fielded_cons {cs : List UInt8} {fs : List Field} (h : Fielded xs off (c :: cs) fs) :
    ∃ fld gs, FieldAt xs off c fld ∧ Fielded xs (off + fld.bytes.length) cs gs ∧ fs = fld :: gs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases fs with
  | nil => simp at h1
  | cons fld gs =>
    simp only [List.map_cons, List.cons.injEq] at h1
    rw [List.flatMap_cons] at h3 h4
    rw [List.length_append] at h4
    exact ⟨fld, gs, ⟨h1.1, h2 _ (by simp), h3.left⟩,
      ⟨h1.2, fun x hx => h2 x (by simp [hx]), h3.right, by omega⟩, rfl⟩

/-- And back. -/
theorem fielded_of {cs : List UInt8} {gs : List Field} {fld : Field} (h : FieldAt xs off c fld)
    (h' : Fielded xs (off + fld.bytes.length) cs gs) : Fielded xs off (c :: cs) (fld :: gs) := by
  refine ⟨by rw [List.map_cons, h.1, h'.1], fun x hx => ?_, ?_, ?_⟩
  · obtain rfl | hx := List.mem_cons.1 hx
    exacts [h.2.1, h'.2.1 x hx]
  · rw [List.flatMap_cons]; exact has_append h.2.2 h'.2.2.1
  · rw [List.flatMap_cons, List.length_append]; have := h'.2.2.2; omega

/-- The fields that have words: an effect's tag has none. -/
def tagless (fs : List Field) : List Field := fs.filter (·.letter ≠ 0x74)

/-- **The words of the fields** `gs` in the array at `w`, where they are numbers. -/
def Listed (m : Memory) (w : Nat) (gs : List Field) : Prop :=
  ∀ t n, gs[t]?.bind Field.value = some n → m.wordAt (w + 32 + 32 * t) = n.toU256

/-- They stay when memory does. -/
theorem Listed.same {m' : Memory} {gs : List Field} (h : Listed m w gs) {a b : Nat} (hs : Same m m' a b) (ha : a ≤ w + 32)
    (hb : w + 32 + 32 * gs.length ≤ a + b) : Listed m' w gs := fun t n e => by
  have ht : t < gs.length := Nat.lt_of_not_le fun h => by rw [List.getElem?_eq_none h] at e; cases e
  rw [hs.wordAt (by omega) (by omega)]; exact h t n e

set_option maxRecDepth 4000 in
/-- **The loop over the fields** reads them all, or reverts. -/
theorem fields_loop (h : BytesIn ctx d xs) (hw : 128 ≤ L) (hLw : L + 32 + N ≤ w) :
    ∀ (cs : List UInt8) (m₁ : Memory) (p₁ i j off : Nat) (gs : List Field), i + cs.length = N → j ≤ i → gs.length = j → Listed m₁ w gs →
      Free m₁ p₁ → p ≤ p₁ → p₁ ≤ p + 64 * i → Same m m₁ 96 (w - 64) →
      p + 64 * N + 128 < 2 ^ 64 → w + 32 + 32 * N ≤ p →
      m₁.wordAt w = N.toU256 → m₁.wordAt L = N.toU256 →
      (∀ t (ht : t < cs.length), m₁.byteAt (32 + (i + t + L)) = cs[t]) →
      (∀ c ∈ cs, c ∈ letters) → off ≤ xs.length →
      ((¬ ∃ fs, Fielded xs off cs fs) → ∀ z, Q (.reverted z)) →
      (∀ fs, Fielded xs off cs fs → ∀ m' p', Free m' p' → p ≤ p' → p' ≤ p + 64 * N → Same m m' 96 (w - 96) → Listed m' w (gs ++ tagless fs) → m'.wordAt w = (gs ++ tagless fs).length.toU256 →
        Q (.returned ⟨w.toU256 :: s, m'⟩)) →
      Enter prog ctx 228 ⟨off.toU256 :: w.toU256 :: xs.length.toU256 :: i.toU256 :: d :: j.toU256 :: L.toU256 ::
        ret :: w.toU256 :: s, m₁⟩ Q := by
  intro cs
  have hh := h.high
  have hsh := h.short
  induction cs with
  | nil =>
    intro m₁ p₁ i j off gs hi hj hgl hgs hf h1 h2 hs ht hp hN hL hc hcs hx no yes_
    simp only [List.length_nil, Nat.add_zero] at hi
    subst hi
    have hlt : ¬ (yes (i < i)).eqCheck 0 = 0 := by rw [yes_not, yes_eq_zero, not_not]; omega
    rw [Enter.of (show prog[228]? = some t_11a9_c228 from rfl)]
    have hlow := hf.low
    have htop := hf.top
    steps_mem [hL, yes_lt (show i < 2 ^ 256 by omega) (show i < 2 ^ 256 by omega), hlt]
    refine consumed_enter (by omega) (by omega) (fun hne => ?_) fun he => ?_
    · steps []
      refine no ?_
      rintro ⟨fs, h1, -, -, h4⟩
      cases fs with
      | nil => exact hne h4
      | cons => simp at h1
    · steps_mem []
      refine yes_ [] ⟨rfl, by simp, rfl, he⟩ _ p₁ ⟨?_, hf.low, hf.top, ?_⟩ h1 h2 ((hs.part (by omega) (by omega)).trans ?_) ?_ ?_
      · simp (disch := omega) only [wordAt_other, wordAt_extend, hf.ptr]
      · simp (disch := omega) only [wordAt_other, wordAt_extend, hf.zero]
      · same_mem
      · rw [tagless, List.filter_nil, List.append_nil]
        intro t n e
        have ht : t < gs.length := Nat.lt_of_not_le fun h => by rw [List.getElem?_eq_none h] at e; cases e
        simp (disch := omega) only [wordAt_other, wordAt_extend, hgs t n e]
      · rw [tagless, List.filter_nil, List.append_nil, hgl]
        simp (disch := omega) only [wordAt_same, wordAt_extend]
  | cons c cs ih =>
    intro m₁ p₁ i j off gs hi hj hgl hgs hf h1 h2 hs ht hp hN hL hc hcs hx no yes_
    simp only [List.length_cons] at hi
    have hlow := hf.low
    have hlet : m₁.byteAt (32 + (i + L)) = c := by
      have := hc 0 (by simp)
      rw [Nat.add_zero] at this; exact this
    have hlt : (yes (i < N)).eqCheck 0 = 0 := by rw [yes_not, yes_eq_zero, not_not]; omega
    have hjn : (yes (j < N)).eqCheck 0 = 0 := by rw [yes_not, yes_eq_zero, not_not]; omega
    have hjt : (Nat.toU256 j).eqCheck (~~~ Nat.toU256 0) = 0 := U256.eqCheck_eq_zero_iff.mpr fun e => by
      have e := congrArg U256.toNat e
      rw [toNat_word (by omega), show (~~~ Nat.toU256 0).toNat = 2 ^ 256 - 1 by decide +kernel] at e
      omega
    have item {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} (hM : M.wordAt L = N.toU256) :=
      letter_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q') (a := L) (i := i) (n := N) (by omega) (by omega) hM
    have at_loop {q : St} : Ends prog ctx t_11a9_c228 q Q ↔ Enter prog ctx 228 q Q := (code 228).symm
    rw [Enter.of (show prog[228]? = some t_11a9_c228 from rfl)]
    steps_mem [hL, yes_lt (show i < 2 ^ 256 by omega) (show N < 2 ^ 256 by omega), hlt]
    rw [item (by simp only [wordAt_extend, hL])]
    steps_mem [first_byte', hlet]
    refine word_enter (hcs c (by simp)) h (p := p₁) ?_ (by omega) hx (fun hno z => ?_) fun fld hfld m' p' v g hp' hval => ?_
    · exact ⟨by simp only [wordAt_extend, hf.ptr], hf.low, hf.top, by simp only [wordAt_extend, hf.zero]⟩
    · steps []
      refine no ?_ _
      rintro ⟨fs, hfs⟩
      obtain ⟨fld, -, hfld, -⟩ := fielded_cons hfs
      exact hno ⟨fld, hfld⟩
    have g0 := g.le
    have hs' : Same m₁ m' 96 (p₁ - 96) := (Same.trans (by same_mem) g.same)
    have fin : ∀ M j' gs', gs'.length = j' → Listed M w gs' → gs' ++ [] = gs ++ tagless [fld] → Free M p' → Same m' M 96 (w - 64) → j' ≤ i + 1 →
        Enter prog ctx 228 ⟨(off + fld.bytes.length).toU256 :: w.toU256 :: xs.length.toU256 :: (i + 1).toU256 :: d ::
          j'.toU256 :: L.toU256 :: ret :: w.toU256 :: s, M⟩ Q := fun M j' gs' hgl' hgs' hge hf' hsM hj' => by
      have hs2 : Same m₁ M 96 (w - 64) := (hs'.part (by omega) (by omega)).trans hsM
      refine ih M p' (i + 1) j' _ gs' (by omega) hj' hgl' hgs' hf' (by omega) (by omega) (hs.trans hs2) ht hp
        ((hs2.wordAt (by omega) (by omega)).trans hN) ((hs2.wordAt (by omega) (by omega)).trans hL)
        (fun t ht => ?_) (fun x hx => hcs x (by simp [hx])) (hfld.2.2.length (bytes_ne fld)) (fun hno => no ?_)
        (fun fs hfs => ?_)
      · have := hc (t + 1) (by simpa using ht)
        rw [hs2 _ (by omega) (by omega), show i + 1 + t = i + (t + 1) by omega, this]
        rfl
      · rintro ⟨fs, hfs⟩
        obtain ⟨g, gs, hg, hgs, -⟩ := fielded_cons hfs
        exact hno ⟨gs, FieldAt.inj hfld hg ▸ hgs⟩
      · have := yes_ _ (fielded_of hfld hfs)
        rwa [show fld :: fs = [fld] ++ fs from rfl, tagless, List.filter_append, ← List.append_assoc, ← tagless, ← hge, List.append_nil] at this
    have hL' : m'.wordAt L = N.toU256 := (hs'.wordAt (by omega) (by omega)).trans hL
    have hN' : m'.wordAt w = N.toU256 := (hs'.wordAt (by omega) (by omega)).trans hN
    have hlet' : m'.byteAt (32 + (i + L)) = c := (hs' _ (by omega) (by omega)).trans hlet
    steps_mem []
    rw [item (by simp only [wordAt_extend, hL'])]
    steps_mem [first_byte', hlet', is_tag (hcs c (by simp))]
    refine check Iff.rfl (fun hct => ?_) fun hct => ?_
    · rw [ite_eq_left hjt, hN', yes_lt (show j < 2 ^ 256 by omega) (show N < 2 ^ 256 by omega), ite_eq_left hjn]
      steps_mem [code 23]
      rw [Nat.add_comm 1 i, Nat.add_comm 1 j, show (Nat.toU256 w + Nat.toU256 j <<< 5 + Nat.toU256 32).toNat = w + 32 * j + 32 by
        rw [word_shl (by omega), Nat.toU256_add_toU256, Nat.toU256_add_toU256, toNat_word (by omega)]; omega]
      have hct : tagless [fld] = [fld] := List.filter_eq_self.2 fun x hx => by
        obtain rfl := List.mem_singleton.1 hx
        rw [hfld.1]; exact decide_eq_true hct
      have hgs' := hgs.same hs' (by omega) (by omega)
      refine fin _ (j + 1) (gs ++ [fld]) (by simp [hgl]) (fun t n e => ?_) (by rw [hct, List.append_nil]) ⟨?_, g.free.low, g.free.top, ?_⟩ ?_ (by omega)
      · by_cases ht : t = j
        · subst ht
          rw [List.getElem?_append_right (by omega), hgl, Nat.sub_self] at e
          rw [show w + 32 + 32 * t = w + 32 * t + 32 by omega, wordAt_same rfl]
          exact hval n e
        · have ht' : t < gs.length := Nat.lt_of_not_le fun h => by
            rw [List.getElem?_eq_none (by rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega)] at e; cases e
          rw [List.getElem?_append_left ht'] at e
          simp (disch := omega) only [wordAt_other, wordAt_extend, hgs' t n e]
      · simp (disch := omega) only [wordAt_other, wordAt_extend, g.free.ptr]
      · simp (disch := omega) only [wordAt_other, wordAt_extend, g.free.zero]
      · same_mem
    · rw [Nat.add_comm 1 i]
      have hct : tagless [fld] = [] := by
        rw [tagless, List.filter_eq_nil_iff]
        intro x hx
        obtain rfl := List.mem_singleton.1 hx
        rw [hfld.1]; simpa using hct
      have hgs' := hgs.same hs' (by omega) (by omega)
      exact fin _ j gs hgl (fun t n e => by simp only [wordAt_extend, hgs' t n e]) (by rw [hct]) ⟨by simp only [wordAt_extend, g.free.ptr], g.free.low, g.free.top, by simp only [wordAt_extend, g.free.zero]⟩
        (by same_mem) (by omega)

set_option maxRecDepth 4000 in
/-- **`RoomFields._words`** ends on the fields that the list at `L` names, and on nothing else. -/
theorem words_enter {cs : List UInt8} (h : BytesIn ctx d xs) (hf : Free m p) (hw : 128 ≤ L)
    (hLp : L + 32 + cs.length ≤ p) (ht : p + 32 + 32 * cs.length + 64 * cs.length + 128 < 2 ^ 64)
    (hcl : cs.length < 2 ^ 32) (hL : m.wordAt L = cs.length.toU256)
    (hc : ∀ t (ht : t < cs.length), m.byteAt (32 + (t + L)) = cs[t]) (hcs : ∀ c ∈ cs, c ∈ letters)
    (no : (¬ ∃ fs, Fielded xs 0 cs fs) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fs, Fielded xs 0 cs fs → ∀ m' p', Grown m m' p p' → p + 32 + 32 * cs.length ≤ p' → p' ≤ p + 32 + 96 * cs.length → Listed m' p (tagless fs) → m'.wordAt p = (tagless fs).length.toU256 → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx 223 ⟨d :: xs.length.toU256 :: L.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  obtain ⟨n, hn⟩ : ∃ n, cs.length = n := ⟨_, rfl⟩
  rw [hn] at hLp ht hL yes_ hcl
  have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (p := p) (n := 32 * n + 32) (ret := r) (s := s') (Q := Q') (by omega)
  rw [show p + (32 * n + 32 + 31) / 32 * 32 = p + 32 * (n + 1) by omega] at hr
  have hcd : (Nat.toU256 (32 * n + 32) + ~~~ Nat.toU256 31).toNat = 32 * n := by
    rw [U256.toNat_add, toNat_word (by omega), show (~~~ Nat.toU256 31).toNat = 2 ^ 256 - 32 by decide +kernel,
      Nat.lowBits_eq]
    omega
  have at_loop {q : St} : Ends prog ctx t_11a9_c223 q Q ↔ Enter prog ctx 228 q Q :=
    (Enter.of (show prog[228]? = some t_11a9_c223 from rfl)).symm
  steps_mem [code 223, hL, hf.ptr, size_enter hcl, hr, ↓at_loop]
  rw [hcd]
  generalize hz : List.sliceD ctx.calldata _ (32 * n) 0 = zs
  have hz : zs.length = 32 * n := by rw [← hz]; exact List.takeD_length _ _ _
  have rd {a : Nat} (M : Memory) (ha : a + 32 ≤ p + 32) : (M.write (p + 32) zs).wordAt a = M.wordAt a :=
    Memory.wordAt_write_disjoint _ _ _ _ (.inr ha)
  have hs : Same m ((((m.extend L 32).extend 64 32).write 64 (p + 32 * (n + 1)).toU256.toBytes).write p
      n.toU256.toBytes |>.write (p + 32) zs) 96 (p - 96) := by
    refine Same.trans ?_ (Same.write (by omega))
    same_mem
  refine fields_loop (p := p + 32 * (n + 1)) (N := n) h hw hLp cs _
    (p + 32 * (n + 1)) 0 0 0 [] (by omega) (by omega) rfl nofun ⟨?_, by omega, by omega, ?_⟩ (by omega) (by omega)
    (fun _ _ _ => rfl) (by omega) (by omega) ?_ ?_ (fun t ht => ?_) hcs (by omega) no
    (fun fs he m' p' hf' h1 h2 hs' hl hn => ?_)
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_other, wordAt_same]
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_other, wordAt_extend, hf.zero]
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_same]
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_other, wordAt_extend, hL]
  · rw [Nat.zero_add, hs _ (by omega) (by omega)]; exact hc t ht
  · exact yes_ fs he m' p' ⟨hf', by omega, hs.trans hs'⟩ (by omega) (by omega) hl hn

end Knomosis.StepLaws
