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

/-- **One turn** of the loop, whatever the letter. -/
theorem turn_enter (hcs : c ∈ letters) (h : AtTurn ctx m p L w N i j d xs c) (hx : off ≤ xs.length)
    (no : (¬ ∃ fld, FieldAt xs off c fld) → ∀ z, Q (.reverted z))
    (yes_ : ∀ fld, FieldAt xs off c fld →
      Turned ctx m p L w i (off + fld.bytes.length) ret d xs.length.toU256 s Q) :
    Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: xs.length.toU256 :: i.toU256 ::
      w.toU256 :: ret :: j.toU256 :: s, m⟩ Q := by
  simp only [letters, List.mem_cons, List.not_mem_nil, or_false] at hcs
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hcs
  · exact turn_num h hx no yes_
  · exact turn_hash h hx no yes_
  · exact turn_address h hx no yes_
  · exact turn_third h hx no yes_
  · exact turn_tag h hx no yes_
  · exact turn_amount h hx no yes_
  · exact turn_small h hx no yes_
  · exact turn_side h hx no yes_
  · exact turn_flag h hx no yes_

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

/-- **The loop over the fields** reads them all, or reverts. -/
theorem fields_loop (h : BytesIn ctx d xs) (hw : 128 ≤ L) (hLw : L + 32 + N ≤ w) :
    ∀ (cs : List UInt8) (m₁ : Memory) (p₁ i j off : Nat), i + cs.length = N → j ≤ i →
      Free m₁ p₁ → p ≤ p₁ → p₁ ≤ p + 64 * i → Same m m₁ 96 (w - 64) →
      p + 64 * N + 128 < 2 ^ 64 → w + 32 + 32 * N ≤ p →
      m₁.wordAt w = N.toU256 → m₁.wordAt L = N.toU256 →
      (∀ t (ht : t < cs.length), m₁.byteAt (32 + (i + t + L)) = cs[t]) →
      (∀ c ∈ cs, c ∈ letters) → off ≤ xs.length →
      ((¬ ∃ fs, Fielded xs off cs fs) → ∀ z, Q (.reverted z)) →
      ((∃ fs, Fielded xs off cs fs) → ∀ m' p', Free m' p' → p ≤ p' → p' ≤ p + 64 * N → Same m m' 96 (w - 96) →
        Q (.returned ⟨w.toU256 :: s, m'⟩)) →
      Enter prog ctx 223 ⟨off.toU256 :: w.toU256 :: L.toU256 :: d :: xs.length.toU256 :: i.toU256 ::
        w.toU256 :: ret :: j.toU256 :: s, m₁⟩ Q := by
  intro cs
  have hh := h.high
  have hsh := h.short
  induction cs with
  | nil =>
    intro m₁ p₁ i j off hi hj hf h1 h2 hs ht hp hN hL hc hcs hx no yes_
    simp only [List.length_nil, Nat.add_zero] at hi
    subst hi
    have hlt : ¬ (yes (i < i)).eqCheck 0 = 0 := by rw [yes_not, yes_eq_zero, not_not]; omega
    rw [Enter.of (show prog[223]? = some t_0e0b_c223 from rfl)]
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
      refine yes_ ⟨[], rfl, by simp, rfl, he⟩ _ p₁ ⟨?_, hf.low, hf.top, ?_⟩ h1 h2 ((hs.part (by omega) (by omega)).trans ?_)
      · simp (disch := omega) only [wordAt_other, wordAt_extend, hf.ptr]
      · simp (disch := omega) only [wordAt_other, wordAt_extend, hf.zero]
      · same_mem
  | cons c cs ih =>
    intro m₁ p₁ i j off hi hj hf h1 h2 hs ht hp hN hL hc hcs hx no yes_
    simp only [List.length_cons] at hi
    have hlet := hc 0 (by simp)
    refine turn_enter (N := N) (p := p₁) (hcs c (by simp)) ⟨h, hf, by omega, hw, by omega, hN, hL, hLw,
      by omega, hj, by simpa using hlet⟩ hx (fun hno => no ?_) fun fld hfld m' p' j' hf' h1' h2' hs' hj' => ?_
    · rintro ⟨fs, hfs⟩
      obtain ⟨fld, -, hfld, -⟩ := fielded_cons hfs
      exact hno ⟨fld, hfld⟩
    refine ih m' p' (i + 1) j' _ (by omega) hj' hf' (by omega) (by omega) (hs.trans hs') ht hp
      ((hs'.wordAt (by omega) (by omega)).trans hN) ((hs'.wordAt (by omega) (by omega)).trans hL)
      (fun t ht => ?_) (fun x hx => hcs x (by simp [hx])) (hfld.2.2.length (bytes_ne fld)) (fun hno => no ?_)
      (fun ⟨gs, hgs⟩ => yes_ ⟨_, fielded_of hfld hgs⟩)
    · have := hc (t + 1) (by simpa using ht)
      rw [hs' _ (by omega) (by omega), show i + 1 + t = i + (t + 1) by omega, this]
      rfl
    · rintro ⟨fs, hfs⟩
      obtain ⟨g, gs, hg, hgs, -⟩ := fielded_cons hfs
      exact hno ⟨gs, FieldAt.inj hfld hg ▸ hgs⟩

set_option maxRecDepth 4000 in
/-- **`RoomFields._words`** ends on the fields that the list at `L` names, and on nothing else. -/
theorem words_enter {cs : List UInt8} (h : BytesIn ctx d xs) (hf : Free m p) (hw : 128 ≤ L)
    (hLp : L + 32 + cs.length ≤ p) (ht : p + 32 + 32 * cs.length + 64 * cs.length + 128 < 2 ^ 64)
    (hcl : cs.length < 2 ^ 32) (hL : m.wordAt L = cs.length.toU256)
    (hc : ∀ t (ht : t < cs.length), m.byteAt (32 + (t + L)) = cs[t]) (hcs : ∀ c ∈ cs, c ∈ letters)
    (no : (¬ ∃ fs, Fielded xs 0 cs fs) → ∀ z, Q (.reverted z))
    (yes_ : (∃ fs, Fielded xs 0 cs fs) → ∀ m' p', Grown m m' p p' → p' ≤ p + 32 + 96 * cs.length → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx 214 ⟨d :: xs.length.toU256 :: L.toU256 :: ret :: s, m⟩ Q := by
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
  have at_loop {q : St} : Ends prog ctx t_0e0b_c214 q Q ↔ Enter prog ctx 223 q Q :=
    (Enter.of (show prog[223]? = some t_0e0b_c214 from rfl)).symm
  steps_mem [code 214, hL, hf.ptr, size_enter hcl, hr, ↓at_loop]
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
    (p + 32 * (n + 1)) 0 0 0 (by omega) (by omega) ⟨?_, by omega, by omega, ?_⟩ (by omega) (by omega)
    (fun _ _ _ => rfl) (by omega) (by omega) ?_ ?_ (fun t ht => ?_) hcs (by omega) no
    (fun he m' p' hf' h1 h2 hs' => ?_)
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_other, wordAt_same]
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_other, wordAt_extend, hf.zero]
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_same]
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_other, wordAt_extend, hL]
  · rw [Nat.zero_add, hs _ (by omega) (by omega)]; exact hc t ht
  · exact yes_ he m' p' ⟨hf', by omega, hs.trans hs'⟩ (by omega)

end Knomosis.StepLaws
