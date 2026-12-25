-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Call
import Knomosis.StepLaws.Rooms
import Knomosis.StepLaws.Cells

/-!
Knomosis.StepLaws.Entry: from the first byte of `KnomosisStepLaws` to the
seven values of the opened cells (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f : Nat}
  {k signer pos n : Nat} {xs : Bytes} {cs : Nat → Raw × Bytes}

/-- What stands on the stack while the cells are read. -/
def asked (l n pos : Nat) : List U256 :=
  [Nat.toU256 96, Nat.toU256 100, (cellsAt l).toU256, n.toU256, pos.toU256, Nat.toU256 128]

set_option maxRecDepth 4000 in
/-- The rest of the seven places filled, and the action's kind read. -/
theorem fill_enter (h : Question ctx k xs signer pos cs n) (hk : k < 256)
    (hQ : ∀ M w, Table M 352 128 (fun _ => 96) (fun _ => []) →
      Enter prog ctx 1 ⟨w :: yes (k = 33 ∨ k = 34) :: asked xs.length n pos, M⟩ Q) :
    ∀ (r j : Nat) (M : Memory), r + j = 7 → Free M 352 → (∀ i < j, M.wordAt (128 + 32 * i) = Nat.toU256 96) →
      Enter prog ctx 74 ⟨(32 * j).toU256 :: Nat.toU256 224 :: asked xs.length n pos, M⟩ Q := by
  intro r
  induction r with
  | zero =>
    intro j M hj hf hm
    obtain rfl : j = 7 := by omega
    have t : Table M 352 128 (fun _ => 96) (fun _ => []) := by
      refine ⟨hf, by decide, by decide, hm, fun i hi => ⟨⟨hf.zero, nofun⟩, by decide, by simp⟩, fun _ _ => .inl ⟨rfl, rfl⟩, fun _ _ _ _ _ => .inl rfl⟩
    have at1 {q : St} : Ends prog ctx t_00d4_c1 q Q ↔ Enter prog ctx 1 q Q := (code 1).symm
    have e : k &&& 255 = k := by rw [Nat.and_two_pow_sub_one_eq_mod k 8]; exact Nat.mod_eq_of_lt hk
    steps_mem [code 74, asked, byte_enter h.kind (by decide) hk, ↓at1, e, yes_eq (show k < 2 ^ 256 by omega) (show 33 < 2 ^ 256 by omega),
      yes_eq (show k < 2 ^ 256 by omega) (show 34 < 2 ^ 256 by omega)]
    by_cases e33 : k = 33
    · rw [ite_eq_left (by rw [yes_not, yes_eq_zero, not_not]; exact e33), yes_iff (show k = 33 ↔ k = 33 ∨ k = 34 by omega)]
      exact hQ _ _ t
    · rw [ite_eq_right (by rw [yes_not, yes_eq_zero]; exact not_not.2 e33), yes_iff (show k = 34 ↔ k = 33 ∨ k = 34 by omega)]
      exact hQ _ _ t
  | succ r ih =>
    intro j M hj hf hm
    have hlt : ¬ (Nat.toU256 (32 * j)).ltCheck (Nat.toU256 224) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have := ih (j + 1) (M.write (32 * j + 128) (Nat.toU256 96).toBytes) (by omega)
      ⟨(wordAt_other (by omega)).trans hf.ptr, hf.low, hf.top, (wordAt_other (by omega)).trans hf.zero⟩ (fun i hi => by
        by_cases e : i = j
        · subst e; exact wordAt_same (by omega)
        · rw [wordAt_other (by omega)]; exact hm i (by omega))
    refine (code 74).2 ?_
    steps [asked, Nat.toU256_add_toU256, toNat_word (show 32 * j + 128 < 2 ^ 256 by omega)]
    rw [ite_eq_right hlt, show 32 + 32 * j = 32 * (j + 1) by omega]
    exact this

/-- **The entry**: the call is understood, and seven empty values stand in memory. -/
theorem entry_enter (h : Question ctx k xs signer pos cs n) (hv : ctx.value = 0) (hk : k < 256)
    (hQ : ∀ M w, Table M 352 128 (fun _ => 96) (fun _ => []) →
      Enter prog ctx 1 ⟨w :: yes (k = 33 ∨ k = 34) :: asked xs.length n pos, M⟩ Q) :
    Enter prog ctx 0 ⟨[], .empty⟩ Q := by
  have hs := h.short
  have hc := h.places
  have hO : 420 ≤ cellsAt xs.length := by unfold cellsAt; omega
  have hin := h.inside
  have hi : 388 + (xs.length + 31) / 32 * 32 ≤ ctx.calldata.length := by unfold cellsAt at hc; omega
  have e1 : ~~~ Nat.toU256 3 + ctx.calldata.length.toU256 = (ctx.calldata.length - 4).toU256 := lit_sub' (by omega) (by omega)
  have e2 : ctx.calldata.length.toU256 - Nat.toU256 96 + ~~~ Nat.toU256 3 = (ctx.calldata.length - 100).toU256 := by
    refine eq_word ?_
    rw [U256.toNat_add, U256.toNat_sub, show (~~~ Nat.toU256 3).toNat = 2 ^ 256 - 4 by decide, toNat_word (by omega), toNat_word (by omega),
      Nat.lowBits_eq, Nat.lowBits_eq]; omega
  have e3 : (Nat.toU256 (4 + (cellsAt xs.length - 36))).toNat = cellsAt xs.length - 32 := by rw [toNat_word (by omega)]; omega
  have room {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 224) (ret := r) (s := s') (Q := Q') (p := 128) (by omega)
  steps [code 0, h.selector, hv, h.action, h.cells, e1, e2, Nat.toU256_add_toU256, Nat.reduceAdd, e3, h.count,
    word_shl (show n * 2 ^ 5 < 2 ^ 256 by omega), h.index]
  rw [ite_eq_right (by rw [U256.eqCheck_eq_zero_iff, not_not, lt_zero (by omega) (by omega)]; omega),
    ite_eq_right (by decide), ite_eq_left (by trivial), ite_eq_left ((small_slt (by omega) (by omega)).2 (by omega)), ite_eq_left (by decide +kernel),
    ite_eq_left ((small_slt (by omega) (by omega)).2 (by omega)),
    ite_eq_left (by rw [gt_mask64, toNat_word (by omega)]; omega),
    ite_eq_left (by rw [U256.eqCheck_eq_zero_iff, ne_eq, small_slt (by omega) (by omega)]; omega),
    ite_eq_left (by rw [gt_mask64, toNat_word (by omega)]; omega),
    ite_eq_left (by rw [gt_zero (by omega) (by omega)]; omega)]
  rw [show (Memory.empty.write 64 (Nat.toU256 128).toBytes).wordAt 64 = Nat.toU256 128 from wordAt_same rfl, room]
  have hz : Memory.empty.wordAt 96 = 0 := by decide +kernel
  have f0 : Free (((Memory.empty.write 64 (Nat.toU256 128).toBytes).extend 64 32).write 64 (Nat.toU256 352).toBytes) 352 :=
    ⟨wordAt_same rfl, by omega, by omega, by rw [wordAt_other (.inl (by omega)), wordAt_extend, wordAt_other (.inl (by omega)), hz]⟩
  steps_mem []
  rw [Nat.sub_add_cancel (by omega)]
  exact fill_enter h hk hQ 6 1 _ rfl ⟨(wordAt_other (by omega)).trans f0.ptr, f0.low, f0.top, (wordAt_other (by omega)).trans f0.zero⟩
    fun i hi => by obtain rfl : i = 0 := (by omega); exact wordAt_same rfl

/-! ### The loop over the cells -/

/-- The seven values after the first `i` cells. -/
def valuesOf (cs : Nat → Raw × Bytes) : Nat → Nat → List UInt8
  | 0 => fun _ => []
  | i + 1 => if 15 ≤ (cs i).1.1.toNat then upd (valuesOf cs i) ((cs i).1.1.toNat - 15) (cs i).2 else valuesOf cs i

set_option maxRecDepth 8000 in
/-- **One turn of the loop**, from where a cell's kind is read. -/
theorem cell_enter {i f : Nat} {P : Nat → Nat} (h : Question ctx k xs signer pos cs n) (hi : i < n) {sw : Prop} [Decidable sw]
    {j : Nat} (hj : (cs i).1.1 = j.toU256) (hj' : j < 22) (hj18 : ¬ sw → j ≤ 18) (hlen : (cs i).2.length < 2 ^ 25) (hff : f + 2 ^ 26 < 2 ^ 63)
    (t : Table m f 128 P (valuesOf cs i)) {q : List U256} (hq : q = asked xs.length n pos)
    (no : ¬ sw → 15 ≤ j → ¬ Stored j (cs i).2 → ∀ z, Q (.reverted z))
    (hQ : (¬ sw → 15 ≤ j → Stored j (cs i).2) → ∀ M f' P', f' ≤ f + 2 ^ 26 → Table M f' 128 P' (valuesOf cs (i + 1)) →
      Enter prog ctx 96 ⟨(i + 1).toU256 :: yes (¬ sw) :: yes sw :: q, M⟩ Q) :
    Enter prog ctx 96 ⟨i.toU256 :: yes (¬ sw) :: yes sw :: q, m⟩ Q := by
  subst hq
  have hs := h.short
  have hc := h.places
  have hin := h.high i hi
  have hO : cellsAt xs.length ≤ cellPlace xs.length cs n i := by unfold cellPlace; omega
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  have kind {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := byte_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
    ((h.cellKind i hi).trans hj) (by omega) (by omega)
  have at4 {q : St} : Ends prog ctx t_042c_c4 q Q ↔ Enter prog ctx 4 q Q := (code 4).symm
  have at5 {q : St} : Ends prog ctx t_0474_c5 q Q ↔ Enter prog ctx 5 q Q := (code 5).symm
  refine (code 96).2 ?_
  steps [asked]
  rw [ite_eq_right hlt]
  have e : j.toU256.and (Nat.toU256 255) = j.toU256 := kind_byte' (show j < 256 by omega)
  have e' : (Nat.toU256 255).and j.toU256 = j.toU256 := kind_byte (show j < 256 by omega)
  have str {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :
      Enter prog ctx 75 ⟨(cellPlace xs.length cs n i).toU256 :: (cellPlace xs.length cs n i + 96).toU256 :: r :: s', M⟩ Q' ↔
        Q' (.returned ⟨(cs i).2.length.toU256 :: (cellPlace xs.length cs n i + 160).toU256 :: s', M⟩) :=
    string_enter hs (h.value i hi) (by omega) (h.length i hi) (by omega)
  -- The cell is copied to its place.
  have copy {M : Memory} {f1 : Nat} {w : U256} (h15 : 15 ≤ j) (t1 : Table M f1 128 P (valuesOf cs i)) (hf1 : f1 ≤ f + 4096)
      (hst : ¬ sw → 15 ≤ j → Stored j (cs i).2) :
      Enter prog ctx 4 ⟨w :: i.toU256 :: j.toU256 :: yes (¬ sw) :: yes sw :: asked xs.length n pos, M⟩ Q := by
    steps [code 4, asked, h.opened hi, Nat.toU256_add_toU256, h.string hi]
    rw [lit_sub' (show 14 < j by omega) (by omega), ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
    refine copy_enter t1.free (by omega) (by omega) (e := ctx.calldata.length) (by omega) (by omega) fun M2 g2 h2 => ?_
    rw [slice_bytes (h.held i hi) (by omega)] at h2
    have d8 : (j - (14 + 1)).toU256.and (Nat.toU256 255) = (j - 15).toU256 := kind_byte' (show j - 15 < 256 by omega)
    have d8' : (Nat.toU256 255).and (j - (14 + 1)).toU256 = (j - 15).toU256 := kind_byte (show j - 15 < 256 by omega)
    have slot {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      slot_enter (ctx := ctx) (m := M) (a := 128) (ret := r) (s := s') (Q := Q') (i := j - 15) (by omega)
    steps [d8, d8', slot]
    rw [Nat.toU256_add_toU256, toNat_word (by omega)]
    refine hQ hst _ (f1 + 32 + ((cs i).2.length + 31) / 32 * 32) (fun l => if l = j - 15 then f1 else P l) (by omega) ?_
    rw [valuesOf, ite_eq_left (by rw [hj, toNat_word (by omega)]; exact h15), hj, toNat_word (by omega)]
    exact t1.set (by omega) g2 h2 (.inl (Nat.le_refl _))
  steps [h.opened hi, kind, ↓at4, ↓at5, e]
  by_cases h15 : 15 ≤ j
  · rw [ite_eq_left ((lt_zero (by omega) (by omega)).2 h15)]
    by_cases hsw : sw
    · rw [ite_eq_left (yes_eq_zero.2 (not_not.2 hsw))]
      exact copy h15 t (by omega) (absurd hsw)
    · rw [ite_eq_right (fun e => yes_eq_zero.1 e hsw)]
      steps [Nat.toU256_add_toU256, h.string hi]
      refine requireCell_enter h15 (hj18 hsw) (h.held i hi) t.free (by omega) (no hsw h15) fun st M' p' g hp' => ?_
      steps [↓at4]
      exact copy h15 (t.grown g) (by omega) fun _ _ => st
  · rw [ite_eq_right (by rw [lt_zero (by omega) (by omega)]; exact h15)]
    refine (code 5).2 ?_
    steps [Nat.toU256_add_toU256]
    refine hQ (fun _ h => absurd h h15) _ f P (by omega) ?_
    rw [valuesOf, ite_eq_right (by rw [hj, toNat_word (by omega)]; exact h15)]
    exact t

/-- The first turn is one like the others. -/
theorem first_enter {w : U256} {sw : Prop} [Decidable sw] {q : List U256} (hq : q = asked xs.length n pos) :
    Enter prog ctx 1 ⟨w :: yes sw :: q, m⟩ Q ↔ Enter prog ctx 96 ⟨Nat.toU256 0 :: yes (¬ sw) :: yes sw :: q, m⟩ Q := by
  subst hq
  rw [code 1, code 96]
  steps [asked, yes_not]
  rw [show t_00f8_c1 = t_00f8_c96 from rfl, show t_03ef_c1 = t_03ef_c96 from rfl, show t_0228_c1_1 = t_0228_c96_1 from rfl]

set_option maxRecDepth 8000 in
/-- **The loop**: each cell of a room is one, and the seven values are those of the cells. -/
theorem cells_enter (h : Question ctx k xs signer pos cs n) (hn : n ≤ 64) {sw : Prop} [Decidable sw]
    (hj : ∀ i < n, ∃ j < 22, (¬ sw → j ≤ 18) ∧ (cs i).1.1 = j.toU256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (no : ∀ i < n, ¬ sw → 15 ≤ (cs i).1.1.toNat → ¬ Stored (cs i).1.1.toNat (cs i).2 → ∀ z, Q (.reverted z))
    (hQ : (∀ i < n, ¬ sw → 15 ≤ (cs i).1.1.toNat → Stored (cs i).1.1.toNat (cs i).2) → ∀ M f P, f ≤ 2 ^ 33 → Table M f 128 P (valuesOf cs n) →
      Enter prog ctx 96 ⟨n.toU256 :: yes (¬ sw) :: yes sw :: asked xs.length n pos, M⟩ Q) :
    ∀ (r i f : Nat) (P : Nat → Nat) (M : Memory), r + i = n → f ≤ 352 + 2 ^ 26 * i → Table M f 128 P (valuesOf cs i) →
      (∀ l < i, ¬ sw → 15 ≤ (cs l).1.1.toNat → Stored (cs l).1.1.toNat (cs l).2) →
      Enter prog ctx 96 ⟨i.toU256 :: yes (¬ sw) :: yes sw :: asked xs.length n pos, M⟩ Q := by
  intro r
  induction r with
  | zero =>
    intro i f P M hi hf t hs
    obtain rfl : i = n := by omega
    exact hQ hs M f P (by omega) t
  | succ r ih =>
    intro i f P M hi hf t hs
    obtain ⟨j, hj1, hj2, hj3⟩ := hj i (by omega)
    have e : (cs i).1.1.toNat = j := by rw [hj3, toNat_word (by omega)]
    have no := no i (by omega)
    rw [e] at no
    refine cell_enter h (by omega) hj3 hj1 hj2 (hlen i (by omega)) (by omega) t rfl no fun st M' f' P' hf' t' => ?_
    refine ih (i + 1) f' P' M' (by omega) (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.le_trans hf' (Nat.add_le_add_right hf _)) t' fun l hl => ?_
    by_cases el : l = i
    · subst el; rw [e]; exact st
    · exact hs l (by omega)

end Knomosis.StepLaws
