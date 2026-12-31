-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Cell

/-!
Knomosis.Blob.Terms: the terms of the two sums, complete (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {setup : ByteArray} {s : List U256} {m M : Memory}
  {W : Work} {l r : ℕ → Bytes} {f : ℕ} {S : Scalar} {v : ℕ → Scalar} {k : ℕ} {o : Bytes} {first : ℕ}

theorem setupPoint_length {i : ℕ} : (setupPoint setup i).length = 128 := by
  rw [setupPoint, sliceD_eq_map_byteD, List.length_map, List.length_range]

/-- What stays when the left sum's first 65 terms are written. -/
theorem Held.fill (hl : ∀ j, (l j).length = 160) (hr : ∀ j, (r j).length = 160) (H : Held W l r m f S v k) (hk : k ≤ W.cells)
    (h : ∀ a n, 32 ≤ a → a + n ≤ W.left + 32 ∨ W.left + 10432 ≤ a → Same m M a n) : Held W l r M f S v k := by
  have h1 := H.low
  have h3 := H.few
  have h4 : W.stop = W.sums + 13536 + 320 * W.cells := rfl
  have h5 : W.table = W.sums + 12512 + 320 * W.cells := rfl
  have h6 : W.left = W.sums + 2048 := rfl
  have h7 : W.right = W.sums + 12480 + 160 * W.cells := rfl
  have h8 := H.after
  have c : ∀ a, 32 ≤ a → a + 32 ≤ W.left + 32 ∨ W.left + 10432 ≤ a → M.wordAt a = m.wordAt a := fun a h0 h' =>
    (h a 32 h0 h').wordAt (by omega) (by omega)
  exact {
    low := h1
    high := H.high
    few := h3
    free := (c _ (by omega) (by omega)).trans H.free
    zero := (c _ (by omega) (by omega)).trans H.zero
    after := h8
    len := (c _ (by omega) (by omega)).trans H.len
    cells := (c _ (by omega) (by omega)).trans H.cells
    setup := (c _ (by omega) (by omega)).trans H.setup
    sums := (c _ (by omega) (by omega)).trans H.sums
    sum := (c _ (by omega) (by omega)).trans H.sum
    left := (c _ (by omega) (by omega)).trans H.left
    right := (c _ (by omega) (by omega)).trans H.right
    at' := (c _ (by omega) (by omega)).trans H.at'
    leftLen := (c _ (by omega) (by omega)).trans H.leftLen
    rightLen := (c _ (by omega) (by omega)).trans H.rightLen
    table := fun j hj => (c _ (by omega) (by omega)).trans (H.table j hj)
    row := fun n hn => (c _ (by omega) (by omega)).trans (H.row n hn)
    lefts := fun j hj => (H.lefts j hj).same (h _ _ (by omega) (by omega))
    rights := fun j hj => (H.rights j hj).same (h _ _ (by omega) (by omega)) }

/-- Pieces of 160 bytes, one after the other. -/
theorem laid_pieces {a : ℕ} {g : ℕ → Bytes} (hg : ∀ i, (g i).length = 160) :
    ∀ n, (∀ i < n, Laid m (a + 160 * i) (g i)) → Laid m a ((List.range n).flatMap g) ∧ ((List.range n).flatMap g).length = 160 * n := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩
  | succ n ih =>
    intro h
    have ⟨h1, h2⟩ := ih fun i hi => h i (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ⟨h1.append (h n (by omega)) (by omega), by rw [List.length_append, h2, hg]; omega⟩

/-- **The setup's points**, each with its coefficient. -/
theorem setup_enter (hs : ctx.codes W.setup = some setup) (hl : ∀ j, (l j).length = 160) (hr : ∀ j, (r j).length = 160) (hk : k ≤ W.cells)
    (h : ∀ M, Held W l r M f S v k → (∀ i < 64, Laid M (W.left + 32 + 160 * i) (term (setupPoint setup i) (v i))) →
      Ends (prog im) ctx t_0548_c29 ⟨Nat.toU256 64 :: s, M⟩ Q) :
    ∀ (n i : ℕ) (m : Memory), i + n = 64 → Held W l r m f S v k →
      (∀ j < i, Laid m (W.left + 32 + 160 * j) (term (setupPoint setup j) (v j))) →
      Enter (prog im) ctx 29 ⟨i.toU256 :: s, m⟩ Q := by
  intro n
  induction n with
  | zero =>
    intro i m hi H hL
    obtain rfl : i = 64 := by omega
    rw [fn 29 t_053f_c29]
    steps_in [t_053f_c29, lt_zero]
    exact h m H hL
  | succ n ih =>
    intro i m hi H hL
    have h1 := H.low
    have h2 := H.high
    have h3 := H.few
    have h4 : W.stop = W.sums + 13536 + 320 * W.cells := rfl
    have h6 : W.left = W.sums + 2048 := rfl
    have hz : (setup.sliceD (1 + 128 * i) 128 0).length = 128 := setupPoint_length
    rw [fn 29 t_053f_c29]
    steps_in [t_053f_c29, lt_zero]
    rw [ite_eq_right (by rw [ite_eq_left (by omega)]; decide)]
    steps_in [t_0577_c29, H.setup, H.left, H.sums, ends_extcodecopy hs, Nat.toU256_mul_toU256, show Nat.toU256 i <<< 7 = (128 * i).toU256 from word_shl (by omega),
      show Nat.toU256 i <<< 5 = (32 * i).toU256 from word_shl (by omega), wordAt_below, H.row i (by omega)]
    generalize hM : Memory.write _ _ (sw (v i)).toBytes = M
    refine ih (i + 1) M (by omega) (H.fill hl hr hk fun a n h0 h' => ?_) fun j hj => ?_
    · rcases h' with h' | h' <;> subst hM <;> unwritten
    have h9 := U256.length_toBytes (sw (v i))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · refine (hL j hj).same ?_
      rw [term_length setupPoint_length]
      subst hM; unwritten
    · refine .append (b := W.left + 160 * j + 160) ?_ ?_ (by rw [setupPoint]; omega) <;> subst hM
      · rw [show W.left + 32 + 160 * j = W.left + 160 * j + 32 by omega, setupPoint]; still_laid
      · show Laid _ _ (sw (v j)).toBytes; still_laid

end Knomosis.Blob
