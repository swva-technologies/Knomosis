-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Refuter.Functions

/-!
Knomosis.Refuter.Room: how the refuter takes memory, and copies bytes from one
place to another (MV.2d).
-/

namespace Knomosis.Refuter

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisRefuter
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known reverse_enter next_enter item_enter

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256}

/-- A number of bytes, up to whole words. -/
notation "⌈" n "⌉" => (n + 31) / 32 * 32

theorem round_word {n : ℕ} (h : n + 31 < 2 ^ 256) : (Nat.toU256 (n + 31)).and (~~~ Nat.toU256 31) = (⌈n⌉).toU256 := by
  refine eq_word ?_
  rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, word_and_comm, U256.toNat_and, toNat_word (by omega), toNat_word (by omega),
    and_block (by omega) (by omega)]
  omega

/-- **Room for `n` bytes** at `p`, where free memory began: whole words of it. -/
theorem room_enter {p n : ℕ} (hp : p + n + 31 < 2 ^ 64) :
    Enter (prog im) ctx 95 ⟨p.toU256 :: n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨s, m.write 64 (p + ⌈n⌉).toU256.toBytes⟩) := by
  have h1 : (Nat.toU256 (p + ⌈n⌉)).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]
    omega
  steps [code 95, Nat.toU256_add_toU256, round_word (show n + 31 < 2 ^ 256 by omega)]
  rw [h1, (lt_zero (by omega) (by omega)).2 (by omega), ite_eq_left (by decide +kernel)]

/-- **The size of a string** of `n` bytes, its length included. -/
theorem size_enter {n : ℕ} (hn : n < 2 ^ 64) :
    Enter (prog im) ctx 105 ⟨n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(⌈n⌉ + 32).toU256 :: s, m⟩) := by
  have h1 : (Nat.toU256 n).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]; omega
  steps [code 105, h1, ite_true, Nat.toU256_add_toU256, Nat.add_comm 31 n, word_and_comm (~~~ Nat.toU256 31), round_word (show n + 31 < 2 ^ 256 by omega)]
  rw [Nat.add_comm 32]

/-- **A new string** of `n` bytes. -/
theorem zeroed_enter {f n : ℕ} (hf : Free m f) (hn : n < 2 ^ 64) (ht : f + ⌈n⌉ + 64 < 2 ^ 64)
    (h : ∀ M, Grown m M f (f + 32 + ⌈n⌉) → M.wordAt f = n.toU256 → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter (prog im) ctx 139 ⟨n.toU256 :: ret :: s, m⟩ Q := by
  have := hf.low
  steps_in [fn 139 t_21a7_c139, t_21a7_c139, size_enter hn, t_21b1_c139, hf.ptr]
  rw [room_enter (by omega)]
  steps_in [t_21be_c139, size_enter hn, t_21cf_c139]
  have e : (Nat.toU256 (⌈n⌉ + 32) + ~~~ Nat.toU256 31).toNat = ⌈n⌉ := by
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]
    omega
  rw [e, show ⌈⌈n⌉ + 32⌉ = 32 + ⌈n⌉ by omega, ← Nat.add_assoc]
  refine h _ (hf.grow (by omega) (by omega) ?_ ?_) ?_
  · rw [wordAt_below (by omega), wordAt_other (by omega), wordAt_same rfl]
  · exact Same.extend.trans <| (Same.word (by omega)).trans <| (Same.word (by omega)).trans (Same.write (by omega))
  · rw [wordAt_below (by omega), wordAt_same rfl]

/-! ### Copying -/

/-- The copying loop, from its `k`th word on. -/
theorem copied_ends {f a n : ℕ} (hf : 128 ≤ f) (ht : f + n + 64 < 2 ^ 64) (ha : a + n + 64 < 2 ^ 64) (h64 : 64 ≤ a) {M : Memory} (k : ℕ)
    (S : Same m M 64 (f - 32)) (C : a + n ≤ f → ∀ j < n, j < 32 * k → M.byteAt (f + 32 + j) = m.byteAt (a + j)) (hk : 32 * k ≤ n + 31)
    (h : ∀ M, Same m M 64 (f - 32) → (a + n ≤ f → ∀ j < n, M.byteAt (f + 32 + j) = m.byteAt (a + j)) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter (prog im) ctx 162 ⟨(32 * k).toU256 :: a.toU256 :: n.toU256 :: ret :: f.toU256 :: s, M⟩ Q := by
  steps_in [fn 162 t_244e_c162, t_244e_c162, yes_lt (a := 32 * k) (b := n) (by omega) (by omega), yes_eq_zero]
  split
  · next g =>
    steps_in [t_2456_c162]
    exact h M S fun h1 j hj => C h1 j hj (by omega)
  · next g =>
    steps_in [t_245a_c162]
    rw [show 32 * k + 32 = 32 * (k + 1) by omega]
    refine copied_ends hf ht ha h64 (k + 1) (S.trans (Same.extend.trans (Same.word (by omega)))) (fun h1 j hj hk' => ?_) (by omega) h
    by_cases hj' : j < 32 * k
    · rw [Memory.byteAt_write_of_lt (by omega)]; exact C h1 j hj hj'
    · rw [Memory.byteAt_write_in (by omega) (by rw [U256.length_toBytes]; omega), wordAt_getD _ _ (by omega),
        show a + 32 * k + (f + 32 + j - (f + 32 * k + 32)) = a + j by omega]
      exact S _ (by omega) (by omega)
termination_by n + 31 - 32 * k

/-- **`_copy`**: `n` bytes from `a` on, as a string of their own. -/
theorem copy_enter {f a n : ℕ} (hf : Free m f) (ht : f + n + 128 < 2 ^ 64) (ha : a + n + 64 < 2 ^ 64) (h64 : 96 ≤ a)
    (h : ∀ M ys, Grown m M f (f + 32 + ⌈n⌉) → ys.length = n → Held M (f + 32 + ⌈n⌉) f ys → (a + n ≤ f → Laid m a ys) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter (prog im) ctx 126 ⟨a.toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  have := hf.low
  steps_in [fn 126 t_2440_c126, t_2440_c126]
  refine zeroed_enter hf (by omega) (by omega) fun M G hw => ?_
  steps_in [t_244b_c126]
  refine (Enter.of (show (prog im)[162]? = some t_244e_c162 from rfl)).1 ?_
  refine copied_ends (m := M) this (by omega) ha (by omega) 0 (fun _ _ _ => rfl) (fun _ j _ hj => absurd hj (by omega)) (by omega) fun M' S C => ?_
  have hl : ((List.range n).map fun j => M'.byteAt (f + 32 + j)).length = n := by rw [List.length_map, List.length_range]
  have hg : ∀ j < n, ((List.range n).map fun j => M'.byteAt (f + 32 + j)).getD j 0 = M'.byteAt (f + 32 + j) := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map, List.getElem_range]
  refine h M' _ (hf.grow (by omega) (by omega) ((S.wordAt (by omega) (by omega)).trans G.free.ptr) (G.same.trans (S.part (by omega) (by omega)))) hl
    ⟨⟨?_, fun i hi => (hg i (by omega)).symm⟩, by omega, by omega⟩ fun h1 j hj => ?_
  · rw [S.wordAt (by omega) (by omega), hw, hl]
  · rw [hg j (by omega), C h1 j (by omega)]
    exact (G.same _ (by omega) (by omega)).symm

end Knomosis.Refuter
