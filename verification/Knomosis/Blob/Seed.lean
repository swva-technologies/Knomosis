-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Checks

/-!
Knomosis.Blob.Seed: the blob's hash, the hash the factors come from, and the arrays that the loop fills (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {s : List U256} {m : Memory} {f : ℕ} {o xs : Bytes} {first cells at' len : ℕ} {setup : U256}
  {answers : U256 → Bytes → Option Bytes → Prop} {pre : Precompiles} {Q0 Q1 : Res → Prop}

/-- EIP-4844's hash, as the code makes it. -/
theorem versioned_word {w : U256} : (Nat.toU256 1 <<< 248).or ((Nat.toU256 1 <<< 248 - Nat.toU256 1).and w) = versioned w := by
  have h1 := w.toNat_lt
  obtain ⟨n, hn, rfl⟩ : ∃ n < 2 ^ 256, w = Nat.toU256 n := ⟨w.toNat, h1, eq_word rfl⟩
  have h2 : n % 2 ^ 248 < 2 ^ 248 := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [word_and_comm, show Nat.toU256 1 <<< 248 - Nat.toU256 1 = Nat.toU256 (2 ^ 248 - 1) by decide +kernel, word_and_mask hn (by decide), versioned, toNat_word hn, word_shl (by decide)]
  refine eq_word ?_
  rw [U256.toNat_or, toNat_word (by decide), toNat_word (by omega)]
  exact (Nat.two_pow_add_eq_or_of_lt h2 1).symm.trans (by rw [Nat.mul_one])

/-- **The hash of the commitment**, asked. -/
theorem hash_ends {content ret : U256} (hn : ctx.answer = none) (a1 : Asking (prog im) ctx answers Q1 Q0)
    (hf : m.wordAt 64 = f.toU256) (f1 : 480 ≤ f) (f2 : f ≤ 576) (h1 : m.wordAt 384 = Nat.toU256 48) (h2 : Laid m 416 xs) (hx : xs.length = 48)
    (hA : ∀ t, Used t → ∀ i o, answers t i (some o) → pre t i = some o ∧ (t = Nat.toU256 2 → o.length = 32))
    (no : (¬ ∃ d, pre (Nat.toU256 2) xs = some d ∧ versioned (Bytes.toU256 d) = content) → ∀ M, Q0 (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (gone : (∃ t i, answers t i none) → ∀ z, Q0 (.reverted z))
    (yes : (∃ d, pre (Nat.toU256 2) xs = some d ∧ versioned (Bytes.toU256 d) = content) → ∀ M, Same m M 32 (f - 32) →
      Ends (prog im) ctx t_042d_c7 ⟨Nat.toU256 96 :: first.toU256 :: ret :: s, M⟩ Q0) :
    Ends (prog im) ctx t_03fb_c7 ⟨Nat.toU256 384 :: Nat.toU256 416 :: Nat.toU256 0 :: Nat.toU256 32 :: content :: Nat.toU256 96 :: first.toU256 :: ret :: s, m⟩ Q1 := by
  have r1 := laid_read h2
  rw [hx] at r1
  steps_in [t_03fb_c7, hf, h1, r1, read_extend]
  refine a1 _ _ _ _ _ _ _ _ _ fun _ => ⟨fun lost rd2 m2 _ => ?_, fun d hd => ?_⟩
  · steps_in [is_zero, one, ite_false, t_0a03_c7]
    rw [ends_returndatacopy (by rw [toNat_word (by decide), U256.toNat_toU256]; exact Nat.zero_add _ ▸ Nat.mod_le ..)]
    steps_in []
    exact gone ⟨_, _, lost⟩ _
  · have ⟨hd, hl⟩ := hA _ (.inl rfl) _ _ hd
    have hl := hl rfl
    refine Ends.after hn ?_
    have r2 {N : Memory} : (N.write 0 d).wordAt 0 = Bytes.toU256 d := by
      rw [Memory.wordAt, ← hl, laid_read laid_write]
    rw [toNat_word (by omega), StepVMRoot.word_sub (by omega) (by omega), toNat_word (by omega), Nat.add_sub_cancel_left,
      StepLaws.read_below (Nat.le_refl _)] at hd
    have hd := (congrArg _ (laid_read laid_write).symm).trans (hx ▸ hd)
    steps_in [not_zero, ite_true, t_0417_c7, List.take_of_length_le (Nat.le_of_eq hl), r2]
    have r3 : (Nat.toU256 1 <<< 248).or ((Nat.toU256 1 <<< 248 - Nat.toU256 1).and (Bytes.toU256 d)) = versioned (Bytes.toU256 d) := versioned_word
    rw [r3]
    generalize hN : Memory.extend _ 0 32 = N
    have hs : Same m N 32 (f - 32) := by
      subst hN
      intro j a b
      rw [Memory.byteAt_extend, Memory.byteAt_write_of_ge (by omega), Memory.byteAt_extends]
      exact (show Same m _ 32 (f - 32) by unwritten) j a b
    by_cases hc : versioned (Bytes.toU256 d) = content
    · rw [ite_eq_left (sub_eq_zero_iff.2 hc)]
      exact yes ⟨d, hd, hc⟩ N hs
    · rw [ite_eq_right (fun h => hc (sub_eq_zero_iff.1 h))]
      steps_in [fn 13 t_09fd_c13, t_09fd_c13]
      exact no (fun ⟨d', h1, h2⟩ => hc (by rw [hd] at h1; cases h1; exact h2)) N

end Knomosis.Blob
