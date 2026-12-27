-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealRead

/-!
Knomosis.StepLaws.DealOpen: the memory that `DealSteps` takes for the deals of
a step, and what it holds once the opened cells are read (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.Deals
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret : U256} {f : Nat}

/-- Free memory that begins later. -/
theorem _root_.Knomosis.StepVMRoot.Free.later {m' : Memory} {f' : Nat} (hf : Free m f) (h : m'.wordAt 64 = f'.toU256) (hle : f ≤ f') (ht : f' < 2 ^ 64)
    (hs : Same m m' 96 32) : Free m' f' := ⟨h, by have := hf.low; omega, ht, (hs.wordAt (by omega) (by omega)).trans hf.zero⟩

/-- Words that were just written, one by one. -/
local macro "row" n:num : tactic => `(tactic| (
  intro i hi
  iterate $n (
    obtain _ | i := i
    · simp (disch := omega) only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, Nat.add_zero, wordAt_other, wordAt_same]
      rfl)
  exact absurd (show i + $n < $n from hi) (by omega)))

set_option maxRecDepth 8000 in
/-- **An empty round of a jury.** -/
theorem newRound_enter (hf : Free m f) (ht : f + 224 < 2 ^ 64)
    (hQ : ∀ M, Grown m M f (f + 224) → Row M f (roundWords 0 none) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 331 ⟨ret :: s, m⟩ Q := by
  have h0 := hf.low
  steps_mem [code 331, hf.ptr, room_ok ht]
  refine hQ _ ⟨hf.later ?_ (by omega) ht (by same_mem), by omega, by same_mem⟩ ?_
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · row 7

set_option maxRecDepth 8000 in
/-- **An empty deal**, with two empty rounds. -/
theorem newDeal_enter (hf : Free m f) (ht : f + 960 < 2 ^ 64)
    (hQ : ∀ M, Grown m M f (f + 960) → DealAt M f (f + 512) (f + 736) none → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 320 ⟨ret :: s, m⟩ Q := by
  have h0 := hf.low
  steps_mem [code 320, hf.ptr, room_ok (show f + 512 < 2 ^ 64 by omega)]
  generalize hM : Memory.write _ (f + 384) _ = M0
  have r0 : Row M0 f [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rw [← hM]; row 13
  have s0 : Same m M0 96 (f - 96) := by rw [← hM]; same_mem
  have p0 : M0.wordAt 64 = (f + 512).toU256 := by rw [← hM]; simp (disch := omega) only [wordAt_other, wordAt_same]
  refine newRound_enter (f := f + 512) (hf.later p0 (by omega) (by omega) (s0.part (by omega) (by omega))) (by omega) fun M1 g1 r1 => ?_
  steps_mem []
  refine newRound_enter (f := f + 512 + 224) (g1.free.later ?_ (by omega) (by omega) (by same_mem)) (by omega) fun M2 g2 r2 => ?_
  · simp (disch := omega) only [wordAt_other, g1.free.ptr]
  steps_mem []
  have s1 (a k : Nat) (h1 : 96 ≤ a) (h2 : a + k ≤ f + 416) : Same M0 M2 a k :=
    .trans (.trans (g1.same.part h1 (by omega)) (by same_mem)) (g2.same.part h1 (by omega))
  refine hQ _ ⟨g2.free.later ?_ (by omega) (by omega) (by same_mem), by omega, (s0.trans (s1 _ _ (by omega) (by omega))).trans (by same_mem)⟩
    ⟨fun i hi => ?_, ?_, ?_⟩
  · simp (disch := omega) only [wordAt_other, g2.free.ptr]
  · have r := r0.same (s1 _ _ (by omega) (by simp))
    by_cases h13 : i < 13
    · have hi' : i < 16 := hi
      rw [wordAt_other (by omega), wordAt_other (by omega), r i h13]
      exact congrArg Nat.toU256 (List.getElem_append_left (bs := [f + 512, f + 736, 0]) h13).symm
    · have hi' : i < 16 := hi
      obtain rfl | rfl | rfl : i = 13 ∨ i = 14 ∨ i = 15 := by omega
      · rw [wordAt_other (by omega), wordAt_other (by omega), g2.same.wordAt (by omega) (by omega)]
        exact wordAt_same rfl
      · rw [wordAt_other (by omega)]
        exact wordAt_same rfl
      · exact wordAt_same rfl
  · refine ⟨0, Row.same ((r1.same (by same_mem)).same (g2.same.part (by omega) (by rw [roundWords_length]; omega))) (by rw [roundWords_length]; same_mem)⟩
  · exact ⟨0, r2.same (by rw [roundWords_length]; same_mem)⟩

variable {k signer pos l N : Nat} {xs : Bytes} {cs : Nat → Raw × Bytes} {room : Prop} [Decidable room]

set_option maxRecDepth 8000 in
/-- **What the opened cells tell of the deals** (`DealSteps._read`), or no answer. -/
theorem readDeals_enter (h : Question ctx k xs signer pos cs N room) (hl : l = xs.length) (hk : ∀ i < N, (cs i).1.1.toNat ≤ 26)
    (once : ∀ i < N, ∀ i' < i, (cs i').1.1.toNat = (cs i).1.1.toNat → (cs i).1.1.toNat < 22) (hf : Free m f) (ht : f + 1376 < 2 ^ 64)
    (no : ∀ i < N, ∀ c, (∀ c', ¬ DealTakes (cs i).1.1.toNat (cs i).2 c c') → ∀ z, Q (.reverted z))
    (hQ : ∀ M c, DealDrew cs N c → OpenedAt M f c → Grown m M f (f + 1376) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 300 ⟨(cellsAt l).toU256 :: N.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  steps_mem [code 300, hf.ptr, four_enter (show f + 128 < 2 ^ 64 by omega)]
  refine newDeal_enter (f := f + 128) (hf.later ?_ (by omega) (by omega) (by same_mem)) (by omega) fun M1 g1 d1 => ?_
  · simp (disch := omega) only [wordAt_same]
  have p1 : M1.wordAt 64 = (f + 1088).toU256 := g1.free.ptr
  have room1 := room_ok (f := f + 1088) (n := 160) (by omega)
  steps_mem [p1, code 325, room1]
  generalize hM : Memory.write _ (f + 32) _ = M2
  have s2 (a n : Nat) (h : a + n ≤ 64 ∨ 96 ≤ a) (h' : a + n ≤ f ∨ f + 64 ≤ a) (h'' : a + n ≤ f + 1088 ∨ f + 1248 ≤ a) : Same M1 M2 a n := by
    rw [← hM]; same_mem
  have r2 : Row M2 (f + 1088) (poolWords none) := by rw [← hM]; row 5
  have w0 : M2.wordAt f = (f + 128).toU256 := by rw [← hM]; simp (disch := omega) only [wordAt_other, wordAt_extend, wordAt_same]
  have w1 : M2.wordAt (f + 32) = (f + 1088).toU256 := by rw [← hM]; exact wordAt_same rfl
  have w2 : M2.wordAt 64 = (f + 1248).toU256 := by rw [← hM]; simp (disch := omega) only [wordAt_other, wordAt_same]
  refine round_enter (f := f + 1248) (g1.free.later w2 (by omega) (by omega) (s2 _ _ (by omega) (by omega) (by omega))) (by omega) fun M3 g3 r3 => ?_
  steps_mem []
  generalize hM' : Memory.write _ (f + 96) _ = M4
  have s4 (a n : Nat) (h : 96 ≤ a) (h' : a + n ≤ f + 64 ∨ f + 128 ≤ a) : Same M3 M4 a n := by rw [← hM']; same_mem
  have s5 (a n : Nat) (h : 96 ≤ a) (h' : a + n ≤ f + 1248) (h2 : a + n ≤ f ∨ f + 128 ≤ a) (h3 : a + n ≤ f + 1088 ∨ f + 1248 ≤ a) :
      Same M1 M4 a n := .trans (s2 _ _ (by omega) (by omega) h3) (.trans (g3.same.part h (by omega)) (s4 _ _ h (by omega)))
  have w3 : M4.wordAt 64 = (f + 1376).toU256 := by
    rw [← hM', wordAt_other (by omega), wordAt_other (by omega)]; exact g3.free.ptr
  have o4 : OpenedAt M4 f .empty := by
    refine ⟨fun i hi => ?_, d1.same (s5 _ _ (by omega) (by omega) (by omega) (by omega)) (s5 _ _ (by omega) (by omega) (by omega) (by omega))
      (s5 _ _ (by omega) (by omega) (by omega) (by omega)),
      r2.same (.trans (g3.same.part (by omega) (by rw [poolWords_length]; omega)) (s4 _ _ (by omega) (by omega))), ?_⟩
    · have hi' : i < 4 := hi
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · exact (((g3.same.part (by omega) (by omega)).trans (s4 f 32 (by omega) (by omega))).wordAt (by omega) (by omega)).trans w0
      · exact (((g3.same.part (by omega) (by omega)).trans (s4 (f + 32) 32 (by omega) (by omega))).wordAt (by omega) (by omega)).trans w1
      · rw [← hM', wordAt_other (by omega)]; exact wordAt_same rfl
      · rw [← hM']; exact wordAt_same rfl
    · refine Row.same (m := M3) ?_ (s4 _ _ (by omega) (by omega))
      intro i hi
      have hi' : i < 4 := hi
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      exacts [r3.one, r3.two, r3.three, r3.four]
  have s6 : Same m M4 96 (f - 96) := .trans (.trans (by same_mem) (g1.same.part (by omega) (by omega))) (s5 _ _ (by omega) (by omega) (by omega) (by omega))
  have go := dealTurns_enter (m := M4) (ret := ret) h hl hk once ht no (fun M c h1 h2 h3 => hQ M c h1 h2 ⟨⟨(h3 64 32 (by omega)).wordAt (by omega) (by omega) |>.trans w3, by omega, ht,
      (((s6.trans (h3 _ _ (by omega))).wordAt (i := 96) (by omega) (by omega))).trans hf.zero⟩, by omega, s6.trans (h3 _ _ (by omega))⟩)
    N 0 .empty M4 rfl rfl o4 fun _ _ _ => .refl
  rw [code 241] at go
  revert go
  steps [turned]
  exact id

end Knomosis.StepLaws
