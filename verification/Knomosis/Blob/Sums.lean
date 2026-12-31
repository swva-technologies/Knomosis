-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Terms
import Knomosis.Blob.Pairing

/-!
Knomosis.Blob.Sums: from the last cell to the answer, both sums' terms and their check (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {s : List U256} {m : Memory} {f : ℕ} {W : Work} {o : Bytes} {first : ℕ} {setup : ByteArray}
  {answers : U256 → Bytes → Option Bytes → Prop} {pre : Precompiles} {Q0 Q1 Q2 Q3 : Res → Prop}

theorem at_setup {q : St} {Q : Res → Prop} : Ends (prog im) ctx t_053f_c33 q Q ↔ Enter (prog im) ctx 29 q Q :=
  (Enter.of (show (prog im)[29]? = some t_053f_c33 from rfl)).symm

theorem leftTerms_eq {cells : ℕ} : leftTerms o first cells setup = ((List.range 64).flatMap fun i => term (setupPoint setup i) (partials o first cells cells i)) ++
    term (o.sliceD 0 128 0) (factors o first cells) ++ (List.range cells).flatMap (leftTerm o first) := by
  unfold leftTerms partials factors leftTerm interpolated
  rfl

/-- The left sum's terms, from its three parts. -/
theorem left_laid {a n : ℕ} (h1 : ∀ i < 64, Laid m (a + 160 * i) (term (setupPoint setup i) (partials o first n n i)))
    (h2 : Laid m (a + 160 * 64) (term (o.sliceD 0 128 0) (factors o first n))) (hl : ∀ j, (leftTerm o first j).length = 160)
    (hz : (o.sliceD 0 128 0).length = 128) (h3 : ∀ i < n, Laid m (a + 160 * (65 + i)) (leftTerm o first i)) :
    Laid m a (leftTerms o first n setup) ∧ (leftTerms o first n setup).length = 160 * (65 + n) := by
  have ⟨c1, c2⟩ := laid_pieces (a := a) (fun i => term_length (a := partials o first n n i) (setupPoint_length (setup := setup) (i := i))) 64
    h1
  have ⟨c3, c4⟩ := laid_pieces (m := m) (a := a + 160 * 65) hl n fun i hi => by
    rw [show a + 160 * 65 + 160 * i = a + 160 * (65 + i) by ring]; exact h3 i hi
  have c5 : (term (o.sliceD 0 128 0) (factors o first n)).length = 160 := term_length hz
  exact ⟨leftTerms_eq ▸ (c1.append h2 (by omega)).append c3 (by rw [List.length_append]; omega), by
    rw [leftTerms_eq, List.length_append, List.length_append, c2, c4, c5]; omega⟩

/-- What the caller makes of a result keeps an implication. -/
theorem then_imp {g : SFunc} {Q Q' : Res → Prop} (h : ∀ r, Q r → Q' r) : ∀ r, Then (prog im) ctx g Q r → Then (prog im) ctx g Q' r
  | .returned _, ⟨n, r, h1, h2⟩ => ⟨n, r, h1, h r h2⟩
  | .finished _, h' => h _ h'
  | .reverted _, h' => h _ h'
  | .asks _ _ _, h' => h _ h'

/-- **Both sums** are in memory, and the check gives the answer. -/
theorem sums_ends (P : Placed im ctx setup) (ho : o = ctx.calldata.sliceD W.at' W.len 0)
    (hlen : W.len = 128 * (W.cells + 1) + 2048 * W.cells) (hat : W.at' + W.len < 2 ^ 64) {x1 x2 x3 x4 x5 x6 x7 x8 ret : U256}
    (H : Held W (leftTerm o first) (rightTerm o first) m f (factors o first W.cells) (partials o first W.cells W.cells) W.cells)
    (hf : f ≤ W.stop + 2144 * W.cells) (hs : W.stop + 2 ^ 20 < 2 ^ 60)
    (hset : W.setup = (Nat.toU256 1 <<< 160 - Nat.toU256 1).and (im 0))
    (a3 : Asking (prog im) ctx answers Q3 Q2) (a2 : Asking (prog im) ctx answers Q2 Q1) (a1 : Asking (prog im) ctx answers Q1 Q0)
    (n1 : ∀ r, Q0 r → Q1 r) (n2 : ∀ r, Q1 r → Q2 r) (n3 : ∀ r, Q2 r → Q3 r)
    (hA : ∀ t i o, answers t i (some o) → pre t i = some o ∧ o.length < 2 ^ 40)
    (good : PairingHolds pre (leftTerms o first W.cells setup) (rightTerms o first W.cells) →
      ∀ M f', M.wordAt 64 = Nat.toU256 f' → f' < 2 ^ 63 → Q0 (.returned ⟨Nat.toU256 1 :: s, M⟩))
    (bad : ¬ PairingHolds pre (leftTerms o first W.cells setup) (rightTerms o first W.cells) ∨ (∃ t i, answers t i none) →
      (∀ M, Q0 (.returned ⟨Nat.toU256 0 :: s, M⟩)) ∧ ∀ z, Q0 (.reverted z)) :
    Ends (prog im) ctx t_0536_c33 ⟨x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: ret :: s, m⟩ Q3 := by
  have hp : ∀ j, (proof o j).length = 128 := fun j => by rw [proof, sliceD_eq_map, List.length_map, List.length_range]
  have hl : ∀ j, (leftTerm o first j).length = 160 := fun j => term_length (hp j)
  have hr : ∀ j, (rightTerm o first j).length = 160 := fun j => term_length (hp j)
  have h1 := H.low
  have h2 := H.high
  have h3 := H.few
  have h4 : W.stop = W.sums + 13536 + 320 * W.cells := rfl
  have h6 : W.left = W.sums + 2048 := rfl
  have h7 : W.right = W.sums + 12480 + 160 * W.cells := rfl
  have h8 := H.after
  steps_in [t_0536_c33]
  rw [at_setup]
  refine setup_enter (hset ▸ P.setup) hl hr Nat.le.refl (fun M H hL => ?_) 64 0 m rfl H (fun j hj => absurd hj (Nat.not_lt_zero j))
  steps_in [t_0548_c29, H.at', H.left, H.right, H.sum, wordAt_below]
  have ho' : o.sliceD 0 128 0 = ctx.calldata.sliceD W.at' 128 0 := by
    rw [ho, slice_in (by omega), Nat.add_zero]
  have hz : (o.sliceD 0 128 0).length = 128 := by rw [sliceD_eq_map, List.length_map, List.length_range]
  have hz' : (ctx.calldata.sliceD W.at' 128 0).length = 128 := ho' ▸ hz
  generalize hM : (Memory.extend (Memory.extend (Memory.write _ _ (sw _).toBytes) _ _) _ _) = M1
  have g1 {a n : ℕ} (h0 : 32 ≤ a) (h : a + n ≤ W.left + 32 ∨ W.left + 10432 ≤ a) : Same M M1 a n := by
    rcases h with h | h <;> (subst hM; unwritten)
  have g2 : Same M M1 (W.left + 32) 10240 := by subst hM; unwritten
  have H1 : Held W (leftTerm o first) (rightTerm o first) M1 f (factors o first W.cells) (partials o first W.cells W.cells) W.cells :=
    H.fill hl hr Nat.le.refl fun a n => g1
  have hc : Laid M1 (W.left + 32 + 160 * 64) (term (o.sliceD 0 128 0) (factors o first W.cells)) := by
    have e : W.left + 32 + 160 * 64 = W.left + 10272 := by omega
    have p1 : Laid M1 (W.left + 10272) (ctx.calldata.sliceD W.at' 128 0) := by subst hM; still_laid
    have p2 : Laid M1 (W.left + 10400) (sw (factors o first W.cells)).toBytes := by subst hM; still_laid
    rw [e, term, ho']
    exact p1.append p2 (by rw [hz'])
  have Lf := left_laid (m := M1) (fun i hi => (hL i hi).same (g2.part (by omega) (by rw [term_length setupPoint_length]; omega))) hc hl hz H1.lefts
  have ⟨c1, c2⟩ := laid_pieces (m := M1) (a := W.right + 32) hr W.cells H1.rights
  refine pairing_enter a3.call a2.call a1.call (then_imp n1) (then_imp n2) hA (left := leftTerms o first W.cells setup) (right := rightTerms o first W.cells) (f := f) ?_ (fun h M f' h1 h2 => ?_) fun h => ⟨fun M => ?_, fun z => (bad h).2 z⟩
  · exact {
      free := H1.free, zero := H1.zero, high := by omega
      left := ⟨H1.leftLen.trans (congrArg _ Lf.2.symm), Lf.1⟩
      right := ⟨H1.rightLen.trans (congrArg _ c2.symm), c1⟩
      leftLow := by omega
      leftHigh := by rw [Lf.2]; omega
      rightLow := by omega
      rightHigh := by rw [rightTerms]; exact c2 ▸ by omega }
  · steps_in [t_0574_c29]
    exact good h M f' h1 h2
  · steps_in [t_0574_c29]
    exact (bad h).1 M

end Knomosis.Blob
