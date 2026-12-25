-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Layout

/-!
Knomosis.StepVMRoot.Encoded: `StepPlan._writesFit` of a room action, from the
deployed bytes: its fields are read to their end and always fit (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.Encoding

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256}

section

variable {off N i j w L p : Nat} {d ret k : U256} {xs : List UInt8}

/-- **One turn** of the loop, whatever the field. -/
theorem turn_enter (fld : Field) (h : Turn ctx m p L w N i j d xs fld.letter)
    (hx : Has xs off fld.bytes) (hl : off + fld.bytes.length ≤ xs.length) (ok : fld.Ok)
    (hQ : Turned ctx m p L w i (off + fld.bytes.length) ret d k xs.length.toU256 s Q) :
    Enter prog ctx 203 ⟨off.toU256 :: ret :: L.toU256 :: d :: xs.length.toU256 :: j.toU256 ::
      w.toU256 :: k :: i.toU256 :: s, m⟩ Q := by
  cases fld with
  | num n => exact turn_num h hx ok hQ
  | flag n => exact turn_flag h hx ok hQ
  | third n => exact turn_third h hx ok hQ
  | tag n => exact turn_tag h hx ok hQ
  | amount n => exact turn_amount h hx ok hQ
  | hash ys =>
    have e : (Field.hash ys).bytes.length = 41 := by
      rw [Field.bytes, List.length_append, show ys.length = 32 from ok]; rfl
    rw [e] at hl hQ
    exact turn_hash h hx.left hl hQ
  | address ys =>
    have e : (Field.address ys).bytes.length = 29 := by
      rw [Field.bytes, List.length_append, show ys.length = 20 from ok]; rfl
    rw [e] at hl hQ
    exact turn_address h hx.left hl hQ

/-- **The loop over the fields** reads them all. -/
theorem fields_loop (h : BytesIn ctx d xs) (hw : 128 ≤ L) (hLw : L + 32 + N ≤ w)
    (hQ : ∀ m' p', Free m' p' → p ≤ p' → p' ≤ p + 64 * N → Same m m' 96 (w - 96) →
      Enter prog ctx 63 ⟨Nat.toU256 0x13 :: k :: d :: xs.length.toU256 :: ret :: s, m'⟩ Q) :
    ∀ (fs : List Field) (m₁ : Memory) (p₁ i j off : Nat), i + fs.length = N → j ≤ i →
      Free m₁ p₁ → p ≤ p₁ → p₁ ≤ p + 64 * i → Same m m₁ 96 (w - 64) →
      p + 64 * N + 128 < 2 ^ 64 → w + 32 + 32 * N ≤ p →
      m₁.wordAt w = N.toU256 → m₁.wordAt L = N.toU256 →
      (∀ t (ht : t < fs.length), m₁.byteAt (32 + (i + t + L)) = fs[t].letter) →
      (∀ fld ∈ fs, fld.Ok) → Has xs off (fs.flatMap Field.bytes) →
      off + (fs.flatMap Field.bytes).length = xs.length →
      Enter prog ctx 203 ⟨off.toU256 :: ret :: L.toU256 :: d :: xs.length.toU256 :: j.toU256 ::
        w.toU256 :: k :: i.toU256 :: s, m₁⟩ Q := by
  intro fs
  induction fs with
  | nil =>
    intro m₁ p₁ i j off hi hj hf h1 h2 hs ht hp hN hL hc hok hx hl
    simp only [List.length_nil, List.flatMap_nil, Nat.add_zero] at hi hl
    subst hi hl
    have hlt : ¬ (yes (i < i)).eqCheck 0 = 0 := by rw [yes_not, yes_eq_zero, not_not]; omega
    rw [Enter.of (show prog[203]? = some t_2efc_c203 from rfl)]
    have hz : xs.length.toU256 - xs.length.toU256 = 0 := sub_eq_zero_iff.2 rfl
    have hlow := hf.low
    have htop := hf.top
    steps_mem [hL, yes_lt (show i < 2 ^ 256 by omega) (show i < 2 ^ 256 by omega), hlt, hz]
    refine hQ _ p₁ ⟨?_, hf.low, hf.top, ?_⟩ h1 h2 ((hs.part (by omega) (by omega)).trans ?_)
    · simp (disch := omega) only [wordAt_other, wordAt_extend, hf.ptr]
    · simp (disch := omega) only [wordAt_other, wordAt_extend, hf.zero]
    · same_mem
  | cons fld fs ih =>
    intro m₁ p₁ i j off hi hj hf h1 h2 hs ht hp hN hL hc hok hx hl
    simp only [List.length_cons] at hi
    rw [List.flatMap_cons] at hx hl
    rw [List.length_append] at hl
    have hlet := hc 0 (by simp)
    refine turn_enter (N := N) (p := p₁) fld ⟨h, hf, by omega, hw, by omega, hN, hL, hLw, by omega, hj,
      by simpa using hlet⟩ hx.left (by omega) (hok _ (by simp)) fun m' p' j' hf' h1' h2' hs' hj' => ?_
    refine ih m' p' (i + 1) j' _ (by omega) hj' hf' (by omega) (by omega) (hs.trans hs') ht hp
      ((hs'.wordAt (by omega) (by omega)).trans hN) ((hs'.wordAt (by omega) (by omega)).trans hL)
      (fun t ht => ?_) (fun x hx => hok x (by simp [hx])) hx.right (by omega)
    have := hc (t + 1) (by simpa using ht)
    rw [hs' _ (by omega) (by omega), show i + 1 + t = i + (t + 1) by omega, this]
    rfl

set_option maxRecDepth 4000 in
/-- **`RoomFields._words`** reads the fields the list at `L` names. -/
theorem roomWords_enter {fs : List Field} (h : BytesIn ctx d xs) (hf : Free m p) (hw : 128 ≤ L)
    (hLp : L + 32 + fs.length ≤ p) (ht : p + 32 + 32 * fs.length + 64 * fs.length + 128 < 2 ^ 64)
    (hL : m.wordAt L = fs.length.toU256)
    (hc : ∀ t (ht : t < fs.length), m.byteAt (32 + (t + L)) = fs[t].letter)
    (hok : ∀ fld ∈ fs, fld.Ok) (hx : Has xs 0 (fs.flatMap Field.bytes))
    (hl : (fs.flatMap Field.bytes).length = xs.length)
    (hQ : ∀ m' p', Grown m m' p p' → p' ≤ p + 32 + 96 * fs.length →
      Enter prog ctx 63 ⟨Nat.toU256 0x13 :: k :: d :: xs.length.toU256 :: ret :: s, m'⟩ Q) :
    Enter prog ctx 65 ⟨xs.length.toU256 :: ret :: d :: k :: L.toU256 :: s, m⟩ Q := by
  have h0 := hf.low
  obtain ⟨n, hn⟩ : ∃ n, fs.length = n := ⟨_, rfl⟩
  rw [hn] at hLp ht hL hQ
  have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    reserve_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
      (show p + 32 * (n + 1) < 2 ^ 64 by omega)
  have at_loop {q : St} : Ends prog ctx t_2efc_c65 q Q ↔ Enter prog ctx 203 q Q :=
    (Enter.of (show prog[203]? = some t_2efc_c65 from rfl)).symm
  steps_mem [code 65, hL, hf.ptr, arraySize_enter (show n < 2 ^ 58 by omega), arraySize_less (show n < 2 ^ 58 by omega), hr, ↓at_loop]
  generalize hz : List.sliceD ctx.calldata _ (32 * n) 0 = zs
  have hz : zs.length = 32 * n := by rw [← hz]; exact List.takeD_length _ _ _
  have rd {a : Nat} (M : Memory) (ha : a + 32 ≤ p + 32) : (M.write (p + 32) zs).wordAt a = M.wordAt a :=
    Memory.wordAt_write_disjoint _ _ _ _ (.inr ha)
  have hs : Same m ((((m.extend L 32).extend 64 32).write 64 (p + 32 * (n + 1)).toU256.toBytes).write p
      n.toU256.toBytes |>.write (p + 32) zs) 96 (p - 96) := by
    refine Same.trans ?_ (Same.write (by omega))
    same_mem
  refine fields_loop (p := p + 32 * (n + 1)) (N := n) h hw hLp (fun m' p' hf' h1 h2 hs' => ?_) fs _
    (p + 32 * (n + 1)) 0 0 0 (by omega) (by omega) ⟨?_, by omega, by omega, ?_⟩ (by omega) (by omega)
    (fun _ _ _ => rfl) (by omega) (by omega) ?_ ?_ (fun t ht => ?_) hok hx (by omega)
  · exact hQ m' p' ⟨hf', by omega, hs.trans hs'⟩ (by omega)
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_other, wordAt_same]
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_other, wordAt_extend, hf.zero]
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_same]
  · rw [rd _ (by omega)]; simp (disch := omega) only [wordAt_other, wordAt_extend, hL]
  · rw [Nat.zero_add, hs _ (by omega) (by omega)]; exact hc t ht

end

end Knomosis.StepVMRoot
