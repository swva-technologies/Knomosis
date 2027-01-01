-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.LawGate.Run

/-!
Knomosis.LawGate.Enact: what a room's vote may add to it, its agent, a budget and a payment to all members, in
`KnomosisLawGate` (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel LegalKernel.Encoding LegalKernel.Authority LegalKernel.Agents LegalKernel.Governance LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret d : U256} {f W n : Nat}
  {P R : Nat → Nat} {v : Nat → Bytes} {gs : Nat → List Field} {xs : Bytes}

gather_loop 32 102 gather_amount
gather_loop 8 103 gather_window

/-- The loop over the bytes of the effect's kind, which keeps its count last. -/
theorem gather_kind {w : U256} (k : Nat) : ∀ i, i + k = 8 →
    (Enter prog ctx 104 ⟨w :: gather w i :: i.toU256 :: s, m⟩ Q ↔ Enter prog ctx 104 ⟨w :: gather w 8 :: Nat.toU256 8 :: s, m⟩ Q) := by
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = 8 := by omega
    exact Iff.rfl
  | succ k ih =>
    intro i hi
    rw [← ih (i + 1) (by omega), gather, code 104]
    generalize gather w i = g
    have hlt : ¬ i.toU256.ltCheck (Nat.toU256 8) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
      rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
    steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)]

/-- Past the call data there are only zeros. -/
theorem past_data {o : Nat} (h : ctx.calldata.length ≤ o) (k : Nat) : ctx.calldata.sliceD o k 0 = List.replicate k 0 := by
  rw [sliceD_eq_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_replicate, List.getD_eq_default _ _ (by omega)]

/-- A number of the effect, where the compiler reads it. -/
theorem effect_number {D o k n : Nat} {t : UInt8} (h : BytesIn ctx D.toU256 xs) (hD : D < 2 ^ 256) (ht : Tagged xs o t k n) (hk : k ≤ 32) :
    wordOf ctx (D + o) >>> 248 = t.toNat.toU256 ∧ gather (wordOf ctx (D + (o + 1))) k = n.toU256 := by
  obtain ⟨-, -, h1, h2, -⟩ := ht.seen h hk
  have hs := h.short
  have hh := h.high
  have hl := ht.2.length (by simp)
  rw [List.length_cons] at hl
  rw [toNat_word hD] at hh
  rw [Nat.toU256_add_toU256, toNat_word (by omega)] at h1 h2
  exact ⟨h1, h2⟩

/-- A read of what is not written, past the write. -/
theorem read_past {a b k : Nat} {zs : Bytes} (h : a + zs.length ≤ b) : ((m.write a zs).read b k).1 = (m.read b k).1 := by
  rw [Memory.read_eq_map, Memory.read_eq_map]
  exact List.map_congr_left fun i hi => Memory.byteAt_write_of_ge (by omega)

/-- Reading leaves it. -/
theorem read_extend {a n b k : Nat} : ((m.extend a n).read b k).1 = (m.read b k).1 := by
  rw [Memory.read_eq_map, Memory.read_eq_map]
  exact List.map_congr_left fun i hi => Memory.byteAt_extend ..

/-- No more than what there is. -/
theorem within {a b : Nat} (h : a ≤ b) (hb : b < 2 ^ 256) : a.toU256.gtCheck b.toU256 = 0 := (gt_zero (by omega) hb).2 (by omega)

set_option maxRecDepth 8000 in
/-- **The effect's kind is read.** -/
theorem kind_enter {D e turn : Nat} (h : BytesIn ctx D.toU256 xs) (hD : D < 2 ^ 32) (he : Tagged xs 18 0 8 e)
    (hQ : Enter prog ctx 104 ⟨wordOf ctx (D + 19) :: e.toU256 :: Nat.toU256 8 :: turn.toU256 :: (xs.length - 18).toU256 :: W.toU256 :: (D + 18).toU256 ::
      Nat.toU256 128 :: D.toU256 :: xs.length.toU256 :: ret :: s, m⟩ Q) :
    Enter prog ctx 62 ⟨Nat.toU256 128 :: W.toU256 :: D.toU256 :: xs.length.toU256 :: turn.toU256 :: ret :: s, m⟩ Q := by
  have at104 {q : St} : Ends prog ctx t_0b09_c62 q Q ↔ Enter prog ctx 104 q Q := (Enter.of (show prog[104]? = some t_0b09_c62 from rfl)).symm
  have hs := h.short
  have hh := h.high
  rw [toNat_word (by omega)] at hh
  have hl := he.2.length (by simp)
  rw [List.length_cons, natToBytesLE_length] at hl
  obtain ⟨w1, g1⟩ := effect_number h (by omega) he (by omega)
  have sub {a k : Nat} (ha : k < a) (h : a < 2 ^ 256) : a.toU256 + ~~~ Nat.toU256 k = (a - (k + 1)).toU256 := sub_lit ha h
  have c2 : (xs.length - 18).toU256.eqCheck 0 = 0 := by rw [yes_zero (by omega), yes_isnt (by omega)]; decide
  have z0 : Nat.toU256 (UInt8.toNat 0) = 0 := rfl
  steps_mem [code 62, ↓at104, sub, w1, within, c2, z0]
  refine (gather_kind 8 0 rfl).2 ?_
  rw [show gather (Bytes.toU256 (List.sliceD ctx.calldata (D + 19) 32 0)) 8 = e.toU256 from g1]
  exact hQ

set_option maxRecDepth 8000 in
/-- **A new agent**: paused if the one before was, and waiting as long for its next trade. -/
theorem newAgent_enter {D turn : Nat} (T : Table m f 128 P v) (h : BytesIn ctx D.toU256 xs) (hl : xs.length = 177) (hD : D < 2 ^ 32) (he : Tagged xs 18 0 8 4) :
    Enter prog ctx 62 ⟨Nat.toU256 128 :: W.toU256 :: D.toU256 :: xs.length.toU256 :: turn.toU256 :: ret :: s, m⟩ Q := by
  refine kind_enter h hD he ?_
  have hf : f < 2 ^ 40 := sorry
  have last : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have is4 : Nat.toU256 4 - Nat.toU256 4 = 0 := by decide +kernel
  have sub {a k : Nat} (ha : k < a) (h : a < 2 ^ 256) : a.toU256 + ~~~ Nat.toU256 k = (a - (k + 1)).toU256 := sub_lit ha h
  have sub' {a k : Nat} (ha : k < a) (h : a < 2 ^ 256) : ~~~ Nat.toU256 k + a.toU256 = (a - (k + 1)).toU256 := lit_sub' ha h
  have hs := h.short
  have hh := h.high
  rw [toNat_word (by omega)] at hh
  have past : List.sliceD ctx.calldata ctx.calldata.length 32 0 = List.replicate 32 0 := past_data (Nat.le_refl _) 32
  have hz : (List.replicate 32 (0 : UInt8)).length = 32 := rfl
  have hz' : (List.replicate 9 (0 : UInt8)).length = 9 := rfl
  have tz : (List.replicate 32 (0 : UInt8)).take 9 = List.replicate 9 0 := rfl
  have sA : List.sliceD ctx.calldata (D + 27) 9 0 = (xs.drop 27).take 9 := slice h (by omega) (by rw [toNat_word (by omega)])
  have sB : List.sliceD ctx.calldata (D + 36) 141 0 = (xs.drop 36).take 141 := slice h (by omega) (by rw [toNat_word (by omega)])
  have lA : ((xs.drop 27).take 9).length = 9 := by rw [List.length_take, List.length_drop]; omega
  have lB : ((xs.drop 36).take 141).length = 141 := by rw [List.length_take, List.length_drop]; omega
  rw [hl]
  generalize (xs.drop 27).take 9 = A at *
  generalize (xs.drop 36).take 141 = B at *
  steps_mem [code 104, last, low64, low64', is4, within, room_enter, T.free.ptr, sub, sub', past, sA, sB, tz, read_past, read_below, read_here, read_extend, Nat.reduceSub]
  skip
  done

end Knomosis.LawGate
