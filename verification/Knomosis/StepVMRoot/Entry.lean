-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Front

/-!
Knomosis.StepVMRoot.Entry: from the first byte to the answer (MV.1d).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm LegalKernel LegalKernel.Authority LegalKernel.FaultProof Lift.KnomosisStepVMRoot

variable {ctx : CallContext} {Q : Res → Prop}

/-- **The frame of the call data**, as Solidity's decoder asks for it: five words, with the three offsets among
them inside the call data and room there for the action, the cells and the head of the proof. -/
structure Framed (ctx : CallContext) : Prop where
  /-- No ether comes with the call. -/
  value : ctx.value = 0
  /-- Five words. -/
  head : 164 ≤ ctx.calldata.length
  /-- Where the action is. -/
  action : (wordOf ctx 36).toNat < 2 ^ 64 ∧ (wordOf ctx 36).toNat + 260 ≤ ctx.calldata.length
  /-- Where the cells are. -/
  cells : (wordOf ctx 100).toNat < 2 ^ 64 ∧ (wordOf ctx 100).toNat + 35 < ctx.calldata.length
  /-- How many there are. -/
  count : (wordOf ctx (Nat.toU256 4 + wordOf ctx 100).toNat).toNat < 2 ^ 64 ∧
    (wordOf ctx 100).toNat + 32 * (wordOf ctx (Nat.toU256 4 + wordOf ctx 100).toNat).toNat + 36 ≤ ctx.calldata.length
  /-- Where the proof is. -/
  proof : (wordOf ctx 132).toNat < 2 ^ 64 ∧ (wordOf ctx 132).toNat + 100 ≤ ctx.calldata.length

/-- A signed comparison with the space after an offset. -/
theorem room_check {w : U256} {l o c : Nat} (hl : l < 2 ^ 63) (ho : o < 2 ^ 64) (hc : c < 2 ^ 63)
    (h : w.toNat = (2 ^ 257 + l - o - 4) % 2 ^ 256) : w.sltCheck c.toU256 = 0 ↔ o + 4 + c ≤ l := by
  have hc' : (Nat.toU256 c).toInt = c := by rw [toInt_small (by rw [toNat_word (by omega)]; omega), toNat_word (by omega)]
  rw [U256.sltCheck_eq_zero_iff, hc', U256.toInt]
  split <;> omega

/-- One check: it stands for `p`, and the call reverts without it. -/
theorem check {c p t e : Prop} [Decidable c] (h : c ↔ p) (no : ¬ p → e) (yes : p → t) : if c then t else e := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact yes (h.1 hc)
  · rw [ite_eq_right hc]; exact no fun hp => hc (h.2 hp)

/-- The entry point's own checks. -/
theorem frame_enter {a : U256} {m : Memory} (hl : ctx.calldata.length < 2 ^ 32) (h : ¬ Framed ctx → ∀ z, Q (.reverted z))
    (hok : Framed ctx → Ends prog ctx t_0daf_c253 ⟨wordOf ctx 4 :: wordOf ctx 100 :: wordOf ctx 36 :: a :: [], m⟩ Q) :
    Ends prog ctx t_0d18_c253 ⟨[a], m⟩ Q := by
  have n3 : (~~~ Nat.toU256 3).toNat = 2 ^ 256 - 4 := by decide
  have hw (o : U256) : (Nat.toU256 ctx.calldata.length - o + ~~~ Nat.toU256 3).toNat =
      (2 ^ 257 + ctx.calldata.length - o.toNat - 4) % 2 ^ 256 := by
    have := o.toNat_lt
    rw [U256.toNat_add, U256.toNat_sub, n3, toNat_word (by omega), Nat.lowBits_eq, Nat.lowBits_eq]; omega
  steps []
  refine check Iff.rfl (fun hc => h (fun F => hc F.value) _) fun hv => ?_
  refine check (room_check (l := ctx.calldata.length) (o := 0) (by omega) (by omega) (by omega)
    (by rw [U256.toNat_add, n3, toNat_word (by omega), Nat.lowBits_eq]; omega))
    (fun hc => h (fun F => hc (by have := F.head; omega)) _) fun h1 => ?_
  refine check (gt_mask64 _) (fun hc => h (fun F => hc F.action.1) _) fun (h2 : (wordOf ctx 36).toNat < 2 ^ 64) => ?_
  refine check (room_check (l := ctx.calldata.length) (by omega) h2 (by omega) (hw _))
    (fun hc => h (fun F => hc (by have := F.action.2; omega)) _) fun h3 => ?_
  refine check (gt_mask64 _) (fun hc => h (fun F => hc F.cells.1) _) fun (h4 : (wordOf ctx 100).toNat < 2 ^ 64) => ?_
  have t4 : (wordOf ctx 100 + Nat.toU256 35).toNat = (wordOf ctx 100).toNat + 35 := by
    rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  have e5 : ((wordOf ctx 100 + Nat.toU256 35).sltCheck (Nat.toU256 ctx.calldata.length)).eqCheck 0 = 0 ↔
      (wordOf ctx 100).toNat + 35 < ctx.calldata.length := by
    rw [U256.eqCheck_eq_zero_iff, ne_eq, U256.sltCheck_eq_zero_iff, toInt_small (by omega),
      toInt_small (by rw [toNat_word (by omega)]; omega), t4, toNat_word (by omega)]
    omega
  refine check e5 (fun hc => h (fun F => hc F.cells.2) _) fun h5 => ?_
  refine check (gt_mask64 _) (fun hc => h (fun F => hc F.count.1) _) fun (h6 : (wordOf ctx (Nat.toU256 4 + wordOf ctx 100).toNat).toNat < 2 ^ 64) => ?_
  have e7 : (wordOf ctx 100 + wordOf ctx (Nat.toU256 4 + wordOf ctx 100).toNat <<< 5 + Nat.toU256 36).gtCheck
      (Nat.toU256 ctx.calldata.length) = 0 ↔
      (wordOf ctx 100).toNat + 32 * (wordOf ctx (Nat.toU256 4 + wordOf ctx 100).toNat).toNat + 36 ≤ ctx.calldata.length := by
    rw [U256.gtCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, U256.toNat_add, U256.toNat_add, U256.toNat_shiftLeft,
      toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq, Nat.lowBits_eq, Nat.shiftLeft_eq]
    generalize wordOf ctx (Nat.toU256 4 + wordOf ctx 100).toNat = n at *
    omega
  refine check e7 (fun hc => h (fun F => hc F.count.2) _) fun h7 => ?_
  refine check (gt_mask64 _) (fun hc => h (fun F => hc F.proof.1) _) fun (h8 : (wordOf ctx 132).toNat < 2 ^ 64) => ?_
  refine check (room_check (l := ctx.calldata.length) (by omega) h8 (by omega) (by rw [U256.add_comm]; exact hw _))
    (fun hc => h (fun F => hc (by have := F.proof.2; omega)) _) fun h9 => ?_
  have := hok ⟨hv, by omega, ⟨h2, by omega⟩, ⟨h4, h5⟩, ⟨h6, h7⟩, h8, by omega⟩
  revert this
  steps []
  exact id

/-- **From the first byte** to the entry point of a step. -/
theorem select_enter (hl : ctx.calldata.length < 2 ^ 32) (h4 : 4 ≤ ctx.calldata.length)
    (hsel : wordOf ctx 0 >>> 224 = Nat.toU256 0x3c651d8e)
    (h : Ends prog ctx t_0d18_c253 ⟨[Nat.toU256 0x3c651d8e], Memory.empty.write 64 (Nat.toU256 128).toBytes⟩ Q) :
    Enter prog ctx 0 ⟨[], .empty⟩ Q := by
  have e : ((Nat.toU256 ctx.calldata.length).ltCheck (Nat.toU256 4)).eqCheck 0 ≠ 0 := by
    rw [ne_eq, U256.eqCheck_eq_zero_iff, not_not, U256.ltCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, toNat_word (by omega),
      toNat_word (by omega)]
    omega
  steps_lit [lit_sub, code 0, hsel, ite_eq_right e]
  rw [ite_eq_right (by decide)]
  exact (Enter.of (show prog[253]? = some t_0d18_c253 from rfl)).2 h

end Knomosis.StepVMRoot
