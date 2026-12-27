-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Loop

/-!
Knomosis.StepVMRoot.Finish: what the deployed code checks after the walk
(MV.1b): the proof is exactly what the walk read, and the root before is the
one claimed.  Then it returns the root after.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot

variable {L : Layout} {ctx : Env} {Q : Res → Prop} {pf : U256} {W sib : Nat → U256}

/-- The first byte of a word of call data. -/
theorem firstByte (cd : Bytes) (a : Nat) :
    (Bytes.toU256 (cd.sliceD a 32 0) >>> 248).toNat = (cd.getD a 0).toNat := by
  have h0 : (cd.sliceD a 32 0).getD 0 0 = cd.getD a 0 := by rw [List.sliceD_succ]; rfl
  have h := U256.toNat_getD_toBytes (Bytes.toU256 (cd.sliceD a 32 0)) 0
  have hlen : (cd.sliceD a 32 0).length = 32 := by rw [sliceD_eq_map]; simp
  rw [Blanc.Lift.Bytes.toBytes_toU256 _ hlen, h0, ite_eq_left (by omega)] at h
  rw [h, U256.toNat_shiftRight, Nat.mul_zero, Nat.sub_zero]
  have := U256.toNat_lt (Bytes.toU256 (cd.sliceD a 32 0))
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- **The proof is what the walk read**, `g` gaps: the code's three checks. -/
def UsedUp (ctx : Env) {pf : U256} {W sib : Nat → U256} (R : Reads ctx pf W sib)
    (g : Nat) : Prop :=
  R.maskLen.toNat = (g + 7) / 8 ∧
    (g % 8 ≠ 0 → (ctx.calldata.getD (R.maskAt.toNat + (R.maskLen.toNat - 1)) 0).toNat >>> (g % 8) = 0) ∧
    R.sibsLen.toNat = taken W g

/-- The place of an array's first item. -/
abbrev firstFn : Nat := 134

/-- **An array's first item**, when there is one. -/
theorem first_enter {m : Memory} {a n : Nat} {ret : U256} {s : List U256} (ha : a < 2 ^ 64)
    (h0 : 0 < n) (h1 : n < 2 ^ 64) (hn : m.wordAt a = n.toU256) :
    Enter prog ctx firstFn ⟨a.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(a + 32).toU256 :: s, m.extend a 32⟩) := by
  have hne : ¬ Nat.toU256 n = 0 := fun h => by
    have := congrArg U256.toNat h
    rw [← word_zero, toNat_word (by omega), toNat_word (by omega)] at this
    omega
  steps [code firstFn, toNat_word (show a < 2 ^ 256 by omega), hn, U256.eqCheck_eq_zero_iff, ne_eq,
    hne, not_false_eq_true, ite_true, Nat.toU256_add_toU256, Nat.add_comm 32 a]

/-- The place of a byte of the call data. -/
abbrev byteFn : Nat := 172

/-- **A byte's place**, when the bytes have one there. -/
theorem byte_enter {m : Memory} {a i n : Nat} {ret : U256} {s : List U256} (hi : i < n)
    (hn : n < 2 ^ 256) : Enter prog ctx byteFn ⟨a.toU256 :: n.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(a + i).toU256 :: s, m⟩) := by
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 :=
    U256.ltCheck_ne_zero_of_toNat_lt (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  steps [code byteFn, U256.eqCheck_eq_zero_iff, ne_eq, hlt, not_false_eq_true, ite_true,
    Nat.toU256_add_toU256]

/-- The part after the gap mask's checks. -/
def Rest₂ (ctx : Env) (q : St) (Q : Res → Prop) : Prop := Ends prog ctx t_136e_c29 q Q

/-- That part, by its name. -/
theorem at_rest {q : St} : Ends prog ctx t_136e_c29 q Q ↔ Rest₂ ctx q Q := Iff.rfl

/-- **The siblings' check**, the claimed root's, and the result. -/
theorem rest_enter (R : Reads ctx pf W sib) (hunfit : R.Unfit Q)
    {m₀ m : Memory} {g top : Nat} {r : U256 × U256}
    {ap x : U256} {s : List U256} (hn : m₀.wordAt L.pend = L.n.toU256)
    (hx4 : Bytes.toU256 (ctx.calldata.sliceD 4 32 0) = x)
    (hpos : 0 < L.n) (htop : top < 2 ^ 64) (hg : g < 2 ^ 64)
    (hS : State L W m₀ m g top [(256, r)])
    (hbad : ¬ (R.sibsLen.toNat = taken W g ∧ r.1 = x) → ∀ out, Q (.reverted out))
    (hgood : R.Fits → R.sibsLen.toNat = taken W g → r.1 = x →
      Q (.finished (r.2.toBytes ++ ap.toBytes))) :
    Rest₂ ctx ⟨L.cur.toU256 :: ap :: L.pend.toU256 :: s, m⟩ Q := by
  have := L.pend_ge; have := L.apart; have := L.cur_le; have := L.pend_le; have := L.cur_ge
  have := L.small; have ht := taken_le (W := W) g
  obtain ⟨⟨q, q1, q2, q3, q4⟩, -, -⟩ := hS.pending
  rw [List.length_nil, Nat.mul_zero, Nat.add_zero] at q3
  have hlen := hS.length_eq hn
  unfold Rest₂
  by_cases hfit : R.Fits
  case neg =>
    steps [R.place, R.sibsPlace]
    exact R.unfit hfit fun out => hunfit hfit out
  steps [R.place, R.sibsPlace, R.sibs hfit, toNat_word (show L.cur + 32 < 2 ^ 256 by omega), hS.sibling,
    Nat.toU256_add_toU256]
  have hsib : R.sibsLen - Nat.toU256 (taken W g) = 0 ↔ R.sibsLen.toNat = taken W g := by
    rw [show R.sibsLen = R.sibsLen.toNat.toU256 from eq_word rfl,
      word_sub_eq_zero (U256.toNat_lt _) (by omega), ← eq_word rfl]
  by_cases h1 : R.sibsLen.toNat = taken W g
  · rw [ite_eq_left (hsib.2 h1)]
    have ft {M : Memory} {ret : U256} {s' : List U256} {Q' : Res → Prop}
        (hM : M.wordAt L.pend = L.n.toU256) := first_enter (ctx := ctx) (ret := ret) (s := s')
          (Q := Q') (show L.pend < 2 ^ 64 by omega) hpos (show L.n < 2 ^ 64 by omega) hM
    have hx : r.1 - x = 0 ↔ r.1 = x := sub_eq_zero_iff
    steps [wordAt_extend, hlen, ft, toNat_word (show L.pend + 32 < 2 ^ 256 by omega), q3,
      Nat.toU256_add_toU256, toNat_word (show q + 32 < 2 ^ 256 by omega),
      toNat_word (show q + 64 < 2 ^ 256 by omega), q4.2.1, q4.2.2, hx4]
    by_cases h2 : r.1 = x
    · rw [ite_eq_left (hx.2 h2), hS.top_eq, Nat.toU256_add_toU256, toNat_word (by omega),
        toNat_word (by omega), show (64 : Nat) = 32 + 32 from rfl, Memory.read_append,
        Memory.read_wordAt_bytes, Memory.read_wordAt_bytes, Memory.wordAt_write_self,
        Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
        Memory.wordAt_write_self]
      exact hgood hfit h1 h2
    · rw [ite_eq_right (fun h => h2 (hx.1 h))]
      exact hbad (fun h => h2 h.2) _
  · rw [ite_eq_right (fun h => h1 (hsib.1 h))]
    exact hbad (fun h => h1 h.1) _

/-- **After the walk**: a proof that is not used up reverts, and so does a root before that is not
the claimed one; otherwise the root after is returned. -/
theorem finish_enter (R : Reads ctx pf W sib) (hunfit : R.Unfit Q)
    {m₀ m : Memory} {g top i : Nat} {r : U256 × U256}
    {c n ap x : U256} {s : List U256} {z : U256} (hn : m₀.wordAt L.pend = L.n.toU256)
    (hx4 : Bytes.toU256 (ctx.calldata.sliceD 4 32 0) = x)
    (hpos : 0 < L.n) (htop : top < 2 ^ 64) (hg : g < 2 ^ 64)
    (hS : State L W m₀ m g top [(256, r)])
    (hbad : ¬ (UsedUp ctx R g ∧ r.1 = x) → ∀ out, Q (.reverted out))
    (hgood : R.Fits → UsedUp ctx R g → r.1 = x → Q (.finished (r.2.toBytes ++ ap.toBytes))) :
    Finish ctx ⟨(1 : Nat).toU256 :: n :: c :: i.toU256 :: L.cur.toU256 :: ap ::
      L.pend.toU256 :: z :: s, m⟩ Q := by
  have := L.pend_ge; have := L.apart; have := L.cur_le; have := L.pend_le; have := L.cur_ge
  have := L.small; have ht := taken_le (W := W) g
  unfold Finish
  steps [toNat_word (show L.cur < 2 ^ 256 by omega), hS.gap, Nat.toU256_add_toU256, Nat.add_comm 7 g,
    R.place', R.mask, ↓at_rest]
  rw [word_shr (by omega), show (g + 7) >>> 3 = (g + 7) / 8 from Nat.shiftRight_eq_div_pow ..,
    show Nat.toU256 7 = Nat.toU256 (2 ^ 3 - 1) from rfl, word_and_mask (by omega) (by omega),
    show 2 ^ 3 = 8 from rfl]
  have hmask : R.maskLen - Nat.toU256 ((g + 7) / 8) = 0 ↔ R.maskLen.toNat = (g + 7) / 8 := by
    rw [show R.maskLen = R.maskLen.toNat.toU256 from eq_word rfl,
      word_sub_eq_zero (U256.toNat_lt _) (by omega), ← eq_word rfl]
  by_cases h1 : R.maskLen.toNat = (g + 7) / 8
  · rw [ite_eq_left (hmask.2 h1)]
    have hS2 := (hS.extend (a := L.cur) (n := 32)).extend (a := L.cur) (n := 32)
    by_cases h0 : g % 8 = 0
    · rw [h0, ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
      exact rest_enter R hunfit hn hx4 hpos htop hg hS2 (fun h => hbad fun h' => h ⟨h'.1.2.2, h'.2⟩)
        fun hf h => hgood hf ⟨h1, fun h' => absurd h0 h', h⟩
    · have hne : ¬ Nat.toU256 (g % 8) = 0 := fun h => by
        have := congrArg U256.toNat h
        rw [← word_zero, toNat_word (by omega), toNat_word (by omega)] at this
        omega
      obtain ⟨k, hk⟩ : ∃ k, (g + 7) / 8 = k + 1 := ⟨(g + 7) / 8 - 1, by omega⟩
      have hb := firstByte ctx.calldata (R.maskAt.toNat + k)
      have hat : R.maskAt = R.maskAt.toNat.toU256 := eq_word rfl
      have hmo := R.maskAt_lt (fun h => by
        rw [h] at h1; exact absurd (hk ▸ h1) (by rw [← word_zero, toNat_word (by omega)]; omega))
      have hlt := (ctx.calldata.getD (R.maskAt.toNat + k) 0).toNat_lt
      generalize ha : R.maskAt.toNat = a at hat hmo hb hlt
      rw [show R.maskLen = (k + 1).toU256 from eq_word (by rw [h1, hk]), hk, hat]
      steps [U256.eqCheck_eq_zero_iff, ne_eq, hne, not_true_eq_false, not_false_eq_true, ite_true,
        ite_false, word_pred, byte_enter (show k < k + 1 by omega) (show k + 1 < 2 ^ 256 by omega),
        toNat_word (show a + k < 2 ^ 256 by omega), code 29, ↓at_rest,
        toNat_word (show g % 8 < 2 ^ 256 by omega)]
      have hbyte : ((Bytes.toU256 (ctx.calldata.sliceD (a + k) 32 0) >>> 248 >>>
          (g % 8)).and (Nat.toU256 255) = 0) ↔
          (ctx.calldata.getD (a + k) 0).toNat >>> (g % 8) = 0 := by
        have hle : (ctx.calldata.getD (a + k) 0).toNat >>> (g % 8) < 256 :=
          Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) hlt
        have hv : ((Bytes.toU256 (ctx.calldata.sliceD (a + k) 32 0) >>> 248 >>>
            (g % 8)).and (Nat.toU256 255)).toNat =
            (ctx.calldata.getD (a + k) 0).toNat >>> (g % 8) := by
          rw [U256.toNat_and, U256.toNat_shiftRight, hb, toNat_word (by omega),
            show 255 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hle]
        rw [← hv, ← word_zero]
        exact ⟨fun h => by rw [h, toNat_word (by omega)], fun h => eq_word h⟩
      have hused : UsedUp ctx R g ↔
          (ctx.calldata.getD (a + k) 0).toNat >>> (g % 8) = 0 ∧
            R.sibsLen.toNat = taken W g := by
        rw [UsedUp, h1, hk, ha, show k + 1 - 1 = k from rfl]
        exact ⟨fun h => ⟨h.2.1 h0, h.2.2⟩, fun h => ⟨rfl, fun _ => h.1, h.2⟩⟩
      by_cases h2 : (ctx.calldata.getD (a + k) 0).toNat >>> (g % 8) = 0
      · rw [ite_eq_left (not_not.2 (hbyte.2 h2))]
        exact rest_enter R hunfit hn hx4 hpos htop hg hS2
          (fun h => hbad fun h' => h ⟨(hused.1 h'.1).2, h'.2⟩)
          fun hf h => hgood hf (hused.2 ⟨h2, h⟩)
      · rw [ite_eq_right (fun h => h2 (hbyte.1 (not_not.1 h)))]
        exact hbad (fun h => h2 (hused.1 h.1).1) _
  · rw [ite_eq_right (fun h => h1 (hmask.1 h))]
    exact hbad (fun h => h1 h.1.1) _

end Knomosis.StepVMRoot
