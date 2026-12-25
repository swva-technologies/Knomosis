-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Fits

/-!
Knomosis.StepVMRoot.Credits: `StepPlan._creditsFit`, from the deployed bytes:
whether a budget has room for what an action credits it (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256}
  {f b n : Nat} {o ret : U256} {recipient units signer charge poster pay : Nat}

/-- What a budget cell's value counts: nothing where it is no counter. -/
def counted (v : List UInt8) : Nat := (decodeNatCellValue ⟨v.toArray⟩).getD 0

/-- The first opened budget of account `a` holds `v`. -/
def BudgetIs (ctx : CallContext) (o : U256) (n a v : Nat) : Prop :=
  ∃ i, First ctx o n (Nat.toU256 13) a.toU256 0 i ∧ v = counted (valueAt ctx o i)

/-- Whether account `a`, which holds `v`, has room for a credit of `u`, with every credit the step
makes it. -/
def HasRoom (u a v recipient units poster pay : Nat) : Prop :=
  u = 0 ∨ (units < 2 ^ 64 ∧ pay < 2 ^ 64 ∧
    v + (if a = recipient then units else 0) + (if a = poster then pay else 0) < 2 ^ 64)

instance {u a v recipient units poster pay : Nat} :
    Decidable (HasRoom u a v recipient units poster pay) := by unfold HasRoom; infer_instance

/-- Zero. -/
theorem yes_zero {a : Nat} (ha : a < 2 ^ 256) : a.toU256.eqCheck 0 = yes (a = 0) :=
  yes_eq ha (show 0 < 2 ^ 256 by omega)

/-- More than eight bytes hold. -/
theorem yes_big {a : Nat} (ha : a < 2 ^ 256) :
    a.toU256.gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = yes (¬ a < 2 ^ 64) := by
  rw [mask64, yes_gt ha (by omega)]
  exact yes_congr (by omega)

/-- **`_creditsFit`** of account `a`. -/
theorem credit_fits {a u : Nat} (hf : Free m f) (hf' : f + 2 ^ 33 < 2 ^ 64)
    (hm : MovesAt m b recipient units signer charge poster pay) (hb : 128 ≤ b) (hbf : b + 192 ≤ f)
    (hn : n < 2 ^ 63) (hcd : ctx.calldata.length < 2 ^ 32) (ha : a < 2 ^ 64) (hu : u < 2 ^ 256)
    (b1 : recipient < 2 ^ 64) (b2 : units < 2 ^ 256) (b3 : poster < 2 ^ 64) (b4 : pay < 2 ^ 256)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (h0 : u ≠ 0 → (∀ i < n, ¬ Is ctx o (Nat.toU256 13) a.toU256 0 i) → ∀ z, Q (.reverted z))
    (h : ∀ m' f' v, Grown m m' f f' → f' ≤ f + 2 ^ 32 + 64 → (u ≠ 0 → units < 2 ^ 64 → pay < 2 ^ 64 → BudgetIs ctx o n a v) →
      Q (.returned ⟨yes (HasRoom u a v recipient units poster pay) :: s, m'⟩)) :
    Enter prog ctx 180 ⟨b.toU256 :: a.toU256 :: u.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q := by
  have hlow := hf.low
  have at_count {q : St} : Ends prog ctx t_3373_c71 q Q ↔ Enter prog ctx 71 q Q :=
    (Enter.of (show prog[71]? = some t_3373_c71 from rfl)).symm
  -- The budget is looked up and the credits are added.
  have core {M : Memory} (g : Grown m M f f) (hu0 : u ≠ 0) (hU : units < 2 ^ 64) (hP : pay < 2 ^ 64) :
      Enter prog ctx 191 ⟨o :: n.toU256 :: a.toU256 :: Nat.toU256 5869 :: Nat.toU256 13146 ::
        (b + 32).toU256 :: Nat.toU256 13188 :: b.toU256 :: a.toU256 :: Nat.toU256 13213 ::
          (Nat.toU256 1 <<< 64 - Nat.toU256 1) :: ret :: s, M⟩ (Then prog ctx t_16ed_c70 Q) := by
    -- What is left once the count is known.
    have last {M' : Memory} {f' v : Nat} (g' : Grown m M' f f') (hf' : f' ≤ f + 2 ^ 32 + 64)
        (hv : v < 2 ^ 64) (hB : BudgetIs ctx o n a v) :
        Enter prog ctx 71 ⟨(b + 32).toU256 :: v.toU256 :: Nat.toU256 13188 :: b.toU256 :: a.toU256 ::
          Nat.toU256 13213 :: (Nat.toU256 1 <<< 64 - Nat.toU256 1) :: ret :: s, M'⟩ Q := by
      have w {i : Nat} (hi : i + 32 ≤ 192) : M'.wordAt (b + i) = m.wordAt (b + i) :=
        g'.same.wordAt (by omega) (by omega)
      have w0 : M'.wordAt b = recipient.toU256 := (w (i := 0) (by omega)).trans hm.recipient
      have w1 := (w (i := 32) (by omega)).trans hm.units
      have w2 := (w (i := 128) (by omega)).trans hm.poster
      have w3 := (w (i := 160) (by omega)).trans hm.pay
      have e1 : (a.toU256 - recipient.toU256 = 0) = (a = recipient) := by
        rw [sub_eq_zero_iff]
        exact propext ⟨fun h => by rw [← toNat_word (n := a) (by omega), h, toNat_word (by omega)], fun h => h ▸ rfl⟩
      rw [Nat.add_comm b 160] at w3
      have fin (M : Memory) (hM : Grown m M f f') := h M f' v hM hf' fun _ _ _ => hB
      simp only [HasRoom, hu0, hU, hP, false_or, true_and] at fin
      steps_mem [code 71, code 206, w0, w1, w2, w3, low64' b1, low64 b3, e1, sum_enter, hm.recipient,
        yes_eq (show a < 2 ^ 256 by omega) (show poster < 2 ^ 256 by omega),
        yes_eq (show poster < 2 ^ 256 by omega) (show a < 2 ^ 256 by omega)]
      have e2 {p : Prop} [Decidable p] : (Nat.toU256 0).eqCheck (yes p) = yes (¬ p) := by
        rw [yes_eq (by omega) (by split <;> omega)]
        exact yes_congr (by split <;> simp [*])
      have e3 : poster = a ↔ a = poster := eq_comm
      have hx {k : Nat} (hk : k < 2 ^ 256) :
          (k.toU256.gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1)).eqCheck 0 = yes (k < 2 ^ 64) := by
        rw [yes_big hk, yes_not]; exact yes_congr not_not
      steps_mem [e2, yes_eq_zero, not_not, e3, hx]
      have y1 {M : Memory} (hM : Grown m M f f') {j k : Nat} : Grown m (M.extend j k) f f' :=
        hM.trans hf hM.free.extend
      by_cases c1 : a = recipient <;> by_cases c2 : a = poster
      · rw [ite_eq_left c1, ite_eq_left c2]
        rw [ite_eq_left c1, ite_eq_left c2] at fin
        exact fin _ (y1 (y1 (y1 (y1 g'))))
      · rw [ite_eq_left c1, ite_eq_right c2]
        rw [ite_eq_left c1, ite_eq_right c2] at fin
        exact fin _ (y1 (y1 (y1 g')))
      · rw [ite_eq_right c1, ite_eq_left c2]
        rw [ite_eq_right c1, ite_eq_left c2] at fin
        exact fin _ (y1 (y1 (y1 g')))
      · rw [ite_eq_right c1, ite_eq_right c2]
        rw [ite_eq_right c1, ite_eq_right c2] at fin
        exact fin _ (y1 (y1 g'))
    refine opened_enter hn (fun h z => ?_) (fun h z => ?_) fun i hi hd => ?_
    · steps [hr h z]
    · steps [h0 hu0 h z]
    obtain ⟨hl, hl'⟩ := hd.value_le hcd
    steps []
    refine copy_enter (p := f) g.free hcd (by omega) hl hl' (fun hc z => ?_) fun m1 f1 g1 hf1 hv => ?_
    · steps [hr (fun hf => hc (hf i hi.1).inside) z]
    steps []
    have hg := g.trans hf g1
    refine isCounter_enter hg.free hv (fun hc m2 g2 w hw => ?_) fun hc m2 g2 => ?_
    · steps [ite_eq_left (U256.eqCheck_eq_zero_iff.2 hw)]
      have hg2 := hg.trans hf g2
      refine decode_enter hg2.free (hv.grown g2) (fun h => absurd hc h)
        fun m3 v g3 hv3 hsome => ?_
      steps [↓at_count]
      exact last (hg2.trans hf g3) hf1 hv3 ⟨i, hi, (congrArg (Option.getD · 0) hsome).symm⟩
    · steps [↓at_count, yes_zero (show 0 < 2 ^ 256 by omega)]
      exact last (hg.trans hf g2) hf1 (by omega) ⟨i, hi, (congrArg (Option.getD · 0) (decodeNat_none hc)).symm⟩
  have hw1 := hm.units
  steps_mem [code 180, code 70, yes_zero hu, yes_not, yes_eq_zero, hm.units, hm.pay, yes_big b2, yes_big b4,
    low64 ha, low64' ha, not_not]
  by_cases c0 : u = 0
  · rw [ite_eq_right (not_not.2 c0)]
    have := h m f 0 ⟨hf, Nat.le_refl _, fun _ _ _ => rfl⟩ (by omega) fun h => absurd c0 h
    rwa [yes, ite_eq_left (show HasRoom .. from .inl c0)] at this
  rw [ite_eq_left c0]
  have no {M : Memory} (hM : Grown m M f f) (hh : ¬ (units < 2 ^ 64 ∧ pay < 2 ^ 64)) :
      Q (.returned ⟨Nat.toU256 0 :: s, M⟩) := by
    have := h M f 0 hM (by omega) fun _ h1 h2 => absurd ⟨h1, h2⟩ hh
    rwa [yes, ite_eq_right (show ¬ HasRoom .. from fun h => h.elim c0 fun h => hh ⟨h.1, h.2.1⟩)] at this
  have x1 := (hf.extend (a := b + 32) (n := 32))
  have x2 := x1.trans hf (x1.free.extend (a := b + 160) (n := 32))
  by_cases c1 : units < 2 ^ 64
  · rw [ite_eq_right (not_not.2 c1)]
    by_cases c2 : pay < 2 ^ 64
    · rw [ite_eq_left c2]; exact core x2 c0 c1 c2
    · rw [ite_eq_right c2]; exact no x2 fun h => c2 h.2
  · rw [ite_eq_left c1, ite_eq_right c1]; exact no x1 fun h => c1 h.1

end Knomosis.StepVMRoot
