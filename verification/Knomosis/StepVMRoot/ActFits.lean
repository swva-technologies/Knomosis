-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Acts

/-!
Knomosis.StepVMRoot.ActFits: whether what an action writes fits its cells, for
every kind of action (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

variable {ctx : Env} {d o : U256} {n : Nat}

/-! ### Every kind -/

/-- **What an action writes fits its cells**: the first three conditions of the width gate. -/
def Fitting (a : Action) (id : Nat) : Prop :=
  Action.fieldsBounded a ∧ registeredKeyFits a = true ∧ withdrawalIdFits a id = true

instance (a : Action) (id : Nat) : Decidable (Fitting a id) := by unfold Fitting; infer_instance

/-- What the step contract itself looks at of these conditions: it leaves the amounts of a deal's action to
the laws' contract. -/
def Checked (a : Action) (id : Nat) : Prop := match a with | .deal _ => True | _ => Fitting a id

instance (a : Action) (id : Nat) : Decidable (Checked a id) := by unfold Checked; split <;> infer_instance

/-- Together they look at all of them. -/
theorem fitting_iff {a : Action} {id : Nat} (hw : InWords a) : Fitting a id ↔ Checked a id ∧ Holdable a := by
  cases a with
  | deal a =>
    cases a with
    | openPool p x y => exact ⟨fun h => ⟨trivial, h.1⟩, fun h => ⟨h.2, rfl, rfl⟩⟩
    | openDeal n t => exact ⟨fun h => ⟨trivial, h.1.2⟩, fun h => ⟨⟨hw.1, h.2⟩, rfl, rfl⟩⟩
    | _ => exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨hw, rfl, rfl⟩⟩
  | _ => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

/-- It does. -/
theorem fits_yes {k len : Nat} {W R : Prop} [Decidable W] (hW : W) (hR : ¬ R)
    (h : ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
      Enter prog ctx 264 ⟨k.toU256 :: d :: len.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 1 :: s, m⟩)) :
    FitsAs ctx k d len o n W R := fun hf _ _ _ hQ =>
  h.2 (by have := hQ hR _ _ (Grown.refl hf) (by omega); rwa [yes, ite_eq_left hW] at this)

/-- It does exactly when `P`. -/
theorem fits_when {k len : Nat} {W P R : Prop} [Decidable W] [Decidable P] (hW : P ↔ W) (hR : ¬ R)
    (h : ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
      Enter prog ctx 264 ⟨k.toU256 :: d :: len.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨yes P :: s, m⟩)) :
    FitsAs ctx k d len o n W R := fun hf _ _ _ hQ =>
  h.2 (by rw [yes_congr hW]; exact hQ hR _ _ (Grown.refl hf) (by omega))

set_option maxRecDepth 2000 in
/-- **The contract finds whether it fits.** -/
theorem fits_of {a : Action} {id : Nat} {R : Prop} (h : BytesIn ctx d (fieldsOf a)) (hl : (fieldsOf a).length < 2 ^ 32)
    (ha : FaultProofAdjudicable a = true) (hw : InWords a) (hcd : ctx.calldata.length < 2 ^ 32) (hn : n < 2 ^ 63)
    (hid : kindOf a = 14 → ∃ i < n, kindAt ctx o i = Nat.toU256 6 ∧ (∀ j < i, kindAt ctx o j ≠ Nat.toU256 6) ∧
      (decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = none → R) ∧
      ∀ v, decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = some v → v = id ∧ ¬ R)
    (hR0 : kindOf a ≠ 14 → ¬ R) :
    FitsAs ctx (kindOf a) d (fieldsOf a).length o n (Checked a id) R := by
  cases a with
  | distributeOthers => exact nomatch ha
  | proportionalDilute => exact nomatch ha
  | replaceKey x key =>
    refine fits_when (P := (fieldsOf (.replaceKey x key)).length = 41 ∨ (fieldsOf (.replaceKey x key)).length = 8) ?_ (hR0 (of_decide_eq_true rfl)) (fits_key hl)
    have e : (fieldsOf (.replaceKey x key)).length = 8 + key.size := by
      simp only [fieldsOf, actionFieldsForL1, ByteArray.data_append, Array.toList_append, List.length_append,
        show ∀ v, (uint64BE v).data.toList.length = 8 from fun _ => rfl, Array.length_toList]; rfl
    rw [e]
    simp only [Checked, Fitting, Action.fieldsBounded, registeredKeyFits, withdrawalIdFits, decide_eq_true_eq, and_true,
      show compressedKeySize = 33 from rfl]
    have := x.toNat_lt
    constructor
    · intro h; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨-, h⟩; omega
  | declareLocalPolicy p =>
    refine fits_when (P := (fieldsOf (.declareLocalPolicy p)).length ≤ 1024) ?_ (hR0 (of_decide_eq_true rfl)) (fits_policy hl)
    simp only [Checked, Fitting, Action.fieldsBounded, LocalPolicy.fieldsBounded, registeredKeyFits, withdrawalIdFits, and_true]
    exact ⟨fun h => ⟨hw.1, hw.2, h⟩, fun h => h.2.2⟩
  | depositWithFee x u p dep q =>
    refine fits_when (P := u + p < 2 ^ 256) ?_ (hR0 (of_decide_eq_true rfl)) (fits_deposit h (by has) hw.1 (by has) hw.2.1)
    simp only [Checked, Fitting, Action.fieldsBounded, registeredKeyFits, withdrawalIdFits, and_true]
    have := x.toNat_lt; have := hw.1; have := hw.2.1; have := hw.2.2.1; have := hw.2.2.2
    exact ⟨fun h => ⟨by omega, by omega, by omega, by omega⟩, fun h => by have := h.2.1; omega⟩
  | withdraw r x v rcp fee =>
    intro Q m f ret s hf hf' hr hR hQ
    obtain ⟨i, hi, h6, hj, hnone, hsome⟩ := hid rfl
    refine fits_withdraw hn hf hcd (by omega) hr (fun h => absurd h6 (h i hi)) (fun j hj' h6' hjj hd => ?_)
      (fun j hj' h6' hjj m' p' v' hg hp hv hd => ?_)
    all_goals
      have hij : j = i := by
        rcases Nat.lt_trichotomy j i with h | h | h
        · exact absurd h6' (hj j h)
        · exact h
        · exact absurd h6 (hjj i h)
      subst hij
    · exact hR (hnone hd)
    · obtain ⟨e, hnr⟩ := hsome _ hd; subst e
      have := hQ hnr m' p' hg (by omega)
      rwa [yes_congr (show Checked (.withdraw r x v rcp fee) v' ↔ v' < 2 ^ 64 - 1 from ?_)] at this
      simp only [Checked, Fitting, registeredKeyFits, withdrawalIdFits, decide_eq_true_eq, true_and]
      exact ⟨fun h => by have := h.2; omega, fun h => ⟨hw, by omega⟩⟩
  | deal a =>
    cases a <;> exact fits_yes trivial (hR0 (of_decide_eq_true rfl)) (fits_plain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl))
  | swap a | room a =>
    cases a <;> exact fits_yes ⟨hw, rfl, rfl⟩ (hR0 (of_decide_eq_true rfl)) (fits_plain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl))
  | _ => exact fits_yes ⟨hw, rfl, rfl⟩ (hR0 (of_decide_eq_true rfl)) (fits_plain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl))

end Knomosis.StepVMRoot
