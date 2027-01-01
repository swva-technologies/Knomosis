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
def Fitting (a : Action) (dep wd : Nat) : Prop :=
  Action.fieldsBounded a ∧ registeredKeyFits a = true ∧ countersFit a dep wd = true

instance (a : Action) (dep wd : Nat) : Decidable (Fitting a dep wd) := by unfold Fitting; infer_instance

/-- What the step contract itself looks at of these conditions: it leaves the amounts of a deal's action to
the laws' contract. -/
def Checked (a : Action) (dep wd : Nat) : Prop := match a with | .deal _ => True | _ => Fitting a dep wd

instance (a : Action) (dep wd : Nat) : Decidable (Checked a dep wd) := by unfold Checked; split <;> infer_instance

/-- Together they look at all of them. -/
theorem fitting_iff {a : Action} {dep wd : Nat} (hw : InWords a) : Fitting a dep wd ↔ Checked a dep wd ∧ Holdable a := by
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
      Enter prog ctx 233 ⟨k.toU256 :: d :: len.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 1 :: s, m⟩)) :
    FitsAs ctx k d len o n W R := fun hf _ _ _ hQ =>
  h.2 (by have := hQ hR _ _ (Grown.refl hf) (by omega); rwa [yes, ite_eq_left hW] at this)

/-- It does exactly when `P`. -/
theorem fits_when {k len : Nat} {W P R : Prop} [Decidable W] [Decidable P] (hW : P ↔ W) (hR : ¬ R)
    (h : ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
      Enter prog ctx 233 ⟨k.toU256 :: d :: len.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨yes P :: s, m⟩)) :
    FitsAs ctx k d len o n W R := fun hf _ _ _ hQ =>
  h.2 (by rw [yes_congr hW]; exact hQ hR _ _ (Grown.refl hf) (by omega))

/-- **An action that takes the next number** of deposits or of withdrawals, and whose rest fits when `P`. -/
theorem fits_next {k K c len : Nat} {W P R : Prop} {xs : List UInt8} [Decidable W] [Decidable P]
    (hk : k = 13 ∧ K = 4 ∨ k = 14 ∧ K = 6 ∨ k = 19 ∧ K = 4) (hl : len = xs.length)
    (hcd : ctx.calldata.length < 2 ^ 32) (hn : n < 2 ^ 63)
    (hid : ∃ i < n, kindAt ctx o i = K.toU256 ∧ (∀ j < i, kindAt ctx o j ≠ K.toU256) ∧
      (decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = none → R) ∧
      ∀ v, decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = some v → v = c ∧ ¬ R)
    (hP : ∀ {Q : Res → Prop} {M : Memory} {ret : U256} {s : List U256},
      Enter prog ctx 61 ⟨Nat.toU256 0 :: Nat.toU256 0 :: k.toU256 :: d :: xs.length.toU256 :: ret :: s, M⟩ Q ↔
        Q (.returned ⟨yes P :: s, M⟩))
    (hW : c < 2 ^ 64 - 1 ∧ P ↔ W) : FitsAs ctx k d len o n W R := by
  intro Q m f ret s hf hf' hr hR hQ
  subst hl
  obtain ⟨i, hi, h6, hj, hnone, hsome⟩ := hid
  have at_i {j : Nat} (h6' : kindAt ctx o j = K.toU256) (hjj : ∀ l < j, kindAt ctx o l ≠ K.toU256) : j = i := by
    rcases Nat.lt_trichotomy j i with h | h | h
    · exact absurd h6' (hj j h)
    · exact h
    · exact absurd h6 (hjj i h)
  refine fits_numbered hk hn hf hcd (by omega) hP hr (fun h => absurd h6 (h i hi)) (fun j _ h6' hjj hd => ?_)
    (fun j _ h6' hjj m' p' v hg hp hv hd => ?_)
  all_goals obtain rfl := at_i h6' hjj
  · exact hR (hnone hd)
  · obtain ⟨rfl, hnr⟩ := hsome _ hd
    rw [yes_congr hW]; exact hQ hnr m' p' hg (by omega)

set_option maxRecDepth 2000 in
/-- **The contract finds whether it fits.** -/
theorem fits_of {a : Action} {dep wd : Nat} {R : Prop} (h : BytesIn ctx d (fieldsOf a)) (hl : (fieldsOf a).length < 2 ^ 32)
    (hw : InWords a) (hcd : ctx.calldata.length < 2 ^ 32) (hn : n < 2 ^ 63)
    (hid : ∀ K c, (kindOf a = 13 ∨ kindOf a = 19) ∧ K = 4 ∧ c = dep ∨ kindOf a = 14 ∧ K = 6 ∧ c = wd →
      ∃ i < n, kindAt ctx o i = Nat.toU256 K ∧ (∀ j < i, kindAt ctx o j ≠ Nat.toU256 K) ∧
      (decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = none → R) ∧
      ∀ v, decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = some v → v = c ∧ ¬ R)
    (hR0 : kindOf a ≠ 13 ∧ kindOf a ≠ 14 ∧ kindOf a ≠ 19 → ¬ R) :
    FitsAs ctx (kindOf a) d (fieldsOf a).length o n (Checked a dep wd) R := by
  cases a with
  | replaceKey x key =>
    refine fits_when (P := (fieldsOf (.replaceKey x key)).length = 41 ∨ (fieldsOf (.replaceKey x key)).length = 8) ?_ (hR0 (of_decide_eq_true rfl)) (fits_key hl)
    have e : (fieldsOf (.replaceKey x key)).length = 8 + key.size := by
      simp only [fieldsOf, actionFieldsForL1, ByteArray.data_append, Array.toList_append, List.length_append,
        show ∀ v, (uint64BE v).data.toList.length = 8 from fun _ => rfl, Array.length_toList]; rfl
    rw [e]
    simp only [Checked, Fitting, Action.fieldsBounded, registeredKeyFits, countersFit, decide_eq_true_eq, and_true,
      show compressedKeySize = 33 from rfl]
    have := x.toNat_lt
    constructor
    · intro h; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨-, h⟩; omega
  | declareLocalPolicy p =>
    refine fits_when (P := (fieldsOf (.declareLocalPolicy p)).length ≤ 1024) ?_ (hR0 (of_decide_eq_true rfl)) (fits_policy hl)
    simp only [Checked, Fitting, Action.fieldsBounded, LocalPolicy.fieldsBounded, registeredKeyFits, countersFit, and_true]
    exact ⟨fun h => ⟨hw.1, hw.2, h⟩, fun h => h.2.2⟩
  | deposit r x v i =>
    refine fits_next (.inl ⟨rfl, rfl⟩) rfl hcd hn (hid 4 dep (.inl ⟨.inl rfl, rfl, rfl⟩)) (rest_plain (.inl rfl)) ?_
    simp only [Checked, Fitting, registeredKeyFits, countersFit, decide_eq_true_eq, true_and, and_true]
    exact ⟨fun h => ⟨hw, by omega⟩, fun h => by have := h.2; omega⟩
  | depositWithFee x u p i q =>
    refine fits_next (.inr (.inr ⟨rfl, rfl⟩)) rfl hcd hn (hid 4 dep (.inl ⟨.inr rfl, rfl, rfl⟩))
      (rest_deposit h (by has) hw.1 (by has) hw.2.1) ?_
    simp only [Checked, Fitting, Action.fieldsBounded, registeredKeyFits, countersFit, decide_eq_true_eq, true_and]
    have := x.toNat_lt; have := hw.1; have := hw.2.1; have := hw.2.2.1; have := hw.2.2.2
    exact ⟨fun h => ⟨⟨by omega, h.2, by omega, by omega⟩, by omega⟩, fun h => ⟨by have := h.2; omega, h.1.2.1⟩⟩
  | withdraw r x v rcp fee =>
    refine fits_next (.inr (.inl ⟨rfl, rfl⟩)) rfl hcd hn (hid 6 wd (.inr ⟨rfl, rfl, rfl⟩)) (rest_plain (.inr rfl)) ?_
    simp only [Checked, Fitting, registeredKeyFits, countersFit, decide_eq_true_eq, true_and, and_true]
    exact ⟨fun h => ⟨hw, by omega⟩, fun h => by have := h.2; omega⟩
  | deal a =>
    cases a <;> exact fits_yes trivial (hR0 (of_decide_eq_true rfl)) (fits_plain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
  | swap a | room a | agent a =>
    cases a <;> exact fits_yes ⟨hw, rfl, rfl⟩ (hR0 (of_decide_eq_true rfl)) (fits_plain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
  | _ => exact fits_yes ⟨hw, rfl, rfl⟩ (hR0 (of_decide_eq_true rfl)) (fits_plain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl))

end Knomosis.StepVMRoot
