-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Agree
import Knomosis.StepVMRoot.ActFits

/-!
Knomosis.StepVMRoot.AgreeBudget: the budgets that the contract moves are those
that the specification moves, and both ask whether they fit (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

/-- What an action credits, as the contract says it. -/
theorem credit_to (a : Action) (u : ActorId) :
    budgetCreditTo a u = if u.toNat = (buyerOf a).toNat then budgetCreditTotal a else 0 := by
  unfold budgetCreditTo buyerOf budgetCreditTotal
  cases budgetCredit a with
  | none => exact (ite_self 0).symm
  | some p =>
    show (if p.1 = u then p.2 else 0) = if u.toNat = p.1.toNat then p.2 else 0
    simp only [UInt64.toNat_inj, eq_comm]

/-- What the terms pay. -/
theorem pay_to (t : Terms) (u : ActorId) : t.payTo u = if u.toNat = t.poster.toNat then t.pay else 0 := by
  unfold Terms.payTo
  simp only [UInt64.toNat_inj, eq_comm]

/-- **The budget that the specification derives is the contract's.** -/
theorem derive_moved (st : LedgerAction) (c t : Nat) (u : ActorId) :
    deriveBudget st c t u = movedBudget c t u.toNat (buyerOf st.action).toNat (budgetCreditTotal st.action) st.signer.toNat
      (st.terms.charge + budgetSold st.action) st.terms.poster.toNat st.terms.pay := by
  unfold deriveBudget movedBudget budgetChargeTo
  rw [credit_to, credit_to, pay_to]
  simp only [UInt64.toNat_inj, eq_comm (a := st.signer)]
  by_cases h : st.terms.charge + budgetSold st.action ≤
      c + if buyerOf st.action = st.signer then budgetCreditTotal st.action else 0
  · rw [ite_eq_left h, ite_eq_right (Nat.not_lt.2 h)]
  · rw [ite_eq_right h, ite_eq_left (Nat.not_le.1 h)]

/-- **Both ask the same of the two budgets that a step credits.** -/
theorem credits_fit {st : LedgerAction} {budgetOf : ActorId → Nat} {v1 v2 : Nat}
    (hb : ∀ u, budgetOf u < 2 ^ 64)
    (h1 : budgetCreditTotal st.action ≠ 0 → budgetCreditTotal st.action < 2 ^ 64 → st.terms.pay < 2 ^ 64 →
      v1 = budgetOf (buyerOf st.action))
    (h2 : HasRoom (budgetCreditTotal st.action) (buyerOf st.action).toNat v1 (buyerOf st.action).toNat
        (budgetCreditTotal st.action) st.terms.poster.toNat st.terms.pay → st.terms.pay ≠ 0 →
      budgetCreditTotal st.action < 2 ^ 64 → st.terms.pay < 2 ^ 64 → v2 = budgetOf st.terms.poster) :
    budgetCreditFits st budgetOf = true ↔
      HasRoom (budgetCreditTotal st.action) (buyerOf st.action).toNat v1 (buyerOf st.action).toNat
        (budgetCreditTotal st.action) st.terms.poster.toNat st.terms.pay ∧
      HasRoom st.terms.pay st.terms.poster.toNat v2 (buyerOf st.action).toNat
        (budgetCreditTotal st.action) st.terms.poster.toNat st.terms.pay := by
  have hbuy := hb (buyerOf st.action)
  have hpos := hb st.terms.poster
  have e : budgetCreditFits st budgetOf = true ↔
      (budgetCredit st.action = none ∨ budgetOf (buyerOf st.action) + budgetCreditTo st.action (buyerOf st.action) +
        st.terms.payTo (buyerOf st.action) < 2 ^ 64) ∧
      (st.terms.pay = 0 ∨ budgetOf st.terms.poster + budgetCreditTo st.action st.terms.poster +
        st.terms.payTo st.terms.poster < 2 ^ 64) := by
    unfold budgetCreditFits buyerOf
    cases budgetCredit st.action <;> simp
  have hn : budgetCredit st.action = none → budgetCreditTotal st.action = 0 := fun h => by
    unfold budgetCreditTotal; rw [h]; rfl
  have hsame : (buyerOf st.action).toNat = st.terms.poster.toNat → budgetOf (buyerOf st.action) = budgetOf st.terms.poster :=
    fun h => congrArg _ (UInt64.toNat_inj.1 h)
  rw [e, credit_to, credit_to, pay_to, pay_to]
  unfold HasRoom at h2 ⊢
  simp only [ite_true] at h2 ⊢
  generalize budgetCreditTotal st.action = V at *
  generalize st.terms.pay = P at *
  generalize (buyerOf st.action).toNat = b at *
  generalize st.terms.poster.toNat = p at *
  generalize budgetOf (buyerOf st.action) = B at *
  generalize budgetOf st.terms.poster = D at *
  by_cases hbp : b = p
  · obtain rfl := hsame hbp
    subst hbp
    simp only [ite_true] at h2 ⊢
    constructor
    · rintro ⟨h3, h4⟩
      have h3' : V = 0 ∨ B + V + P < 2 ^ 64 := h3.imp_left hn
      have k1 : V = 0 ∨ (V < 2 ^ 64 ∧ P < 2 ^ 64 ∧ v1 + V + P < 2 ^ 64) := by
        by_cases hV : V = 0
        · exact .inl hV
        · have := h1 hV (by omega) (by omega); omega
      refine ⟨k1, ?_⟩
      by_cases hP : P = 0
      · exact .inl hP
      · have := h2 k1 hP (by omega) (by omega); omega
    · rintro ⟨h3, h4⟩
      by_cases hP : P = 0
      · subst hP
        refine ⟨?_, .inl rfl⟩
        by_cases hV : V = 0
        · subst hV; exact .inr (by omega)
        · have := h1 hV (by omega) (by omega); exact .inr (by omega)
      · have := h2 h3 hP (by omega) (by omega)
        exact ⟨.inr (by omega), .inr (by omega)⟩
  · simp only [hbp, Ne.symm hbp, ite_false, Nat.add_zero] at h2 ⊢
    constructor
    · rintro ⟨h3, h4⟩
      have h3' : V = 0 ∨ B + V < 2 ^ 64 := h3.imp_left hn
      have k1 : V = 0 ∨ (V < 2 ^ 64 ∧ P < 2 ^ 64 ∧ v1 + V < 2 ^ 64) := by
        by_cases hV : V = 0
        · exact .inl hV
        · have := h1 hV (by omega) (by omega); omega
      refine ⟨k1, ?_⟩
      by_cases hP : P = 0
      · exact .inl hP
      · have := h2 k1 hP (by omega) (by omega); omega
    · rintro ⟨h3, h4⟩
      constructor
      · by_cases hV : V = 0
        · subst hV; exact .inr (by omega)
        · have := h1 hV (by omega) (by omega); exact .inr (by omega)
      · by_cases hP : P = 0
        · exact .inl hP
        · have := h2 h3 hP (by omega) (by omega); exact .inr (by omega)

end Knomosis.StepVMRoot
