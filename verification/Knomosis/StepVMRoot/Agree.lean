-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.ActBalances

/-!
Knomosis.StepVMRoot.Agree: the contract's balances are those of the
specification's plan (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

variable {read : BalanceReader}

/-- The three balances. -/
def third (t : Nat × Nat × Nat × Nat) (j : Nat) : Nat := if j = 0 then t.2.1 else if j = 1 then t.2.2.1 else t.2.2.2

/-- A plan has these entries, and no cell twice with different values. -/
def Planning (o : Option (List ((ResourceId × ActorId) × Nat))) (es : List ((ResourceId × ActorId) × Nat)) : Prop :=
  ∃ plan, o = some plan ∧ aliasConsistent plan = true ∧ ∀ e ∈ es, e ∈ plan

/-- Such an entry is what the plan says of its cell. -/
theorem Planning.at {o : Option (List ((ResourceId × ActorId) × Nat))} {es : List ((ResourceId × ActorId) × Nat)}
    (h : Planning o es) : ∃ plan, o = some plan ∧ ∀ e ∈ es, plannedBalanceAt plan e.1.1 e.1.2 = some e.2 := by
  obtain ⟨plan, h1, h2, h3⟩ := h
  exact ⟨plan, h1, fun e he => plannedBalanceAt?_of_mem plan e.1.1 e.1.2 e.2 (h3 e he) h2⟩

/-- A movement of money. -/
theorem transfer_plan {r : ResourceId} {a b : ActorId} {v x y : Nat} {same : Prop} [Decidable same] (hs : same ↔ a = b)
    (hx : read r a = some x) (hy : read r b = some y) (bx : x < 2 ^ 256) :
    Planning (deriveTransferBalances read r a b v) [((r, a), (moved same x y v).2.1), ((r, b), (moved same x y v).2.2)] := by
  have key : deriveTransferBalances read r a b v = some [((r, a), (moved same x y v).2.1), ((r, b), (moved same x y v).2.2)] := by
    unfold deriveTransferBalances moved
    rw [hx, hy]
    dsimp only
    have hm : Laws.maxAmount = 2 ^ 256 := by decide +kernel
    rw [hm]
    by_cases e : a = b
    · have hs' := hs.2 e
      subst e
      obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
      by_cases c : 0 < v ∧ v ≤ x
      · rw [ite_eq_left ⟨c.1, c.2, by rw [ite_eq_left rfl]; omega⟩, ite_eq_left rfl, ite_eq_left c, ite_eq_left hs']
      · rw [ite_eq_right fun h => c ⟨h.1, h.2.1⟩, ite_eq_right c]
    · have hs' := fun h => e (hs.1 h)
      by_cases c : 0 < v ∧ v ≤ x
      · by_cases c' : y + v < 2 ^ 256
        · rw [ite_eq_left ⟨c.1, c.2, by rwa [ite_eq_right e]⟩, ite_eq_right e, ite_eq_left c, ite_eq_right hs', ite_eq_left c']
        · rw [ite_eq_right fun h => c' (by have := h.2.2; rwa [ite_eq_right e] at this), ite_eq_left c, ite_eq_right hs', ite_eq_right c']
      · rw [ite_eq_right fun h => c ⟨h.1, h.2.1⟩, ite_eq_right c]
  exact ⟨_, key, deriveTransferBalances_alias_consistent read r a b v _ key, fun e he => he⟩

/-- A credit. -/
theorem credit_plan {r : ResourceId} {a : ActorId} {v x : Nat} (hx : read r a = some x) :
    Planning (deriveCreditBalance read r a v) [((r, a), (credited x v).2)] := by
  have key : deriveCreditBalance read r a v = some [((r, a), (credited x v).2)] := by
    unfold deriveCreditBalance credited
    rw [hx, show Laws.maxAmount = 2 ^ 256 by decide +kernel]
    dsimp only; split <;> simp_all
  exact ⟨_, key, deriveCreditBalance_alias_consistent read r a v _ key, fun e he => he⟩

/-- A debit. -/
theorem debit_plan {r : ResourceId} {a : ActorId} {v x : Nat} (hx : read r a = some x) :
    Planning (deriveBurnBalance read r a v) [((r, a), (debited x v).2)] := by
  have key : deriveBurnBalance read r a v = some [((r, a), (debited x v).2)] := by
    unfold deriveBurnBalance debited
    rw [hx]
    dsimp only; split <;> simp_all
  exact ⟨_, key, deriveBurnBalance_alias_consistent read r a v _ key, fun e he => he⟩

/-- A withdrawal's. -/
theorem withdraw_plan {r : ResourceId} {a : ActorId} {v x : Nat} (hx : read r a = some x) :
    Planning (deriveWithdrawBalance read r a v) [((r, a), (debited x v).2)] := by
  have key : deriveWithdrawBalance read r a v = some [((r, a), (debited x v).2)] := by
    unfold deriveWithdrawBalance debited
    rw [hx]
    dsimp only; split <;> simp_all
  exact ⟨_, key, deriveWithdrawBalance_alias_consistent read r a v _ key, fun e he => he⟩

/-- A deposit's. -/
theorem deposit_plan {r : ResourceId} {a : ActorId} {v x : Nat} (hx : read r a = some x) :
    Planning (deriveDepositBalance read r a v) [((r, a), (deposited x v).2)] := by
  have key : deriveDepositBalance read r a v = some [((r, a), (deposited x v).2)] := by
    unfold deriveDepositBalance deposited
    rw [hx, show Laws.maxAmount = 2 ^ 256 by decide +kernel]
    dsimp only; split <;> simp_all
  exact ⟨_, key, deriveDepositBalance_alias_consistent read r a v _ key, fun e he => he⟩

/-- A deposit with a fee, which is shared between the pool and the reserve. -/
theorem fee_plan {a : ActorId} {u p q x y z : Nat} (hx : read 0 a = some x) (hy : read 0 1 = some y) (hz : read 0 3 = some z) :
    Planning (deriveDepositWithFeeBalances read 0 a 1 u p q 3)
      [((0, a), (shared a.toNat x y z u p q).2.1), ((0, 1), (shared a.toNat x y z u p q).2.2.1),
        ((0, 3), (shared a.toNat x y z u p q).2.2.2)] := by
  have e1 : a.toNat = 1 ↔ a = 1 := ⟨fun h => UInt64.toNat_inj.1 h, fun h => h ▸ rfl⟩
  have e3 : a.toNat = 3 ↔ a = 3 := ⟨fun h => UInt64.toNat_inj.1 h, fun h => h ▸ rfl⟩
  have key : deriveDepositWithFeeBalances read 0 a 1 u p q 3 = some
      [((0, a), (shared a.toNat x y z u p q).2.1), ((0, 1), (shared a.toNat x y z u p q).2.2.1),
        ((0, 3), (shared a.toNat x y z u p q).2.2.2)] := by
    unfold deriveDepositWithFeeBalances shared deriveChainTriple
    rw [hx, hy, hz, show Laws.maxAmount = 2 ^ 256 by decide +kernel]
    simp only [e1, e3, show (1 : ActorId) ≠ 3 by decide, show (3 : ActorId) ≠ 1 by decide, ite_false]
    by_cases c1 : a = 1
    · subst c1
      obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
      simp only [show (1 : ActorId) ≠ 3 by decide, ite_false, ite_true]
      by_cases h : x + u < 2 ^ 256 ∧ q ≤ p ∧ x + u + (p - q) < 2 ^ 256 ∧ z + q < 2 ^ 256
      · have h' : x + u < 2 ^ 256 ∧ x + u + (p - q) < 2 ^ 256 ∧ q ≤ p ∧ z + q < 2 ^ 256 := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
        simp only [ite_eq_left h, ite_eq_left h', show (1 : ActorId) ≠ 3 by decide, show (3 : ActorId) ≠ 1 by decide, ite_false]
      · have h' : ¬ (x + u < 2 ^ 256 ∧ x + u + (p - q) < 2 ^ 256 ∧ q ≤ p ∧ z + q < 2 ^ 256) :=
          fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2⟩
        simp only [ite_eq_right h, ite_eq_right h']
    · by_cases c3 : a = 3
      · subst c3
        obtain rfl : x = z := Option.some.inj (hx.symm.trans hz)
        simp only [show (3 : ActorId) ≠ 1 by decide, ite_false, ite_true]
        by_cases h : x + u < 2 ^ 256 ∧ q ≤ p ∧ y + (p - q) < 2 ^ 256 ∧ x + u + q < 2 ^ 256
        · have h' : x + u < 2 ^ 256 ∧ y + (p - q) < 2 ^ 256 ∧ q ≤ p ∧ x + u + q < 2 ^ 256 := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
          simp only [ite_eq_left h, ite_eq_left h', show (1 : ActorId) ≠ 3 by decide, show (3 : ActorId) ≠ 1 by decide, ite_true, ite_false]
        · have h' : ¬ (x + u < 2 ^ 256 ∧ y + (p - q) < 2 ^ 256 ∧ q ≤ p ∧ x + u + q < 2 ^ 256) :=
            fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2⟩
          simp only [ite_eq_right h, ite_eq_right h']
      · simp only [c1, c3, ite_false]
        by_cases h : x + u < 2 ^ 256 ∧ q ≤ p ∧ y + (p - q) < 2 ^ 256 ∧ z + q < 2 ^ 256
        · have h' : x + u < 2 ^ 256 ∧ y + (p - q) < 2 ^ 256 ∧ q ≤ p ∧ z + q < 2 ^ 256 := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
          simp only [ite_eq_left h, ite_eq_left h', show (1 : ActorId) ≠ 3 by decide, show (3 : ActorId) ≠ 1 by decide, Ne.symm c1, Ne.symm c3, ite_false]
        · have h' : ¬ (x + u < 2 ^ 256 ∧ y + (p - q) < 2 ^ 256 ∧ q ≤ p ∧ z + q < 2 ^ 256) :=
            fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2⟩
          simp only [ite_eq_right h, ite_eq_right h']
  exact ⟨_, key, deriveDepositWithFeeBalances_alias_consistent read 0 a 1 u p q 3 _ key, fun e he => he⟩

/-- **The contract's balances are the plan's.** -/
theorem plan_of {a : Action} {signer : ActorId} {id : Nat} {x y z : Nat} (ha : FaultProofAdjudicable a = true)
    (b0 : x < 2 ^ 256)
    (h0 : ∀ r u, (tailCells a signer id)[0]? = some (.balance r u) → read r u = some x)
    (h1 : ∀ r u, (tailCells a signer id)[1]? = some (.balance r u) → read r u = some y)
    (h2 : ∀ r u, (tailCells a signer id)[2]? = some (.balance r u) → read r u = some z) :
    ∃ plan, plannedBalances read a signer = some plan ∧ ∀ j < 3, ∀ r u,
      (tailCells a signer id)[j]? = some (.balance r u) →
        plannedBalanceAt plan r u = some (third (newBalances a signer x y z) j) := by
  have two {r : ResourceId} {p q : ActorId} {v : Nat} {same : Prop} [Decidable same] (hs : same ↔ p = q)
      (e0 : (tailCells a signer id)[0]? = some (.balance r p)) (e1 : (tailCells a signer id)[1]? = some (.balance r q))
      (e2 : ∀ r u, (tailCells a signer id)[2]? ≠ some (.balance r u))
      (hp : plannedBalances read a signer = deriveTransferBalances read r p q v)
      (hn : ∃ z', newBalances a signer x y z = ((moved same x y v).1, (moved same x y v).2.1, (moved same x y v).2.2, z')) :
      ∃ plan, plannedBalances read a signer = some plan ∧ ∀ j < 3, ∀ r u,
        (tailCells a signer id)[j]? = some (.balance r u) →
          plannedBalanceAt plan r u = some (third (newBalances a signer x y z) j) := by
    obtain ⟨plan, h, hv⟩ := (transfer_plan (v := v) hs (h0 _ _ e0) (h1 _ _ e1) b0).at
    obtain ⟨z', hn⟩ := hn
    refine ⟨plan, hp.trans h, fun j hj r' u' e => ?_⟩
    rw [hn]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · cases e0.symm.trans e; exact hv _ (.head _)
    · cases e1.symm.trans e; exact hv _ (.tail _ (.head _))
    · exact absurd e (e2 _ _)
  have one {r : ResourceId} {p : ActorId} {t : Nat × Nat} {o : Option (List ((ResourceId × ActorId) × Nat))}
      (e0 : (tailCells a signer id)[0]? = some (.balance r p))
      (e1 : ∀ r u, (tailCells a signer id)[1]? ≠ some (.balance r u))
      (e2 : ∀ r u, (tailCells a signer id)[2]? ≠ some (.balance r u))
      (hp : plannedBalances read a signer = o) (ho : read r p = some x → Planning o [((r, p), t.2)])
      (hn : ∃ y', newBalances a signer x y z = (t.1, t.2, y')) :
      ∃ plan, plannedBalances read a signer = some plan ∧ ∀ j < 3, ∀ r u,
        (tailCells a signer id)[j]? = some (.balance r u) →
          plannedBalanceAt plan r u = some (third (newBalances a signer x y z) j) := by
    obtain ⟨plan, h, hv⟩ := (ho (h0 _ _ e0)).at
    obtain ⟨y', hn⟩ := hn
    refine ⟨plan, hp.trans h, fun j hj r' u' e => ?_⟩
    rw [hn]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · cases e0.symm.trans e; exact hv _ (.head _)
    · exact absurd e (e1 _ _)
    · exact absurd e (e2 _ _)
  have none (e0 : ∀ r u, (tailCells a signer id)[0]? ≠ some (.balance r u))
      (e1 : ∀ r u, (tailCells a signer id)[1]? ≠ some (.balance r u))
      (e2 : ∀ r u, (tailCells a signer id)[2]? ≠ some (.balance r u))
      (hp : plannedBalances read a signer = some []) :
      ∃ plan, plannedBalances read a signer = some plan ∧ ∀ j < 3, ∀ r u,
        (tailCells a signer id)[j]? = some (.balance r u) →
          plannedBalanceAt plan r u = some (third (newBalances a signer x y z) j) := by
    refine ⟨[], hp, fun j hj r' u' e => ?_⟩
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact absurd e (e0 _ _)
    · exact absurd e (e1 _ _)
    · exact absurd e (e2 _ _)
  cases a with
  | distributeOthers => exact nomatch ha
  | proportionalDilute => exact nomatch ha
  | transfer r p q v => exact two (same := p.toNat = q.toNat) UInt64.toNat_inj rfl rfl nofun rfl ⟨_, rfl⟩
  | mint r p v => exact one rfl nofun nofun rfl credit_plan ⟨_, rfl⟩
  | reward r p v => exact one rfl nofun nofun rfl credit_plan ⟨_, rfl⟩
  | burn r p v => exact one rfl nofun nofun rfl debit_plan ⟨_, rfl⟩
  | withdraw r p v => exact one rfl nofun nofun rfl withdraw_plan ⟨_, rfl⟩
  | deposit r p v => exact one rfl nofun nofun rfl deposit_plan ⟨_, rfl⟩
  | topUpActionBudget x u =>
    exact two (p := signer) (q := 1) (same := 1 = signer.toNat) ⟨fun h => UInt64.toNat_inj.1 (show signer.toNat = (1 : UInt64).toNat from h.symm), fun h => h ▸ rfl⟩ rfl rfl nofun rfl ⟨_, rfl⟩
  | sellBudget u =>
    exact two (p := 1) (q := signer) (same := 1 = signer.toNat) ⟨fun h => UInt64.toNat_inj.1 h, fun h => h ▸ rfl⟩ rfl rfl nofun rfl ⟨_, rfl⟩
  | depositWithFee p u o dep q =>
    obtain ⟨plan, h, hv⟩ := (fee_plan (u := u) (p := o) (q := q) (h0 _ _ rfl) (h1 _ _ rfl) (h2 _ _ rfl)).at
    refine ⟨plan, h, fun j hj r' u' e => ?_⟩
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · cases e; exact hv _ (.head _)
    · cases e; exact hv _ (.tail _ (.head _))
    · cases e; exact hv _ (.tail _ (.tail _ (.head _)))
  | swap a =>
    cases a with
    | order n r v o =>
      exact two (p := signer) (q := 3) (same := 3 = signer.toNat) ⟨fun h => UInt64.toNat_inj.1 (show signer.toNat = (3 : UInt64).toNat from h.symm), fun h => h ▸ rfl⟩ rfl rfl nofun rfl ⟨_, rfl⟩
    | settle n r p v =>
      exact two (p := 3) (q := p) (same := 3 = p.toNat) ⟨fun h => UInt64.toNat_inj.1 h, fun h => h ▸ rfl⟩ rfl rfl nofun rfl ⟨_, rfl⟩
  | room a =>
    cases a with
    | enact r n e =>
      cases e with
      | payout q p v => exact two UInt64.toNat_inj rfl rfl nofun rfl ⟨_, rfl⟩
      | _ => exact none nofun nofun nofun rfl
    | _ => exact none nofun nofun nofun rfl
  | _ => exact none nofun nofun nofun rfl

end Knomosis.StepVMRoot
