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
        simp only [ite_eq_left h, ite_eq_left h', show (3 : ActorId) ≠ 1 by decide, ite_false]
      · have h' : ¬ (x + u < 2 ^ 256 ∧ x + u + (p - q) < 2 ^ 256 ∧ q ≤ p ∧ z + q < 2 ^ 256) :=
          fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2⟩
        simp only [ite_eq_right h, ite_eq_right h']
    · by_cases c3 : a = 3
      · subst c3
        obtain rfl : x = z := Option.some.inj (hx.symm.trans hz)
        simp only [show (3 : ActorId) ≠ 1 by decide, ite_false, ite_true]
        by_cases h : x + u < 2 ^ 256 ∧ q ≤ p ∧ y + (p - q) < 2 ^ 256 ∧ x + u + q < 2 ^ 256
        · have h' : x + u < 2 ^ 256 ∧ y + (p - q) < 2 ^ 256 ∧ q ≤ p ∧ x + u + q < 2 ^ 256 := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
          simp only [ite_eq_left h, ite_eq_left h']
        · have h' : ¬ (x + u < 2 ^ 256 ∧ y + (p - q) < 2 ^ 256 ∧ q ≤ p ∧ x + u + q < 2 ^ 256) :=
            fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2⟩
          simp only [ite_eq_right h, ite_eq_right h']
      · simp only [c1, c3, ite_false]
        by_cases h : x + u < 2 ^ 256 ∧ q ≤ p ∧ y + (p - q) < 2 ^ 256 ∧ z + q < 2 ^ 256
        · have h' : x + u < 2 ^ 256 ∧ y + (p - q) < 2 ^ 256 ∧ q ≤ p ∧ z + q < 2 ^ 256 := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
          simp only [ite_eq_left h, ite_eq_left h', Ne.symm c1, Ne.symm c3, ite_false]
        · have h' : ¬ (x + u < 2 ^ 256 ∧ y + (p - q) < 2 ^ 256 ∧ q ≤ p ∧ z + q < 2 ^ 256) :=
            fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2⟩
          simp only [ite_eq_right h, ite_eq_right h']
  exact ⟨_, key, deriveDepositWithFeeBalances_alias_consistent read 0 a 1 u p q 3 _ key, fun e he => he⟩

/-- An action that is no deal's: the contract's balances are the plan's. -/
theorem moved_plan {a : Action} {signer : ActorId} {id : Nat} {x y z : Nat} {b : Nat → Nat}
    (ha : FaultProofAdjudicable a = true) (hd : ∀ d, a ≠ .deal d)
    (b0 : x < 2 ^ 256)
    (h0 : ∀ r u, (tailCells a signer id)[0]? = some (.balance r u) → read r u = some x)
    (h1 : ∀ r u, (tailCells a signer id)[1]? = some (.balance r u) → read r u = some y)
    (h2 : ∀ r u, (tailCells a signer id)[2]? = some (.balance r u) → read r u = some z) :
    ∃ plan, plannedBalances read a signer = some plan ∧ ∀ j < 3, ∀ r u,
      (tailCells a signer id)[j]? = some (.balance r u) →
        plannedBalanceAt plan r u = some (three (movedBalances a signer x y z).2 b j) := by
  have two {r : ResourceId} {p q : ActorId} {v : Nat} {same : Prop} [Decidable same] (hs : same ↔ p = q)
      (e0 : (tailCells a signer id)[0]? = some (.balance r p)) (e1 : (tailCells a signer id)[1]? = some (.balance r q))
      (e2 : ∀ r u, (tailCells a signer id)[2]? ≠ some (.balance r u))
      (hp : plannedBalances read a signer = deriveTransferBalances read r p q v)
      (hn : ∃ z', movedBalances a signer x y z = ((moved same x y v).1, (moved same x y v).2.1, (moved same x y v).2.2, z')) :
      ∃ plan, plannedBalances read a signer = some plan ∧ ∀ j < 3, ∀ r u,
        (tailCells a signer id)[j]? = some (.balance r u) →
          plannedBalanceAt plan r u = some (three (movedBalances a signer x y z).2 b j) := by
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
      (hn : ∃ y', movedBalances a signer x y z = (t.1, t.2, y')) :
      ∃ plan, plannedBalances read a signer = some plan ∧ ∀ j < 3, ∀ r u,
        (tailCells a signer id)[j]? = some (.balance r u) →
          plannedBalanceAt plan r u = some (three (movedBalances a signer x y z).2 b j) := by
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
          plannedBalanceAt plan r u = some (three (movedBalances a signer x y z).2 b j) := by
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
      | deal t =>
        exact two (p := Governance.treasuryOf r) (q := Bridge.courtActor) (same := (Governance.treasuryOf r).toNat = 2)
          ⟨fun h => UInt64.toNat_inj.1 h, fun h => h ▸ rfl⟩ rfl rfl nofun rfl ⟨_, rfl⟩
      | _ => exact none nofun nofun nofun rfl
    | _ => exact none nofun nofun nofun rfl
  | deal d => exact absurd rfl (hd d)
  | _ => exact none nofun nofun nofun rfl

/-! ### A payment to several -/

/-- Two debits are one. -/
theorem debit_twice (x t rest : Nat) : (if rest < x then none else if t ≤ rest - x then some (rest - x - t) else none) =
    if x + t ≤ rest then some (rest - (x + t)) else none := by
  by_cases h1 : rest < x
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : t ≤ rest - x
    · rw [ite_eq_left h2, ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- Debits, one after another, are one debit of what they add up to. -/
theorem debitsOf_total {cr : Nat → Nat} : ∀ (cs : Laws.Credits) (i rest : Nat),
    (∀ j c, cs[j]? = some c → cr (i + j) = c.2) →
    debitsOf cr cs.length i rest = if cs.total ≤ rest then some (rest - cs.total) else none := by
  intro cs
  induction cs with
  | nil => intro i rest _; simp [debitsOf, Laws.Credits.total]
  | cons c cs ih =>
    intro i rest h
    have h0 : cr i = c.2 := h 0 c rfl
    have ih' := ih (i + 1) (rest - cr i) fun j c' hc => by rw [← h (j + 1) c' hc]; congr 1; omega
    rw [List.length_cons, debitsOf, ih', h0]
    show _ = if c.2 + Laws.Credits.total cs ≤ rest then some (rest - (c.2 + Laws.Credits.total cs)) else none
    exact debit_twice _ _ _

/-- An account stands first where every place of its own says. -/
theorem firstPlace_iff {acc : Nat → Nat} {i j : Nat} : firstPlace acc i = firstPlace acc j ↔ acc i = acc j :=
  ⟨fun h => by have := firstPlace_spec acc i; rw [h, firstPlace_spec acc j] at this; exact this.symm, fun h => by unfold firstPlace; simp only [h]⟩

/-- **The contract's credits are the law's.** -/
theorem creditsTo_law {who : Nat → ActorId} {cr : Nat → Nat} {n : Nat} {r : ResourceId} :
    ∀ (cs : Laws.Credits) (i : Nat) (s : LegalKernel.State) (l : Nat → Nat),
    (∀ j c, cs[j]? = some c → who (i + j) = c.1 ∧ cr (i + j) = c.2) → i + cs.length = n + 1 →
    (∀ j ≤ n, getBalance s r (who j) = l (firstPlace (fun k => (who k).toNat) j)) →
    match creditsTo (fun k => (who k).toNat) cr cs.length i l with
    | some l' => Laws.CreditsBounded r cs s ∧
        ∀ j ≤ n, getBalance (Laws.creditAll r cs s) r (who j) = l' (firstPlace (fun k => (who k).toNat) j)
    | none => ¬ Laws.CreditsBounded r cs s := by
  intro cs
  induction cs with
  | nil => exact fun i s l _ _ hs => ⟨trivial, hs⟩
  | cons c cs ih =>
    intro i s l hc hn hs
    obtain ⟨h1, h2⟩ := hc 0 c rfl
    rw [Nat.add_zero] at h1 h2
    rw [List.length_cons] at hn
    have hb : Laws.AmountBounded s r c.1 c.2 ↔ l (firstPlace (fun k => (who k).toNat) i) + cr i < 2 ^ 256 := by
      rw [← hs i (by omega), h1, h2]; exact Iff.rfl
    rw [List.length_cons, creditsTo]
    by_cases h : l (firstPlace (fun k => (who k).toNat) i) + cr i < 2 ^ 256
    swap
    · rw [ite_eq_right h]; exact fun h' => h (hb.1 h'.1)
    rw [ite_eq_left h]
    have := ih (i + 1) (setBalance s r c.1 (getBalance s r c.1 + c.2))
      (Function.update l (firstPlace (fun k => (who k).toNat) i) (l (firstPlace (fun k => (who k).toNat) i) + cr i))
      (fun j c' h' => by have := hc (j + 1) c' h'; rwa [show i + 1 + j = i + (j + 1) by omega]) (by omega) fun j hj => by
        by_cases e : who j = c.1
        · rw [e, getBalance_setBalance_same, firstPlace_iff (acc := fun k => (who k).toNat) (i := j) (j := i) |>.2 (show (who j).toNat = (who i).toNat by rw [e, h1]),
            Function.update_self, ← hs i (by omega), h1, h2]
        · rw [getBalance_setBalance_other _ _ _ _ _ _ (.inr (Ne.symm e)), hs j hj, Function.update_of_ne]
          exact fun e' => e ((UInt64.toNat_inj.1 (firstPlace_iff.1 e')).trans h1)
    revert this
    cases creditsTo (fun k => (who k).toNat) cr cs.length (i + 1) _ with
    | none => exact fun h' h'' => h' h''.2
    | some l' => exact fun h' => ⟨⟨hb.2 h, h'.1⟩, h'.2⟩

/-- **The contract's payment is the law's.** -/
theorem paidOut_law {r : ResourceId} {payer : ActorId} {cs : Laws.Credits} {s : LegalKernel.State} {b : Nat → Nat}
    (hs : ∀ i x, (payer :: cs.map Prod.fst)[i]? = some x → getBalance s r x = b i) :
    ((paidOut cs.length (partyOf payer cs) (credits (cs.map Prod.snd)) b).1 = 1 ↔ (Laws.payOut r payer cs).pre s) ∧
    ∀ i x, (payer :: cs.map Prod.fst)[i]? = some x →
      getBalance (step_impl s (Laws.payOut r payer cs)) r x =
        (paidOut cs.length (partyOf payer cs) (credits (cs.map Prod.snd)) b).2 i := by
  let who (i : Nat) : ActorId := ((payer :: cs.map Prod.fst)[i]?).getD 0
  have hlen : (payer :: cs.map Prod.fst).length = cs.length + 1 := by simp
  have hwho {i : Nat} (hi : i ≤ cs.length) : (payer :: cs.map Prod.fst)[i]? = some (who i) := by
    show _ = some (((payer :: cs.map Prod.fst)[i]?).getD 0)
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hle {i : Nat} {x : ActorId} (h : (payer :: cs.map Prod.fst)[i]? = some x) : i ≤ cs.length := by
    have := (List.getElem?_eq_some_iff.1 h).1; omega
  have hcs (j : Nat) (c : ActorId × Amount) (h : cs[j]? = some c) :
      who (1 + j) = c.1 ∧ credits (cs.map Prod.snd) (1 + j) = c.2 := by
    rw [Nat.add_comm]
    show (((payer :: cs.map Prod.fst)[j + 1]?).getD 0) = _ ∧ (0 :: cs.map Prod.snd).getD (j + 1) 0 = _
    rw [List.getElem?_cons_succ, List.getElem?_map, h, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map, h]
    exact ⟨rfl, rfl⟩
  have h0 : getBalance s r payer = b 0 := hs 0 payer rfl
  have hstep : step_impl s (Laws.payOut r payer cs) = if (Laws.payOut r payer cs).pre s then
      Laws.creditAll r cs (Laws.debited r payer cs.total s) else s := by
    unfold step_impl; split <;> rfl
  have hpre : (Laws.payOut r payer cs).pre s ↔
      cs.total ≤ b 0 ∧ Laws.CreditsBounded r cs (Laws.debited r payer cs.total s) := by rw [← h0]; exact Iff.rfl
  have fail (h : ¬ (Laws.payOut r payer cs).pre s) (i : Nat) (x : ActorId) (hx : (payer :: cs.map Prod.fst)[i]? = some x) :
      getBalance (step_impl s (Laws.payOut r payer cs)) r x = b i := by rw [hstep, ite_eq_right h]; exact hs i x hx
  unfold paidOut
  rw [debitsOf_total cs 1 (b 0) fun j c h => (hcs j c h).2]
  by_cases ht : cs.total ≤ b 0
  swap
  · rw [ite_eq_right ht]
    have h : ¬ (Laws.payOut r payer cs).pre s := fun h => ht (hpre.1 h).1
    exact ⟨⟨nofun, fun h' => absurd h' h⟩, fail h⟩
  rw [ite_eq_left ht, Option.bind_some]
  have key := creditsTo_law (who := who) (cr := credits (cs.map Prod.snd)) (n := cs.length) (r := r) cs 1
    (Laws.debited r payer cs.total s) (Function.update b 0 (b 0 - cs.total)) hcs (by omega) fun j hj => by
      by_cases e : who j = payer
      · have : firstPlace (fun k => (who k).toNat) j = 0 := by
          have h1 : firstPlace (fun k => (who k).toNat) j = firstPlace (fun k => (who k).toNat) 0 :=
            firstPlace_iff.2 (congrArg UInt64.toNat e)
          have h2 := firstPlace_le (fun k => (who k).toNat) 0
          omega
        rw [this, Function.update_self, e, Laws.debited, getBalance_setBalance_same, h0]
      · have h1 : who (firstPlace (fun k => (who k).toNat) j) = who j :=
          UInt64.toNat_inj.1 (firstPlace_spec (fun k => (who k).toNat) j)
        have h2 := firstPlace_le (fun k => (who k).toNat) j
        rw [Laws.debited, getBalance_setBalance_other _ _ _ _ _ _ (.inr (Ne.symm e)), Function.update_of_ne, ← h1]
        · exact hs _ _ (hwho (by omega))
        · intro h3; rw [h3] at h1; exact e h1.symm
  have hacc : partyOf payer cs = fun k => (who k).toNat := rfl
  rw [hacc]
  revert key
  cases creditsTo (fun k => (who k).toNat) (credits (cs.map Prod.snd)) cs.length 1 (Function.update b 0 (b 0 - cs.total)) with
  | none =>
    intro key
    have h : ¬ (Laws.payOut r payer cs).pre s := fun h => key (hpre.1 h).2
    exact ⟨⟨nofun, fun h' => absurd h' h⟩, fail h⟩
  | some l =>
    intro key
    have h := hpre.2 ⟨ht, key.1⟩
    refine ⟨⟨fun _ => h, fun _ => rfl⟩, fun i x hx => ?_⟩
    have hi := hle hx
    obtain rfl := Option.some.inj ((hwho hi).symm.trans hx)
    rw [hstep, ite_eq_left h, key.2 i hi]
    exact (ite_eq_left hi).symm

/-- **The contract's balances are the plan's.** -/
theorem plan_of {a : Action} {signer : ActorId} {id : Nat} {b : Nat → Nat} (ha : FaultProofAdjudicable a = true)
    (b0 : b 0 < 2 ^ 256)
    (h : ∀ j < 4, ∀ r u, (tailCells a signer id)[j]? = some (.balance r u) → read r u = some (b j)) :
    ∃ plan, plannedBalances read a signer = some plan ∧ ∀ j < 4, ∀ r u,
      (tailCells a signer id)[j]? = some (.balance r u) →
        plannedBalanceAt plan r u = some ((newBalances a signer b).2 j) := by
  by_cases hd : ∀ d, a ≠ .deal d
  · obtain ⟨plan, h1, h2⟩ := moved_plan (b := b) ha hd b0 (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega))
    have e : newBalances a signer b = ((movedBalances a signer (b 0) (b 1) (b 2)).1, three (movedBalances a signer (b 0) (b 1) (b 2)).2 b) := by
      cases a <;> first | rfl | exact absurd rfl (hd _)
    refine ⟨plan, h1, fun j hj r u hc => ?_⟩
    rw [e]
    obtain hj | rfl : j < 3 ∨ j = 3 := by omega
    · exact h2 j hj r u hc
    · cases a with
      | deal d => exact absurd rfl (hd d)
      | room a => cases a with
        | enact r n f => cases f <;> simp [tailCells, Action.writeCells, RoomAction.writeCells, Governance.RoomAction.writes, Governance.RoomAction.payment?, roomCell] at hc
        | _ => exact nomatch hc
      | swap a => cases a <;> exact nomatch hc
      | _ => exact nomatch hc
  · obtain ⟨d, rfl⟩ : ∃ d, a = .deal d := by by_contra h'; exact hd fun d e => h' ⟨d, e⟩
    cases hp : d.payment? signer with
    | none =>
      refine ⟨[], by simp only [plannedBalances, hp], fun j hj r u hc => ?_⟩
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      all_goals cases d <;> cases hp <;> exact nomatch hc
    | some p =>
      obtain ⟨r, payer, cs⟩ := p
      have hn : cs.length ≤ 3 := by
        cases d <;> cases hp <;> simp
      have hcell (i : Nat) (x : ActorId) (hx : (payer :: cs.map Prod.fst)[i]? = some x) :
          i < 4 ∧ (tailCells (.deal d) signer id)[i]? = some (.balance r x) := by
        have hi := (List.getElem?_eq_some_iff.1 hx).1
        rw [List.length_cons, List.length_map] at hi
        refine ⟨by omega, ?_⟩
        simp only [tailCells, Action.writeCells, DealAction.writeCells, hp, paymentCells, List.append_assoc]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, hx]; rfl
      have hread (i : Nat) (x : ActorId) (hx : (payer :: cs.map Prod.fst)[i]? = some x) : read r x = some (b i) :=
        h i (hcell i x hx).1 r x (hcell i x hx).2
      have hall : ((payer :: cs.map Prod.fst).all fun a => (read r a).isSome) = true := by
        rw [List.all_eq_true]; intro x hx
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
        rw [hread i x hi]; rfl
      have law := paidOut_law (r := r) (payer := payer) (cs := cs) (b := b)
        (s := stateOfBalances r (fun a => (read r a).getD 0) (payer :: cs.map Prod.fst)) fun i x hx => by
          rw [getBalance_stateOfBalances r _ _ x (List.mem_of_getElem? hx), hread i x hx]; rfl
      have hplan : plannedBalances read (.deal d) signer = some ((payer :: cs.map Prod.fst).map fun a => ((r, a),
          getBalance (step_impl (stateOfBalances r (fun a => (read r a).getD 0) (payer :: cs.map Prod.fst))
            (Laws.payOut r payer cs)) r a)) := by
        simp only [plannedBalances, hp, derivePayOutBalances]
        exact ite_eq_left hall
      refine ⟨_, hplan, fun j hj r' u hc => ?_⟩
      have hj' : (payer :: cs.map Prod.fst)[j]? = some u ∧ r' = r := by
        simp only [tailCells, Action.writeCells, DealAction.writeCells, hp, paymentCells, List.append_assoc] at hc
        by_cases hl : j < (payer :: cs.map Prod.fst).length
        · rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, List.getElem?_eq_getElem hl] at hc
          cases hc; exact ⟨List.getElem?_eq_getElem hl, rfl⟩
        · have hm := List.mem_of_getElem? ((List.getElem?_append_right (by simpa using hl)).symm.trans hc)
          exfalso
          simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hm
          cases d <;> simp [DealAction.dealCells] at hm
      obtain ⟨hj', rfl⟩ := hj'
      have hal := plannedBalances_alias_consistent read (.deal d) signer _ hplan
      refine (plannedBalanceAt?_of_mem _ r' u _ (List.mem_map.2 ⟨u, List.mem_of_getElem? hj', rfl⟩) hal).trans ?_
      rw [law.2 j u hj']
      simp only [newBalances, hp]

end Knomosis.StepVMRoot
