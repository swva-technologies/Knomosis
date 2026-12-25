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
Knomosis.StepVMRoot.ActBalances: the balances that the contract makes, for every
kind of action (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

variable {ctx : CallContext} {d : U256}

/-- **The balances after an action**: whether its law of balances applies, and the first three of
the balances that it writes. -/
def newBalances (a : Action) (signer : ActorId) (x y z : Nat) : Nat × Nat × Nat × Nat :=
  let two (t : Nat × Nat × Nat) := (t.1, t.2.1, t.2.2, z)
  let one (t : Nat × Nat) := (t.1, t.2, y, z)
  match a with
  | .transfer _ snd rcv v => two (moved (snd.toNat = rcv.toNat) x y v)
  | .mint _ _ v | .reward _ _ v => one (credited x v)
  | .burn _ _ v | .withdraw _ _ v _ _ => one (debited x v)
  | .deposit _ _ v _ => one (deposited x v)
  | .depositWithFee acc user pool _ seed => shared acc.toNat x y z user pool seed
  | .topUpActionBudget _ units | .sellBudget units => two (moved (1 = signer.toNat) x y (1000000000 * units))
  | .swap (.order _ _ v _) => two (moved (3 = signer.toNat) x y v)
  | .swap (.settle _ _ acc v) => two (moved (3 = acc.toNat) x y v)
  | .room (.enact r _ (.payout _ acc v)) => two (moved ((Governance.treasuryOf r).toNat = acc.toNat) x y v)
  | _ => (1, x, y, z)

/-- Whether it applies is a yes or a no. -/
theorem newBalances_applies (a : Action) (signer : ActorId) (x y z : Nat) : (newBalances a signer x y z).1 < 2 := by
  have h1 {p : Prop} [Decidable p] {x y v : Nat} : (moved p x y v).1 < 2 := by unfold moved; split <;> [split <;> [skip; split]; skip] <;> exact of_decide_eq_true rfl
  have h2 {x v : Nat} : (credited x v).1 < 2 ∧ (debited x v).1 < 2 ∧ (deposited x v).1 < 2 := by
    unfold credited debited deposited; refine ⟨?_, ?_, ?_⟩ <;> split <;> exact of_decide_eq_true rfl
  have h3 {a x y z u p s : Nat} : (shared a x y z u p s).1 < 2 := by unfold shared; extract_lets; split <;> exact of_decide_eq_true rfl
  unfold newBalances
  split <;> first | exact h1 | exact h2.1 | exact h2.2.1 | exact h2.2.2 | exact h3 | exact Nat.lt_succ_self 1

/-- An action with at most two balances. -/
theorem balances_two {k signer : Nat} {xs : List UInt8} {F : Nat → Nat → Nat → Nat × Nat × Nat × Nat}
    (hk : k < 256) (hn : k ≠ 19) (h1 : ∀ x y z, (F x y z).1 < 2)
    (h : ∀ x y z, x < 2 ^ 256 → y < 2 ^ 256 → z < 2 ^ 256 → (F x y z).2.2.2 = z ∧
      ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
        Enter prog ctx 243 ⟨k.toU256 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔
          Q (.returned ⟨(F x y z).2.2.1.toU256 :: (F x y z).2.1.toU256 :: (F x y z).1.toU256 :: s, m⟩)) :
    BalancesAs ctx k d xs.length signer F := fun x y z hx hy hz => ⟨h1 x y z, fun {Q m ret s} => by
  obtain ⟨e, he⟩ := h x y z hx hy hz
  rw [planned_two hk hn, he, two_back, e]⟩

/-- **The contract makes these balances.** -/
theorem balances_of {a : Action} {signer : ActorId} (h : BytesIn ctx d (fieldsOf a))
    (ha : FaultProofAdjudicable a = true) (hw : InWords a) :
    BalancesAs ctx (kindOf a) d (fieldsOf a).length signer.toNat (newBalances a signer) := by
  have hs := signer.toNat_lt
  have h1 := newBalances_applies a signer
  cases a with
  | distributeOthers => exact nomatch ha
  | proportionalDilute => exact nomatch ha
  | transfer r x y v =>
    refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
    exact planned_transfer h (by has) (by has) (by has) hx hy hw.2.2.2 x.toNat_lt y.toNat_lt
  | mint r x v =>
    refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
    exact planned_credit (.inl rfl) h (by has) hx hw.2.2
  | reward r x v =>
    refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
    exact planned_credit (.inr rfl) h (by has) hx hw.2.2
  | burn r x v =>
    refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
    exact planned_debit (.inl rfl) h (by has) hx hw.2.2
  | withdraw r x v =>
    refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
    exact planned_debit (.inr rfl) h (by has) hx hw.2.2.1
  | deposit r x v =>
    refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
    exact planned_deposit h (by has) hx hw.2.2.1
  | topUpActionBudget x u =>
    refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
    exact planned_topUp h (by has) hw.2 hx hy hs
  | sellBudget u =>
    refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
    exact planned_sell h (by has) hw hx hy hs
  | depositWithFee x u p dep q =>
    exact fun a b c hx hy hz => ⟨h1 a b c,
      planned_fee h (by has) x.toNat_lt (by has) hw.1 (by has) hw.2.1 (by has) hw.2.2.2 hx hy hz⟩
  | freezeResource | replaceKey | declareLocalPolicy | revokeLocalPolicy =>
    exact balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl,
      planned_none (of_decide_eq_true rfl) (of_decide_eq_true rfl)⟩
  | swap a =>
    cases a with
    | order n r v o =>
      refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
      exact planned_order h (by has) hx hy hw.1 hs
    | settle n r x o =>
      refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
      exact planned_settle h (by has) (by has) hx hy hw x.toNat_lt
  | room a =>
    cases a with
    | enact r n e =>
      cases e with
      | charter =>
        refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
        exact planned_enact (e := 0) h (by has) (by omega) (by omega)
      | officers =>
        refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, ?_⟩
        exact planned_enact (e := 1) h (by has) (by omega) (by omega)
      | payout u x v =>
        refine balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl, fun {Q m ret s} => ?_⟩
        have := planned_payout (Q := Q) (m := m) (ret := ret) (s := s) (signer := signer.toNat) (room := r.toNat)
          (r := u.toNat) (acc := x.toNat) (amt := v) h (by has) r.toNat_lt (by has) (by has) u.toNat_lt (by has)
          x.toNat_lt (by has) hw hx hy
        simp only [← treasury_nat] at this
        exact this
    | _ =>
      exact balances_two (of_decide_eq_true rfl) (of_decide_eq_true rfl) h1 fun p q z hx hy hz => ⟨rfl,
        planned_none (of_decide_eq_true rfl) (of_decide_eq_true rfl)⟩

end Knomosis.StepVMRoot
