-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.Admissible
import LegalKernel.Laws.Transfer
import LegalKernel.Meta.Attributes
import LegalKernel.Runtime.Reachable

/-!
# LegalKernel.Bridge.GasPoolCover: the gas pool covers every unspent budget

Genesis Plan §6.10; design in `docs/planning/slot_price_design.md`.

A budget unit is one gwei of prepaid ETH, held by `gasPoolActor` from the
moment it is bought until it is sold back.  `pool_covers_unspent_budget`:
along any run of the ledger the pool holds at least `weiPerBudgetUnit`
wei for every unit in any budget, so everyone could sell everything they
have left at once.

Three things make it true.  Whoever buys units pays the pool for them in
the same action (`pool_paid_for_credit`); whoever posts a turn is paid
units its signers were charged; and nobody takes ETH from the pool but by
selling units (`PoolGuardedPolicy`, which the binary's table has:
`binaryTable_poolGuarded`).

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority

/-! ## Steps that lower no balance -/

/-- If a transition's `apply_impl` does not decrease the `(r, a)` cell,
    then neither does its `step_impl` (the precondition-gated step is
    either the apply, or a no-op when the precondition fails). -/
theorem step_impl_nondecreasing_of_apply_nondecreasing
    (s : State) (t : Transition) (r : ResourceId) (a : ActorId)
    (happly : getBalance s r a ≤ getBalance (t.apply_impl s) r a) :
    getBalance s r a ≤ getBalance (step_impl s t) r a := by
  unfold step_impl
  by_cases hpre : t.pre s
  · rw [if_pos hpre]; exact happly
  · rw [if_neg hpre]; exact Nat.le_refl _

/-- Crediting `(rWrite, to)` by `δ` does not decrease the `(rRead, a)`
    cell: either the credited cell is the read cell (balance rises by
    `δ`) or it is a different cell (balance unchanged). -/
theorem getBalance_credit_nondecreasing
    (s : State) (rWrite rRead : ResourceId) (to a : ActorId) (δ : Amount) :
    getBalance s rRead a ≤
      getBalance (setBalance s rWrite to (getBalance s rWrite to + δ)) rRead a := by
  by_cases hcell : rWrite = rRead ∧ to = a
  · obtain ⟨h1, h2⟩ := hcell; subst h1; subst h2
    rw [getBalance_setBalance_same]; exact Nat.le_add_right _ _
  · rw [getBalance_setBalance_other s rWrite rRead to a _ ?_]
    · exact Nat.le_refl _
    · by_cases h1 : rWrite = rRead
      · exact Or.inr (fun h2 => hcell ⟨h1, h2⟩)
      · exact Or.inl h1

/-- A left fold of per-actor self-credits (`setBalance s' r kv.1
    (newVal s' kv)` with `newVal ≥` the prior balance) does not decrease
    any `(rRead, a)` cell.  This is the per-actor monotonicity the
    `distributeOthers` / `proportionalDilute` fold-of-credits laws need
    (their `IsMonotonic` instances are `TotalSupply`-level, not
    per-actor). -/
theorem getBalance_foldl_credit_nondecreasing
    (r rRead : ResourceId) (a : ActorId)
    (newVal : State → ActorId × Amount → Amount)
    (hcredit : ∀ (s' : State) (kv : ActorId × Amount),
      getBalance s' r kv.1 ≤ newVal s' kv)
    (xs : List (ActorId × Amount)) (s : State) :
    getBalance s rRead a ≤
      getBalance (xs.foldl (fun s' kv => setBalance s' r kv.1 (newVal s' kv)) s) rRead a := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      refine Nat.le_trans ?_ (ih (setBalance s r x.1 (newVal s x)))
      by_cases hcell : rRead = r ∧ a = x.1
      · obtain ⟨h1, h2⟩ := hcell; subst h1; subst h2
        rw [getBalance_setBalance_same]; exact hcredit s x
      · rw [getBalance_setBalance_other s r rRead x.1 a (newVal s x) ?_]
        · exact Nat.le_refl _
        · by_cases h1 : rRead = r
          · exact Or.inr (fun h2 => hcell ⟨h1, h2.symm⟩)
          · exact Or.inl (fun h2 => h1 h2.symm)

/-! ## A step lowers only what its action debits

`Action.debits` names the balances an action takes money from.  Every
other balance is left alone or raised, whatever the action. -/

/-- A cell off a list of debits is another cell than each of them. -/
private theorem ne_of_not_mem_debits {l : List (ResourceId × ActorId)} {r r₀ : ResourceId}
    {a a₀ : ActorId} (h : (r₀, a₀) ∉ l) (hmem : (r, a) ∈ l) : r ≠ r₀ ∨ a ≠ a₀ := by
  by_cases hr : r = r₀
  · exact .inr fun ha => h (hr ▸ ha ▸ hmem)
  · exact .inl hr

/-- Moving `amount` out of one cell and into another lowers no third
    cell. -/
private theorem debit_credit_nondecreasing (s : State) {r r₀ : ResourceId} {a a₀ : ActorId}
    (h : r ≠ r₀ ∨ a ≠ a₀) (to : ActorId) (v amount : Amount) :
    getBalance s r₀ a₀ ≤
      getBalance (setBalance (setBalance s r a v) r to
        (getBalance (setBalance s r a v) r to + amount)) r₀ a₀ :=
  Nat.le_trans (Nat.le_of_eq (getBalance_setBalance_other s r r₀ a a₀ _ h).symm)
    (getBalance_credit_nondecreasing _ r r₀ to a₀ amount)

/-- **A step lowers no balance its action does not debit.**  Strategy: a
    refused step changes nothing; otherwise, by action, each write is a
    credit or misses the cell. -/
theorem balance_nondecreasing_of_not_debited (s : State) (action : Action) (signer : ActorId)
    (r₀ : ResourceId) (a₀ : ActorId) (h : (r₀, a₀) ∉ action.debits signer) :
    getBalance s r₀ a₀ ≤ getBalance (step_impl s (action.toTransition signer)) r₀ a₀ := by
  apply step_impl_nondecreasing_of_apply_nondecreasing
  cases action with
  | transfer r sender receiver amount =>
      exact debit_credit_nondecreasing s
        (ne_of_not_mem_debits h (List.mem_singleton_self _)) receiver _ amount
  | topUpActionBudget recipient units =>
      exact debit_credit_nondecreasing s
        (ne_of_not_mem_debits h (List.mem_singleton_self _)) gasPoolActor _ _
  | sellBudget units =>
      exact debit_credit_nondecreasing s
        (ne_of_not_mem_debits h (List.mem_singleton_self _)) signer _ _
  | reclaimAmmReserves r amount reserveActor poolActor =>
      exact debit_credit_nondecreasing s
        (ne_of_not_mem_debits h (List.mem_singleton_self _)) poolActor _ amount
  | mint r to amount | reward r to amount | deposit r to amount _ =>
      exact getBalance_credit_nondecreasing s r r₀ to a₀ amount
  | depositWithFee recipient userAmount poolAmount depositId seedAmount =>
      exact Nat.le_trans (getBalance_credit_nondecreasing s 0 r₀ recipient a₀ userAmount)
        (Nat.le_trans
          (getBalance_credit_nondecreasing _ 0 r₀ gasPoolActor a₀ (poolAmount - seedAmount))
          (getBalance_credit_nondecreasing _ 0 r₀ ammReserveActor a₀ seedAmount))
  | distributeOthers r excluded amount =>
      exact getBalance_foldl_credit_nondecreasing r r₀ a₀ _ (fun _ _ => Nat.le_add_right _ _) _ s
  | proportionalDilute r excluded totalReward =>
      exact getBalance_foldl_credit_nondecreasing r r₀ a₀ _ (fun _ _ => Nat.le_add_right _ _) _ s
  | burn r a amount | withdraw r a amount _ =>
      exact Nat.le_of_eq (getBalance_setBalance_other s r r₀ a a₀ _
        (ne_of_not_mem_debits h (List.mem_singleton_self _))).symm
  | reserveSwap r toR user amountIn minAmountOut reserveActor =>
      -- The user pays the reserve in `r`, then the reserve pays the user
      -- in `toR`.
      exact Nat.le_trans
        (debit_credit_nondecreasing s
          (ne_of_not_mem_debits h (List.mem_cons_self ..)) reserveActor _ amountIn)
        (debit_credit_nondecreasing _
          (ne_of_not_mem_debits h (List.mem_cons_of_mem _ (List.mem_singleton_self _))) user _ _)
  | room a =>
      simp only [Action.toTransition]
      cases hp : a.payment? with
      | none => exact Nat.le_refl _
      | some p =>
        obtain ⟨r, treasury, recipient, amount⟩ := p
        exact debit_credit_nondecreasing s
          (ne_of_not_mem_debits h (by simp [Action.debits, hp])) recipient _ amount
  | freezeResource _ | replaceKey _ _ | registerIdentity _ _ | declareLocalPolicy _
  | revokeLocalPolicy => exact Nat.le_refl _

/-! ## The pool -/

/-- The action takes no ETH from the pool, unless by selling budget.  A
    sweep of the swap reserves qualifies: bridge admission pins the account
    it debits to the reserve. -/
def Action.sparesPool (signer : ActorId) (action : Action) : Prop :=
  match action with
  | .reclaimAmmReserves .. | .sellBudget _ => True
  | _ => (0, gasPoolActor) ∉ action.debits signer

/-- `Action.sparesPool` is decidable. -/
instance Action.sparesPool_decidable (signer : ActorId) (action : Action) :
    Decidable (Action.sparesPool signer action) := by
  unfold Action.sparesPool
  cases action <;> infer_instance

/-- **The policy guards the pool**: it authorises nobody to take the pool's
    ETH but by selling budget. -/
def PoolGuardedPolicy (P : AuthorityPolicy) : Prop :=
  ∀ signer act, P.authorized signer act → Action.sparesPool signer act

/-- An admitted step that spares the pool lowers its ETH by no more than
    the budget it sells is worth. -/
theorem pool_pays_only_for_sales
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : LedgerAction) (h : BridgeAdmissibleWith verify P d es st)
    (hsafe : Action.sparesPool st.signer st.action) :
    getBalance es.base 0 gasPoolActor ≤
      getBalance (apply_admissible_with verify P d es st h.toAdmissibleWith).base 0 gasPoolActor
        + weiPerBudgetUnit * budgetSold st.action := by
  rw [apply_admissible_with_base]
  have hreclaim := h.reclaimGate
  have hpre := h.toAdmissibleWith.2.2.1
  revert hsafe hreclaim hpre
  cases st.action with
  | sellBudget units =>
      intro _ _ hpre
      unfold step_impl
      rw [if_pos hpre]
      show _ ≤ getBalance ((Laws.transfer 0 gasPoolActor st.signer
        (weiPerBudgetUnit * units)).apply_impl es.base) 0 gasPoolActor + weiPerBudgetUnit * units
      simp only [Laws.transfer]
      have hself := getBalance_credit_nondecreasing
        (setBalance es.base 0 gasPoolActor
          (getBalance es.base 0 gasPoolActor - weiPerBudgetUnit * units))
        0 0 st.signer gasPoolActor (weiPerBudgetUnit * units)
      rw [getBalance_setBalance_same] at hself
      exact Nat.le_trans (Nat.sub_le_iff_le_add.mp (Nat.le_refl _)) (Nat.add_le_add_right hself _)
  | reclaimAmmReserves r amount reserveActor poolActor =>
      intro _ hreclaim _
      refine Nat.le_trans (balance_nondecreasing_of_not_debited _ _ st.signer 0 gasPoolActor ?_)
        (Nat.le_add_right _ _)
      rw [Action.debits, (hreclaim r amount reserveActor poolActor rfl).1]
      simp [ammReserveActor, gasPoolActor]
  | _ =>
      exact fun hsafe _ _ => Nat.le_trans
        (balance_nondecreasing_of_not_debited _ _ _ _ _ hsafe) (Nat.le_add_right _ _)

/-- An accepted step's kernel state is the kernel step's. -/
theorem apply_bridge_admissible_with_budget_base_eq_apply
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : LedgerAction) (idx : Nat) (h : BridgeAdmissibleWith verify P d es st)
    {es' : ExtendedState}
    (hsuc : apply_bridge_admissible_with_budget verify P d es st idx h = some es') :
    es'.base = (apply_admissible_with verify P d es st h.toAdmissibleWith).base := by
  rw [apply_bridge_admissible_with_budget_eq_with_budgets hsuc]
  rfl

/-- An action that sells budget pays the pool for it: the pool's ETH
    grows by at least `weiPerBudgetUnit` for each unit credited.
    Strategy: only a deposit's fee and a top-up credit any.  The first
    mints the pool `poolAmount - seedAmount` wei and credits that
    amount's whole gwei; the second transfers the exact price from a
    signer the top-up gate requires not to be the pool. -/
theorem pool_paid_for_credit
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : LedgerAction) (h : AdmissibleWith verify P d es st)
    (hgate : topUpGate st.action st.signer es = true)
    (hsold : budgetCredit st.action ≠ none) :
    getBalance es.base 0 gasPoolActor + weiPerBudgetUnit * budgetCreditTotal st.action ≤
      getBalance (apply_admissible_with verify P d es st h).base 0 gasPoolActor := by
  have hpre : (Action.toTransition st.action st.signer).pre es.base := h.2.2.1
  rw [apply_admissible_with_base]
  unfold step_impl
  rw [if_pos hpre]
  revert hpre hgate hsold
  cases st.action with
  | depositWithFee recipient userAmount poolAmount depositId seedAmount =>
    intro _ _ _
    show getBalance es.base 0 gasPoolActor
        + weiPerBudgetUnit * ((poolAmount - seedAmount) / weiPerBudgetUnit) ≤
      getBalance ((Laws.depositWithFee 0 recipient gasPoolActor userAmount poolAmount seedAmount
        ammReserveActor).apply_impl es.base) 0 gasPoolActor
    simp only [Laws.depositWithFee]
    refine Nat.le_trans ?_ (getBalance_credit_nondecreasing _ 0 0 ammReserveActor gasPoolActor _)
    rw [getBalance_setBalance_same]
    exact Nat.add_le_add
      (getBalance_credit_nondecreasing es.base 0 0 recipient gasPoolActor userAmount)
      (Nat.mul_div_le _ _)
  | topUpActionBudget recipient units =>
    intro hgate _ _
    simp only [topUpGate, Bool.and_eq_true, decide_eq_true_eq] at hgate
    show getBalance es.base 0 gasPoolActor + weiPerBudgetUnit * units ≤
      getBalance ((Laws.transfer 0 st.signer gasPoolActor
        (weiPerBudgetUnit * units)).apply_impl es.base) 0 gasPoolActor
    simp only [Laws.transfer]
    rw [getBalance_setBalance_same,
      getBalance_setBalance_other es.base 0 0 st.signer gasPoolActor _ (Or.inr hgate.1)]
    exact Nat.le_refl _
  | _ => intro _ hsold _; exact absurd rfl hsold

/-- The step of the invariant, over `Nat`: `b` units before, `b'` after,
    `sold` of them sold and `g` bought. -/
private theorem covers_arith (w b b' g sold pool pool' : Nat) (hb : b' + sold ≤ b + g)
    (hcov : w * b ≤ pool) (hpaid : pool + w * g ≤ pool' + w * sold) : w * b' ≤ pool' := by
  have := Nat.mul_le_mul_left w hb
  rw [Nat.mul_add, Nat.mul_add] at this
  omega

/-- **The pool keeps covering the budgets.**  If the pool's ETH is worth at
    least all unspent budgets together, it still is after any accepted step
    that spares the pool and pays its poster no more than it charges. -/
theorem pool_covers_budget_step
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : LedgerAction) (idx : Nat) (h : BridgeAdmissibleWith verify P d es st)
    {es' : ExtendedState}
    (hsuc : apply_bridge_admissible_with_budget verify P d es st idx h = some es')
    (hsafe : Action.sparesPool st.signer st.action)
    (hpay : st.terms.pay ≤ st.terms.charge)
    (hcov : weiPerBudgetUnit * es.budgets.total ≤ getBalance es.base 0 gasPoolActor) :
    weiPerBudgetUnit * es'.budgets.total ≤ getBalance es'.base 0 gasPoolActor := by
  obtain ⟨_, hgate, _, b, hb, _, _, hes⟩ := apply_bridge_admissible_with_budget_eq_some_iff.mp hsuc
  have hbud : es'.budgets = b := by rw [← hes]
  rw [hbud, apply_bridge_admissible_with_budget_base_eq_apply verify P d es st idx h hsuc]
  have htotal := total_nextBudgets hb
  refine covers_arith _ _ _ (budgetCreditTotal st.action) (budgetSold st.action) _ _
    (by omega) hcov ?_
  by_cases hsold : budgetCredit st.action = none
  · have h0 : budgetCreditTotal st.action = 0 := by simp [budgetCreditTotal, hsold]
    rw [h0, Nat.mul_zero, Nat.add_zero]
    exact pool_pays_only_for_sales verify P d es st h hsafe
  · exact Nat.le_trans (pool_paid_for_credit verify P d es st h.toAdmissibleWith hgate hsold)
      (Nat.le_add_right _ _)

open LegalKernel.Runtime in
/-- **The gas pool always covers the unspent budgets.**  Under a policy that
    guards the pool, and if no posting pays more for an action than it
    charged, the pool holds after any run at least `weiPerBudgetUnit` wei
    for every budget unit, if it did before.  Strategy: induction over the
    run; an accepted action is `pool_covers_budget_step`. -/
@[headline "GP" "The gas pool always covers the unspent budgets"]
theorem pool_covers_unspent_budget (cfg : RuntimeConfig) (hguard : PoolGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (hpay : ∀ st ∈ runtimeFoldLogged cfg p log, st.terms.pay ≤ st.terms.charge)
    (hcov : weiPerBudgetUnit * p.state.budgets.total ≤ getBalance p.state.base 0 gasPoolActor) :
    let q := (runtimeFold cfg p log).state
    weiPerBudgetUnit * q.budgets.total ≤ getBalance q.base 0 gasPoolActor := by
  revert hpay hcov
  refine runtimeFold_induction (motive := fun p q logged =>
    (∀ st ∈ logged, st.terms.pay ≤ st.terms.charge) →
    weiPerBudgetUnit * p.state.budgets.total ≤ getBalance p.state.base 0 gasPoolActor →
    weiPerBudgetUnit * q.state.budgets.total ≤ getBalance q.state.base 0 gasPoolActor)
    (fun _ _ hcov => hcov) ?_ p log
  intro p pos st es' q logged _ hok ih hpay hcov
  obtain ⟨hadm, happ⟩ := (runtimeStep_ok_iff cfg p.state es' pos st).1 hok
  exact ih (fun st h => hpay st (List.mem_cons_of_mem _ h))
    (pool_covers_budget_step _ _ _ _ st pos hadm happ (hguard _ _ hadm.1.1)
      (hpay st List.mem_cons_self) hcov)

end Bridge
end LegalKernel
