-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Bridge.RefundDrainBound — the gas-pool drain bound with the
refund outflow included (Genesis Plan §6.10, GP.7.3 and GP.9.1;
remediation plan CB.6, audit 22 finding A22-12).

The GP.7.3 bound `pool_drain_bounded_by_action_count_per_resource`
(`Bridge/PoolDrainBound.lean`) runs over `PoolBoundedTrace`, whose steps
are kernel steps (`apply_admissible_with`) and whose non-pool steps
carry, as a HYPOTHESIS, that they do not lower the pool.  A refund
(`claimBudgetRefund`, signed by a user, paid by the pool) is exactly a
non-pool step that lowers the pool, so it could not occur in such a
trace and the bound said nothing about the refund outflow.

This module bounds both outflows over the production entry the runtime
actually executes, `apply_bridge_admissible_with_budget … pricing`:

  * `refund_step_drain_le` — a kernel refund step lowers the pool's
    leg-`rLeg` balance by at most its payout `budgetUnits ×
    weiPerBudgetUnit`, and not at all off its own leg or pool;
  * `refund_step_drain_le_cap` — on the production entry the CB.6 gate
    caps that payout at `pricing.refundCap rLeg`;
  * `PricedPoolTrace` — admitted production steps under one price list,
    each either signed by the pool (and authorised by the gas-pool
    policy), a refund, or an action that does not debit the pool
    (`Action.doesNotDebitPoolAt`, a structural property of the action
    and its signer, not an assumption about the state);
  * `pool_drain_bounded_with_refunds` — over `n` such steps the pool's
    leg-`rLeg` balance falls by at most `n × max (legCap …) (refundCap
    rLeg)`;
  * `refund_drain_bounded_by_action_count` — with the gas-pool caps at
    zero, the refund outflow alone is at most `n × refundCap rLeg`.
-/

import LegalKernel.Bridge.PoolDrainBound
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority

/-- `b ≤ (b - k) + k` over `Nat` (the debited cell is within the payout
    of its start). -/
private theorem le_sub_add (b k : Nat) : b ≤ (b - k) + k := by omega

/-- The induction step of the trace bound, over `Nat`. -/
private theorem priced_trace_arith (a b c x C : Nat)
    (h1 : a ≤ b + x) (h2 : b ≤ c + C) : a ≤ c + (x + C) := by omega

/-- The non-pool steps a priced trace admits: any action that does not
    debit the pool at `rLeg` (`Action.doesNotDebitPoolAt`), plus every
    refund, whose outflow the admission gate caps.  Structural in the
    action and its signer. -/
def Action.poolOutflowPricedAt (rLeg : ResourceId) (signer : ActorId) : Action → Prop
  | .claimBudgetRefund _ _ _ _ => True
  | a => Action.doesNotDebitPoolAt rLeg signer a

/-- A precondition-gated step lowers a cell by at most `k` when its
    `apply_impl` does (the failed-precondition branch is the identity). -/
theorem step_impl_drain_le_of_apply_drain_le
    (s : State) (t : Transition) (r : ResourceId) (a : ActorId) (k : Nat)
    (happly : getBalance s r a ≤ getBalance (t.apply_impl s) r a + k) :
    getBalance s r a ≤ getBalance (step_impl s t) r a + k := by
  unfold step_impl
  by_cases hpre : t.pre s
  · rw [if_pos hpre]; exact happly
  · rw [if_neg hpre]; exact Nat.le_add_right _ _

/-- **A refund lowers the pool by at most its payout.**  An admitted
    `claimBudgetRefund gasResource budgetUnits weiPerBudgetUnit
    poolActor` lowers `gasPoolActor`'s leg-`rLeg` balance by at most
    `budgetUnits × weiPerBudgetUnit`.

    Strategy: reduce to the law's `apply_impl` (debit `poolActor`, then
    credit the claimant).  The credit never lowers the pool's cell; the
    debit lowers it by at most the payout when it is the pool's cell
    (`Nat` subtraction: `b ≤ (b - k) + k`) and leaves it alone
    otherwise. -/
@[api] theorem refund_step_drain_le
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (gasResource : ResourceId) (budgetUnits weiPerBudgetUnit : Nat)
    (poolActor signer : ActorId) (nonce : Nonce) (sig : Signature)
    (rLeg : ResourceId)
    (h : AdmissibleWith verify P d es
            ⟨.claimBudgetRefund gasResource budgetUnits weiPerBudgetUnit poolActor,
              signer, nonce, sig⟩) :
    getBalance es.base rLeg gasPoolActor ≤
      getBalance (apply_admissible_with verify P d es _ h).base rLeg gasPoolActor
        + budgetUnits * weiPerBudgetUnit := by
  rw [apply_admissible_with_base]
  apply step_impl_drain_le_of_apply_drain_le
  show getBalance es.base rLeg gasPoolActor ≤
    getBalance ((Laws.claimBudgetRefund signer poolActor gasResource
      (budgetUnits * weiPerBudgetUnit)).apply_impl es.base) rLeg gasPoolActor
      + budgetUnits * weiPerBudgetUnit
  simp only [Laws.claimBudgetRefund]
  -- After the debit, the pool's cell is within the payout of its start.
  have hdebit : getBalance es.base rLeg gasPoolActor ≤
      getBalance (setBalance es.base gasResource poolActor
        (getBalance es.base gasResource poolActor - budgetUnits * weiPerBudgetUnit))
        rLeg gasPoolActor + budgetUnits * weiPerBudgetUnit := by
    by_cases hcell : gasResource = rLeg ∧ poolActor = gasPoolActor
    · obtain ⟨h1, h2⟩ := hcell; subst h1; subst h2
      rw [getBalance_setBalance_same]
      exact le_sub_add _ _
    · rw [getBalance_setBalance_other es.base gasResource rLeg poolActor gasPoolActor _ ?_]
      · exact Nat.le_add_right _ _
      · by_cases h1 : gasResource = rLeg
        · exact Or.inr (fun h2 => hcell ⟨h1, h2⟩)
        · exact Or.inl h1
  exact Nat.le_trans hdebit (Nat.add_le_add_right
    (getBalance_credit_nondecreasing _ gasResource rLeg signer gasPoolActor _) _)

/-- **On the production entry, one refund drains at most the cap.**  A
    successful `apply_bridge_admissible_with_budget … pricing` step
    carrying a refund lowers `gasPoolActor`'s leg-`rLeg` balance by at
    most `pricing.refundCap rLeg`: the CB.6 gate conjunct caps the
    payout on the refund's own leg, and off that leg or pool the step
    does not lower the cell at all. -/
@[api] theorem refund_step_drain_le_cap
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (gasResource : ResourceId) (budgetUnits weiPerBudgetUnit : Nat)
    (poolActor signer : ActorId) (nonce : Nonce) (sig : Signature)
    (rLeg : ResourceId) (idx : Nat) (pricing : BudgetPricing)
    (h : BridgeAdmissibleWith verify P d es
            ⟨.claimBudgetRefund gasResource budgetUnits weiPerBudgetUnit poolActor,
              signer, nonce, sig⟩)
    {es' : ExtendedState}
    (hsuc : apply_bridge_admissible_with_budget verify P d es _ idx h pricing = some es') :
    getBalance es.base rLeg gasPoolActor ≤
      getBalance es'.base rLeg gasPoolActor + pricing.refundCap rLeg := by
  rw [apply_bridge_admissible_with_budget_base_eq_apply verify P d es _ idx h hsuc]
  by_cases hcell : gasResource = rLeg ∧ poolActor = gasPoolActor
  · -- The refund pays from this cell: its payout is within the cap,
    -- read off the gate the successful step passed.
    obtain ⟨h1, _⟩ := hcell
    subst h1
    have hgate : claimBudgetRefund_gate
        (.claimBudgetRefund gasResource budgetUnits weiPerBudgetUnit poolActor)
        signer es pricing = true := by
      cases hg : claimBudgetRefund_gate
          (.claimBudgetRefund gasResource budgetUnits weiPerBudgetUnit poolActor)
          signer es pricing with
      | true => rfl
      | false =>
          exfalso
          unfold apply_bridge_admissible_with_budget at hsuc
          cases hpol : es.budgetPolicy with
          | bounded freeTier actionCost currentEpoch =>
              rw [hpol] at hsuc
              simp [topUpActionBudget_gasCheck, depositWithFee_signerCheck,
                topUpActionBudgetFor_gate, topUpPriceCheck, hg] at hsuc
    cases hpol : es.budgetPolicy with
    | bounded freeTier actionCost currentEpoch =>
        obtain ⟨_, _, _, _, _, _, _, _, _, hcap⟩ :=
          (claimBudgetRefund_gate_characterization gasResource budgetUnits weiPerBudgetUnit
            poolActor signer es pricing freeTier actionCost currentEpoch hpol).mp hgate
        exact Nat.le_trans
          (refund_step_drain_le verify P d es gasResource budgetUnits weiPerBudgetUnit
            poolActor signer nonce sig gasResource h.toAdmissibleWith)
          (Nat.add_le_add_left hcap _)
  · -- Off the refund's cell the step does not debit the pool.
    have hsafe : Action.doesNotDebitPoolAt rLeg signer
        (.claimBudgetRefund gasResource budgetUnits weiPerBudgetUnit poolActor) := by
      simp only [Action.doesNotDebitPoolAt]
      by_cases h1 : gasResource = rLeg
      · exact Or.inr (fun h2 => hcell ⟨h1, h2⟩)
      · exact Or.inl h1
    exact Nat.le_trans
      (pool_nondecreasing_of_does_not_debit verify P d es _ rLeg h.toAdmissibleWith hsafe)
      (Nat.le_add_right _ _)

/-- The per-step drain cap of a priced trace at leg `rLeg`: the larger
    of the gas-pool authority cap and the refund cap. -/
def pricedDrainCap (mEth mBold : Amount) (pricing : BudgetPricing) (rLeg : ResourceId) : Nat :=
  max (legCap mEth mBold rLeg) (pricing.refundCap rLeg)

/-- **One priced production step drains at most `pricedDrainCap`.**  A
    successful budget-gated step that is pool-signed (and authorised by
    the gas-pool policy), a refund, or an action that does not debit
    the pool lowers the pool's leg-`rLeg` balance by at most
    `pricedDrainCap`. -/
@[api] theorem priced_step_drain_le
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (mEth mBold : Amount) (rLeg : ResourceId) (idx : Nat)
    (pricing : BudgetPricing)
    (h : BridgeAdmissibleWith verify P d es st)
    {es' : ExtendedState}
    (hsuc : apply_bridge_admissible_with_budget verify P d es st idx h pricing = some es')
    (hpool : st.signer = gasPoolActor →
        gasPoolActorAuthorized mEth mBold gasPoolActor st.action)
    (hpriced : st.signer ≠ gasPoolActor →
        Action.poolOutflowPricedAt rLeg st.signer st.action) :
    getBalance es.base rLeg gasPoolActor ≤
      getBalance es'.base rLeg gasPoolActor + pricedDrainCap mEth mBold pricing rLeg := by
  unfold pricedDrainCap
  by_cases hs : st.signer = gasPoolActor
  · exact Nat.le_trans
      (pool_signed_step_drain_le_budget verify P d es st mEth mBold rLeg idx h hsuc hs (hpool hs))
      (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  · have hp := hpriced hs
    obtain ⟨action, signer, nonce, sig⟩ := st
    cases action with
    | claimBudgetRefund gr bu w pa =>
        exact Nat.le_trans
          (refund_step_drain_le_cap verify P d es gr bu w pa signer nonce sig rLeg idx pricing h hsuc)
          (Nat.add_le_add_left (Nat.le_max_right _ _) _)
    | _ =>
        exact Nat.le_trans
          (pool_nondecreasing_of_does_not_debit_budget verify P d es _ rLeg idx h hsuc hp)
          (Nat.le_add_right _ _)

/-- A trace of `n` successful production steps (`apply_bridge_admissible_
    with_budget` under one price list) from `es0`, each pool-signed and
    authorised by the gas-pool policy, a refund, or an action that does
    not debit the pool at `rLeg`. -/
inductive PricedPoolTrace (mEth mBold : Amount) (rLeg : ResourceId) (pricing : BudgetPricing)
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es0 : ExtendedState) :
    Nat → ExtendedState → Prop where
  /-- The empty trace. -/
  | refl : PricedPoolTrace mEth mBold rLeg pricing verify P d es0 0 es0
  /-- Extend a trace by one successful production step. -/
  | step {n : Nat} {es es' : ExtendedState} (st : SignedAction) (idx : Nat)
      (hprev : PricedPoolTrace mEth mBold rLeg pricing verify P d es0 n es)
      (h : BridgeAdmissibleWith verify P d es st)
      (hsuc : apply_bridge_admissible_with_budget verify P d es st idx h pricing = some es')
      (hpool : st.signer = gasPoolActor →
          gasPoolActorAuthorized mEth mBold gasPoolActor st.action)
      (hpriced : st.signer ≠ gasPoolActor →
          Action.poolOutflowPricedAt rLeg st.signer st.action) :
      PricedPoolTrace mEth mBold rLeg pricing verify P d es0 (n + 1) es'

/-- **The gas-pool drain bound, refunds included.**  Across `n`
    successful production steps of a `PricedPoolTrace`, `gasPoolActor`'s
    leg-`rLeg` balance falls by at most `n × pricedDrainCap`: the
    gas-pool authority cap bounds the pool's own transfers, the CB.6
    refund cap bounds each refund, and every other step leaves the pool
    alone.  Unlike `pool_drain_bounded_by_action_count_per_resource`, no
    step's effect on the pool is assumed. -/
@[api] theorem pool_drain_bounded_with_refunds
    (mEth mBold : Amount) (rLeg : ResourceId) (pricing : BudgetPricing)
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es0 : ExtendedState)
    (n : Nat) (es' : ExtendedState)
    (h : PricedPoolTrace mEth mBold rLeg pricing verify P d es0 n es') :
    getBalance es0.base rLeg gasPoolActor ≤
      getBalance es'.base rLeg gasPoolActor + n * pricedDrainCap mEth mBold pricing rLeg := by
  induction h with
  | refl => simp
  | step st idx _hprev hadm hsuc hpool hpriced ih =>
      have hstep := priced_step_drain_le verify P d _ st mEth mBold rLeg idx pricing hadm hsuc
        hpool hpriced
      rw [Nat.succ_mul]
      exact priced_trace_arith _ _ _ _ _ ih hstep

/-- **The refund outflow alone.**  With the gas-pool authority caps at
    zero, the pool's leg-`rLeg` balance falls by at most `n ×
    pricing.refundCap rLeg` across `n` priced production steps: each
    refund is held to the per-action cap. -/
@[api] theorem refund_drain_bounded_by_action_count
    (rLeg : ResourceId) (pricing : BudgetPricing)
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es0 : ExtendedState)
    (n : Nat) (es' : ExtendedState)
    (h : PricedPoolTrace 0 0 rLeg pricing verify P d es0 n es') :
    getBalance es0.base rLeg gasPoolActor ≤
      getBalance es'.base rLeg gasPoolActor + n * pricing.refundCap rLeg := by
  have hb := pool_drain_bounded_with_refunds 0 0 rLeg pricing verify P d es0 n es' h
  have hcap : pricedDrainCap 0 0 pricing rLeg = pricing.refundCap rLeg := by
    unfold pricedDrainCap
    have hleg : legCap 0 0 rLeg = 0 := by
      unfold legCap; split <;> rfl
    rw [hleg]
    exact Nat.zero_max _
  rw [hcap] at hb
  exact hb

end Bridge
end LegalKernel
