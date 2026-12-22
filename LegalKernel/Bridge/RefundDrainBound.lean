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

A refund (`claimBudgetRefund`, signed by a user, paid by the pool) is
a step not signed by the pool that still lowers the pool.  This module
bounds both outflows, the pool's own transfers and the refunds, for
one step of the production entry the runtime executes,
`apply_bridge_admissible_with_budget … pricing`:

  * `refund_step_drain_le` — a kernel refund step lowers the pool's
    leg-`rLeg` balance by at most its payout `budgetUnits ×
    weiPerBudgetUnit`, and not at all off its own leg or pool;
  * `refund_step_drain_le_cap` — on the production entry the CB.6 gate
    caps that payout at `pricing.refundCap rLeg`;
  * `priced_step_drain_le` — a step that is pool-signed (and authorised
    by the gas-pool policy), a refund, a reserve reclaim, or an action
    that does not debit the pool (`Action.poolOutflowPricedAt`, a
    structural property of the action and its signer) lowers the pool's
    leg-`rLeg` balance by at most `pricedDrainCap`.

`Bridge/RuntimePoolDrain.lean` folds the step bound over the runtime's
own trace (`pool_drain_bounded_on_runtime_trace`, the GP.7.3 headline).
-/

import LegalKernel.Bridge.PoolDrainBound
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority

/-- `b ≤ (b - k) + k` over `Nat` (the debited cell is within the payout
    of its start). -/
private theorem le_sub_add (b k : Nat) : b ≤ (b - k) + k := by omega

/-- The non-pool steps a priced trace admits: any action that does not
    debit the pool at `rLeg` (`Action.doesNotDebitPoolAt`), plus every
    refund, whose outflow the admission gate caps, and every reserve
    reclaim, whose swept actor bridge admission pins to
    `ammReserveActor` (conjunct 9).  Structural in the action and its
    signer. -/
def Action.poolOutflowPricedAt (rLeg : ResourceId) (signer : ActorId) : Action → Prop
  | .claimBudgetRefund _ _ _ _ => True
  | .reclaimAmmReserves _ _ _ _ => True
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
          | bounded freeTier actionCost currentEpoch epochLength =>
              rw [hpol] at hsuc
              replace hsuc := (of_guard_eq_some hsuc).2
              simp [topUpActionBudget_gasCheck, depositWithFee_signerCheck,
                topUpActionBudgetFor_gate, topUpPriceCheck, hg] at hsuc
    cases hpol : es.budgetPolicy with
    | bounded freeTier actionCost currentEpoch epochLength =>
        obtain ⟨_, _, _, _, _, _, _, _, _, hcap⟩ :=
          (claimBudgetRefund_gate_characterization gasResource budgetUnits weiPerBudgetUnit
            poolActor signer es pricing freeTier actionCost currentEpoch epochLength hpol).mp hgate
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
    | reclaimAmmReserves r amount reserveActor poolActor =>
        -- Admission pins the swept actor to the reserve, which is not
        -- the pool, so the sweep only credits the pool.
        have hres : reserveActor = ammReserveActor :=
          (h.2.2.2.2.2.1 r amount reserveActor poolActor rfl).1
        have hsafe : Action.doesNotDebitPoolAt rLeg signer
            (.reclaimAmmReserves r amount reserveActor poolActor) :=
          Or.inr (by rw [hres]; decide)
        exact Nat.le_trans
          (pool_nondecreasing_of_does_not_debit_budget verify P d es _ rLeg idx h hsuc hsafe)
          (Nat.le_add_right _ _)
    | _ =>
        exact Nat.le_trans
          (pool_nondecreasing_of_does_not_debit_budget verify P d es _ rLeg idx h hsuc hp)
          (Nat.le_add_right _ _)

end Bridge
end LegalKernel
