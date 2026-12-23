-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Bridge.PoolDrainBound — Workstream GP.7.3 (+ GP.7.5 core):
the per-step facts of the gas-pool drain bound.

  * A step signed by `gasPoolActor` and authorised by the gas-pool
    authority discipline (GP.7.2) lowers the pool's balance at a gas leg
    (`ResourceId 0` = ETH, `ResourceId 1` = BOLD) by at most `legCap`
    (`pool_signed_step_drain_le`), and the two legs are independent
    accounting domains (`per_resource_pool_independence`).
  * A step whose action satisfies the decidable
    `Action.doesNotDebitPoolAt` does not lower the pool at all
    (`pool_nondecreasing_of_does_not_debit`, a case of
    `balance_nondecreasing_of_not_debited`: a step lowers only the
    balances in its `Action.debits`).
  * Both lift onto the budget-gated bridge entry the runtime executes
    (`pool_signed_step_drain_le_budget`,
    `pool_nondecreasing_of_does_not_debit_budget`).
  * A step that does not debit the pool keeps its ETH at least equal to
    what all unspent budgets were sold for (`pool_covers_budget_step`).

`Bridge/RuntimePoolDrain.lean` folds the step bound over a runtime trace
(`pool_drain_bounded_on_runtime_trace`, the GP.7.3 headline).

## Why the bound rests on the AuthorityPolicy, not the LocalPolicy

The bare `LocalPolicy` (`gasPoolPolicy`) is *sender-blind* (the kernel
`transfer` law debits the action's `sender`, not the signer) and
subject to the *LP.7 meta-action exemption*, so the per-step facts are
stated in terms of the complementary `gasPoolAuthorityPolicy`.  For
signers other than the pool, `doesNotDebitPoolAt` is the deployment's
`sender = signer` discipline: under `AuthorityPolicy.unrestricted` an
arbitrary actor could drain the pool, which is why the runtime bound
assumes `PoolGuardedPolicy`.

## A note on the arithmetic helpers

`omega` cannot atomise `Amount`-typed (`= Nat`) terms — the same
limitation `Laws.Transfer`'s `transfer_arithmetic` works around — so the
linear algebra is discharged through small `Nat`-parameter helper lemmas
applied to the `Amount`-valued balances.

This module is **not** part of the kernel TCB.
-/

import LegalKernel.Bridge.BridgeActor
import LegalKernel.Bridge.GasPoolPolicy
import LegalKernel.Bridge.Admissible
import LegalKernel.Authority.SignedAction
import LegalKernel.Laws.Transfer
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority

/-! ## `Nat`-arithmetic helpers

`omega` does not surface `Amount`-typed (`= Nat`) atoms, so the linear
algebra of the drain bound is discharged here over explicit `Nat`
parameters and applied to the `Amount` balances at the call sites (the
`Laws.Transfer.transfer_arithmetic` pattern). -/

/-- A debit of `amount ≤ bal` capped at `amount ≤ cap` leaves at least
    `bal − cap` behind: `bal ≤ (bal − amount) + cap`.  The per-step
    leg drain inequality, over `Nat`. -/
private theorem drain_eth_step_arith
    (bal amount cap : Nat) (h1 : amount ≤ bal) (h2 : amount ≤ cap) :
    bal ≤ bal - amount + cap := by omega

/-! ## Per-leg cap selector -/

/-- The per-action drain cap for resource `r`: `maxDrainPerActionEth`
    for the ETH leg (`r = 0`), `maxDrainPerActionBold` otherwise.  Only
    the two gas legs `{0, 1}` are meaningful; the `else` branch is never
    reached by an authorised pool transfer (which is on `0` or `1`). -/
def legCap (mEth mBold : Amount) (r : ResourceId) : Amount :=
  if r = 0 then mEth else mBold

/-- `legCap` on the ETH leg is the ETH cap. -/
@[simp] theorem legCap_zero (mEth mBold : Amount) : legCap mEth mBold 0 = mEth := rfl

/-- `legCap` on the BOLD leg is the BOLD cap. -/
@[simp] theorem legCap_one (mEth mBold : Amount) : legCap mEth mBold 1 = mBold := by
  simp [legCap]

/-! ## Generic non-decrease infrastructure

These resource/actor-generic facts feed both the per-step drain bound
(`gasPoolActor`-signed steps) and the exhaustive external discharge. -/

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

/-! ## Decomposing the gas-pool authority restriction -/

/-- An action authorised for `gasPoolActor` by `gasPoolActorAuthorized`
    is a `transfer` from `gasPoolActor` to `sequencerActor`, capped per
    leg: either resource `0` with amount `≤ mEth`, or resource `1` with
    amount `≤ mBold`. -/
theorem gasPoolActorAuthorized_gasPool_imp_transfer
    (mEth mBold : Amount) (action : Action)
    (h : gasPoolActorAuthorized mEth mBold gasPoolActor action) :
    ∃ r sender receiver amount, action = .transfer r sender receiver amount ∧
      ((r = 0 ∧ sender = gasPoolActor ∧ receiver = sequencerActor ∧ amount ≤ mEth) ∨
       (r = 1 ∧ sender = gasPoolActor ∧ receiver = sequencerActor ∧ amount ≤ mBold)) := by
  simp only [gasPoolActorAuthorized, if_pos] at h
  cases action
  case transfer r sender receiver amount =>
    exact ⟨r, sender, receiver, amount, rfl, h⟩
  all_goals exact (h : False).elim

/-! ## Pool-transfer leg arithmetic

A `gasPoolActor → sequencerActor` transfer over resource `r` debits the
pool by `amount` on leg `r` and leaves every other leg untouched.  These
two facts are the per-leg ingredients of the drain bound and the two-leg
independence theorems. -/

/-- A pool transfer over resource `r` reads back as a debit on the SAME
    leg: the pool's leg-`r` balance falls by exactly `amount` (the credit
    lands on `sequencerActor ≠ gasPoolActor`). -/
theorem getBalance_pool_transfer_self_leg
    (s : State) (r : ResourceId) (amount : Amount) :
    getBalance ((Laws.transfer r gasPoolActor sequencerActor amount).apply_impl s)
        r gasPoolActor = getBalance s r gasPoolActor - amount := by
  simp only [Laws.transfer]
  rw [getBalance_setBalance_other _ r r sequencerActor gasPoolActor _
        (Or.inr sequencerActor_ne_gasPoolActor)]
  rw [getBalance_setBalance_same]

/-- A pool transfer over resource `r` leaves every OTHER leg `rRead ≠ r`
    of the pool untouched (per-resource locality).  This is the engine of
    the two-leg independence theorems. -/
theorem getBalance_pool_transfer_other_leg
    (s : State) (r rRead : ResourceId) (amount : Amount) (hne : r ≠ rRead) :
    getBalance ((Laws.transfer r gasPoolActor sequencerActor amount).apply_impl s)
        rRead gasPoolActor = getBalance s rRead gasPoolActor := by
  simp only [Laws.transfer]
  rw [getBalance_setBalance_other _ r rRead sequencerActor gasPoolActor _ (Or.inl hne)]
  rw [getBalance_setBalance_other _ r rRead gasPoolActor gasPoolActor _ (Or.inl hne)]

/-! ## The per-step drain bound (per-resource)

A single admitted `gasPoolActor`-signed step decreases the pool's
balance at any leg `rLeg` by at most `legCap mEth mBold rLeg`.  Either
the authorised transfer is on `rLeg` (debit `≤` that leg's cap) or on the
other leg (no change to `rLeg`). -/

/-- **Per-step drain bound (any leg).**  For an admitted step signed by
    `gasPoolActor` whose action is authorised by `gasPoolActorAuthorized`,
    the pre-state pool balance at leg `rLeg` is at most the post-state
    balance plus `legCap mEth mBold rLeg`. -/
theorem pool_signed_step_drain_le
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (mEth mBold : Amount) (rLeg : ResourceId)
    (h : AdmissibleWith verify P d es st)
    (hsigner : st.signer = gasPoolActor)
    (hauth : gasPoolActorAuthorized mEth mBold gasPoolActor st.action) :
    getBalance es.base rLeg gasPoolActor ≤
      getBalance (apply_admissible_with verify P d es st h).base rLeg gasPoolActor
        + legCap mEth mBold rLeg := by
  have hpre : (Action.toTransition st.action st.signer).pre es.base := h.2.2.2.1
  obtain ⟨r, sender, receiver, amount, hst, hdisj⟩ :=
    gasPoolActorAuthorized_gasPool_imp_transfer mEth mBold st.action hauth
  rw [apply_admissible_with_base, hst, hsigner]
  rw [hst] at hpre
  have hpreT : (Laws.transfer r sender receiver amount).pre es.base := hpre
  show getBalance es.base rLeg gasPoolActor ≤
    getBalance (step_impl es.base (Laws.transfer r sender receiver amount)) rLeg gasPoolActor
      + legCap mEth mBold rLeg
  unfold step_impl
  rw [if_pos hpreT]
  -- Resolve the authorised transfer's sender / receiver.
  have hsr : sender = gasPoolActor ∧ receiver = sequencerActor := by
    rcases hdisj with ⟨_, hs, hr, _⟩ | ⟨_, hs, hr, _⟩ <;> exact ⟨hs, hr⟩
  obtain ⟨hs, hrcv⟩ := hsr; subst hs; subst hrcv
  by_cases hrr : rLeg = r
  · -- bounding the same leg the transfer drains
    subst hrr
    rw [getBalance_pool_transfer_self_leg es.base rLeg amount]
    have hbal : amount ≤ getBalance es.base rLeg gasPoolActor := hpreT.1
    have hcap : amount ≤ legCap mEth mBold rLeg := by
      rcases hdisj with ⟨hr0, _, _, ha⟩ | ⟨hr1, _, _, ha⟩
      · rw [hr0]; simpa using ha
      · rw [hr1]; simpa using ha
    exact drain_eth_step_arith _ amount (legCap mEth mBold rLeg) hbal hcap
  · -- bounding the other leg: the pool's `rLeg` balance is untouched
    rw [getBalance_pool_transfer_other_leg es.base r rLeg amount (fun he => hrr he.symm)]
    exact Nat.le_add_right _ _

/-- **Per-step ETH-leg drain bound.**  The `rLeg = 0` specialisation of
    `pool_signed_step_drain_le`. -/
theorem pool_signed_step_drain_le_eth
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (mEth mBold : Amount)
    (h : AdmissibleWith verify P d es st)
    (hsigner : st.signer = gasPoolActor)
    (hauth : gasPoolActorAuthorized mEth mBold gasPoolActor st.action) :
    getBalance es.base 0 gasPoolActor ≤
      getBalance (apply_admissible_with verify P d es st h).base 0 gasPoolActor + mEth := by
  have := pool_signed_step_drain_le verify P d es st mEth mBold 0 h hsigner hauth
  simpa using this

/-- **Per-step BOLD-leg drain bound.**  The `rLeg = 1` specialisation of
    `pool_signed_step_drain_le`. -/
theorem pool_signed_step_drain_le_bold
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (mEth mBold : Amount)
    (h : AdmissibleWith verify P d es st)
    (hsigner : st.signer = gasPoolActor)
    (hauth : gasPoolActorAuthorized mEth mBold gasPoolActor st.action) :
    getBalance es.base 1 gasPoolActor ≤
      getBalance (apply_admissible_with verify P d es st h).base 1 gasPoolActor + mBold := by
  have := pool_signed_step_drain_le verify P d es st mEth mBold 1 h hsigner hauth
  simpa using this

/-! ## Two-leg independence (GP.7.5 core)

The two gas legs are independent accounting domains: a pool transfer on
one leg leaves the other leg's pool balance EXACTLY unchanged.  These
follow from the per-resource locality of `transfer`. -/

/-- **ETH leg independent of BOLD actions.**  A pool transfer over the
    BOLD leg (`resource 1`) leaves the pool's ETH-leg (`resource 0`)
    balance unchanged. -/
theorem pool_balance_eth_leg_independent_of_bold_actions
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (amount : Amount)
    (h : AdmissibleWith verify P d es st)
    (hsigner : st.signer = gasPoolActor)
    (hst : st.action = .transfer 1 gasPoolActor sequencerActor amount)
    (hpre : (Laws.transfer 1 gasPoolActor sequencerActor amount).pre es.base) :
    getBalance (apply_admissible_with verify P d es st h).base 0 gasPoolActor =
      getBalance es.base 0 gasPoolActor := by
  rw [apply_admissible_with_base, hst, hsigner]
  show getBalance (step_impl es.base (Laws.transfer 1 gasPoolActor sequencerActor amount))
        0 gasPoolActor = getBalance es.base 0 gasPoolActor
  unfold step_impl
  rw [if_pos hpre]
  exact getBalance_pool_transfer_other_leg es.base 1 0 amount (by decide)

/-- **BOLD leg independent of ETH actions.**  A pool transfer over the
    ETH leg (`resource 0`) leaves the pool's BOLD-leg (`resource 1`)
    balance unchanged. -/
theorem pool_balance_bold_leg_independent_of_eth_actions
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (amount : Amount)
    (h : AdmissibleWith verify P d es st)
    (hsigner : st.signer = gasPoolActor)
    (hst : st.action = .transfer 0 gasPoolActor sequencerActor amount)
    (hpre : (Laws.transfer 0 gasPoolActor sequencerActor amount).pre es.base) :
    getBalance (apply_admissible_with verify P d es st h).base 1 gasPoolActor =
      getBalance es.base 1 gasPoolActor := by
  rw [apply_admissible_with_base, hst, hsigner]
  show getBalance (step_impl es.base (Laws.transfer 0 gasPoolActor sequencerActor amount))
        1 gasPoolActor = getBalance es.base 1 gasPoolActor
  unfold step_impl
  rw [if_pos hpre]
  exact getBalance_pool_transfer_other_leg es.base 0 1 amount (by decide)

/-- **Per-resource pool independence (combined).**  The two gas legs are
    separate accounting domains: an authorised pool transfer on one leg
    leaves the pool's balance on the other leg exactly unchanged.  Stated
    over the raw transfer law (the kernel effect both admitted-step forms
    reduce to), parameterised by the leg the transfer is over. -/
theorem per_resource_pool_independence
    (rTransfer rOther : ResourceId) (s : State) (amount : Amount)
    (hne : rTransfer ≠ rOther) :
    getBalance ((Laws.transfer rTransfer gasPoolActor sequencerActor amount).apply_impl s)
        rOther gasPoolActor = getBalance s rOther gasPoolActor :=
  getBalance_pool_transfer_other_leg s rTransfer rOther amount hne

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

/-! ## The pool, for a signer that is not the pool -/

/-- The action does not debit `gasPoolActor` at leg `rLeg`.  A sweep of
    the swap reserves always qualifies: bridge admission pins the account
    it debits to the reserve, and it credits the pool. -/
def Action.doesNotDebitPoolAt (rLeg : ResourceId) (signer : ActorId) (action : Action) : Prop :=
  match action with
  | .reclaimAmmReserves .. => True
  | _ => (rLeg, gasPoolActor) ∉ action.debits signer

/-- `Action.doesNotDebitPoolAt` is decidable. -/
instance Action.doesNotDebitPoolAt_decidable
    (rLeg : ResourceId) (signer : ActorId) (action : Action) :
    Decidable (Action.doesNotDebitPoolAt rLeg signer action) := by
  unfold Action.doesNotDebitPoolAt
  cases action <;> infer_instance

/-- **External non-interference.**  An admitted step whose action
    satisfies `doesNotDebitPoolAt` does not lower `gasPoolActor`'s
    balance at leg `rLeg`. -/
theorem pool_nondecreasing_of_does_not_debit
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (rLeg : ResourceId)
    (h : BridgeAdmissibleWith verify P d es st)
    (hsafe : Action.doesNotDebitPoolAt rLeg st.signer st.action) :
    getBalance es.base rLeg gasPoolActor ≤
      getBalance (apply_admissible_with verify P d es st h.toAdmissibleWith).base
        rLeg gasPoolActor := by
  rw [apply_admissible_with_base]
  apply balance_nondecreasing_of_not_debited
  have hreclaim := h.reclaimGate
  revert hsafe hreclaim
  cases st.action with
  | reclaimAmmReserves r amount reserveActor poolActor =>
      intro _ hreclaim
      rw [Action.debits, (hreclaim r amount reserveActor poolActor rfl).1]
      simp [ammReserveActor, gasPoolActor]
  | _ => exact fun hsafe _ => hsafe

/-! ## Lift onto the entry the runtime runs

`apply_bridge_admissible_with_budget` returns the kernel step's balances:
beyond it, it writes only the budgets and the bridge ledger. -/

/-- An accepted step's kernel state is the kernel step's. -/
theorem apply_bridge_admissible_with_budget_base_eq_apply
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (idx : Nat) (h : BridgeAdmissibleWith verify P d es st)
    {es' : ExtendedState}
    (hsuc : apply_bridge_admissible_with_budget verify P d es st idx h = some es') :
    es'.base = (apply_admissible_with verify P d es st h.toAdmissibleWith).base := by
  rw [apply_bridge_admissible_with_budget_eq_with_budgets hsuc]
  rfl

/-- **Per-step drain bound over the runtime entry.**  An accepted step
    signed by `gasPoolActor` and authorised by `gasPoolActorAuthorized`
    lowers the pool's leg-`rLeg` balance by at most `legCap`. -/
theorem pool_signed_step_drain_le_budget
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (mEth mBold : Amount) (rLeg : ResourceId) (idx : Nat)
    (h : BridgeAdmissibleWith verify P d es st)
    {es' : ExtendedState}
    (hsuc : apply_bridge_admissible_with_budget verify P d es st idx h = some es')
    (hsigner : st.signer = gasPoolActor)
    (hauth : gasPoolActorAuthorized mEth mBold gasPoolActor st.action) :
    getBalance es.base rLeg gasPoolActor ≤
      getBalance es'.base rLeg gasPoolActor + legCap mEth mBold rLeg := by
  rw [apply_bridge_admissible_with_budget_base_eq_apply verify P d es st idx h hsuc]
  exact pool_signed_step_drain_le verify P d es st mEth mBold rLeg h.toAdmissibleWith hsigner hauth

/-- **External non-interference over the runtime entry.**  An accepted
    step whose action satisfies `doesNotDebitPoolAt` does not lower the
    pool's leg-`rLeg` balance. -/
theorem pool_nondecreasing_of_does_not_debit_budget
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (rLeg : ResourceId) (idx : Nat)
    (h : BridgeAdmissibleWith verify P d es st)
    {es' : ExtendedState}
    (hsuc : apply_bridge_admissible_with_budget verify P d es st idx h = some es')
    (hsafe : Action.doesNotDebitPoolAt rLeg st.signer st.action) :
    getBalance es.base rLeg gasPoolActor ≤ getBalance es'.base rLeg gasPoolActor := by
  rw [apply_bridge_admissible_with_budget_base_eq_apply verify P d es st idx h hsuc]
  exact pool_nondecreasing_of_does_not_debit verify P d es st rLeg h hsafe

/-! ## The pool holds what the budgets were sold for -/

/-- An action that sells budget pays the pool for it: the pool's ETH
    grows by at least `weiPerBudgetUnit` for each unit credited.
    Strategy: only a deposit's fee and a top-up credit any.  The first
    mints the pool `poolAmount - seedAmount` wei and credits that
    amount's whole gwei; the second transfers the exact price from a
    signer the top-up gate requires not to be the pool. -/
theorem pool_paid_for_credit
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (h : AdmissibleWith verify P d es st)
    (hgate : topUpGate st.action st.signer es = true)
    (hsold : budgetCredit st.action ≠ none) :
    getBalance es.base 0 gasPoolActor + weiPerBudgetUnit * budgetCreditTotal st.action ≤
      getBalance (apply_admissible_with verify P d es st h).base 0 gasPoolActor := by
  have hpre : (Action.toTransition st.action st.signer).pre es.base := h.2.2.2.1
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

/-- The step of the coverage invariant, over `Nat`. -/
private theorem covers_arith (w b b' g pool pool' : Nat) (hb : b' ≤ b + g)
    (hcov : w * b ≤ pool) (hpaid : pool + w * g ≤ pool') : w * b' ≤ pool' := by
  have := Nat.mul_le_mul_left w hb
  rw [Nat.mul_add] at this
  omega

/-- **The pool keeps covering the budgets** (RX.10).  If the pool's ETH
    is worth at least the sum of all unspent budgets, it still is after
    any accepted step that does not debit the pool.  The steps that do
    are the pool's own capped payouts to the sequencer. -/
@[api] theorem pool_covers_budget_step
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (idx : Nat) (h : BridgeAdmissibleWith verify P d es st)
    {es' : ExtendedState}
    (hsuc : apply_bridge_admissible_with_budget verify P d es st idx h = some es')
    (hsafe : Action.doesNotDebitPoolAt 0 st.signer st.action)
    (hcov : weiPerBudgetUnit * es.budgets.total ≤ getBalance es.base 0 gasPoolActor) :
    weiPerBudgetUnit * es'.budgets.total ≤ getBalance es'.base 0 gasPoolActor := by
  obtain ⟨_, hgate, b, hb, _, _, hes⟩ := apply_bridge_admissible_with_budget_eq_some_iff.mp hsuc
  have hbud : es'.budgets = b := by rw [← hes]
  rw [hbud]
  refine covers_arith _ _ _ _ _ _ (total_nextBudgets_le hb) hcov ?_
  by_cases hsold : budgetCredit st.action = none
  · have h0 : budgetCreditTotal st.action = 0 := by simp [budgetCreditTotal, hsold]
    rw [h0, Nat.mul_zero, Nat.add_zero]
    exact pool_nondecreasing_of_does_not_debit_budget verify P d es st 0 idx h hsuc hsafe
  · rw [apply_bridge_admissible_with_budget_base_eq_apply verify P d es st idx h hsuc]
    exact pool_paid_for_credit verify P d es st h.toAdmissibleWith hgate hsold

end Bridge
end LegalKernel
