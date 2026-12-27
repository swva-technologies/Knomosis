-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Bridge.Admissible — Workstream C.0
(`docs/dev_history/ethereum_integration_plan.md` §7.0).

The bridge-aware admissibility predicate
(`BridgeAdmissibleWith`) and entry point
(`apply_bridge_admissible_with`).

A deposit asks for more than `AdmissibleWith` does, because what makes it
right is not in the ledger's state:

  1. it comes from L1's record of deposits, and nothing else does;
  2. the ledger has not credited it before.

A third rule keeps the two bulk actions out of a deployment that settles
by one-step proofs.  `apply_bridge_admissible_with` takes the stronger
witness and also updates the `ExtendedState.bridge` field, via
`applyActionToBridgeState`.

The strict subset:
`BridgeAdmissibleWith verify P d es st →
 Authority.AdmissibleWith verify P d es st`
makes every Phase-3 / Phase-4-prelude / Phase-6 admissibility
theorem (replay protection, nonce uniqueness, etc.) lift
transparently to the bridge layer via the
`BridgeAdmissibleWith.toAdmissibleWith` projection.

This module is **not** part of the kernel TCB.  Bugs here would
weaken the guarantee that a deposit is credited once, but cannot violate any kernel invariant — every bridge
admissibility witness inherits the kernel's `AdmissibleWith` body
verbatim.

Coverage map:

  * §7.0a (WU C.0) — `BridgeAdmissibleWith`,
    `apply_bridge_admissible_with`, `applyActionToBridgeState`,
    `BridgeAdmissibleWith.toAdmissibleWith`.
  * §7.1.3 (WU C.1.3) — `apply_admissible_with_preserves_bridge`.
-/

import LegalKernel.Authority.BudgetGate
import LegalKernel.Authority.GovernanceGate
import LegalKernel.Authority.SwapGate
import LegalKernel.Authority.DealGate
import LegalKernel.Authority.PolicyTable
import LegalKernel.Bridge.State
import LegalKernel.Bridge.BridgeActor
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority
open LegalKernel.Governance

/-! ## applyActionToBridgeState

The bridge-side state-update helper.  For most actions this is the
identity (the bridge state is unchanged).  For `deposit` and
`depositWithFee`, the deposit-id is recorded in `consumed` with its
resource and the amount it credited.  For
`withdraw`, a new `PendingWithdrawal` entry is inserted at `nextWdId`
and the counter is bumped. -/

/-- The bridge-state effect of an action, with explicit per-action
    closure over the L2 log index.  Most actions are bridge-state-
    identity; only `deposit`, `depositWithFee`, and `withdraw` mutate
    it.

    Workstream GP closure: `.depositWithFee` also carries a `depositId`
    sourced from an L1 attestation; recording it in `consumed` is
    required to prevent bridge-aware replay of the same L1 deposit
    payload (`BridgeAdmissibleWith` conjunct 7 enforces freshness
    at admission time, and this function persists the consumption at
    apply time so subsequent admissions reject duplicates).  The
    `consumed` entry records the whole amount the deposit credited to
    L2 balances, so for `.depositWithFee` it is
    `userAmount + poolAmount`: the seed is a part of `poolAmount`. -/
def applyActionToBridgeState (bs : BridgeState) (action : Action)
    (position : Nat) : BridgeState :=
  match action with
  | .deposit r _recipient amount d =>
    bs.markConsumed d { resource := r, amount := amount }
  | .depositWithFee _recipient userAmount poolAmount d _seedAmount =>
    bs.markConsumed d { resource := 0, amount := userAmount + poolAmount }
  | .withdraw r _sender amount rcp maxFee =>
    bs.appendWithdrawal
      { resource    := r
        recipient   := rcp
        amount      := amount
        maxFee      := maxFee
        position    := position
        -- `appendWithdrawal` overwrites this with the key it inserts
        -- at; naming the same value here keeps the record readable at
        -- the construction site rather than leaving a placeholder.
        wdId        := bs.nextWdId }
  | _ => bs

/-- A `.depositWithFee` admission persists the `depositId` in
    `bridge.consumed`.  Companion to `applyActionToBridgeState`'s
    new `.depositWithFee` arm: the `consumed` cell becomes `true`,
    so any subsequent `.depositWithFee` (or `.deposit`) carrying
    the same `depositId` is rejected by `BridgeAdmissibleWith`'s
    deposit-id-uniqueness conjuncts. -/
@[simp] theorem applyActionToBridgeState_depositWithFee_consumed
    (bs : BridgeState) (recipient : ActorId) (userAmount poolAmount : Amount)
    (d : DepositId) (seedAmount : Amount) (idx : Nat) :
    (applyActionToBridgeState bs
      (.depositWithFee recipient userAmount poolAmount d seedAmount)
      idx).consumed.contains d = true := by
  unfold applyActionToBridgeState BridgeState.markConsumed
  simp

/-! ## BridgeAdmissibleWith

The §7.0 strengthened admissibility predicate: `AdmissibleWith` and three
rules of its own.  Of an action that is no deposit the first two ask only
that it does not claim to come from L1's record of them. -/

/-- The bridge-aware admissibility predicate (§7.0, plan AD.5, AD.8). -/
def BridgeAdmissibleWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (deploymentId : ByteArray)
    (es : ExtendedState) (st : LedgerAction) : Prop :=
  AdmissibleWith verify P deploymentId es st ∧
  -- (6) A deposit comes from L1's record of them, and nothing else does.
  -- So no signature and no entry of the queue can credit one.
  (st.origin = .deposited ↔ st.depositId?.isSome = true) ∧
  -- (7) It is credited once.
  (∀ id, st.depositId? = some id → es.bridge.consumed.contains id = false) ∧
  -- (8) A deployment that settles every step by the one-step proof never
  -- logs an action that proof cannot adjudicate: the write set of the bulk
  -- pair grows with the state, so no bounded bundle opens it and a false
  -- root over such a step could not be refuted (plan AD.5).
  (P.faultProofOnly = true → st.action.tag ∉ bulkTags)

/-- Projection: bridge admissibility implies kernel admissibility.
    Direct consequence of `BridgeAdmissibleWith`'s definition: the
    kernel-level `AdmissibleWith` is the first conjunct. -/
theorem BridgeAdmissibleWith.toAdmissibleWith
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray}
    {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st) :
    AdmissibleWith verify P d es st := h.1

/-- KR.1: bridge admissibility certifies the step's kernel transition.
    The law `st.action` runs, with its signer threaded in, is legal at
    `es.base`: conjunct 5 of `AdmissibleWith` is exactly its `pre`
    (KR.2), so the certificate is a projection of the witness. -/
def _root_.LegalKernel.Authority.LedgerAction.certify
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray} {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st) : CertifiedTransition es.base where
  t    := Action.toTransition st.action st.signer
  cert := ⟨h.1.2.2.1⟩

/-- KR.1: the certified transition is the one the step executes. -/
@[api] theorem _root_.LegalKernel.Authority.LedgerAction.certify_t
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray} {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st) :
    (LedgerAction.certify h).t = Action.toTransition st.action st.signer := rfl

/-- A deposit that is admitted has not been credited. -/
theorem BridgeAdmissibleWith.depositIdFresh
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray}
    {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st)
    {id : DepositId} (h_id : st.depositId? = some id) :
    es.bridge.consumed.contains id = false :=
  h.2.2.1 id h_id

/-- The policy authorised it, or it is a deposit. -/
theorem BridgeAdmissibleWith.authorized_or_deposit
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray}
    {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st) :
    P.authorized st.signer st.action ∨ st.depositId?.isSome = true := by
  by_cases h_origin : st.origin = .deposited
  · exact .inr (h.2.1.mp h_origin)
  · exact .inl (h.1.1 h_origin)

/-- **A fault-proof-only deployment admits no bulk action** (plan AD.5):
    projection of conjunct 8.  `FaultProof.bridgeAdmissible_adjudicable`
    restates it as `FaultProofAdjudicable`. -/
@[api] theorem BridgeAdmissibleWith.not_bulk_of_faultProofOnly
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray}
    {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st)
    (hfp : P.faultProofOnly = true) :
    st.action.tag ∉ bulkTags :=
  h.2.2.2 hfp

/-! ## apply_bridge_admissible_with

The bridge-aware entry point.  Calls the Phase-3 `apply_admissible_with`
on the underlying `AdmissibleWith` witness, then additionally
updates the `ExtendedState.bridge` field for `deposit` / `withdraw`
actions.  Non-bridge actions leave the bridge field unchanged
(`applyActionToBridgeState` is the identity on them). -/

/-- The bridge-aware single-step state advance.  Equivalent to
    `apply_admissible_with` on every field except `bridge`, which
    is updated via `applyActionToBridgeState`.

    `position` is the logical position of this signed action in
    the deployment's log.  The runtime layer (Phase 5) tracks it as
    `RuntimeState.logIndex`; for tests / unit-of-work proofs that
    don't need a meaningful index, callers pass `0`. -/
def apply_bridge_admissible_with
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (deploymentId : ByteArray)
    (es : ExtendedState) (st : LedgerAction)
    (position : Nat)
    (h : BridgeAdmissibleWith verify P deploymentId es st) :
    ExtendedState :=
  let es' := apply_admissible_with verify P deploymentId es st h.toAdmissibleWith
  { es' with bridge :=
      applyActionToBridgeState es.bridge st.action position }

/-! ## The runtime entry: admission, bridge state and budget gate -/

/-- **The state advance the runtime runs.**  It refuses an action the
    width gate, the top-up gate or the limits gate rejects, that the rooms, the swap
    rounds or the deals refuse, or whose signer cannot pay for it; otherwise it applies the action with
    `apply_bridge_admissible_with` and stores the new budgets
    (`Authority.nextBudgets`), rooms (`Authority.nextGovernance`),
    swap rounds (`Authority.nextSwaps`) and deals (`Authority.nextDeals`).

    `position` is where this action sits in the deployment's log.  A
    withdrawal records it, so L1 withdrawal proofs carry it too, and it
    fixes the turn votes are counted in. -/
def apply_bridge_admissible_with_budget
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : LedgerAction) (position : Nat)
    (h : BridgeAdmissibleWith verify P d es st) :
    Option ExtendedState :=
  if widthGate st es && topUpGate st.action st.signer es && limitsGate st (turnOf position) then
    (nextBudgets st.terms st.action st.signer es.budgets).bind fun budgets =>
      (nextGovernance (turnOf position) st.action st.signer es.governance).bind fun governance =>
        (nextSwaps (turnOf position) st.action st.signer es.base es.swaps).bind fun swaps =>
          (nextDeals (turnOf position) st.action st.signer es.deals).map fun deals =>
            { apply_bridge_admissible_with verify P d es st position h with
              budgets, governance, swaps, deals }
  else none

/-- **What an accepted step did.**  Every property of the runtime's
    state advance is read off this one characterisation: the gates
    held, the signer paid, the rooms, the swap rounds and the deals agreed, and the
    result is the unbudgeted step with the new budgets, rooms, swap rounds
    and deals stored. -/
theorem apply_bridge_admissible_with_budget_eq_some_iff
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray} {es es' : ExtendedState}
    {st : LedgerAction} {idx : Nat} {h : BridgeAdmissibleWith verify P d es st} :
    apply_bridge_admissible_with_budget verify P d es st idx h = some es' ↔
      widthGate st es = true ∧ topUpGate st.action st.signer es = true ∧
      limitsGate st (turnOf idx) = true ∧
      ∃ budgets, nextBudgets st.terms st.action st.signer es.budgets = some budgets ∧
      ∃ governance,
        nextGovernance (turnOf idx) st.action st.signer es.governance = some governance ∧
      ∃ swaps, nextSwaps (turnOf idx) st.action st.signer es.base es.swaps = some swaps ∧
      ∃ deals, nextDeals (turnOf idx) st.action st.signer es.deals = some deals ∧
        { apply_bridge_admissible_with verify P d es st idx h with
          budgets, governance, swaps, deals } = es' := by
  unfold apply_bridge_admissible_with_budget
  split <;> rename_i hg <;> simp only [Bool.and_eq_true] at hg
  · simp [hg, Option.bind_eq_some_iff]
  · simp only [reduceCtorEq, false_iff]
    exact fun hs => hg ⟨⟨hs.1, hs.2.1⟩, hs.2.2.1⟩

/-- An accepted step leaves every field but the budgets, rooms, swap rounds and deals where the
    unbudgeted step puts it. -/
theorem apply_bridge_admissible_with_budget_eq_with_budgets
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray} {es es' : ExtendedState}
    {st : LedgerAction} {idx : Nat} {h : BridgeAdmissibleWith verify P d es st}
    (hsuc : apply_bridge_admissible_with_budget verify P d es st idx h = some es') :
    es' = { apply_bridge_admissible_with verify P d es st idx h with
              budgets := es'.budgets, governance := es'.governance, swaps := es'.swaps,
              deals := es'.deals } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := apply_bridge_admissible_with_budget_eq_some_iff.mp hsuc
  rfl

/-! ## Pass-through preservation theorems (§7.1.3) -/

/-- §7.1.3 (WU C.1.3): the Phase-3 `apply_admissible_with` does NOT
    mutate the `bridge` field of `ExtendedState`.  Direct `rfl`:
    `apply_admissible_with`'s body uses `{ es with base := s' }` and
    `{ es'' with registry := … }` syntax, which preserves all other
    fields (including the new `bridge` field) by construction. -/
theorem apply_admissible_with_preserves_bridge
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : LedgerAction)
    (h : AdmissibleWith verify P d es st) :
    (apply_admissible_with verify P d es st h).bridge = es.bridge := rfl

/-- The Phase-3 `apply_admissible` (back-compat alias) likewise
    preserves the bridge field. -/
theorem apply_admissible_preserves_bridge
    (P : AuthorityPolicy) (es : ExtendedState) (st : LedgerAction)
    (h : Admissible P es st) :
    (apply_admissible P es st h).bridge = es.bridge := rfl

/-! ## §7.0a — Post-application bridge-state invariants

After a successful `apply_bridge_admissible_with` call, the
`bridge` field reflects the action's effect:

  * Deposit: the depositId IS in `consumed` (so a replay attempt
    fails conjunct 6).  Along a whole trace this is
    `Runtime.deposit_never_reapplied`: a malicious bridge cannot
    credit the same L1 deposit twice on L2.
  * Withdraw: a new `PendingWithdrawal` is at `nextWdId`, and
    `nextWdId` is bumped.  Closes the L2-withdraw-replay
    attack: distinct withdrawals get distinct ids.

These are the type-level statements that the bridge ledger
actually evolves under bridge-admissible application. -/

/-- §7.0a / audit-1: after `apply_bridge_admissible_with` of a
    `withdraw r sender amount rcp`, the post-state's
    `bridge.nextWdId` is exactly one greater than the pre-state's.
    Direct corollary: distinct withdrawals get distinct ids. -/
theorem withdraw_bumps_nextWdId
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (depId : ByteArray) (es : ExtendedState)
    (st : LedgerAction) (idx : Nat)
    (h : BridgeAdmissibleWith verify P depId es st)
    (r : ResourceId) (sender : ActorId) (amount : Amount)
    (rcp : EthAddress) (maxFee : Amount)
    (heq : st.action = .withdraw r sender amount rcp maxFee) :
    (apply_bridge_admissible_with verify P depId es st idx h).bridge.nextWdId =
    es.bridge.nextWdId + 1 := by
  unfold apply_bridge_admissible_with
  show (applyActionToBridgeState es.bridge st.action idx).nextWdId =
       es.bridge.nextWdId + 1
  rw [heq]
  rfl

end Bridge
end LegalKernel
