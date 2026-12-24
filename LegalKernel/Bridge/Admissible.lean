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

The existing kernel `Transition.pre` operates on `State`, not on
`ExtendedState` or `BridgeState`.  This means three new bridge-
specific preconditions have nowhere to live in the existing
`AdmissibleWith` predicate:

  1. **Deposit-id uniqueness** — `depositId ∉ es.bridge.consumed`
     for `Action.deposit`.
  2. **Registration first-time-only** — `KeyRegistry.lookup
     es.registry actor = none` for `Action.registerIdentity`.
  3. **Bridge-only authority** — `Action.deposit` /
     `Action.withdraw` (and `Action.registerIdentity`) must be
     signed by `bridgeActor` (which is the L1 → L2 translator's
     authority).

Workstream C.0 extends the `AdmissibleWith` predicate with three
extra conjuncts capturing these obligations, and defines a
`apply_bridge_admissible_with` entry point that consumes the
strengthened witness and additionally updates the
`ExtendedState.bridge` field via `applyActionToBridgeState`.

The strict subset:
`BridgeAdmissibleWith verify P d es st →
 Authority.AdmissibleWith verify P d es st`
makes every Phase-3 / Phase-4-prelude / Phase-6 admissibility
theorem (replay protection, nonce uniqueness, etc.) lift
transparently to the bridge layer via the
`BridgeAdmissibleWith.toAdmissibleWith` projection.

This module is **not** part of the kernel TCB.  Bugs here would
weaken the bridge's deposit-uniqueness or registration-uniqueness
guarantees but cannot violate any kernel invariant — every bridge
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
import LegalKernel.Authority.PolicyTable
import LegalKernel.Bridge.State
import LegalKernel.Bridge.BridgeActor
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority
open LegalKernel.Governance

/-! ## Bridge-only action classification

`Action.isBridgeOnly` is `true` exactly for the action constructors
that **must** be signed by the bridge actor — namely the
L1-attested actions: `registerIdentity` (first-time identity
registration) and `deposit` (L1 deposit credit).

`withdraw` is *not* bridge-only.  Withdrawals are user-initiated:
the L2 sender signs their own withdrawal, and the deployment's
per-actor authority policy authorises the action.  The bridge
records the resulting `PendingWithdrawal` entry into its ledger
via `applyActionToBridgeState`, but does NOT need to sign the
withdrawal itself.  Workstream-C audit-1 hardening removed
`withdraw` from this set after surfacing that the original
listing forced ALL withdrawals to be bridge-actor-signed via
conjunct 8 of `BridgeAdmissibleWith` — contradicting the
user-initiated flow.  See CLAUDE.md's audit-1 changelog. -/

/-- Predicate: the action is a bridge-attested L1 → L2 action that
    must be signed by the bridge actor.  Used by
    `BridgeAdmissibleWith` conjunct 8.  Returns `true` for:

      * `registerIdentity` — first-time bridge-attested identity
        registration.
      * `deposit` — bridge-attested L1 deposit credit.
      * `depositWithFee` — bridge-attested L1 deposit credit whose
        fee buys the recipient an action budget.

    Returns `false` for `withdraw` (user-initiated) and
    `topUpActionBudget` (user-initiated; user pays gas to refill
    their own action budget). -/
def Action.isBridgeOnly : Action → Bool
  | .registerIdentity _ _              => true
  | .deposit _ _ _ _                   => true
  | .depositWithFee _ _ _ _ _          => true
  | _                                  => false

/-- **Bridge-classification consistency invariant.**  Every
    `isBridgeOnly` action is bridge-authorised
    (`bridgeAuthorizedAction = true`).

    This is the load-bearing well-formedness guarantee that ties the
    two bridge classifiers together: `BridgeAdmissibleWith` conjunct 8
    REQUIRES an `isBridgeOnly` action to be bridge-actor-signed, while
    `bridgePolicy.authorized bridgeActor` reduces to
    `bridgeAuthorizedAction`.  Were any `isBridgeOnly` action NOT
    bridge-authorised, it would be *unadmittable under `bridgePolicy`*
    — bridge-signing is forced, yet the policy would reject it.  This
    theorem rules that out at the type level, so adding a new
    `isBridgeOnly` action without authorising it is a compile-time
    failure here rather than a silent dead-on-arrival action variant. -/
theorem bridgeAuthorizedAction_of_isBridgeOnly
    (action : Action) (h : Action.isBridgeOnly action = true) :
    bridgeAuthorizedAction action = true := by
  cases action <;> simp_all [Action.isBridgeOnly, bridgeAuthorizedAction]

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
    payload (`BridgeAdmissibleWith` conjunct 6b enforces freshness
    at admission time, and this function persists the consumption at
    apply time so subsequent admissions reject duplicates).  The
    `consumed` entry records the whole amount the deposit credited to
    L2 balances, so for `.depositWithFee` it is
    `userAmount + poolAmount`: the seed is a part of `poolAmount`. -/
def applyActionToBridgeState (bs : BridgeState) (action : Action)
    (l2LogIndex : Nat) : BridgeState :=
  match action with
  | .deposit r _recipient amount d =>
    bs.markConsumed d { resource := r, amount := amount }
  | .depositWithFee _recipient userAmount poolAmount d _seedAmount =>
    bs.markConsumed d { resource := 0, amount := userAmount + poolAmount }
  | .withdraw r _sender amount rcp =>
    bs.appendWithdrawal
      { resource    := r
        recipient   := rcp
        amount      := amount
        l2LogIndex  := l2LogIndex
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

The §7.0 strengthened admissibility predicate.  Inherits the five
`AdmissibleWith` conjuncts and adds four bridge-specific obligations.

Each new conjunct fires only on the relevant action variant:

  * Conjunct 6 (deposit-id uniqueness for `.deposit`) is vacuous
    for non-`deposit` actions.
  * Conjunct 6b (deposit-id uniqueness for `.depositWithFee`) is
    vacuous for non-`depositWithFee` actions.  Required by
    Workstream GP: a bridge-signed `.depositWithFee` carries an
    L1-attested `depositId`; without this conjunct the same payload
    could be admitted multiple times, re-crediting balances and
    re-granting budget on every replay.
  * Conjunct 7 (first-time registration) is vacuous for non-
    `registerIdentity` actions.
  * Conjunct 8 (bridge-only signer) only restricts the
    `isBridgeOnly` action variants
    (`.registerIdentity`, `.deposit`, `.depositWithFee`).
  * Conjunct 9 (fault-proof-only exclusion, plan AD.5) refuses the
    two bulk actions (`distributeOthers`, `proportionalDilute`, the
    `Authority.bulkTags`) when the deployment policy sets
    `faultProofOnly`; it is vacuous otherwise.

For non-bridge actions, `BridgeAdmissibleWith` collapses to the
underlying `AdmissibleWith` (via vacuous truth on each new
conjunct). -/

/-- The bridge-aware admissibility predicate.  Strengthens the
    Phase-3 `AdmissibleWith` with the bridge-specific obligations
    (§7.0 + Workstream GP) and the fault-proof-only exclusion (AD.5).
    Non-bridge actions discharge each bridge conjunct vacuously, so
    outside the bridge surface this predicate is `AdmissibleWith` plus,
    on a fault-proof-only policy, the refusal of the bulk kinds. -/
def BridgeAdmissibleWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (deploymentId : ByteArray)
    (es : ExtendedState) (st : LedgerAction) : Prop :=
  AdmissibleWith verify P deploymentId es st ∧
  -- (6) deposit-id uniqueness for `.deposit`:
  (∀ r recipient amount depositId,
    st.action = .deposit r recipient amount depositId →
    es.bridge.consumed.contains depositId = false) ∧
  -- (6b) deposit-id uniqueness for `.depositWithFee` (Workstream GP).
  -- Same uniqueness contract as (6), but for the depositWithFee
  -- constructor, which also carries a depositId.  Without this,
  -- the bridge-aware admission path would accept the same
  -- bridge-signed depositWithFee payload multiple times and
  -- re-credit user/pool balances + re-grant budget on each replay.
  (∀ recipient userAmount poolAmount depositId seedAmount,
    st.action = .depositWithFee recipient userAmount poolAmount depositId seedAmount →
    es.bridge.consumed.contains depositId = false) ∧
  -- (7) registration first-time-only:
  (∀ actor pk,
    st.action = .registerIdentity actor pk →
    es.registry[actor]? = none) ∧
  -- (8) bridge-only authority for bridge-emitted actions:
  (Action.isBridgeOnly st.action = true → st.signer = bridgeActor) ∧
  -- (9) fault-proof-only exclusion (plan AD.5).  A deployment that
  -- settles every step by the one-step fault proof must never log an
  -- action that proof cannot adjudicate: the bulk pair's write set
  -- grows with the state, so no bounded bundle opens it and a false
  -- root over such a step could not be refuted.  So it is refused at
  -- admission, on every policy that carries the flag (a `PolicyTable`
  -- with `faultProofOnly`, or any composition with one).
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

/-- The deposit-id-uniqueness conjunct for `.deposit`, projected. -/
theorem BridgeAdmissibleWith.depositIdFresh
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray}
    {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st)
    (r : ResourceId) (recipient : ActorId) (amount : Amount)
    (depositId : DepositId)
    (heq : st.action = .deposit r recipient amount depositId) :
    es.bridge.consumed.contains depositId = false :=
  h.2.1 r recipient amount depositId heq

/-- The deposit-id-uniqueness conjunct for `.depositWithFee`,
    projected (Workstream GP). -/
theorem BridgeAdmissibleWith.depositWithFeeIdFresh
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray}
    {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st)
    (recipient : ActorId) (userAmount poolAmount : Amount)
    (depositId : DepositId) (seedAmount : Amount)
    (heq : st.action = .depositWithFee recipient userAmount poolAmount depositId seedAmount) :
    es.bridge.consumed.contains depositId = false :=
  h.2.2.1 recipient userAmount poolAmount depositId seedAmount heq

/-- The first-time-registration conjunct, projected. -/
theorem BridgeAdmissibleWith.registrationFresh
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray}
    {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st)
    (actor : ActorId) (pk : PublicKey)
    (heq : st.action = .registerIdentity actor pk) :
    es.registry[actor]? = none :=
  h.2.2.2.1 actor pk heq

/-- The bridge-actor-signing conjunct, projected. -/
theorem BridgeAdmissibleWith.bridgeOnlySigner
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray}
    {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st)
    (hBridgeOnly : Action.isBridgeOnly st.action = true) :
    st.signer = bridgeActor :=
  h.2.2.2.2.1 hBridgeOnly

/-- **A fault-proof-only deployment admits no bulk action** (plan AD.5):
    projection of conjunct 9.  `FaultProof.bridgeAdmissible_adjudicable`
    restates it as `FaultProofAdjudicable`. -/
@[api] theorem BridgeAdmissibleWith.not_bulk_of_faultProofOnly
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray}
    {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st)
    (hfp : P.faultProofOnly = true) :
    st.action.tag ∉ bulkTags :=
  h.2.2.2.2.2 hfp

/-! ## apply_bridge_admissible_with

The bridge-aware entry point.  Calls the Phase-3 `apply_admissible_with`
on the underlying `AdmissibleWith` witness, then additionally
updates the `ExtendedState.bridge` field for `deposit` / `withdraw`
actions.  Non-bridge actions leave the bridge field unchanged
(`applyActionToBridgeState` is the identity on them). -/

/-- The bridge-aware single-step state advance.  Equivalent to
    `apply_admissible_with` on every field except `bridge`, which
    is updated via `applyActionToBridgeState`.

    `l2LogIndex` is the logical position of this signed action in
    the deployment's log.  The runtime layer (Phase 5) tracks it as
    `RuntimeState.logIndex`; for tests / unit-of-work proofs that
    don't need a meaningful index, callers pass `0`. -/
def apply_bridge_admissible_with
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (deploymentId : ByteArray)
    (es : ExtendedState) (st : LedgerAction)
    (l2LogIndex : Nat)
    (h : BridgeAdmissibleWith verify P deploymentId es st) :
    ExtendedState :=
  let es' := apply_admissible_with verify P deploymentId es st h.toAdmissibleWith
  { es' with bridge :=
      applyActionToBridgeState es.bridge st.action l2LogIndex }

/-! ## The runtime entry: admission, bridge state and budget gate -/

/-- **The state advance the runtime runs.**  It refuses an action the
    width gate, the top-up gate or the limits gate rejects, that the rooms refuse, or
    whose signer cannot pay for it; otherwise it applies the action with
    `apply_bridge_admissible_with` and stores the new budgets
    (`Authority.nextBudgets`) and rooms (`Authority.nextGovernance`).

    `l2LogIndex` is where this action sits in the deployment's log.  A
    withdrawal records it, so L1 withdrawal proofs carry it too, and it
    fixes the turn votes are counted in. -/
def apply_bridge_admissible_with_budget
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : LedgerAction) (l2LogIndex : Nat)
    (h : BridgeAdmissibleWith verify P d es st) :
    Option ExtendedState :=
  if widthGate st es && topUpGate st.action st.signer es && limitsGate st (turnOf l2LogIndex) then
    (nextBudgets st.terms st.action st.signer es.budgets).bind fun budgets =>
      (nextGovernance (turnOf l2LogIndex) st.action st.signer es.governance).map fun governance =>
        { apply_bridge_admissible_with verify P d es st l2LogIndex h with
            budgets := budgets, governance := governance }
  else none

/-- **What an accepted step did.**  Every property of the runtime's
    state advance is read off this one characterisation: the gates
    held, the signer paid, the rooms agreed, and the result is the
    unbudgeted step with the new budgets and rooms stored. -/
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
        { apply_bridge_admissible_with verify P d es st idx h with
            budgets := budgets, governance := governance } = es' := by
  unfold apply_bridge_admissible_with_budget
  split <;> rename_i hg <;> simp only [Bool.and_eq_true] at hg
  · simp [hg, Option.bind_eq_some_iff]
  · simp only [reduceCtorEq, false_iff]
    exact fun hs => hg ⟨⟨hs.1, hs.2.1⟩, hs.2.2.1⟩

/-- An accepted step leaves every field but the budgets and rooms where the
    unbudgeted step puts it. -/
theorem apply_bridge_admissible_with_budget_eq_with_budgets
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray} {es es' : ExtendedState}
    {st : LedgerAction} {idx : Nat} {h : BridgeAdmissibleWith verify P d es st}
    (hsuc : apply_bridge_admissible_with_budget verify P d es st idx h = some es') :
    es' = { apply_bridge_admissible_with verify P d es st idx h with
              budgets := es'.budgets, governance := es'.governance } := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := apply_bridge_admissible_with_budget_eq_some_iff.mp hsuc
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
    (rcp : EthAddress)
    (heq : st.action = .withdraw r sender amount rcp) :
    (apply_bridge_admissible_with verify P depId es st idx h).bridge.nextWdId =
    es.bridge.nextWdId + 1 := by
  unfold apply_bridge_admissible_with
  show (applyActionToBridgeState es.bridge st.action idx).nextWdId =
       es.bridge.nextWdId + 1
  rw [heq]
  rfl

end Bridge
end LegalKernel
