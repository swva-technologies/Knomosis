-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Events.Extract — `extractEvents : LogEntry → List Event`.

Phase 5 WU 5.6.  Defines the deployment-supplied `extractEvents`
function that derives the per-action `Event` list from a
`(preState, signedAction, postState)` triple.  Implementation is
deterministic: equal inputs produce equal output event lists, and
two replays of the same log produce identical event streams
(Genesis Plan §8.9.1 / §8.9.2).

`extractEvents` enumerates the `Action` constructors and emits zero
or more events per action; the table shows the core ones.  **All balance-event emission is
*delta-filtered*: events fire only when a probed balance actually
changed.**  This means a self-transfer (sender = receiver,
preserving the actor's balance) emits no balance events, and a
`distributeOthers` with `amount = 0` emits no events at all.

| Action constructor      | Events emitted (when balance changed)                                          |
|-------------------------|--------------------------------------------------------------------------------|
| `transfer r s r' a`     | `balanceChanged r s` (if s changed) + `balanceChanged r r'` (if r' changed); from `gasPoolActor` to `sequencerActor` also `gasPoolClaim r r' δ` (δ = what left the pool, if > 0) |
| `mint r to a`           | `balanceChanged r to` (if to's balance changed)                                |
| `burn r fr a`           | `balanceChanged r fr` (if fr's balance changed)                                |
| `freezeResource r`      | (no event — kernel-level no-op)                                                |
| `replaceKey actor key`  | `identityRegistered actor key` (always, unconditionally)                       |
| `reward r to a`         | `balanceChanged r to` (if to's balance changed) + `rewardIssued r to a` (always) |
| `distributeOthers r e a`| one `balanceChanged` per affected actor whose balance changed                  |
| `proportionalDilute …`  | one `balanceChanged` per affected actor whose balance changed                  |

Plus a `nonceAdvanced signer old new` event for every successfully
applied action (every admissible signed action advances the
signer's nonce by 1).  This event always fires, regardless of
whether any balances changed — so indexers can rely on at least one
event per applied action (`extractEvents_nonempty`).

This module is **not** part of the trusted computing base.  Bugs
here produce wrong event observations, but cannot violate any
kernel invariant.  In particular: an `extractEvents` that emitted
the wrong actor in `balanceChanged` would mislead an indexer, but
the kernel's `getBalance` queries still produce correct answers; the
wrong event is a *deployment-level* observability bug, not a kernel
bug.
-/

import LegalKernel.Authority.BudgetGate
import LegalKernel.Bridge.AddressBook
import LegalKernel.Events.Types

open Std

namespace LegalKernel
namespace Events

open LegalKernel.Authority

/-! ## extractEvents

The function takes the pre-application `ExtendedState`, the
`SignedAction` that was applied, and the post-application
`ExtendedState`.  It returns a list of events in the order they
should be observed.

Determinism: every branch is a closed expression in the inputs (no
IO, no mutation), so `extractEvents` is a function and trivially
deterministic. -/

/-- Iterate over a list, emitting one `balanceChanged` event per
    actor whose pre-balance differs from its post-balance at
    resource `r`.  Used by the multi-actor laws
    (`distributeOthers`, `proportionalDilute`).

    The `actors` list is the set of actors potentially touched; we
    filter to only those whose balance actually changed (so a
    `distributeOthers` with `amount = 0` emits no events). -/
def balanceChangeEvents
    (preState postState : LegalKernel.State) (r : ResourceId)
    (actors : List ActorId) : List Event :=
  actors.filterMap (fun a =>
    let oldV := LegalKernel.getBalance preState  r a
    let newV := LegalKernel.getBalance postState r a
    if oldV != newV then some (.balanceChanged r a oldV newV) else none)

/-- The actors a Phase-5 multi-actor law (`distributeOthers` /
    `proportionalDilute`) affects: exactly the recipients the two laws
    fold over.

    **This reads `Laws.bulkRecipients` rather than re-deriving the
    set.**  It used to spell its own filter —
    `(bm.toList.map (·.1)).filter (· ≠ excluded)` — which was a fourth
    independent copy of the recipient rule alongside both laws'
    `apply_impl`s and the fault proof's `Action.stateWriteCells`.  The
    events it produced stayed correct only because
    `balanceChangeEvents` re-checks `oldV != newV` downstream and
    silently dropped the surplus; a divergence would therefore have
    been invisible here and shown up somewhere else.  Now the two
    cannot diverge, and the downstream delta filter is a second line
    rather than the only one.

    **AR.13.5 / m-6 note.**  Returns *pre-state* recipients only.  If a
    future law introduces new actors at a resource via
    `distributeOthers` / `proportionalDilute` (i.e. credits an actor
    with no live balance cell), those gained-only actors would NOT
    surface here, and the corresponding `balanceChanged` events would
    not be emitted.  No current law triggers this: both bulk laws fold
    `Laws.bulkRecipients`, which is a sub-list of the pre-state's
    entries.  The hazard stands for any new-actor-introducing law,
    which would need a separate pass over the post-state actor set or
    would have to make this helper consume both states and union the
    sets. -/
def affectedActors
    (preState : LegalKernel.State) (r : ResourceId) (excluded : ActorId) :
    List ActorId :=
  (Laws.bulkRecipients preState r excluded).map (·.1)

/-- The per-action event list, ignoring the nonce-advance event
    (which is uniformly emitted by `extractEvents`). -/
def actionEvents
    (preState postState : LegalKernel.State) (action : Action) : List Event :=
  match action with
  | .transfer r s r' _a =>
    let s_old  := LegalKernel.getBalance preState  r s
    let s_new  := LegalKernel.getBalance postState r s
    let r_old  := LegalKernel.getBalance preState  r r'
    let r_new  := LegalKernel.getBalance postState r r'
    -- Filter zero-delta events: a self-transfer (sender == receiver,
    -- where the §4.11 self-transfer fix preserves the actor's balance)
    -- emits no balance events.  An indexer that needs to observe the
    -- "an action happened" beat picks it up via the always-emitted
    -- nonceAdvanced event.
    let evS := if s_old != s_new then [.balanceChanged r s s_old s_new] else []
    let evR := if r_old != r_new then [.balanceChanged r r' r_old r_new] else []
    -- The gas-pool drain (GP.7): the sequencer claiming accrued gas from
    -- the pool is an ordinary transfer that `gasPoolPolicy` permits, and
    -- it is the event the indexer's pool view drains on (tag 18).
    -- Emitted for exactly what left the pool, so a refused transfer (a
    -- no-op step) emits nothing.
    let evClaim :=
      if s == Bridge.gasPoolActor && r' == Bridge.sequencerActor && s_new < s_old then
        [.gasPoolClaim r r' (s_old - s_new)]
      else []
    evS ++ evR ++ evClaim
  | .mint r to _a =>
    let oldV := LegalKernel.getBalance preState  r to
    let newV := LegalKernel.getBalance postState r to
    if oldV != newV then [.balanceChanged r to oldV newV] else []
  | .burn r fr _a =>
    let oldV := LegalKernel.getBalance preState  r fr
    let newV := LegalKernel.getBalance postState r fr
    if oldV != newV then [.balanceChanged r fr oldV newV] else []
  | .freezeResource _r =>
    []  -- kernel-level no-op; commitment to not mutate balances
  | .replaceKey actor newKey =>
    [.identityRegistered actor newKey]
  | .reward r to amt =>
    -- Phase-6 incentive-integration amendment: emit BOTH the
    -- delta-filtered `balanceChanged` (kernel-level effect) AND
    -- the unconditional `rewardIssued` (deployment-level
    -- semantic).  Indexers can subscribe to either or both.
    let oldV := LegalKernel.getBalance preState  r to
    let newV := LegalKernel.getBalance postState r to
    let balanceEv :=
      if oldV != newV then [Event.balanceChanged r to oldV newV] else []
    let rewardEv : List Event := [Event.rewardIssued r to amt]
    balanceEv ++ rewardEv
  | .distributeOthers r excluded _a =>
    balanceChangeEvents preState postState r (affectedActors preState r excluded)
  | .proportionalDilute r excluded _tr =>
    balanceChangeEvents preState postState r (affectedActors preState r excluded)
  | .registerIdentity actor pk =>
    -- Workstream B (Ethereum integration §6.3): a first-time
    -- identity registration.  Emit the same `identityRegistered`
    -- event that `replaceKey` emits, since the on-the-wire effect
    -- is identical (a new (actor, key) pair appears in the
    -- registry); subscribers can distinguish first-time from
    -- rotation by inspecting the prior registry state via the
    -- snapshot machinery.
    [.identityRegistered actor pk]
  | .deposit r recipient _amount _d =>
    -- Workstream C.5: bridge L1 → L2 deposit credit.  The
    -- `balanceChanged` event is delta-filtered; the
    -- `depositCredited` semantic event is appended by
    -- `extractEvents` (which has the original action's depositId
    -- in scope).
    let oldV := LegalKernel.getBalance preState  r recipient
    let newV := LegalKernel.getBalance postState r recipient
    if oldV != newV then [.balanceChanged r recipient oldV newV] else []
  | .withdraw r sender _amount _rcp =>
    -- Workstream C.5: bridge L2 → L1 withdrawal scheduling.  The
    -- balance-change event is delta-filtered; the
    -- `withdrawalRequested` semantic event is appended by
    -- `extractEvents` (which has access to the post-state's
    -- `BridgeState.nextWdId`).
    let oldV := LegalKernel.getBalance preState  r sender
    let newV := LegalKernel.getBalance postState r sender
    if oldV != newV then [.balanceChanged r sender oldV newV] else []
  | .declareLocalPolicy _ =>
    -- Workstream LP: actor-scoped local-policy declaration.  The
    -- kernel-level effect is identity (compiles to
    -- `Laws.freezeResource 0`), so no `balanceChanged` event.
    -- The deployment-level semantic event (`localPolicyDeclared`)
    -- is emitted by `extractEvents` (LP.10) which has the signer
    -- and policy in scope.
    []
  | .revokeLocalPolicy =>
    -- Workstream LP: actor-scoped local-policy revocation.  Same
    -- shape as `declareLocalPolicy`: kernel-level no-op; the
    -- semantic event (`localPolicyRevoked`) is emitted by
    -- `extractEvents` (LP.10).
    []
  | .depositWithFee recipient _userAmount _poolAmount _depositId _seedAmount =>
    -- Three delta-filtered legs: the recipient, the gas pool and the
    -- AMM reserve.
    balanceChangeEvents preState postState 0 [recipient] ++
    balanceChangeEvents preState postState 0 [Bridge.gasPoolActor] ++
    balanceChangeEvents preState postState 0 [Bridge.ammReserveActor]
  | .topUpActionBudget _recipient _units =>
    -- The payer is the signer, which only `extractEvents` has in scope.
    balanceChangeEvents preState postState 0 [Bridge.gasPoolActor]
  | .reclaimAmmReserves resource _amount reserveActor poolActor =>
    -- Workstream GP (GP.11.10): post-disable reserve sweep.  The sweep
    -- debits the reserve actor (to zero) and credits the pool actor at
    -- the single `resource`; emit delta-filtered `balanceChanged`
    -- events for both legs.  The semantic `ammReservesReclaimed` event
    -- is emitted by `extractEvents` (full action payload in scope).
    let resOld  := LegalKernel.getBalance preState  resource reserveActor
    let resNew  := LegalKernel.getBalance postState resource reserveActor
    let poolOld := LegalKernel.getBalance preState  resource poolActor
    let poolNew := LegalKernel.getBalance postState resource poolActor
    let evRes  := if resOld != resNew then
                    [Event.balanceChanged resource reserveActor resOld resNew]
                  else []
    let evPool := if poolOld != poolNew then
                    [Event.balanceChanged resource poolActor poolOld poolNew]
                  else []
    evRes ++ evPool
  | .reserveSwap fromResource toResource user _amountIn _minAmountOut reserveActor =>
    -- Workstream SB: the user-facing L2 swap.  Four legs move — the
    -- user and the reserve each at both resources; emit
    -- delta-filtered `balanceChanged` events for all four.  The
    -- semantic `reserveSwapExecuted` event is emitted by
    -- `extractEvents` (which recomputes the quote from the
    -- pre-state, exactly as the law's apply did).
    let userFromOld := LegalKernel.getBalance preState  fromResource user
    let userFromNew := LegalKernel.getBalance postState fromResource user
    let resFromOld  := LegalKernel.getBalance preState  fromResource reserveActor
    let resFromNew  := LegalKernel.getBalance postState fromResource reserveActor
    let resToOld    := LegalKernel.getBalance preState  toResource reserveActor
    let resToNew    := LegalKernel.getBalance postState toResource reserveActor
    let userToOld   := LegalKernel.getBalance preState  toResource user
    let userToNew   := LegalKernel.getBalance postState toResource user
    let evUserFrom := if userFromOld != userFromNew then
                        [Event.balanceChanged fromResource user userFromOld userFromNew]
                      else []
    let evResFrom  := if resFromOld != resFromNew then
                        [Event.balanceChanged fromResource reserveActor resFromOld resFromNew]
                      else []
    let evResTo    := if resToOld != resToNew then
                        [Event.balanceChanged toResource reserveActor resToOld resToNew]
                      else []
    let evUserTo   := if userToOld != userToNew then
                        [Event.balanceChanged toResource user userToOld userToNew]
                      else []
    evUserFrom ++ evResFrom ++ evResTo ++ evUserTo
  | .room a =>
    -- The two legs of a payout.
    match a.payment? with
    | some (r, treasury, recipient, _) =>
      balanceChangeEvents preState postState r ([treasury, recipient].eraseDups)
    | none => []
  -- Workstream-LX (LX.19): codegen-managed Lex `actionEvents`
  -- arms land between the fence markers below.  Empty in M1
  -- (the example law has no `Action` constructor, so it has no
  -- event arm).  M2 migrates kernel-built-in laws here.
  -- BEGIN LEX-GENERATED (do not edit by hand)
  -- END LEX-GENERATED

/-- The Phase-5 `extractEvents` per Genesis Plan §8.9.1.  Given the
    pre / post `ExtendedState` and the applied `SignedAction`,
    returns the deterministically-derived list of events.

    Every successful `apply_admissible` advances the signer's nonce,
    so `extractEvents` always emits a `nonceAdvanced` event for the
    signer, in addition to the action-specific balance / registry
    events.  The order is: action events first, then the nonce
    event — this matches the temporal order an observer would see
    if the runtime emitted events as the state changes happened. -/
def extractEvents
    (preState postState : ExtendedState) (st : SignedAction) : List Event :=
  let actEvts  := actionEvents preState.base postState.base st.action
  let bridgeEvts : List Event :=
    -- Workstream C.5 semantic bridge events.  Emitted UNCONDITIONALLY
    -- (i.e. NOT delta-filtered): an `Action.deposit … 0 …` still
    -- emits a `depositCredited … 0 …` event, mirroring the
    -- `rewardIssued` convention from the Phase-6 incentive
    -- amendment (the runtime-level effect is delta-filtered via
    -- `balanceChanged`; the deployment-level intent is emitted
    -- unconditionally).
    match st.action with
    | .deposit r recipient amount d =>
      [Event.depositCredited r recipient amount d]
    | .withdraw r sender amount rcp =>
      -- The withdrawal id is the *pre*-state's `nextWdId` (which
      -- the bridge then bumps to assign on this `withdraw`).  Using
      -- the pre-state lets the event match the runtime adaptor's
      -- side-effect: `applyActionToBridgeState` reads `nextWdId`,
      -- inserts at that key, then bumps.  An equivalent reading
      -- via the post-state's `nextWdId - 1` is recorded in the
      -- module docstring.
      [Event.withdrawalRequested r sender amount rcp preState.bridge.nextWdId]
    | _ => []
  let lpEvts : List Event :=
    -- Workstream LP / LP.10 semantic local-policy events.  Emitted
    -- UNCONDITIONALLY (mirroring `rewardIssued` / bridge events): an
    -- idempotent re-declaration still emits the event.  The events
    -- carry the *signer* as the actor since the LP actions are by
    -- construction signer-mutating only.
    match st.action with
    | .declareLocalPolicy p => [Event.localPolicyDeclared st.signer p]
    | .revokeLocalPolicy    => [Event.localPolicyRevoked st.signer]
    | _                     => []
  let semanticEvts : List Event :=
    -- What the action meant to the gas pool, the swap pool or a room, emitted unconditionally: the budget
    -- credit is an admission-layer effect that indexers consume to
    -- maintain a per-actor budget view.
    match st.action with
    | .depositWithFee recipient userAmount poolAmount depositId seedAmount =>
      -- `poolAmount` here is what the gas pool kept; the seed leg gets
      -- its own event, attributable to the deposit by id.
      [Event.depositWithFeeCredited recipient userAmount (poolAmount - seedAmount)
         (budgetCreditTotal st.action) depositId,
       Event.reserveSeeded 0 seedAmount Bridge.ammReserveActor depositId]
    | .topUpActionBudget recipient units =>
      [Event.actionBudgetTopUp recipient st.signer units (weiPerBudgetUnit * units)]
    | .reclaimAmmReserves resource amount reserveActor poolActor =>
      -- GP.11.10: post-disable reserve sweep semantic event.  Emitted
      -- UNCONDITIONALLY like the other bridge-family events: indexers
      -- consume it to close out AMM reserve views and attribute the
      -- pool credit to the disaster-recovery flow.
      [Event.ammReservesReclaimed resource amount reserveActor poolActor]
    | .reserveSwap fromResource toResource user amountIn _minAmountOut reserveActor =>
      -- Workstream SB: user-swap semantic event.  Emitted
      -- UNCONDITIONALLY like its bridge-family siblings.  The
      -- `amountOut` is the COMPUTED quote, recomputed here from the
      -- PRE-state exactly as `Laws.reserveSwap`'s apply priced it —
      -- one formula (`Laws.reserveQuote`), read by the law's pre,
      -- its apply, and this event.
      [Event.reserveSwapExecuted fromResource toResource user amountIn
        (Laws.reserveQuote preState.base fromResource toResource
          reserveActor amountIn)
        reserveActor]
    | .room a => [Event.room st.signer a]
    | _                                     => []
  -- A top-up also debits the signer.
  let topUpSignerBalanceEvt : List Event :=
    match st.action with
    | .topUpActionBudget _ _ => balanceChangeEvents preState.base postState.base 0 [st.signer]
    | _ => []
  -- What the step charged the signer.  Not a pre/post difference: a
  -- top-up both credits and charges.
  let charged := budgetChargeTo preState.actionCost st.signer st.signer
  let budgetConsumedEvts : List Event :=
    if charged > 0 then [Event.budgetConsumed st.signer charged] else []
  let oldN     := expectsNonce preState  st.signer
  let newN     := expectsNonce postState st.signer
  let nonceEvt := [Event.nonceAdvanced st.signer oldN newN]
  actEvts ++ topUpSignerBalanceEvt ++ bridgeEvts ++ lpEvts ++
    semanticEvts ++ budgetConsumedEvts ++ nonceEvt

/-! ## Determinism (the §8.9.1 headline property)

`extractEvents` is a pure Lean function, so equal inputs trivially
produce equal output event lists.  This is the type-level statement
that "two replays of the same log produce identical event streams". -/

/-! ## Spot-check lemmas (acceptance gates per WU 5.6)

These document the per-constructor event-emission behaviour at the
type level.  Useful for indexer authors who need to know which events
to expect. -/

/-- Every `extractEvents` output is non-empty: the nonce-advance
    event is uniformly emitted for every signed action.  This is
    the type-level form of "every successful application produces
    at least one observation". -/
theorem extractEvents_nonempty
    (pre post : ExtendedState) (st : SignedAction) :
    extractEvents pre post st ≠ [] := by
  unfold extractEvents
  -- The result is `actionEvents ++ bridgeEvts ++ [nonceEvt]`; the
  -- last list has length 1, so the full concatenation has length ≥ 1,
  -- so it is non-empty.  We use the fact that `xs ++ ys ++ [z]` ends
  -- with `[z]` and hence is non-empty regardless of `xs`/`ys`.
  intro h
  have h_last := congrArg List.length h
  simp [List.length_append] at h_last

/-- `freezeResource` emits exactly one event (the nonce advance) and
    no action events, when the signer is exempt from budget consumption
    (i.e., the bridgeActor).  Any other signer also emits
    `budgetConsumed`; see `extractEvents_emits_budgetConsumed`. -/
theorem extractEvents_freeze_only_nonce
    (pre post : ExtendedState) (r : ResourceId)
    (signer : ActorId) (nonce : Nonce) (sig : Signature)
    (h_bridge : signer = Bridge.bridgeActor) :
    extractEvents pre post ⟨.freezeResource r, signer, nonce, sig⟩ =
    [Event.nonceAdvanced signer (expectsNonce pre signer) (expectsNonce post signer)] := by
  subst h_bridge
  simp [extractEvents, actionEvents, budgetChargeTo]

/-- `replaceKey` emits the registration event, then the nonce event,
    when the signer is exempt from budget consumption (bridgeActor).
    Any other signer also emits `budgetConsumed`. -/
theorem extractEvents_replaceKey_emits_registration
    (pre post : ExtendedState) (actor : ActorId) (newKey : PublicKey)
    (signer : ActorId) (nonce : Nonce) (sig : Signature)
    (h_bridge : signer = Bridge.bridgeActor) :
    extractEvents pre post ⟨.replaceKey actor newKey, signer, nonce, sig⟩ =
    [Event.identityRegistered actor newKey,
     Event.nonceAdvanced signer (expectsNonce pre signer) (expectsNonce post signer)] := by
  subst h_bridge
  simp [extractEvents, actionEvents, budgetChargeTo]

/-! ## Workstream C.5 — bridge event extraction

The `deposit` and `withdraw` actions emit a delta-filtered
`balanceChanged` event, then the unconditional bridge semantic
event (`depositCredited` / `withdrawalRequested`), then the
nonce event.  The semantic event is NOT delta-filtered, so a
zero-amount deposit / withdrawal still emits the bridge event
(matching the `rewardIssued` convention from the Phase-6
incentive amendment). -/

/-- `deposit` always emits a `depositCredited` event in its
    output list (Workstream C.5).  Post-GP the output shape is
    `actEvts ++ topUpSignerBalanceEvt ++ bridgeEvts ++ lpEvts ++
    gasPoolEvts ++ nonceEvt`; for a `deposit`
    action `topUpSignerBalanceEvt = []`, `lpEvts = []`,
    `gasPoolEvts = []`, so the
    `depositCredited` is in the `bridgeEvts` segment (position 3). -/
theorem extractEvents_deposit_emits_credited
    (pre post : ExtendedState) (r : ResourceId) (recipient : ActorId)
    (amount : Amount) (d : LegalKernel.Bridge.DepositId)
    (signer : ActorId) (nonce : Nonce) (sig : Signature) :
    Event.depositCredited r recipient amount d ∈
    extractEvents pre post
      ⟨.deposit r recipient amount d, signer, nonce, sig⟩ := by
  unfold extractEvents
  -- Full output (post-GP.6.4): actEvts ++ topUpSignerBalanceEvt ++ bridgeEvts
  --   ++ lpEvts ++ gasPoolEvts ++ budgetConsumedEvts ++ nonceEvt.
  show _ ∈ _ ++ _ ++ [Event.depositCredited r recipient amount d]
                ++ _ ++ _ ++ _ ++ _
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inr ?_)
  exact List.mem_singleton.mpr rfl

/-- `withdraw` always emits a `withdrawalRequested` event in its
    output list (Workstream C.5).  The withdrawal id is exactly
    the *pre*-state's `BridgeState.nextWdId`. -/
theorem extractEvents_withdraw_emits_requested
    (pre post : ExtendedState) (r : ResourceId) (sender : ActorId)
    (amount : Amount) (rcp : LegalKernel.Bridge.EthAddress)
    (signer : ActorId) (nonce : Nonce) (sig : Signature) :
    Event.withdrawalRequested r sender amount rcp pre.bridge.nextWdId ∈
    extractEvents pre post
      ⟨.withdraw r sender amount rcp, signer, nonce, sig⟩ := by
  unfold extractEvents
  show _ ∈ _ ++ _ ++ [Event.withdrawalRequested r sender amount rcp pre.bridge.nextWdId]
                ++ _ ++ _ ++ _ ++ _
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inr ?_)
  exact List.mem_singleton.mpr rfl

/-! ## Workstream LP / LP.10 — local-policy event extraction

The `declareLocalPolicy` and `revokeLocalPolicy` actions emit a
`localPolicyDeclared` or `localPolicyRevoked` event, then the
nonce event.  The semantic event is NOT delta-filtered: an
idempotent re-declaration (same policy as before) still emits
the event, mirroring the `rewardIssued` / bridge-event
convention. -/

/-- LP.10: `declareLocalPolicy` always emits a `localPolicyDeclared`
    event in its output list.  The event carries the signer as the
    actor (per-actor policies are declared by their owner). -/
theorem extractEvents_declareLocalPolicy_emits_localPolicyDeclared
    (pre post : ExtendedState) (p : Authority.LocalPolicy)
    (signer : ActorId) (nonce : Nonce) (sig : Signature) :
    Event.localPolicyDeclared signer p ∈
    extractEvents pre post
      ⟨.declareLocalPolicy p, signer, nonce, sig⟩ := by
  unfold extractEvents
  -- Output shape (post-GP.6.4): actEvts ++ topUpSignerBalanceEvt ++ bridgeEvts
  --   ++ lpEvts ++ gasPoolEvts ++ budgetConsumedEvts ++ nonceEvt.
  -- The localPolicyDeclared event is in the `lpEvts` segment (position 4).
  show _ ∈ _ ++ _ ++ _ ++ [Event.localPolicyDeclared signer p] ++ _ ++ _ ++ _
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inr ?_)
  exact List.mem_singleton.mpr rfl

/-- LP.10: `revokeLocalPolicy` always emits a `localPolicyRevoked`
    event in its output list. -/
theorem extractEvents_revokeLocalPolicy_emits_localPolicyRevoked
    (pre post : ExtendedState)
    (signer : ActorId) (nonce : Nonce) (sig : Signature) :
    Event.localPolicyRevoked signer ∈
    extractEvents pre post
      ⟨.revokeLocalPolicy, signer, nonce, sig⟩ := by
  unfold extractEvents
  show _ ∈ _ ++ _ ++ _ ++ [Event.localPolicyRevoked signer] ++ _ ++ _ ++ _
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inr ?_)
  exact List.mem_singleton.mpr rfl

/-! ## Workstream GP §15E — gas-pool event extraction

The `depositWithFee` and `topUpActionBudget` actions emit their
respective semantic events (`depositWithFeeCredited` /
`actionBudgetTopUp`) in the `gasPoolEvts` segment of the output
list.  Both events are emitted UNCONDITIONALLY: a zero-amount
deposit or top-up still emits the corresponding semantic event
(matching the `rewardIssued` / bridge / LP event
convention). -/

/-- `depositWithFee` always emits a `depositWithFeeCredited` event. -/
theorem extractEvents_depositWithFee_emits_credited
    (pre post : ExtendedState) (recipient : ActorId)
    (userAmount poolAmount : Amount)
    (depositId : LegalKernel.Bridge.DepositId) (seedAmount : Amount)
    (signer : ActorId) (nonce : Nonce) (sig : Signature) :
    Event.depositWithFeeCredited recipient userAmount (poolAmount - seedAmount)
        ((poolAmount - seedAmount) / weiPerBudgetUnit) depositId ∈
    extractEvents pre post
      ⟨.depositWithFee recipient userAmount poolAmount depositId seedAmount, signer, nonce, sig⟩ := by
  simp [extractEvents, budgetCreditTotal, budgetCredit]

/-- A `depositWithFee` also emits the `reserveSeeded` event, the seed
    leg's own observable, attributable to the L1 deposit by id. -/
theorem extractEvents_depositWithFee_emits_reserveSeeded
    (pre post : ExtendedState) (recipient : ActorId)
    (userAmount poolAmount : Amount)
    (depositId : LegalKernel.Bridge.DepositId) (seedAmount : Amount)
    (signer : ActorId) (nonce : Nonce) (sig : Signature) :
    Event.reserveSeeded 0 seedAmount Bridge.ammReserveActor depositId ∈
    extractEvents pre post
      ⟨.depositWithFee recipient userAmount poolAmount depositId seedAmount, signer, nonce, sig⟩ := by
  simp [extractEvents]

/-- `topUpActionBudget` always emits an `actionBudgetTopUp` event, which
    names both the credited actor and the payer. -/
theorem extractEvents_topUpActionBudget_emits_topUp
    (pre post : ExtendedState) (recipient : ActorId) (units : Nat)
    (signer : ActorId) (nonce : Nonce) (sig : Signature) :
    Event.actionBudgetTopUp recipient signer units (weiPerBudgetUnit * units) ∈
    extractEvents pre post ⟨.topUpActionBudget recipient units, signer, nonce, sig⟩ := by
  simp [extractEvents]

/-! ## Budget-consumption event extraction -/

/-- An action signed by anyone but the bridge emits what it was charged,
    unless actions are free. -/
@[api] theorem extractEvents_emits_budgetConsumed
    (pre post : ExtendedState) (st : SignedAction)
    (h_not_bridge : st.signer ≠ Bridge.bridgeActor) (h_cost : 0 < pre.actionCost) :
    Event.budgetConsumed st.signer pre.actionCost ∈ extractEvents pre post st := by
  simp [extractEvents, budgetChargeTo, h_not_bridge, h_cost]

end Events
end LegalKernel
