<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Statement packet SP2: the Phase 1b theorem chain

Remediation plan §4.3, §9.1, §9.2, §9.4 and §9.5.  This packet holds
the statements the Phase 1b proofs will prove: the runtime's step and
replay (RX.2, RX.3a), the bridge from the runtime to the kernel's
relations (KR.1, KR.3 to KR.6), the policy-table properties (PT.1),
chain accounting over every action (CB.1, CB.3 to CB.5) and the
canonical bounds of reachable states (BD.3).  No proof in KR.1, KR.3
to KR.6, CB.1, CB.3 to CB.5 or BD.3 starts before its entry here is
`approved` by a statement reviewer (plan §3.2).

RX.2 and PT.1 have already landed (PRs #143 and #144), as the plan's
ordering allows: their entries record the statements as merged, for
review after the fact.  A reviewer who wants one changed sends it back
as a one-statement packet and the unit reopens.

Each entry gives the Lean signature as source text, the witness it
will carry, its consumer, and review notes.  `status:` is `approved`
for every entry: a statement reviewer signed off the packet on
2026-12-21 (review record below).  When a theorem lands
tagged `@[headline]`, its elaborated form moves into `headlines.md`
and `statement_check` holds it there.

## Vocabulary

| Name | Unit | Meaning |
|---|---|---|
| `RuntimeConfig`, `runtimeStep`, `ReplayPoint`, `runtimeFold`, `runtimeFoldLogged`, `runtimeReplay` | RX.1, RX.2 | As merged in `Runtime/Step.lean` |
| `epochLengthOf es` | RX.3a | The epoch length read from the committed `budgetPolicy` cell (decided 2026-12-14); `RuntimeConfig.epochLength` is removed |
| `stepFunction es st idx` | RX.3a | `productionApplyBudget (es.withAdvancedEpoch idx) st idx`, where `withAdvancedEpoch` reads the epoch length from the committed `budgetPolicy` cell, as in SP1 |
| `SignedAction.certify` | KR.1 | The `CertifiedTransition es.base` an admissibility proof yields |
| `RuntimeReachable cfg p q` | KR.4 | Zero or more successful `runtimeStep`s from replay point `p` to `q` (question 1) |
| `AgreeOffBudget es es'` | KR.4 | `es` and `es'` agree on every field but `epochBudgets` and `budgetPolicy` |
| `ExtTransition` | KR.6 | A transition over `ExtendedState` with the kernel's `pre`/`decPre`/`apply_impl` shape |
| `SupplyClass`, `Action.supplyClass` | CB.1 | `neutral`, `bridgeBacked` or `unbacked`, decidable, one constructor per action |
| `BridgeBackedPolicy bridged t` | PT.1, CB.2 | As merged (`Authority/PolicyTable.lean`), now covering `burn` (question 3) |
| `PoolPricedPolicy P rLeg` | CB.5 | No signer other than `gasPoolActor` is authorised an action that debits the pool on `rLeg` except a refund (question 5) |
| `SignedAction.depositId?` | CB.5 | The deposit id of a `deposit` or `depositWithFee`, `none` otherwise |
| `BridgeGenesisOk bridged es` | CB.3 | `WithdrawalsMonotonic es` and, for every `r ∈ bridged`, `totalWithdrawn es r + TotalSupply es.base r = totalDeposited es r` |
| `genesisWithKeys keys` | CB.3 | `genesisExtended` with the registry seeded from `keys`, as the binary's `--genesis-key` does; the empty registry of `genesisExtended` admits nothing |
| `HeadRoom p k` | BD.3 | `k` more steps from replay point `p` cannot overflow an 8-byte head: the log index, each nonce and the budget epoch (corrected 2026-12-22; the map sizes left with the commitment that needed them) |

## Questions for the reviewer

1. **`RuntimeReachable` relates replay points, not states.**  Plan
   KR.4 writes `RuntimeReachable cfg genesis (runtimeReplay cfg
   genesis log)` over `ExtendedState`.  But `runtimeStep` reads the log
   index (the epoch advance, and the index recorded in a withdrawal),
   so a relation over bare states cannot say which index the next step
   runs at.  This packet indexes it by `ReplayPoint` (index and state);
   every state-level consequence is a projection.  KR.4's text follows
   if the reviewer agrees.
2. **The budget leg leaves the kernel state alone.**  KR.3 and KR.4's
   bridge lemma rest on the budgeted apply changing only `epochBudgets`
   and `budgetPolicy` beyond what `apply_bridge_admissible_with` does.
   Refunds and top-ups move balances through their laws (inside
   `toTransition`), not through the budget leg, so this should hold;
   the proof is the check, and if it fails the two entries come back.
3. **`BridgeBackedPolicy` now covers `burn`.**  CB.1 classes `burn`
   as an unbacked mover and CB.2 forbids unbacked movers on bridged
   resources, but PT.1's check covered only the supply-creating kinds.
   A burn on a bridged resource breaks CB.3's equation as a mint does.
   Fixed with this packet (`unbackedMoverTags`, which adds tag 2, and
   `bridgeBacked_forbids_unbacked_mover`); the reviewer confirms that
   a deployment burning a bridged asset should be refused rather than
   accounted for with a burned-supply term.
4. **`AdjudicableOnly` became a table flag.**  PT.1's plan row names a
   decidable `AdjudicableOnly` predicate.  AD.5 replaced it with
   `PolicyTable.faultProofOnly`, which admission enforces (conjunct 11
   of `BridgeAdmissibleWith`) instead of a predicate a deployment had
   to remember to check; `faultProofOnly_forbids_bulk` is its
   statement.  The PT.1 row is updated to match.
5. **The pool-drain headline moves to the priced trace.**  The GP.7.3
   headline `pool_drain_bounded_by_action_count_per_resource` assumes
   each step's effect on the pool (`PoolBoundedTrace`'s `hext`).  CB.6
   proved `pool_drain_bounded_with_refunds`, which assumes nothing
   about a step's effect, only who signed it; CB.5 restates it over
   `RuntimeReachable`, where the per-step hypotheses become one
   decidable property of the deployment's policy (`PoolPricedPolicy`).
   Proposal: the runtime form becomes the GP.7.3 headline and the old
   one is retired.  `PoolPricedPolicy` is needed because some laws are
   not signer-bound (`burn` names its `fromActor`), so only the policy
   keeps a stranger from debiting the pool.
6. **BD.3's scope** follows the answer to SP1 question 3: if BD.3 also
   discharges `StateCellsWellFormed`, its second entry below is in
   scope; otherwise it is withdrawn.


## Review record (2026-12-21)

The statement reviewer's answers to the questions, relayed by the
project owner.  The packet as a whole was then approved as written,
so every entry below, including those that landed before review, is
`approved`:

1. Approved: `RuntimeReachable` relates `ReplayPoint`s; KR.4's text
   follows.
2. Accepted: the budget leg leaves the kernel state alone.
3. Refuse: a deployment that burns a bridged asset is refused by
   `BridgeBackedPolicy`, as merged; no burned-supply term.
4. Accepted: `PolicyTable.faultProofOnly` replaces `AdjudicableOnly`.
5. Approved: `pool_drain_bounded_on_runtime_trace` becomes the GP.7.3
   headline and the old `pool_drain_bounded_by_action_count_per_resource`
   is deleted with its witness debt.
6. In scope: BD.3 discharges `StateCellsWellFormed` too (SP1
   question 3), so its second entry stays.

---

## RX.2: replay

### `runtimeReplay_append`
status: approved · unit: RX.2

```lean
theorem runtimeReplay_append (cfg : RuntimeConfig) (genesis : ExtendedState)
    (l₁ l₂ : List SignedAction) :
    runtimeReplay cfg genesis (l₁ ++ l₂) =
      (runtimeFold cfg (runtimeFold cfg ⟨0, genesis⟩ l₁) l₂).state
```

- **Witness.**  No Prop hypotheses.
- **Consumer.**  `Replay.lean`, the exporter's incremental replay, KR.4.

### `runtimeReplay_snoc_ok`
status: approved · unit: RX.2

```lean
theorem runtimeReplay_snoc_ok (cfg : RuntimeConfig) (genesis : ExtendedState)
    (log : List SignedAction) (st : SignedAction) (es' : ExtendedState)
    (hok : runtimeStep cfg (runtimeReplay cfg genesis log)
             (runtimeFold cfg ⟨0, genesis⟩ log).idx st = .ok es') :
    runtimeReplay cfg genesis (log ++ [st]) = es'
```

- **Witness.**  A one-entry log of a registered signer's transfer
  under `mockVerify` (the runtime-step suite already builds it).
- **Consumer.**  GM.3's `truthRoot` induction; KR.4.

### `runtimeFold_idx_eq`
status: approved · unit: RX.2 (added by AD.5)

```lean
theorem runtimeFold_idx_eq (cfg : RuntimeConfig) (p : ReplayPoint)
    (l : List SignedAction) :
    (runtimeFold cfg p l).idx = p.idx + (runtimeFoldLogged cfg p l).length
```

- **Witness.**  No Prop hypotheses.
- **Consumer.**  CB.5 (the drain bound counts logged entries), BD.3.

---

## RX.3a: the epoch advance is part of the step

### `runtimeStep_ok_eq`
status: approved · unit: RX.3a

```lean
theorem runtimeStep_ok_eq (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction)
    (hok : runtimeStep cfg es idx st = .ok es') :
    es' = stepFunction es st idx
```

- **Witness.**  A two-entry log with `epochLength = 1` in the
  committed cell, so the second entry crosses an epoch boundary (the
  RX.3a regression case).
- **Consumer.**  GM.3 (the runtime's state is what the verifier
  adjudicates), AD.4.
- **Notes.**  `cfg` no longer carries the epoch length, so the
  conclusion cannot name one the chain does not commit to (SP1
  question 1).

### `writeSetComplete_stepFunction`
status: approved · unit: RX.3a

```lean
theorem writeSetComplete_stepFunction (es : ExtendedState) (st : SignedAction)
    (idx : Nat) :
    WriteSetComplete es (stepFunction es st idx) st.action st.signer
```

- **Witness.**  No Prop hypotheses.
- **Consumer.**  VS.4 and the verifier's frontier, now with the
  `budgetPolicy` cell in the write set.
- **Notes.**  Replaces `writeSetComplete_productionApplyBudget`, which
  is deleted.

---

## KR.1, KR.3: certificates

### `SignedAction.certify` and `SignedAction.certify_t`
status: approved · unit: KR.1

```lean
def SignedAction.certify
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray} {es : ExtendedState} {st : SignedAction}
    (h : BridgeAdmissibleWith verify P d es st) : CertifiedTransition es.base

theorem SignedAction.certify_t
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray} {es : ExtendedState} {st : SignedAction}
    (h : BridgeAdmissibleWith verify P d es st) :
    (SignedAction.certify h).t = Action.toTransition st.action st.signer
```

- **Witness.**  The admissibility proof of the runtime-step suite's
  transfer.
- **Consumer.**  KR.3.
- **Notes.**  The obligation, that admissibility implies the law's
  `pre`, is conjunct 5 of `AdmissibleWith` since KR.2, so the
  certificate is a projection.

### `runtimeStep_base_eq_apply_certified`
status: approved · unit: KR.3

```lean
theorem runtimeStep_base_eq_apply_certified (cfg : RuntimeConfig)
    (es es' : ExtendedState) (idx : Nat) (st : SignedAction)
    (hok : runtimeStep cfg es idx st = .ok es') :
    ∃ h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId
            (es.withAdvancedEpoch idx) st,
      es'.base = apply_certified (es.withAdvancedEpoch idx).base
                   (SignedAction.certify h)
```

- **Witness.**  The one-entry log of `runtimeReplay_snoc_ok`.
- **Consumer.**  KR.4; gives `impl_refines_spec` and
  `apply_certified_eq_step_impl` their first consumer.
- **Notes.**  Rests on question 2.

---

## KR.4 to KR.6: the runtime is the kernel's relation

### `RuntimeReachable`
status: approved · unit: KR.4

```lean
inductive RuntimeReachable (cfg : RuntimeConfig) : ReplayPoint → ReplayPoint → Prop
  | refl (p : ReplayPoint) : RuntimeReachable cfg p p
  | step {p q : ReplayPoint} (st : SignedAction) (es' : ExtendedState)
      (hok : runtimeStep cfg p.state p.idx st = .ok es')
      (hnext : RuntimeReachable cfg ⟨p.idx + 1, es'⟩ q) :
      RuntimeReachable cfg p q
```

- **Notes.**  Question 1.  A rejected submission is no step, as the
  runtime never logs it.

### `runtime_trace_reachable`
status: approved · unit: KR.4

```lean
theorem runtime_trace_reachable (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List SignedAction) :
    RuntimeReachable cfg p (runtimeFold cfg p log)
```

- **Witness.**  No Prop hypotheses.
- **Consumer.**  Every runtime-trace corollary below.

### `runtimeStep_agreeOffBudget`
status: approved · unit: KR.4

```lean
theorem runtimeStep_agreeOffBudget (cfg : RuntimeConfig)
    (es es' : ExtendedState) (idx : Nat) (st : SignedAction)
    (hok : runtimeStep cfg es idx st = .ok es') :
    ∃ h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId
            (es.withAdvancedEpoch idx) st,
      AgreeOffBudget es'
        (apply_bridge_admissible_with cfg.verify cfg.policy cfg.deploymentId
          (es.withAdvancedEpoch idx) st idx h)
```

- **Witness.**  The one-entry log of `runtimeReplay_snoc_ok`, and a
  top-up, whose budget leg writes `epochBudgets`.
- **Consumer.**  `admissibleReachable_of_runtimeReachable`.
- **Notes.**  The plan's `runtimeStep_proj_eq`, stated as one
  predicate so a field added to `ExtendedState` is covered by
  default.  Rests on question 2.

### `admissibleReachable_of_runtimeReachable`
status: approved · unit: KR.4

```lean
theorem admissibleReachable_of_runtimeReachable (cfg : RuntimeConfig)
    (p q : ReplayPoint) (h : RuntimeReachable cfg p q) :
    ∃ es, AdmissibleReachable cfg.verify cfg.policy cfg.deploymentId p.state es ∧
      AgreeOffBudget es q.state
```

- **Witness.**  The two-entry epoch-boundary log of `runtimeStep_ok_eq`.
- **Consumer.**  KR.5, CB.3, CB.4, BD.3: every result over
  `AdmissibleReachable` that reads no budget field transfers by it.
- **Notes.**  Needs the lemma that `BridgeAdmissibleWith` reads no
  budget field (`bridgeAdmissibleWith_congr_agreeOffBudget`), which
  is part of the unit, not a separate statement.

### `balancesBounded_of_runtimeReachable`
status: approved · unit: KR.5

```lean
theorem balancesBounded_of_runtimeReachable (cfg : RuntimeConfig)
    (p q : ReplayPoint) (hb : BalancesBounded p.state)
    (h : RuntimeReachable cfg p q) :
    BalancesBounded q.state
```

- **Witness.**  The runtime-step suite's transfer from a genesis whose
  balances are below `Laws.maxAmount`.
- **Consumer.**  BD.3; witnesses `balancesBounded_apply_impl` and
  `canonicalBounds_base_amt_of_reachable` (headline debt owned by
  KR.5).
- **Notes.**  Proved through `invariant_preservation` on the `.base`
  projection (KR.3 puts every runtime step in `Reachable`), so a TCB
  theorem is used about the binary's state function.

### `ExtTransition` and its kernel theorems
status: approved · unit: KR.6

```lean
structure ExtTransition where
  pre        : ExtendedState → Prop
  decPre     : DecidablePred pre
  apply_impl : ExtendedState → ExtendedState

def ext_step_impl (es : ExtendedState) (t : ExtTransition) : ExtendedState

theorem ext_impl_noop_if_not_pre (es : ExtendedState) (t : ExtTransition)
    (h : ¬ t.pre es) : ext_step_impl es t = es

theorem ext_impl_refines_spec (es : ExtendedState) (t : ExtTransition)
    (h : t.pre es) : ext_step_impl es t = t.apply_impl es

theorem ext_invariant_preservation (I : ExtendedState → Prop) (es0 : ExtendedState)
    (h_init : I es0)
    (h_step : ∀ es t, I es → t.pre es → I (ext_step_impl es t)) :
    ∀ es, ExtReachable es0 es → I es

theorem runtimeStep_ext (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat)
    (st : SignedAction) (hok : runtimeStep cfg es idx st = .ok es') :
    ∃ t : ExtTransition, t.pre (es.withAdvancedEpoch idx) ∧
      es' = ext_step_impl (es.withAdvancedEpoch idx) t
```

- **Witness.**  `ExtTransition` of the runtime-step suite's transfer;
  `ext_invariant_preservation` instantiated with `BalancesBounded`.
- **Consumer.**  The README's guarantee: no `ExtendedState` change
  happens without an admissibility proof term.
- **Notes.**  Non-TCB module; `Kernel.lean` is untouched.
- **Approved change (2026-12-22, reviewer via Adam).**  `ExtReachable` and `h_step` range
  over a set `T : ExtTransition → Prop`, as `ReachableViaLaws` does.
  Over every transition only an invariant true of every state survives
  `h_step` (an `ExtTransition` may write anything), so the approved
  form could not be witnessed with `BalancesBounded`; over the
  runtime's transitions it is.

---

## PT.1: policy tables (landed)

### `deploymentTable_agrees`
status: approved · unit: PT.1, PT.2

```lean
theorem deploymentTable_agrees (gas : Option GasPoolConfig)
    (amm : Option AmmReserveConfig) (a : ActorId) (act : Action) :
    (deploymentTable gas amm).toPolicy.authorized a act ↔
      (deploymentPolicy gas amm).authorized a act
```

- **Witness.**  No Prop hypotheses.
- **Consumer.**  `Main.lean`'s policy; with `deploymentTableFor_agrees`
  (AD.5) for the fault-proof-only form.
- **Notes.**  `unrestrictedTable_agrees`, `gasPoolTable_agrees` and
  `ammReserveTable_agrees` are its parts and are reviewed with it.

### `bridgeBacked_forbids_unbacked_mover`
status: approved · unit: PT.1 (revised with this packet)

```lean
theorem bridgeBacked_forbids_unbacked_mover (bridged : List ResourceId)
    (t : PolicyTable) (hb : BridgeBackedPolicy bridged t) (a : ActorId) (act : Action)
    (r : ResourceId) (hr : r ∈ bridged) (hres : act.resource? = some r)
    (htag : act.tag ∈ unbackedMoverTags) : ¬ t.toPolicy.authorized a act
```

- **Witness.**  `backedTable` of the policy-table suite, which grants
  `mint` scoped off the bridged resources.
- **Consumer.**  CB.2, CB.3.
- **Notes.**  Question 3.

### `faultProofOnly_forbids_bulk`
status: approved · unit: PT.1, AD.5

```lean
theorem faultProofOnly_forbids_bulk (t : PolicyTable)
    (hfp : t.faultProofOnly = true) (a : ActorId) (act : Action)
    (htag : act.tag ∈ bulkTags) : ¬ t.toPolicy.authorized a act
```

- **Witness.**  `bulkTable` of the policy-table suite.
- **Consumer.**  `runtimeFoldLogged_adjudicable` (AD.5, in SP3).
- **Notes.**  Question 4.

---

## CB.1, CB.3 to CB.5: chain accounting over every action

### `Action.supplyClass` and the per-class step lemmas
status: approved · unit: CB.1

```lean
inductive SupplyClass | neutral | bridgeBacked | unbacked

def Action.supplyClass : Action → SupplyClass

theorem supplyClass_unbacked_iff (a : Action) :
    a.supplyClass = .unbacked ↔ a.tag ∈ unbackedMoverTags

theorem totalSupply_step_of_neutral (a : Action) (signer : ActorId) (s : State)
    (hc : a.supplyClass = .neutral) (r : ResourceId) :
    TotalSupply (step_impl s (Action.toTransition a signer)) r = TotalSupply s r

theorem bridgeConserves_step_of_bridgeBacked
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState) (st : SignedAction)
    (idx : Nat) (h : BridgeAdmissibleWith verify P d es st)
    (hc : st.action.supplyClass = .bridgeBacked) (r : ResourceId)
    (hmono : WithdrawalsMonotonic es)
    (hcons : totalWithdrawn es r + TotalSupply es.base r = totalDeposited es r) :
    let es' := apply_bridge_admissible_with verify P d es st idx h
    totalWithdrawn es' r + TotalSupply es'.base r = totalDeposited es' r
```

- **Witness.**  A transfer, a swap, a top-up and a refund for the
  neutral lemma; a deposit, a deposit with fee and a withdrawal for
  the backed one.
- **Consumer.**  CB.3.
- **Notes.**  The neutral class is transfer, reserveSwap,
  reclaimAmmReserves, freeze, the identity, policy, dispute and
  fault-proof metadata actions, top-ups and refunds; the backed class
  is deposit, depositWithFee and withdraw.  `supplyClass_unbacked_iff`
  ties the class to the table check so CB.2 and CB.3 speak of one set.
  `hmono` is needed: without it a withdrawal can overwrite a pending
  entry whose id equals `nextWdId`, and recorded withdrawals fall
  while supply falls too (`bridgeConserves_step` carries the same
  hypothesis); `withdrawalsMonotonic_step` keeps it along the trace.

### `chain_conserves`
status: approved · unit: CB.3

```lean
theorem chain_conserves (cfg : RuntimeConfig) (bridged : List ResourceId)
    (t : PolicyTable) (hpol : cfg.policy = t.toPolicy)
    (hbb : BridgeBackedPolicy bridged t)
    (p q : ReplayPoint) (h : RuntimeReachable cfg p q)
    (hgen : BridgeGenesisOk bridged p.state) :
    BridgeGenesisOk bridged q.state
```

- **Witness.**  A trace from `genesisWithKeys` (the bridge actor and
  one user registered) mixing a deposit, a transfer, a swap, a top-up
  and a withdrawal under a bridge-backed table.
- **Consumer.**  CB.4; replaces `bridge_chain_conserves` as the CA
  headline.
- **Notes.**  The conclusion carries `WithdrawalsMonotonic` along
  with the equation, so the statement is its own induction invariant.
  The equation is required only for bridged resources, so a genesis
  that pre-mints an unbridged resource is allowed.  Conservation is
  per bridged resource only: an unbridged resource may be minted by
  policy.

### `chain_solvent` and `chain_accounting_equation`
status: approved · unit: CB.4

```lean
theorem chain_solvent (cfg : RuntimeConfig) (bridged : List ResourceId)
    (t : PolicyTable) (hpol : cfg.policy = t.toPolicy)
    (hbb : BridgeBackedPolicy bridged t) (genesis : ExtendedState)
    (hgen : BridgeGenesisOk bridged genesis) (log : List SignedAction)
    (r : ResourceId) (hr : r ∈ bridged) :
    totalWithdrawn (runtimeReplay cfg genesis log) r ≤
      totalDeposited (runtimeReplay cfg genesis log) r

theorem chain_accounting_equation (cfg : RuntimeConfig) (bridged : List ResourceId)
    (t : PolicyTable) (hpol : cfg.policy = t.toPolicy)
    (hbb : BridgeBackedPolicy bridged t) (genesis : ExtendedState)
    (hgen : BridgeGenesisOk bridged genesis) (log : List SignedAction)
    (r : ResourceId) (hr : r ∈ bridged) :
    let es := runtimeReplay cfg genesis log
    totalDeposited es r = totalWithdrawn es r + bridgeEscrowBalance es r
```

- **Witness.**  The trace of `chain_conserves`, from
  `genesisWithKeys`, where every entry is accepted (the witness checks
  `runtimeFoldLogged` returns the whole log, so the result is not the
  empty replay).
- **Consumer.**  Replace `bridgeReachable_solvent` and
  `bridge_chain_accounting_equation` as headlines; `TRUST_MODEL.md`.
- **Notes.**  Stated over a genesis parameter, not `genesisExtended`:
  its registry is empty and `AdmissibleWith` needs a registered
  signer, so from it every submission is rejected and the statements
  would hold only of the empty state.  `genesisWithKeys keys`
  satisfies `BridgeGenesisOk` for every `bridged`.

### `nonce_never_reused`
status: approved · unit: CB.5

```lean
theorem nonce_never_reused (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List SignedAction) :
    ((runtimeFoldLogged cfg p log).map fun st => (st.signer, st.nonce)).Nodup
```

- **Witness.**  A log that submits the same signed action twice, of
  which one copy is logged.
- **Consumer.**  Replaces `nonce_uniqueness` and `replay_impossible`
  (immediate-successor facts) as the Phase 3 headlines.
- **Notes.**  Stated over what the runtime logs, so a replay rejected
  at submission is outside it by construction, and the theorem is the
  claim the documents make: no signed action is applied twice along
  any trace.

### `deposit_never_reapplied`
status: approved · unit: CB.5

```lean
theorem deposit_never_reapplied (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List SignedAction) :
    ((runtimeFoldLogged cfg p log).filterMap SignedAction.depositId?).Nodup ∧
      ∀ d ∈ (runtimeFoldLogged cfg p log).filterMap SignedAction.depositId?,
        p.state.bridge.consumed.contains d = false
```

- **Witness.**  A log that submits one deposit twice, once as
  `deposit` and once re-signed as `depositWithFee` with the same id.
- **Consumer.**  Replaces `deposit_replay_blocked_by_consumed` as the
  E-C headline.
- **Notes.**  The second conjunct says no logged deposit was already
  consumed at the start, which is what makes the statement compose
  across `runtimeReplay_append`.

### `pool_drain_bounded_on_runtime_trace`
status: approved · unit: CB.5

```lean
theorem pool_drain_bounded_on_runtime_trace (cfg : RuntimeConfig)
    (mEth mBold : Amount) (rLeg : ResourceId)
    (hpool : ∀ act, cfg.policy.authorized gasPoolActor act →
      gasPoolActorAuthorized mEth mBold gasPoolActor act)
    (hpriced : PoolPricedPolicy cfg.policy rLeg)
    (p q : ReplayPoint) (h : RuntimeReachable cfg p q) :
    getBalance p.state.base rLeg gasPoolActor ≤
      getBalance q.state.base rLeg gasPoolActor +
        (q.idx - p.idx) * pricedDrainCap mEth mBold cfg.pricing rLeg
```

- **Witness.**  The deployment table with a gas pool, a trace with a
  pool transfer to the sequencer and a refund, and a negative control
  where a table without `PoolPricedPolicy` admits a stranger's burn of
  the pool's balance.
- **Consumer.**  GP.7.3 headline (question 5); `TRUST_MODEL.md`.
- **Notes.**  `q.idx - p.idx` counts logged steps
  (`runtimeFold_idx_eq`).  `hpool` holds of `deploymentTableFor` by
  `gasPoolTable_agrees`.

---

## BD.3: canonical bounds of reachable states

### `canonicalBounds_of_runtimeReachable`
status: approved · unit: BD.3

```lean
theorem canonicalBounds_of_runtimeReachable (cfg : RuntimeConfig)
    (p q : ReplayPoint) (hgen : p.state.CanonicalBounds)
    (hroom : HeadRoom p (q.idx - p.idx))
    (h : RuntimeReachable cfg p q) :
    q.state.CanonicalBounds
```

- **Witness.**  Four submissions from a genesis with three registered
  keys and a funded gas pool (`poolWitnessLog`), three of them logged.
- **Consumer.**  VS.6 loses its `CanonicalBounds` hypothesis for
  reachable states; GM.3's restatement over `runtimeReplay`.
- **Notes.**  `hroom` is the trace-length bound the 8-byte heads need,
  measured from the starting point, so a canonical start whose nonce is
  already `2^64 - 1` is excluded rather than overflowing.  BD.2a adds
  the admission conjuncts for the fields nothing else bounds, so no
  other hypothesis appears.
- **Corrected 2026-12-22** (approved by the project owner).  As first
  approved, `HeadRoom` read the state alone and allowed one new entry
  per step, and the statement was false: a withdrawal records the log
  index, which a state does not bound, and a swap writes four balance
  entries.  `HeadRoom` takes the replay point.
- **Reduced 2026-12-22** (awaiting approval).  `CanonicalBounds` loses
  the twelve length and framed-size fields that only the retired
  concatenated commitment read, and `HeadRoom` loses the map sizes that
  discharged them.  The theorem's text is unchanged; it assumes less
  and concludes the thirteen bounds a cell read or write needs.

### `stateCellsWellFormed_of_runtimeReachable`
status: approved · unit: BD.3

```lean
theorem stateCellsWellFormed_of_runtimeReachable (cfg : RuntimeConfig)
    (p q : ReplayPoint) (hgen : StateCellsWellFormed p.state)
    (h : RuntimeReachable cfg p q) :
    StateCellsWellFormed q.state
```

- **Witness.**  As above.
- **Consumer.**  `commitExtendedState_determines_reached_cells`; VS.6
  and GM.3 drop `StateCellsWellFormed` for reachable states.
- **Notes.**  Question 6.
