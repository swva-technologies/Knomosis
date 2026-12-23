<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Statement packet SP4: withdrawal-sale, sequencing and budget statements

Remediation plan §4.3.  This packet grows as its units start.  It opens
with RX.9 and RX.10, which were pulled ahead of their week so that
AD.2a's admission check is written once over the final budget rule.

## Review record

`status:` is `proposed` until a statement reviewer signs an entry off.

- **2026-12-23.**  The owner approved the packet's three entries as
  written, and the seven headline statements RX.9 and RX.10 changed
  (`headlines.md`).

## RX.9 and RX.10: prepaid budgets

### What the reviewer is asked

1. A budget is one number per actor, counted in gwei of prepaid ETH.
   It rises only by a purchase and falls only by its owner's charge.
2. `pool_covers_budget_step` is stated for a step that does not debit the
   pool.  The plan's row said "every accepted step", which cannot hold
   while the pool's key can still pay the sequencer (up to `legCap` a
   step) for charges the sequencer has not proved.  SQ.6 replaces that
   payout by a rule tied to the charges, and its
   `pool_covers_unspent_budget` is the unconditional form.
3. The drain bound loses the refund cap, because there are no refunds,
   and its policy hypothesis becomes the plain one: nobody but the pool
   may be authorised an action that debits it.

### `budget_changes_only_by_grant_or_charge`
status: approved · unit: RX.9

```lean
theorem budget_changes_only_by_grant_or_charge {cost : Nat} {action : Action}
    {signer : ActorId} {b b' : BudgetState}
    (h : nextBudgets cost action signer b = some b') (a : ActorId) :
    b'.balance a + budgetChargeTo cost signer a = b.balance a + budgetCreditTo action a
```

- **Witness.**  The `authority-budget` suite runs a paid and an unpaid
  charge.
- **Consumer.**  SQ.6 (what a poster is paid is bounded by the charges).

### `topUp_never_stranded`
status: approved · unit: RX.10

```lean
theorem topUp_never_stranded (cost units : Nat) (signer : ActorId) (b : BudgetState)
    (h : cost ≤ units) :
    (nextBudgets cost (.topUpActionBudget signer units) signer b).isSome
```

- **Witness.**  `authority-budget`: a top-up from an empty budget.
- **Consumer.**  SQ.8a.

### `pool_covers_budget_step`
status: approved · unit: RX.10

```lean
theorem pool_covers_budget_step
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
    (st : SignedAction) (idx : Nat) (h : BridgeAdmissibleWith verify P d es st)
    {es' : ExtendedState}
    (hsuc : apply_bridge_admissible_with_budget verify P d es st idx h = some es')
    (hsafe : Action.doesNotDebitPoolAt 0 st.signer st.action)
    (hcov : weiPerBudgetUnit * es.budgets.total ≤ getBalance es.base 0 gasPoolActor) :
    weiPerBudgetUnit * es'.budgets.total ≤ getBalance es'.base 0 gasPoolActor
```

- **Witness.**  The worked gas-pool deployment
  (`Deployments/Examples/GasPoolExample.lean`): both deposits and both
  top-ups are such steps, from an empty genesis.
- **Consumer.**  SQ.6 (`pool_covers_unspent_budget`), BF.8a (the exit
  pays unspent budgets back).

### Headlines whose statement changed

Their full text is in `headlines.md`, which `statement_check` holds to
the theorems.

| Headline | Change |
|---|---|
| `Bridge.pool_drain_bounded_on_runtime_trace` | The cap per step is `legCap`, the pool's own transfer cap; `PoolPricedPolicy` becomes `PoolGuardedPolicy` |
| `Runtime.runtimeStep_ext` | The step starts from the state itself; no epoch advance |
| `FaultProof.apply_bridge_admissible_with_budget_eq` | The price list argument is gone |
| `Bridge.bridgeAuthorizedAction_eq_true_iff` | `depositWithFee` has five fields instead of eight |
| `Authority.localPolicy_meta_action_independent` | The state's budget fields are named `budgets` and `actionCost` |
| `Encoding.Bridge.DepositRecord.encode_injective` | A record is `{resource, amount}`, bounded by `2^64` and `2^256` |
| `Encoding.Bridge.BridgeState.encode_injective` | The same record bound |

### What this packet supersedes

SP1 and SP2 entries that name the budget epoch (`withAdvancedEpoch`,
`epochLengthOf`, `HeadRoom`'s epoch part), the `budgetPolicy` cell or
`PoolPricedPolicy` were approved for the code of their date.  Their
theorems now read as the merged source does, without those terms.
