<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Statement packet SP8: the contract changes before the testnet

Remediation plan units SQ.9, SQ.10, DG.10, RX.11a and LI.9; design note
`docs/planning/contract_changes_design.md`, approved on 2027-01-01.  One
statement is new, eighteen change, and one goes.

## Review record

Approved by the owner on 2027-01-01.

## What changes, in one table

| Statement | Change |
|---|---|
| `draw_has_no_empty_place` | **New** |
| `holder_fixed` | Over the new list of sequencers; a condition less |
| `deposit_never_reapplied` | **Stronger**: the next deposits, in order |
| `only_recorded_deposits_credited` | **Stronger**: also the amounts |
| `deposit_always_applies` | Assumes only what L1 makes true; two conditions of its own |
| `chain_conserves`, `chain_solvent`, `chain_accounting_equation` | "Deposited" is what the log credited; the state no longer keeps a record of each |
| `BridgeState.encode_injective` | A counter where the records were |
| `DepositRecord.encode_injective` | **Goes**: there is no such record |
| `settled_root_true`, `honest_bond_safe`, `true_claim_settles`, `exit_only_when_stuck` | A moment is a block **and** its time |
| `signingInputWith_injective` | The deployment's id stands in the message itself |
| `verifierPostRootMulti_complete`, `verifierPostRootMulti_eq_none_iff`, `refute_complete`, `exit_claim_sound`, `exit_claim_complete` | **A condition less**, the conclusion word for word |

`refuter_decides`, `poster_pay_le_charges`, `poster_pay_le_cost_plus_margin`
and `charge_le_signed_max` keep their text.  The first has lost the field
`fits` of its `Sound`, because the verifier now answers for every action and
not only for those whose numbers fit.  In the other three the cost of a posting
has the gas that L1 measured, where it had 80,000.

## SQ.9: the list of sequencers

A list is what the calls `enter`, `leave`, `slash` and `release` made of the
empty one: `SeatList.ofCalls calls`, where a call has its caller and its period.
`drawn period` holds the numbers of the seats in the draw of that period.

### `draw_has_no_empty_place`
status: approved (2027-01-01) · unit: SQ.9 · headline

In the draw of any period no seat is there twice. Every number in it is a seat
that has not left by then. And once no call can change the period any more,
every seat that has not left is in it.

So a draw always finds a seat, and nobody can thin the list out by coming and
going, which is what the review of 2026-12-28 showed to be possible.

```lean
theorem draw_has_no_empty_place (calls : List (EthAddress × Nat × SeatCall)) (period : Nat) :
    let s := SeatList.ofCalls calls
    (s.drawn period).Nodup ∧
      (∀ id ∈ s.drawn period, ∃ seat, s.seats[id]? = some seat ∧
        seat.leaves.all (period < ·) = true) ∧
      ((∀ c ∈ calls, c.2.1 + 2 ≤ period) →
        ∀ id seat, s.seats[id]? = some seat → seat.leaves = none → id ∈ s.drawn period)
```

### `holder_fixed`
status: approved (2027-01-01) · unit: SQ.9 · headline

Whoever makes calls once a period's randomness is known cannot hand a turn of
that period to somebody else. Whoever had it still has it, or nobody has,
because the bond was burned.

`before` are the calls up to then, `after` the later ones, none of them earlier
than the period before the turn's. The old text also had to say that no call
comes more than a period after the turn, because places were used again. Now no
later call can reach back.

```lean
theorem holder_fixed (pick : Nat → Nat → Nat) (random turn : Nat)
    (before after : List (EthAddress × Nat × SeatCall))
    (h : ∀ c ∈ after, turn / periodTurns ≤ c.2.1 + 1) :
    let now := (SeatList.ofCalls before).holder pick random turn
    let later := (SeatList.ofCalls (before ++ after)).holder pick random turn
    later = now ∨ later = none
```

## RX.11: one counter for deposits

The bridge's part of the state was a record of every deposit ever credited.
It is now `nextDeposit`, how many there were. The record is on L1, where it
always was: `record` is the bridge's list of deposits in order, and
`depositedOnL1 record r` is their sum in the money `r`.

### `deposit_never_reapplied`
status: approved (2027-01-01) · unit: RX.11a · headline

The deposits that a run credits are exactly the next ones, in order and without
a gap, and the counter ends after the last of them. The old text said that none
is credited twice, which follows.

```lean
theorem deposit_never_reapplied (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) :
    let ids := (runtimeFoldLogged cfg p log).filterMap LedgerAction.depositId?
    ids = List.range' p.state.bridge.nextDeposit ids.length ∧
      (runtimeFold cfg p log).state.bridge.nextDeposit =
        p.state.bridge.nextDeposit + ids.length
```

### `only_recorded_deposits_credited`
status: approved (2027-01-01) · unit: RX.11a · headline

Take any list of actions, also one written by an attacker. What the ledger
counted as deposits are the first ones on L1, no more than there are, and each
of them is in the list. And for every bridged kind of money, what was withdrawn
and what is on the ledger together are **exactly** what those deposits brought.

The old text compared records. This one says what they were for: no unit of
money on the ledger comes from anywhere but a deposit on L1.

```lean
theorem only_recorded_deposits_credited {cfg : RuntimeConfig}
    {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
    {list : List (Nat × ListEntry)}
    (h_deployment : DepositsFromL1 bridged genesis)
    (h_record : BridgeAccepts bridged record) :
    let es := runList cfg record genesis list
    let counted := es.bridge.nextDeposit
    counted ≤ record.length ∧ (∀ id < counted, id ∈ depositIds list) ∧
      ∀ r ∈ bridged, totalWithdrawn es r + TotalSupply es.base r =
        depositedOnL1 (record.take counted) r
```

### `deposit_always_applies`
status: approved (2027-01-01) · unit: RX.11a · headline

Whatever else the list holds, a deposit that the bridge took is credited when
its slot is reached.

The old text assumed that the recipient's budget has room for the units bought.
That is now proved, from the amount of ETH there can be (`h_record`). Its
conditions instead are:

- `h_pool`: the policy lets nobody spend from the gas pool. Every deployment's
  table has that.
- `h_budgets`: the pool covers the budgets at the start. At the start there are
  none.
- `h_pay`: no slot pays its poster more than it charges. That is
  `poster_pay_le_charges`, for every list L1 makes.
- `h_order`: the list names the deposits 0, 1, 2 … in order. The inbox numbers
  them and gives them their slots in that order.

```lean
theorem deposit_always_applies {cfg : RuntimeConfig} {bridged : List ResourceId}
    {genesis : ExtendedState} {record : List L1Deposit} {list : List (Nat × ListEntry)} {n : Nat}
    (h_deployment : DepositsFromL1 bridged genesis)
    (h_record : BridgeAccepts bridged record)
    (h_pool : PoolGuardedPolicy cfg.policy)
    (h_budgets : weiPerBudgetUnit * genesis.budgets.total ≤ getBalance genesis.base 0 gasPoolActor)
    (h_pay : ∀ e ∈ list, e.2.terms.pay ≤ e.2.terms.charge)
    (h_order : depositIds list = List.range n)
    (before after : List (Nat × ListEntry)) (idx : Nat) (id : DepositId) (d : L1Deposit)
    (h_list : list = before ++ (idx, .deposit id) :: after) (h_taken : record[id]? = some d) :
    ∃ es', runtimeStep cfg (runList cfg record genesis before) idx (d.ledgerAction id) =
      .ok es'
```

For the next three, `BridgeBooks bridged deposited es` says of a state that for
each kind of money of the list, withdrawn plus on the ledger is `deposited`.
`credited log r` is the sum of the deposits in a log.

### `chain_conserves`
status: approved (2027-01-01) · unit: RX.11a · headline

If the books are right at the start, they are right after any run, with what
the run credited added to what was deposited.

```lean
theorem chain_conserves (cfg : RuntimeConfig) (bridged : List ResourceId)
    (deposited : ResourceId → Nat) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (hgen : BridgeBooks bridged deposited p.state) :
    BridgeBooks bridged (fun r => deposited r + credited (runtimeFoldLogged cfg p log) r)
      (runtimeFold cfg p log).state
```

### `chain_solvent`
status: approved (2027-01-01) · unit: RX.11a · headline

No run from a start without deposits withdraws more than it credited.

```lean
theorem chain_solvent (cfg : RuntimeConfig) (bridged : List ResourceId)
    (genesis : ExtendedState) (hgen : BridgeBooks bridged (fun _ => 0) genesis)
    (log : List (Nat × LedgerAction)) (r : ResourceId) (hr : r ∈ bridged) :
    totalWithdrawn (runtimeReplay cfg genesis log) r ≤
      credited (runtimeFoldLogged cfg ⟨0, genesis⟩ log) r
```

### `chain_accounting_equation`
status: approved (2027-01-01) · unit: RX.11a · headline

What was credited is what was withdrawn plus what the bridge still holds.

```lean
theorem chain_accounting_equation (cfg : RuntimeConfig) (bridged : List ResourceId)
    (genesis : ExtendedState) (hgen : BridgeBooks bridged (fun _ => 0) genesis)
    (log : List (Nat × LedgerAction)) (r : ResourceId) (hr : r ∈ bridged) :
    let es := runtimeReplay cfg genesis log
    let deposited := credited (runtimeFoldLogged cfg ⟨0, genesis⟩ log) r
    deposited = totalWithdrawn es r + bridgeEscrowBalance deposited es r
```

### `Bridge.BridgeState.encode_injective`
status: approved (2027-01-01) · unit: RX.11a · headline

Two states of the bridge with the same bytes are the same: the same counters
and the same pending withdrawals. The conditions on the old records go, and one
on the counter comes.

```lean
theorem Bridge.BridgeState.encode_injective
    (bs₁ bs₂ : Bridge.BridgeState)
    (h_dep₁ : bs₁.nextDeposit < 256 ^ 8)
    (h_dep₂ : bs₂.nextDeposit < 256 ^ 8)
    (h_pend_len₁ : bs₁.pending.toList.length < 256 ^ 8)
    (h_pend_len₂ : bs₂.pending.toList.length < 256 ^ 8)
    (h_pend_id₁ : ∀ p ∈ bs₁.pending.toList, p.1 < 256 ^ 8)
    (h_pend_id₂ : ∀ p ∈ bs₂.pending.toList, p.1 < 256 ^ 8)
    (h_pend_size₁ : ∀ p ∈ bs₁.pending.toList,
                  (Bridge.PendingWithdrawal.encodeAsBytes p.2).size < 256 ^ 8)
    (h_pend_size₂ : ∀ p ∈ bs₂.pending.toList,
                  (Bridge.PendingWithdrawal.encodeAsBytes p.2).size < 256 ^ 8)
    (h_pend_wd₁ : ∀ p ∈ bs₁.pending.toList,
                  p.2.resource.toNat < 256 ^ 8 ∧
                  p.2.amount < 256 ^ 32 ∧
                  p.2.maxFee < 256 ^ 32 ∧
                  p.2.position < 256 ^ 8 ∧
                  p.2.wdId < 256 ^ 8)
    (h_pend_wd₂ : ∀ p ∈ bs₂.pending.toList,
                  p.2.resource.toNat < 256 ^ 8 ∧
                  p.2.amount < 256 ^ 32 ∧
                  p.2.maxFee < 256 ^ 32 ∧
                  p.2.position < 256 ^ 8 ∧
                  p.2.wdId < 256 ^ 8)
    (h_nxt₁ : bs₁.nextWdId < 256 ^ 8)
    (h_nxt₂ : bs₂.nextWdId < 256 ^ 8)
    (h : Bridge.BridgeState.encode bs₁ = Bridge.BridgeState.encode bs₂) :
    bs₁.nextDeposit = bs₂.nextDeposit ∧
    bs₁.pending.Equiv bs₂.pending ∧
    bs₁.nextWdId = bs₂.nextWdId
```

## DG.10: a week is a week

A `Moment` is a block and its time. `m ≤ n` holds when it does for both, and
`m + n` is `n` blocks later **and** `12 · n` seconds later. So a window of a
week (`standBlocks`, 50,400 blocks) is over when 50,400 blocks and seven days
have passed, whichever takes longer. Before, blocks alone counted, and an L1
with faster blocks would have shortened the week in which a false claim can be refuted.

In each of the four, only the type of the transactions changes, from
`Nat × Transaction` to `Moment × Transaction`, and `block` is called `now`.
`Attended`, in the last, now also asks that the honest claimant settles once
somebody has given notice: a stuck chain is closed after a day's notice, and
that notice is a transaction now.

### `settled_root_true`
status: approved (2027-01-01) · unit: DG.10 · headline

Every root that settles is the true one.

```lean
theorem settled_root_true (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts : List (Moment × Transaction Root)) (h_R : R.Decides L ((init genesis).run R ts))
    (h_idle : L.Idle ((init genesis).run R ts)) (h_watch : Watched R (init genesis) ts) :
    ∀ p x, ((init genesis).run R ts).settled[p]? = some x →
      x.root = L.rootAt ((init genesis).run R ts) (p + 1)
```

### `honest_bond_safe`
status: approved (2027-01-01) · unit: DG.10 · headline

Whoever claims only true roots keeps the bond and the claims.

```lean
theorem honest_bond_safe (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts us : List (Moment × Transaction Root)) (bond : Nat)
    (h_R : R.Decides L ((init genesis).run R (ts ++ us)))
    (h_idle : L.Idle ((init genesis).run R (ts ++ us)))
    (h_watch : Watched R (init genesis) (ts ++ us))
    (h_live : bond ∈ ((init genesis).run R ts).bonds)
    (h_honest : Honest R L ((init genesis).run R (ts ++ us)) bond ((init genesis).run R ts) us)
    (h_kept : ∀ now, (now, .release bond) ∉ us) :
    bond ∈ ((init genesis).run R (ts ++ us)).bonds ∧
      ∀ k ∈ ((init genesis).run R ts).claims, k.bond = bond → k.since.isSome = true →
        ((init genesis).run R (ts ++ us)).marker ≤ k.period →
          ∃ rivals, { k with rivals } ∈ ((init genesis).run R (ts ++ us)).claims
```

### `true_claim_settles`
status: approved (2027-01-01) · unit: DG.10 · headline

A true claim settles once its week is over, or a false rival can be refuted in
that very moment.

```lean
theorem true_claim_settles (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts : List (Moment × Transaction Root)) (h_R : R.Decides L ((init genesis).run R ts))
    (h_idle : L.Idle ((init genesis).run R ts)) (h_watch : Watched R (init genesis) ts)
    (h_open : ((init genesis).run R ts).closed = none) (k : Claim Root)
    (h_k : k ∈ ((init genesis).run R ts).claims)
    (h_next : k.period = ((init genesis).run R ts).marker)
    (h_true : k.IsTrue L ((init genesis).run R ts)) (now : Moment)
    (h_now : ((init genesis).run R ts).now ≤ now)
    (h_time : k.since.any (· + standBlocks ≤ now) = true) :
    (∃ c, ((init genesis).run R ts).step R now (.settle (some k.bond)) = some c ∧
      c.settled = ((init genesis).run R ts).settled ++
        [⟨L.rootAt ((init genesis).run R ts) (k.period + 1), now, k.elements⟩]) ∨
    ∃ r ∈ k.rivals, r ∈ ((init genesis).run R ts).bonds ∧ ∃ s c,
      ((init genesis).run R ts).step R now (.refute r s) = some c ∧ r ∉ c.bonds
```

### `exit_only_when_stuck`
status: approved (2027-01-01) · unit: DG.10 · headline

As long as one honest claimant attends, nobody can close the chain.

```lean
theorem exit_only_when_stuck (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts : List (Moment × Transaction Root)) (bond : Nat)
    (h_R : R.Decides L ((init genesis).run R ts)) (h_idle : L.Idle ((init genesis).run R ts))
    (h_honest : Honest R L ((init genesis).run R ts) bond (init genesis) ts)
    (h_attended : Attended R bond (init genesis) ts) :
    ((init genesis).run R ts).closed = none
```

## LI.9: the signed form

### `signingInputWith_injective`
status: approved (2027-01-01) · unit: LI.9 · headline

One signed message names one action, one signer, one number, one set of limits
and one deployment.

The message used to hold a hash of the deployment's id. It now holds the id,
which is the hash of the standard domain: the name, the version, L1's chain id
and the bridge's address. So the last part of the conclusion, `d₁ = d₂`, needs
no assumption about the hash any more, and the list of inputs in `hcf` is shorter by that.

```lean
theorem signingInputWith_injective (hH : Hash32 H) (a₁ a₂ : Action) (s₁ s₂ : ActorId)
    (n₁ n₂ : Nonce) (l₁ l₂ : Limits) (d₁ d₂ : ByteArray)
    (ha₁ : Action.fieldsBounded a₁) (ha₂ : Action.fieldsBounded a₂)
    (hn₁ : n₁ < 256 ^ 8) (hn₂ : n₂ < 256 ^ 8)
    (hcf : CollisionFreeOn
      (signingPreimages H a₁ s₁ n₁ l₁ ++ signingPreimages H a₂ s₂ n₂ l₂) H)
    (h : signingInputWith H a₁ s₁ n₁ l₁ d₁ = signingInputWith H a₂ s₂ n₂ l₂ d₂) :
    a₁ = a₂ ∧ s₁ = s₂ ∧ n₁ = n₂ ∧ l₁ = l₂ ∧ d₁ = d₂
```

## A condition less

In these five a condition goes and nothing else changes, so each holds in
every case it held in before.

### `verifierPostRootMulti_complete`
status: approved (2027-01-01) · unit: RX.11a · headline

L1's verifier reaches the right root from an honest proof. It no longer needs
that the action's numbers fit their fields (`h_action`): one
whose numbers do not fit does nothing, on L1 as on the ledger.

```lean
theorem verifierPostRootMulti_complete (hH : Hash32 H) (es : ExtendedState) (st : LedgerAction)
    (idx : Nat)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn ((stepCells es st es.bridge.nextWdId).map cellKeyPreimage) H) :
    verifierPostRootMultiWith H (commitExtendedStateWith H es) st idx
        (stepMultiBundleWith H es st)
      = some (commitExtendedStateWith H (stepFunction es st idx))
```

### `verifierPostRootMulti_eq_none_iff`
status: approved (2027-01-01) · unit: RX.11a · headline

L1's verifier refuses to answer only when the proof is bad. It loses the same
condition.

```lean
theorem verifierPostRootMulti_eq_none_iff (hH : Hash32 H) (es : ExtendedState)
    (st : LedgerAction) (idx : Nat) (b : MultiBundle) (h_wf : StateCellsWellFormed es)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (verifierPreimages H es st b) (cutHash H)) :
    verifierPostRootMultiWith H (commitExtendedStateWith H es) st idx b = none ↔
      bundleShapeOk H (commitExtendedStateWith H es) st b = false
```

### `refute_complete`
status: approved (2027-01-01) · unit: RX.11a · headline

Every false root can be refuted. It loses `h_fits`, the same condition for each
entry of the segment.

```lean
theorem refute_complete (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy)
    (record : List L1Deposit) (es : ExtendedState) (seg : List (Nat × ListEntry))
    (post : ByteArray) (h_ready : SegmentReady es seg)
    (h_cf : CollisionFreeOn (segmentKeyPreimages cfg record es seg) H) :
    refuteSegment H cfg.verify T cfg.deploymentId record seg
        (l1Root (commitExtendedStateWith H es)) post (segmentBundles H cfg record es seg) =
      if post = l1Root (commitExtendedStateWith H (runList cfg record es seg)) then .upheld
      else .refuted
```

### `exit_claim_sound`
status: approved (2027-01-01) · unit: RX.11a · headline

The exit pays only what the ledger owes. It loses the bound on how many
deposits there are: the counter in the state has one of its own (`h_bounds`).

```lean
theorem exit_claim_sound {H : ByteArray → ByteArray} (hH : Hash32 H) (book : AddressBook)
    (record : List L1Deposit) (es : ExtendedState) (now : Turn) (c : ExitClaim)
    (openings : List Opening) (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (c.preimages H record es openings) (cutHash H)) (p : Payment)
    (h : c.shown H book record (commitExtendedStateWith H es) now openings = some p) :
    c.payment book record es now = some p
```

### `exit_claim_complete`
status: approved (2027-01-01) · unit: RX.11a · headline

Everything the ledger owes can be claimed at the exit. It loses the same bound.

```lean
theorem exit_claim_complete {H : ByteArray → ByteArray} (hH : Hash32 H) (book : AddressBook)
    (record : List L1Deposit) (es : ExtendedState) (now : Turn) (c : ExitClaim)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn ((c.keyCells record es).map cellKeyPreimage) H) :
    c.shown H book record (commitExtendedStateWith H es) now (c.openings H record es) =
      c.payment book record es now
```
