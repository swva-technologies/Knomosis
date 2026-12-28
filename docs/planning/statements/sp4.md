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
- **2026-12-24.**  The owner approved the six theorems of SQ.1 as written.
- **2026-12-24.**  The owner approved the two theorems of OP.0 and the eight
  headline statements it changed (`headlines.md`).
- **2026-12-24.**  The owner approved OP.1's `postedSlots_run` as written.
- **2026-12-24.**  The owner approved the ten theorems of SQ.6 and SQ.7a, the
  headline statements that follow from them (`headlines.md`), the three of
  SQ.8a and the three of DA.6d, as written.
- **2026-12-24.**  The owner approved the two headline statements that BF.6b
  shortened (`headlines.md`), and AD.8's three, one of them new, as written.
- **2026-12-24.**  The owner approved the two theorems of BF.1, the three of
  WD.1, and the two headline statements that WD.1 changed (`headlines.md`), as
  written.
- **2026-12-24.**  The owner approved the four theorems of SR.1 as written.
- **2026-12-24.**  The owner approved the three headline statements that name
  the field `swaps` (`headlines.md`).
- **2026-12-24.**  The owner approved the five theorems of BF.8a as written.
- **2026-12-28.**  The owner approved LI.7's `question_right` as written.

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

SQ.6 restates the first and the third entry of this section, and
`topUp_never_stranded` for its `Terms`; the current text is under "SQ.6 and
SQ.7a" below.  The drain bound is deleted there.

## SQ.1: turns and the action list

### What the reviewer is asked

1. `L1Inbox.ofCalls` is the model of `KnomosisInbox` and of the seats
   SQ.2 adds: a function of the calls L1 ran.  `turnList` is what a turn
   runs, which is what a claim is about.
2. A seat counts for a period if it was taken at least two periods before,
   and its draw is recorded in the period before.  A place is free again
   a week after the last period of its seat, when the bond is.
3. `order_from_l1` replaces the plan's words "determined by L1 data for
   every behaviour of every sequencer" by what can go wrong: no later call
   changes a closed turn.  The two others of the plan's exit line are
   `queued_runs` and `entries_ignore_sequencers`, which need no assumption
   on who holds a turn.
4. The model leaves out the calls the contract refuses because nobody
   settled for a month.

### `holder_fixed`
status: approved · unit: SQ.1 · headline

```lean
theorem holder_fixed (pick : Nat → Nat → Nat → Nat) (random turn : Nat)
    (calls : List (EthAddress × Nat × SeatCall))
    (h : ∀ c ∈ calls, turn / periodTurns ≤ c.2.1 + 1 ∧ c.2.1 ≤ turn / periodTurns + 1)
    (seats : List Seat) :
    let after := calls.foldl (fun seats c => changeSeats seats c.1 c.2.1 c.2.2) seats
    holder pick after random turn = holder pick seats random turn ∨
      holder pick after random turn = none
```

The list may change while a period is drawn for and runs; a turn keeps its holder or loses it to a slash.

- **Witness.**  A seat taken, one given up and one slashed in the period of the draw.
- **Consumer.**  SQ.2 (the contract's list of seats).

### `order_from_l1`
status: approved · unit: SQ.1 · headline

```lean
theorem order_from_l1 (R : InboxRules) (calls later : List L1Call) (turn : Nat)
    (h : ∀ c ∈ later, turnCloses turn ≤ c.block) :
    (ofCalls R (calls ++ later)).turnList turn = (ofCalls R calls).turnList turn
```

- **Witness.**  A call after the turn has closed.
- **Consumer.**  DG.4a (the watcher runs a closed turn once), SQ.4.

### `entries_ignore_sequencers`
status: approved · unit: SQ.1 · headline

```lean
theorem entries_ignore_sequencers (R : InboxRules) (calls : List L1Call) :
    let quiet := calls.filter (!L1Call.ofSequencer ·)
    (ofCalls R calls).queue = (ofCalls R quiet).queue ∧
      (ofCalls R calls).deposits = (ofCalls R quiet).deposits
```

- **Witness.**  A history with a seat, a draw and a posting beside the entries.
- **Consumer.**  SQ.5.

### `queued_runs`
status: approved · unit: SQ.1 · headline

```lean
theorem queued_runs (R : InboxRules) (calls : List L1Call) :
    ∀ e ∈ (ofCalls R calls).queue.queue,
      (e.place.turn * Governance.slotsPerTurn + e.place.first,
        .queued e.action.signer e.action.action) ∈
        (ofCalls R calls).turnList e.place.turn
```

- **Witness.**  A queued action in a turn with a deposit and a posting.
- **Consumer.**  DA.6c, SQ.5.

### `deposit_runs`
status: approved · unit: SQ.1 · headline

```lean
theorem deposit_runs (R : InboxRules) (calls : List L1Call) (id : DepositId)
    (h_id : id < (ofCalls R calls).record.length) :
    ∃ place ∈ (ofCalls R calls).depositPlaces,
      (place.turn * Governance.slotsPerTurn + (ofCalls R calls).queueEnd place.turn + place.first,
        .deposit id) ∈ (ofCalls R calls).turnList place.turn
```

- **Witness.**  A deposit behind that action.
- **Consumer.**  AD.3's `deposit_always_applies`, whose hypotheses on the list `actionList_from_inbox` discharges.

### `posted_by_holder`
status: approved · unit: SQ.1 · headline

```lean
theorem posted_by_holder (R : InboxRules) (calls : List L1Call) :
    (∀ p ∈ (ofCalls R calls).postings, ∃ before c after, calls = before ++ c :: after ∧
      c.msg = .post p.turn p.slots ∧ (ofCalls R before).holderOf R p.turn = some c.caller ∧
      turnOpens p.turn < c.block ∧ c.block < turnCloses p.turn) ∧
    ((ofCalls R calls).postings.map Posting.turn).Nodup
```

- **Witness.**  The posting of that turn.
- **Consumer.**  SQ.2, SQ.6 (whom a posting pays).

## OP.0: a log that follows L1's list

### What the reviewer is asked

1. **Runs have positions.**  Until now a run was a list of actions, and an
   action's place was its number in that list.  L1 gives every action a
   position, `3272 * turn + slot`, and leaves gaps.  So a run is a list of
   positions and actions, and one whose position is not past the last
   accepted one is skipped.  Eight headline statements get the new type
   for the log and nothing else: `chain_solvent`,
   `chain_accounting_equation`, `nonce_never_reused`,
   `deposit_never_reapplied`, `vote_counted_once`, `tally_eq_votes_cast`,
   `enacted_requires_quorum` and `treasury_outflow_requires_enactment`.
   They say what they said, and of more runs.
2. **What L1 has is a run.**  `runList_is_run` ties the action list of L1
   (`turnList`) to the runs that every theorem of the ledger is about.
3. **A corrected log ends where L1 ends.**  `followTurn_runs_list` asks
   nothing of what the log held in the turn: not that it was honest, nor
   that it had anything in common with the list.

### `runList_is_run`
status: approved · unit: OP.0

```lean
theorem runList_is_run (cfg : RuntimeConfig) (record : List L1Deposit)
    (es : ExtendedState) (list : List (Nat × ListEntry)) (first : Nat)
    (h_first : ∀ e ∈ list, first ≤ e.1) (h_ordered : list.Pairwise (·.1 < ·.1)) :
    ∃ log, (runtimeFold cfg ⟨first, es⟩ log).state = runList cfg record es list
```

- **Consumer.**  DA.5, whose blobs become such a list.

### `followTurn_runs_list`
status: approved · unit: OP.0

```lean
theorem followTurn_runs_list {cfg : RuntimeConfig} {record : List L1Deposit}
    {h h' : History} {first stop stays : Nat} {list : List (Nat × ListEntry)}
    {before cs' : CommittedState} (h_sound : h.Sound cfg)
    (h_before : replayPrefix cfg h.genesis h.entries (h.countBefore first) = .ok before)
    (h_ordered : list.Pairwise (·.1 < ·.1))
    (h_first : ∀ e ∈ list, first ≤ e.1)
    (hok : h.followTurn cfg record first stop list = .ok (stays, h', cs')) :
    h'.Live cfg cs' ∧ cs'.state = runList cfg record before.state list
```

`before` is the state the log has at the start of the turn, `cs'` the state
at its end, and `Live` says that the log replays from genesis to that state.

- **Consumer.**  `Serve.follow`, the kernel process's answer to a closed
  turn.

## OP.1: what a holder posts

### What the reviewer is asked

1. **A posting is honest if the log is.**  A node's own log says what it
   promised its users, and its claims rest on what L1 has.  `postedSlots_run`
   says the two agree: whoever reads the posted blobs from the same state
   ends in the same state.
2. **It is about what is written, not about every log.**  `postedSlots` gives
   nothing for a log it cannot write, for example one with an action that
   would run on into the next blob.  The ledger never places one there, and
   the node says so instead of posting something else.

### `postedSlots_run`
status: approved · unit: OP.1

```lean
theorem postedSlots_run (cfg : RuntimeConfig) (record : List L1Deposit)
    (first used : Nat) (log : List LogEntry) (slots : List Stream) (next : Nat)
    (prevHash : ContentHash) (cs mid : CommittedState)
    (h_slots : postedSlots first used log = some slots)
    (h_log : replayLoopWith cfg.verify cfg.deploymentId cfg.policy next prevHash cs log = .ok mid) :
    runList cfg record cs.state (postedFrom first used slots) = mid.state
```

- **Witness.**  `runtime-serve`: the log's actions, one of them moved to the
  next blob, are posted, read back and run to the same root.
- **Consumer.**  DA.5, which compares a closed turn's blobs with the log.

## SQ.6 and SQ.7a: what a slot costs, and who gets it

The design is `docs/planning/slot_price_design.md`.  An action from a
posting runs under `Terms`: a `charge` for its signer and a `pay` for the
posting's `poster`.  Both follow from L1's record of the posting.

### What the reviewer is asked

1. **The price has one source.**  `posted_by_holder` gains one equation:
   a posting is what `postingOf` makes of the call that posted it.  That
   function reads the caller's account, the two fees of the block and the
   number of slots.  So two runs over the same L1 data charge the same.
2. **A poster cannot gain.**  For a whole turn, whatever its holder wrote
   into the slots, the pay is at most the charges and at most 1.1 times the
   cost.  Both count every entry, also those that the ledger then refuses,
   so they bound what is really paid from above.
3. **The pool needs no cap.**  The gas pool signs nothing any more.  Its ETH
   goes out only for budget that is sold back to it, one gwei a unit.
   `pool_covers_unspent_budget` says that it can always pay every unit
   there is.  It replaces the drain bound.
4. **Three headlines go**, with the code they were about: the gas pool's
   transfer caps (`gasPoolPolicy_permits_transfer_iff`), the drain bound
   (`pool_drain_bounded_on_runtime_trace`) and the swap reserve's own
   policy (`ammReservePolicy_permits_iff`).  Every deployment now runs one
   table, in which neither account signs anything
   (`binaryTable_authorized_iff`), so the reserve's guard is no longer a
   setting that an operator can leave out.
5. **No root loses a byte.**  A claim held a state root without its last
   byte.  It now holds all 32, the last one first, so `refute_sound` and
   `refute_complete` speak of the whole root, and `refute_complete` needs
   one collision assumption fewer.

### `posted_by_holder`
status: approved · unit: SQ.7a

```lean
theorem posted_by_holder (R : InboxRules) (calls : List L1Call) :
    (∀ p ∈ (ofCalls R calls).postings, ∃ before c after, calls = before ++ c :: after ∧
      c.msg = .post p.turn p.slots ∧ p = (ofCalls R before).postingOf c p.turn p.slots ∧
      (ofCalls R before).holderOf R p.turn = some c.caller ∧
      turnOpens p.turn < c.block ∧ c.block < turnCloses p.turn) ∧
    ((ofCalls R calls).postings.map Posting.turn).Nodup
```

- **Witness.**  The posting of turn 120.
- **Consumer.**  The two entries below.

### `poster_pay_le_charges`
status: approved · unit: SQ.6

```lean
theorem poster_pay_le_charges (R : InboxRules) (calls : List L1Call) (turn : Nat) :
    ∀ e ∈ (ofCalls R calls).turnList turn, e.2.terms.pay ≤ e.2.terms.charge
```

- **Witness.**  The same turn; the `runtime-action-list` suite adds one with
  real actions, one of them cut.
- **Consumer.**  `pool_covers_unspent_budget`, whose hypothesis it meets.

### `poster_pay_le_cost_plus_margin`
status: approved · unit: SQ.6

```lean
theorem poster_pay_le_cost_plus_margin (R : InboxRules) (calls : List L1Call) :
    ∀ p ∈ (ofCalls R calls).postings, ∃ c ∈ calls, c.msg = .post p.turn p.slots ∧
      10 * (10 ^ 9 * (((ofCalls R calls).turnList p.turn).map (·.2.terms.pay)).sum) ≤
        11 * (postingCost p.slots.length c.baseFee c.blobBaseFee).wei
```

- **Witness.**  The same.
- **Consumer.**  The economics note; DG.8, which gets what is left.

### `pool_covers_unspent_budget`
status: approved · unit: SQ.6

```lean
theorem pool_covers_unspent_budget (cfg : RuntimeConfig) (hguard : PoolGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (hpay : ∀ st ∈ runtimeFoldLogged cfg p log, st.terms.pay ≤ st.terms.charge)
    (hcov : weiPerBudgetUnit * p.state.budgets.total ≤ getBalance p.state.base 0 gasPoolActor) :
    let q := (runtimeFold cfg p log).state
    weiPerBudgetUnit * q.budgets.total ≤ getBalance q.base 0 gasPoolActor
```

- **Witness.**  Two transfers, a sale and a refused theft under the binary's
  table.
- **Consumer.**  BF.8a, the exit, which pays unspent budgets back.

### `budget_changes_only_by_grant_or_charge`
status: approved · unit: SQ.6

```lean
theorem budget_changes_only_by_grant_or_charge {terms : Terms} {action : Action}
    {signer : ActorId} {b b' : BudgetState} (h : nextBudgets terms action signer b = some b')
    (a : ActorId) :
    b'.balance a + budgetChargeTo (terms.charge + budgetSold action) signer a =
      b.balance a + budgetCreditTo action a + terms.payTo a
```

- **Witness.**  The `authority-budget` suite.
- **Consumer.**  `pool_covers_budget_step`.

### `queued_needs_no_budget`
status: approved · unit: SQ.6

```lean
theorem queued_needs_no_budget (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat)
    (action : Action) (signer : ActorId)
    (h : runtimeStep cfg es idx ⟨action, signer, .queued⟩ = .ok es') :
    (∀ a, es'.budgets.balance a + budgetChargeTo (budgetSold action) signer a =
        es.budgets.balance a + budgetCreditTo action a) ∧
      ∀ budgets : BudgetState, (∀ a, budgets.balance a ≤ es.budgets.balance a) →
        budgetSold action ≤ budgets.balance signer →
        ∃ es'', runtimeStep cfg { es with budgets := budgets } idx ⟨action, signer, .queued⟩ =
          .ok es''
```

The new part is a queued sale: it takes the units that it sells, and nothing
else.

### `binaryTable_authorized_iff`
status: approved · unit: SQ.6

```lean
theorem binaryTable_authorized_iff (a : ActorId) (act : Action) :
    binaryTable.toPolicy.authorized a act ↔
      a ≠ gasPoolActor ∧ a ≠ ammReserveActor ∧ act.tag ∉ unbackedMoverTags ∧
        signerBinding a act
```

- **Consumer.**  `binaryTable_poolGuarded`, the policy table's hash in the
  deploy manifest.

### `refute_sound`
status: approved · unit: SQ.6

```lean
theorem refute_sound (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (record : List L1Deposit) (es : ExtendedState) (seg : List (Nat × ListEntry))
    (post : ByteArray) (bundles : List MultiBundle) (h_ready : SegmentReady es seg)
    (h_cf : CollisionFreeOn (segmentPreimages H cfg record es seg bundles) (cutHash H))
    (h : refuteSegment H cfg.verify T cfg.deploymentId record seg
      (l1Root (commitExtendedStateWith H es)) post bundles ≠ .badWitness) :
    refuteSegment H cfg.verify T cfg.deploymentId record seg
        (l1Root (commitExtendedStateWith H es)) post bundles = .refuted ↔
      post ≠ l1Root (commitExtendedStateWith H (runList cfg record es seg))
```

### `refute_complete`
status: approved · unit: SQ.6

```lean
theorem refute_complete (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (record : List L1Deposit) (es : ExtendedState) (seg : List (Nat × ListEntry))
    (post : ByteArray) (h_ready : SegmentReady es seg) (h_fits : ∀ e ∈ seg, e.2.Fits record)
    (h_cf : CollisionFreeOn (segmentKeyPreimages cfg record es seg) H) :
    refuteSegment H cfg.verify T cfg.deploymentId record seg
        (l1Root (commitExtendedStateWith H es)) post (segmentBundles H cfg record es seg) =
      if post = l1Root (commitExtendedStateWith H (runList cfg record es seg)) then .upheld
      else .refuted
```

### `postedSlots_run`
status: approved · unit: SQ.7a

```lean
theorem postedSlots_run (cfg : RuntimeConfig) (record : List L1Deposit)
    (rates : SlotRates) (first used : Nat) (log : List LogEntry) (slots : List Stream) (next : Nat)
    (prevHash : ContentHash) (cs mid : CommittedState)
    (h_slots : postedSlots first used log = some slots)
    (h_rates : ∀ e ∈ log, e.action.terms = rates.terms e.action.slots)
    (h_log : replayLoopWith cfg.verify cfg.deploymentId cfg.policy next prevHash cs log = .ok mid) :
    runList cfg record cs.state (postedFrom rates first used slots) = mid.state
```

New: the log charged what L1's record says (`h_rates`).  A node whose log
still has the estimates runs the turn again first.

### Headlines that only take the terms along

Their meaning is the same.  Their full text is in `headlines.md`.

| Headline | Change |
|---|---|
| `Runtime.disabled_key_never_signs` | Holds under any terms |
| `FaultProof.osp_adjudicates_runtimeStep`, `FaultProof.slot_step_total` | The slot runs at a posting's rates |
| `FaultProof.writeSetComplete_stepFunction` | The write set is that of the whole ledger action, whose poster's budget is one of the cells |
| `FaultProof.verifierPostRootMulti_eq_none_iff`, `FaultProof.verifierAdmissible_iff`, `FaultProof.incrementalRoot_eq_commitExtendedState` | The same |
| `Runtime.queued_ignores_nonce`, `Authority.localPolicy_meta_action_independent` | The state has no `actionCost` field |

## SQ.8a: what a signer agrees to

The design is `docs/planning/slot_price_design.md` §4.  A signed action
carries `Limits`: the most it may cost (`maxCharge`), the last turn it may
run in (`lastTurn`), and whether it may not be in a turn holder's posting
(`relayOnly`).

### What the reviewer is asked

1. **The limit is on the whole cost, not on the price of a slot.**  The
   design first said "per slot".  The whole cost is what leaves the
   signer's budget, so a wallet can show it as an amount of ETH, and nobody
   has to know how many slots an action fills.
2. **Nobody pays more than they signed.**  `charge_le_signed_max` compares
   the signer's budget before and after.  What the action itself buys or
   sells is counted apart, so the difference is what it cost.
3. **Past its limits an action does nothing.**  `past_limits_is_noop` says
   that the whole state stays as it was, the nonce included, so the signer
   can sign again.
4. **The limits are signed.**  `signingInputWith_injective` now also says
   that one signed message names one set of limits.

### `charge_le_signed_max`
status: approved · unit: SQ.8a

```lean
theorem charge_le_signed_max (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat)
    (st : SignedAction) (terms : Terms)
    (h : runtimeStep cfg es idx (st.toLedger terms) = .ok es') :
    es.budgets.balance st.signer + budgetCreditTo st.action st.signer ≤
      es'.budgets.balance st.signer + st.limits.maxCharge.toNat + budgetSold st.action
```

- **Witness.**  A priced transfer at its limit.
- **Consumer.**  `docs/economic_incentive_analysis.md` §4; Licio shows the
  limit as the most an action may cost.

### `past_limits_is_noop`
status: approved · unit: SQ.8a

```lean
theorem past_limits_is_noop (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat)
    (st : SignedAction) (terms : Terms)
    (h : st.limits.maxCharge.toNat < terms.charge ∨ st.limits.lastTurn < turnOf idx) :
    runOrSkip cfg es idx (st.toLedger terms) = es
```

- **Witness.**  The same transfer one unit past its limit.
- **Consumer.**  DA.6d.

### `signingInputWith_injective`
status: approved · unit: SQ.8a

```lean
theorem signingInputWith_injective (hH : Hash32 H) (a₁ a₂ : Action) (s₁ s₂ : ActorId)
    (n₁ n₂ : Nonce) (l₁ l₂ : Limits) (d₁ d₂ : ByteArray)
    (ha₁ : Action.fieldsBounded a₁) (ha₂ : Action.fieldsBounded a₂)
    (hn₁ : n₁ < 256 ^ 8) (hn₂ : n₂ < 256 ^ 8)
    (hcf : CollisionFreeOn
      (signingPreimages H a₁ s₁ n₁ l₁ d₁ ++ signingPreimages H a₂ s₂ n₂ l₂ d₂) H)
    (h : signingInputWith H a₁ s₁ n₁ l₁ d₁ = signingInputWith H a₂ s₂ n₂ l₂ d₂) :
    a₁ = a₂ ∧ s₁ = s₂ ∧ n₁ = n₂ ∧ l₁ = l₂ ∧ d₁ = d₂
```

New: `l₁` and `l₂`, and `l₁ = l₂` at the end.

## DA.6d: signed actions that anybody brings to L1

The design is `docs/planning/open_sequencing_design.md` §9.  Anybody may put
one blob of users' signed actions in line, for a fee.  It runs in its own part
of a turn, behind the queue and the deposits and before what the turn's holder
posts.

### What the reviewer is asked

1. **No holder can keep a batch out.**  `relayed_included` says that every
   slot of every batch the inbox took is in the list of its turn, at the
   batch's own price.  The turn is fixed when L1 takes the batch.
2. **No sequencer changes any of it.**  `entries_ignore_sequencers` now covers
   the relayed batches too: without the calls of any sequencer they would be
   the same, their prices included.
3. **A relayer is paid by the same rule as a poster**, at most 1.1 times what
   its batch cost.  The cost has the fee for the batch's place in it.  The
   plan said that this fee is burned and left open who bears it.  It does
   stay locked on L1, and the users of the batch share it.  If the relayer
   bore it, nobody would relay.

`poster_pay_le_charges` keeps its text.  The entries of relayed batches are
among those it speaks of.

### `relayed_included`
status: approved · unit: DA.6d

```lean
theorem relayed_included (R : InboxRules) (calls : List L1Call) :
    ∀ r ∈ (ofCalls R calls).relays, ∀ i < r.slots.length,
      (r.place.turn * Governance.slotsPerTurn + (ofCalls R calls).depositsEnd r.place.turn +
          r.place.first + i,
        .posted r.rates (blobRest r.slots i)) ∈ (ofCalls R calls).turnList r.place.turn
```

- **Witness.**  A batch in front of a posting; the `runtime-action-list` suite
  adds two in a turn whose holder is silent.
- **Consumer.**  `docs/TRUST_MODEL.md`; SQ.5 and OP.3 show it on a network.

### `entries_ignore_sequencers`
status: approved · unit: DA.6d

```lean
theorem entries_ignore_sequencers (R : InboxRules) (calls : List L1Call) :
    let quiet := calls.filter (!L1Call.ofSequencer ·)
    (ofCalls R calls).queue = (ofCalls R quiet).queue ∧
      (ofCalls R calls).deposits = (ofCalls R quiet).deposits ∧
      (ofCalls R calls).relays = (ofCalls R quiet).relays
```

New: the last line.

### `poster_pay_le_cost_plus_margin`
status: approved · unit: DA.6d

```lean
theorem poster_pay_le_cost_plus_margin (R : InboxRules) (calls : List L1Call) :
    let s := ofCalls R calls
    (∀ p ∈ s.postings, ∃ before c after, calls = before ++ c :: after ∧
      c.msg = .post p.turn p.slots ∧
      10 * (10 ^ 9 * s.paidIn p.turn (s.entriesEnd p.turn) p.slots.length) ≤
        11 * (((ofCalls R before).feesOf c).cost p.slots.length).wei) ∧
    ∀ r ∈ s.relays, ∃ before c after latest, calls = before ++ c :: after ∧
      c.msg = .relay r.slots latest ∧
      10 * (10 ^ 9 * s.paidIn r.place.turn (s.depositsEnd r.place.turn + r.place.first)
          r.slots.length) ≤
        11 * (((ofCalls R before).relayFees c r.slots latest).cost r.slots.length).wei
```

New: the half about relayed batches.  Each half now sums the slots of one
batch (`paidIn`), because a turn can have several.

## AD.8: the bridge signs nothing

### What the reviewer is asked

1. **A deposit has an origin of its own.**  An action of the ledger is
   `signed`, `queued` or `deposited`, and only L1's record of a deposit makes
   one of the third kind.  The ledger admits a deposit of that origin and no
   other, so no policy, key or queue entry can make one.
2. **`registerIdentity` is gone.**  `replaceKey` is the only action that writes
   a key.  An account's first key is a `replaceKey` which its own L1 address
   queues.
3. **`KeysOwnerBound`** is what the new theorem asks of a deployment: its
   policy lets nobody but the account itself replace the account's key.  The
   binary's table does that (`keysOwnerBound_binaryTable`).
4. **The two deposit theorems lose their assumptions about the bridge's key.**
   They no longer ask who queued what (`QueuedByCallers`), and `DepositsFromL1`
   no longer says that the bridge has no key and no policy of its own, that
   nobody can give it a key, and that the table lets it credit deposits.
   With the origin, none of that matters.
5. `bridgeAuthorizedAction_eq_true_iff` is deleted with the policy it speaks of.

### `key_changes_only_by_owner`
status: approved · unit: AD.8 · headline

```lean
theorem key_changes_only_by_owner {cfg : RuntimeConfig} (h_policy : KeysOwnerBound cfg.policy)
    {es es' : ExtendedState} {idx : Nat} {st : LedgerAction}
    (hok : runtimeStep cfg es idx st = .ok es') {a : ActorId}
    (h_changed : es'.registry[a]? ≠ es.registry[a]?) :
    st.signer = a ∧ (st.origin = .queued ∨
      ∃ nonce sig terms limits key, st.origin = .signed nonce sig terms limits ∧
        es.registry[a]? = some key ∧ key.size ≠ 0 ∧
        cfg.verify key (signingInput st.action a nonce limits cfg.deploymentId) sig = true)
```

- **In words.**  If a step changes what account `a` has as its key, then `a`
  itself did it.  Either its L1 address queued the action, or the action is
  signed with the key `a` had before, which is not the empty one.
- **Witness.**  An account without a key queues its first one.
- **Consumer.**  `docs/TRUST_MODEL.md`; it closes REM-10.

### `deposit_always_applies`
status: approved · unit: AD.8 · headline

```lean
theorem deposit_always_applies {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
    {list : List (Nat × ListEntry)}
    (h_deployment : DepositsFromL1 cfg T bridged genesis)
    (h_record : BridgeAccepts bridged record)
    (h_once : (depositIds list).Nodup)
    (before after : List (Nat × ListEntry)) (idx : Nat) (id : DepositId) (d : L1Deposit)
    (h_list : list = before ++ (idx, .deposit id) :: after) (h_taken : record[id]? = some d)
    (h_budget : (runList cfg record genesis before).budgets.balance d.recipient + d.units
      < 2 ^ 64) :
    ∃ es', runtimeStep cfg (runList cfg record genesis before) idx (d.ledgerAction id) =
      .ok es'
```

Gone: the hypothesis `h_callers : QueuedByCallers list`, and four fields of
`DepositsFromL1` (`credits`, `keyless`, `noKey`, `noPolicy`).

### `only_recorded_deposits_credited`
status: approved · unit: AD.8 · headline

```lean
theorem only_recorded_deposits_credited {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
    {list : List (Nat × ListEntry)}
    (h_deployment : DepositsFromL1 cfg T bridged genesis)
    (h_record : BridgeAccepts bridged record) :
    ∀ id entry, (runList cfg record genesis list).bridge.consumed[id]? = some entry →
      id ∈ depositIds list ∧ record[id]?.map L1Deposit.entry = some entry
```

Gone: the same.

## BF.1: a withdrawal is paid against a settled root

L1 is given a record of a withdrawal, a period that has settled, and a proof.
It pays if the record passes `withdrawalOpens` against that period's root, once
for each number (`KnomosisBridge.withdrawWithProof`).

```lean
def withdrawalOpens (H : ByteArray → ByteArray) (root : StateCommit) (wd : PendingWithdrawal)
    (p : SmtMultiProof) : Bool :=
  verifyStateCell H root (.bridgePending wd.wdId) (withdrawalCellValue wd) p
```

`withdrawalCellValue wd` is what the state's cell holds once `wd` is pending.
`WithdrawalFits wd` says that the amount and the highest fee are below `2^256`,
and the position and the number below `2^64`: the ABI's own widths.  `settled_root_true` gives
the other half, that a settled root is a root of the ledger.

Retired with the second tree that only withdrawals had: `verifyProof_complete`,
`verifyProof_sound`.

### `withdrawal_claim_sound`
status: approved · unit: BF.1 · headline

```lean
theorem withdrawal_claim_sound (hH : Hash32 H) (es : ExtendedState) (wd : PendingWithdrawal)
    (p : SmtMultiProof) (h_wf : StateCellsWellFormed es)
    (h_bounds : ExtendedState.CanonicalBounds es) (h_fits : WithdrawalFits wd)
    (h_cf : CollisionFreeOn (withdrawalPreimages H es wd p) (cutHash H))
    (h : withdrawalOpens H (commitExtendedStateWith H es) wd p = true) :
    es.bridge.pending[wd.wdId]? = some wd
```

- **In words.**  A record that passes against a state's root is a withdrawal of
  that state, field for field, whoever built the proof.
- **Hypotheses.**  Every state the ledger reaches is well formed and within the
  bounds (BD.3).  The hash has no collision among the strings that this one
  check and this one state name.
- **Witness.**  A state with one withdrawal, and its proof.
- **Consumer.**  `KnomosisBridge.withdrawWithProof`, compared with
  `withdrawalOpens` on `withdrawal_claim.json`.

### `withdrawal_claim_complete`
status: approved · unit: BF.1 · headline

```lean
theorem withdrawal_claim_complete (hH : Hash32 H) (es : ExtendedState) (wd : PendingWithdrawal)
    (h_wf : StateCellsWellFormed es) (h_id : wd.wdId < 256 ^ 8)
    (h_cf : CollisionFreeOn ((withdrawalCells es wd).map cellKeyPreimage) H)
    (h : es.bridge.pending[wd.wdId]? = some wd) :
    withdrawalOpens H (commitExtendedStateWith H es) wd
      (proveStateCells H es [.bridgePending wd.wdId]) = true
```

- **In words.**  A pending withdrawal passes, by a proof that anybody can build
  from the state.
- **Witness.**  The same state.

## WD.1: a withdrawal can be sold

The bridge pays a withdrawal about a week after it was made.  Until then
anybody may buy it on L1 (`KnomosisBridge.buyWithdrawal`): the buyer pays the
recipient the amount less a fee, and the bridge later pays the buyer.
`PayoutBook` (`LegalKernel/FaultProof/WithdrawalSale.lean`) is what the bridge
keeps of that.

```lean
inductive Call where
  | buy (wd : PendingWithdrawal) (buyer : EthAddress) (fee block seen : Nat) (onChain : Bool)
  | collect (root : StateCommit) (wd : PendingWithdrawal) (proof : SmtMultiProof)

def act (H : ByteArray → ByteArray) (b : PayoutBook) : Call → Option PayoutBook
  | .buy wd buyer fee block seen onChain =>
    if wd.recipient ≠ EthAddress.zero ∧ b.buyerOf wd = none ∧ ¬ b.isPaid wd.wdId ∧
        onChain ∧ saleOpens wd ≤ seen + 1 ∧ (saleFee wd block).any (fee ≤ ·) then
      some { b with sold := ⟨wd, buyer, wd.amount - fee⟩ :: b.sold }
    else none
  | .collect root wd proof =>
    if wd.recipient ≠ EthAddress.zero ∧ ¬ b.isPaid wd.wdId ∧ withdrawalOpens H root wd proof then
      some { b with paid := ⟨wd, b.ownerOf wd⟩ :: b.paid }
    else none
```

`ownerOf wd` is the buyer of exactly this record, or its recipient if it has
none.  `run H {} calls` is a run of calls from the start; a refused one changes
nothing.  The one hypothesis is about payments, not about sales:

```lean
def Call.OfLedger (H : ByteArray → ByteArray) (es : ExtendedState) : Call → Prop
  | .buy .. => True
  | .collect root wd proof => withdrawalOpens H root wd proof = true →
      es.bridge.pending[wd.wdId]? = some wd
```

It says that what the bridge accepts under a settled root is a withdrawal of
the ledger.  `settled_root_true` and `withdrawal_claim_sound` give that, because
no action removes a withdrawal.

### What the reviewer is asked

1. A buyer may buy a withdrawal that the ledger does not have.  The bridge
   cannot tell yet, so that costs its buyer the price and changes nothing for
   the true one: a sale is recorded under the whole record.
2. The most a buyer may keep (`saleFee`) rises for 300 blocks from the closing
   of the withdrawal's turn, to the smaller of `maxFee` and the amount, and
   falls to nothing at the first block in which the period could settle.
   From then on nothing is sold.
3. The buyer names a block after which nothing could change the turn, and the
   sale fails if this chain has another in its place.

### `withdrawal_paid_once`
status: approved · unit: WD.1 · headline

```lean
theorem withdrawal_paid_once (calls : List Call) (h : ∀ c ∈ calls, c.OfLedger H es) :
    ((run H {} calls).paid.map (·.wd.wdId)).Nodup ∧
      ∀ p ∈ (run H {} calls).paid,
        es.bridge.pending[p.wd.wdId]? = some p.wd ∧ p.to = (run H {} calls).ownerOf p.wd
```

- **In words.**  Whatever is bought and collected, in whatever order, no number
  is paid twice.  Every payment is for a withdrawal of the ledger, with its
  amount, and went to its buyer, or to its recipient if nobody bought it.
- **Witness.**  A withdrawal that is bought and then paid.
- **Consumer.**  `KnomosisBridge`, compared with `act` on
  `withdrawal_sale.json`; MV.3.

### `sale_leaves_escrow`
status: approved · unit: WD.1 · headline

```lean
theorem sale_leaves_escrow (calls : List Call) (h : ∀ c ∈ calls, c.OfLedger H es) :
    (run H {} calls).paid.map (·.wd) =
        (run H {} (calls.filter fun c => !c.isBuy)).paid.map (·.wd) ∧
      ∀ r, (run H {} calls).paidOut r ≤ totalWithdrawn es r
```

- **In words.**  The bridge pays the same withdrawals as if nobody had bought
  any, and no more of a resource than the ledger let go of.  With
  `chain_solvent`, that is no more than was deposited.
- **Witness.**  The same two calls.

### `sale_price_fair`
status: approved · unit: WD.1 · headline

```lean
theorem sale_price_fair (H : ByteArray → ByteArray) (calls : List Call) :
    ∀ s ∈ (run H {} calls).sold, s.wd.amount ≤ s.price + s.wd.maxFee
```

- **In words.**  Every buyer paid the recipient at least the amount less the
  highest fee that the withdrawal names.
- **Witness.**  38 units paid for a withdrawal of 40 that names a fee of 2.

### Headlines whose statement changed

`PendingWithdrawal.encode_injective` and `BridgeState.encode_injective` say the
same of the record with its new field: both gain the bound `maxFee < 256 ^ 32`
for each withdrawal, beside the one on the amount.  `l2LogIndex` is now called
`position`.

## SR.1: swap rounds

Design: `docs/planning/swap_rounds_design.md`.  Modules:
`LegalKernel/Swaps/`, `LegalKernel/Runtime/SwapReachable.lean`.

A run is any list of submissions, folded from a state without swaps.
`swapLog` is the swap actions it accepted, each with its signer.  In a log
`L`, `L.taken n r` is what round `n` took of resource `r`, `L.paidInto k` what
one account paid into a round in one direction (`k`), `L.asked k` the least it
asked for, `L.Ordered k` that it ordered at all, and `L.settled` the payments
made: whose order, and how much.

```lean
def ReserveGuardedPolicy (P : AuthorityPolicy) : Prop :=
  ∀ signer act, P.authorized signer act → Action.sparesReserve signer act

def Round.sound (r : Round) : Prop :=
  minimumLiquidity ≤ r.x ∧ minimumLiquidity ≤ r.y ∧
    r.num < sizeLimit ∧ r.den < sizeLimit ∧ r.inBand
```

The first says that nobody takes from the pool's reserve but by a swap.  It is
proved of the table every deployment has (`binaryTable_reserveGuarded`).
`inBand` is the 2% rule.

### What the reviewer is asked

1. There is no escrow account.  The pool's record counts what finished rounds
   owe (`SwapState.owes`), and money moves once, when an order is settled.
2. A settlement names the order's direction and the amount it pays, and the
   ledger refuses any other amount.  An account that ordered both ways in one
   round is settled twice, once for each.
3. The design note named six theorems.  Here `round_price_uniform` also says
   what `round_price_within_band` was to say, and `round_conserves` what
   `round_product_nondecreasing` was to say.

### `round_price_uniform`
status: approved · unit: SR.1 · headline

```lean
theorem round_price_uniform (cfg : RuntimeConfig) (hguard : ReserveGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.swaps = .empty)
    (n : RoundId) :
    let L := swapLog (runtimeFoldLogged cfg p log)
    ∃ R : Round, R.tx = L.taken n 0 ∧ R.ty = L.taken n 1 ∧
      (∀ r a, L.Ordered ((n, r), a) → R.sound) ∧
      ∀ r a out, (((n, r), a), out) ∈ L.settled → out = R.out r (L.paidInto ((n, r), a))
```

- **In words.**  A round has one set of totals: what all its orders paid in.
  Its price is within 2% of the one it started at.  Every payment is exactly
  what those totals give for what the account paid in.
- **Witness.**  A round with three orders, both ways, one of them paid.

### `order_gets_its_minimum`
status: approved · unit: SR.1 · headline

```lean
theorem order_gets_its_minimum (cfg : RuntimeConfig) (hguard : ReserveGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.swaps = .empty) :
    let L := swapLog (runtimeFoldLogged cfg p log)
    ∀ k out, (k, out) ∈ L.settled → L.asked k ≤ out
```

- **In words.**  An account is paid at least the sum of the minimums that its
  orders named.
- **Witness.**  The same run: 9,970 paid where 9,700 was asked for.

### `accepted_order_settles`
status: approved · unit: SR.1 · headline

```lean
theorem accepted_order_settles (cfg : RuntimeConfig) (hguard : ReserveGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.swaps = .empty)
    (h_bounded : BalancesBounded p.state) :
    let L := swapLog (runtimeFoldLogged cfg p log)
    let q := (runtimeFold cfg p log).state
    (L.settled.map Prod.fst).Nodup ∧
      ∀ k, L.Ordered k → (∀ out, (k, out) ∉ L.settled) →
        ∀ now signer, k.1.1 < roundOf now → ∃ out,
          (nextSwaps now (.swap (.settle k.1.1 k.1.2 k.2 out)) signer q.base q.swaps).isSome ∧
            0 < out ∧ out ≤ reserveOf q.base (paidIn k.1.2)
```

- **In words.**  No order is paid twice.  An order not paid yet can be, in any
  turn after its round and by anybody: some amount is accepted, it is more than
  nothing, and the reserve holds it.
- **Witness.**  The same run, which leaves an order to be paid.

### `round_conserves`
status: approved · unit: SR.1 · headline

```lean
theorem round_conserves (cfg : RuntimeConfig) (hguard : ReserveGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.swaps = .empty) :
    let q := (runtimeFold cfg p log).state
    q.swaps.owes 0 ≤ reserveOf q.base 0 ∧ q.swaps.owes 1 ≤ reserveOf q.base 1 ∧
      reserveOf p.state.base 0 * reserveOf p.state.base 1 ≤
        (reserveOf q.base 0 - q.swaps.owes 0) * (reserveOf q.base 1 - q.swaps.owes 1)
```

- **In words.**  The reserve holds everything the pool owes.  What is left over,
  ETH times BOLD, is never less than at the start: payments round in the pool's
  favour and the fee stays in it.
- **Witness.**  The same run, which leaves the pool owing BOLD.

### Headlines whose statement changed

The ledger state has one more field, `swaps`, and three headlines write a state
out in full, so they name it.  In each it is the field of the state that the
theorem starts from, and nothing else changes:
`Authority.localPolicy_meta_action_independent`,
`Runtime.queued_ignores_nonce` and `Runtime.queued_needs_no_budget`.
Status: approved.

## BF.8a: what the bridge pays once the chain is closed

Modules: `LegalKernel/Runtime/Exit.lean`, `LegalKernel/Runtime/ExitCover.lean`,
`LegalKernel/FaultProof/ClaimChainExit.lean`.  When a chain may be closed is
RF.1's `ClaimChain.Transaction.close` (`sp3.md`).  From then on the bridge pays
against the last settled root:

```lean
def payee (book : AddressBook) (es : ExtendedState) (a : ActorId) : Option EthAddress :=
  let to :=
    if a = gasPoolActor ∨ a = ammReserveActor then none
    else if a < firstTreasury then book.lookupRev a
    else (es.governance.room? (a - firstTreasury)).map (·.exitAddress)
  to.filter (· ≠ EthAddress.zero)

/-- The payment of `amount` to an account; `none` for nothing. -/
def payTo (book : AddressBook) (es : ExtendedState) (a : ActorId) (r : ResourceId) (amount : Nat) :
    Option Payment :=
  if amount = 0 then none else (payee book es a).map (⟨·, r, amount⟩)

namespace ExitClaim

/-- **What the bridge pays for a claim** when the last settled state is `es`;
    `none` if it pays nothing. -/
def payment (book : AddressBook) (record : List L1Deposit) (es : ExtendedState) :
    ExitClaim → Option Payment
  | balance r a => payTo book es a r (getBalance es.base r a)
  | budget a => payTo book es a 0 (weiPerBudgetUnit * es.budgets.balance a)
  | deposit id => record[id]?.bind fun d =>
    if es.bridge.consumed[id]? = none then
      payTo book es d.recipient d.resource (d.userAmount + d.poolAmount)
    else none
  | order n r a => (es.swaps.round? n).bind fun round =>
    (es.swaps.order? n r a).bind fun order =>
      payTo book es a (paidIn r) (round.round.out r order.amount)
```

Whoever wants to be paid shows the cells that say what it is owed
(`ExitClaim.cells`), each with a proof (`ExitClaim.shown`).  `ExitBook` is what
the bridge remembers: the sales and payments of withdrawals, the root the chain
was closed at, and the claims paid.  It refuses a sale once the chain is closed.

### What the reviewer is asked

1. **Whom the bridge pays** (`payee`).  Nobody for the gas pool and the swap
   pool, whose money stays locked, and nobody for an account without an address.
2. **An open order gets what its round pays**, never its money back.  A settled
   root ends a period, and a period holds whole rounds.
3. **`Attended`** asks for three transactions, each of which anybody can send.
   That they are enough is the last theorem.

### `exit_claim_sound`
status: approved · unit: BF.8a · headline

```lean
theorem exit_claim_sound {H : ByteArray → ByteArray} (hH : Hash32 H) (book : AddressBook)
    (record : List L1Deposit) (es : ExtendedState) (c : ExitClaim) (openings : List Opening)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_ids : record.length ≤ 2 ^ 64)
    (h_cf : CollisionFreeOn (c.preimages H record es openings) (cutHash H)) (p : Payment)
    (h : c.shown H book record (commitExtendedStateWith H es) openings = some p) :
    c.payment book record es = some p
```

- **In words.**  What the bridge pays for a claim that it is shown is what the state with
  that root owes by it: to whom, of what, and how much.  The hash has no
  collision among the strings involved.
- **Witness.**  The 600 units of ETH of account 7, whose third deposit is not credited yet.

### `exit_claim_complete`
status: approved · unit: BF.8a · headline

```lean
theorem exit_claim_complete {H : ByteArray → ByteArray} (hH : Hash32 H) (book : AddressBook)
    (record : List L1Deposit) (es : ExtendedState) (c : ExitClaim)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_ids : record.length ≤ 2 ^ 64)
    (h_cf : CollisionFreeOn ((c.keyCells record es).map cellKeyPreimage) H) :
    c.shown H book record (commitExtendedStateWith H es) (c.openings H record es) =
      c.payment book record es
```

- **In words.**  Whatever a state owes can be shown, by openings that anybody can build from
  the state.
- **Witness.**  The same claim.

### `exit_paid_once`
status: approved · unit: BF.8a · headline

```lean
theorem exit_paid_once {H : ByteArray → ByteArray} (book : AddressBook) (record : List L1Deposit)
    (es : ExtendedState) (root : StateCommit) (calls : List Call)
    (h : ∀ c ∈ calls, c.OfLedger H book record es root) :
    let b := run H book record {} calls
    (b.withdrawals.paid.map (·.wd.wdId)).Nodup ∧ (b.paid.map (·.1)).Nodup ∧
      (∀ p ∈ b.withdrawals.paid,
        es.bridge.pending[p.wd.wdId]? = some p.wd ∧ p.to = b.withdrawals.ownerOf p.wd) ∧
      ∀ p ∈ b.paid, p.1.payment book record es = some p.2
```

- **In words.**  Whatever calls are made, in whatever order, before the chain is closed and
  after: no withdrawal is paid twice and no claim is; each withdrawal is the
  ledger's and went to its owner, and each claim was paid what the last settled
  state owes by it.
- **Witness.**  The chain is closed, and account 7 claims its ETH, its budget and its third
  deposit, each twice.

### `exit_covered`
status: approved · unit: BF.8a · headline

```lean
theorem exit_covered {H : ByteArray → ByteArray} {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
    {list : List (Nat × ListEntry)}
    (h_deployment : DepositsFromL1 cfg T bridged genesis)
    (h_record : BridgeAccepts bridged record)
    (h_pool : PoolGuardedPolicy cfg.policy) (h_reserve : ReserveGuardedPolicy cfg.policy)
    (h_budgets : weiPerBudgetUnit * genesis.budgets.total ≤ getBalance genesis.base 0 gasPoolActor)
    (h_swaps : genesis.swaps = .empty)
    (h_order : list.Pairwise (·.1 < ·.1)) (h_pay : ∀ e ∈ list, e.2.terms.pay ≤ e.2.terms.charge)
    (book : AddressBook) (root : StateCommit) (calls : List ExitBook.Call)
    (h_calls : ∀ c ∈ calls, c.OfLedger H book record (runList cfg record genesis list) root) :
    let b := ExitBook.run H book record {} calls
    ∀ r ∈ bridged, b.withdrawals.paidOut r + b.paidOut r ≤ depositedOnL1 record r
```

- **In words.**  For each bridged asset, the withdrawals paid before and after the chain was
  closed and everything the exit pays are together at most what L1 ever took in
  deposits.
- **Witness.**  The same calls, over a ledger with three deposits.

### `exit_only_when_stuck`
status: approved · unit: BF.8a · headline

```lean
theorem exit_only_when_stuck (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts : List (Nat × Transaction Root)) (bond : Nat)
    (h_R : R.Decides L ((init genesis).run R ts)) (h_idle : L.Idle ((init genesis).run R ts))
    (h_honest : Honest R L ((init genesis).run R ts) bond (init genesis) ts)
    (h_attended : Attended R bond (init genesis) ts) :
    ((init genesis).run R ts).closed = none
```

- **In words.**  Nobody can close a chain that is attended (`Attended`): one claimant has
  claimed the period in time, nothing refutable has stood for a day, and that
  claimant's claim is settled within the notice day once it can be.
- **Witness.**  A dispute that is refuted and settled, after which somebody tries to close the
  chain.  `open_chain_needs_refuter` in `ClaimChainControls.lean` closes a chain
  whose refuter always fails, and `open_chain_needs_attendance` one that nobody
  watches.

`Attended` is:

```lean
def Attended (R : Refuter Root) (bond : Nat) :
    ClaimChain Root → List (Nat × Transaction Root) → Prop
  | _, [] => True
  | c, t :: ts =>
    (c.hasBatch c.marker = true → exitOpens c.marker ≤ t.1 →
      ∃ k ∈ c.claims, k.bond = bond ∧ k.period = c.marker ∧ k.since.isSome = true) ∧
    (∀ k ∈ c.claims, c.marker ≤ k.period → k.since.any (· + cutoffBlocks ≤ t.1) = true →
      ∀ s : SegmentId, s.period = k.period → c.isSegment s = true →
        R.refuted s (c.before k s) (k.element s.place) = false) ∧
    (exitOpens c.marker + noticeBlocks ≤ t.1 →
      (c.step R t.1 (.settle (some bond))).isNone = true) ∧
    Attended R bond (c.next R t) ts
```

## LI.7: what an app is told before a wallet opens

### `question_right`
status: approved · unit: LI.7 · headline

```lean
theorem question_right (verify : PublicKey → ByteArray → Signature → Bool) (rs : RuntimeState)
    (draws : Nat → Option UInt64) (st : SignedAction) (h_direct : st.limits.relayOnly = false) :
    (trueDraw draws (rs.placeOf st / Governance.slotsPerTurn) st.action = true ∧
        ∃ result, processPureWith verify rs.deploymentId rs st = .ok result) ↔
      (rs.outlook draws st).runs = true ∧ SignatureGood (rs.config verify) rs.state st
```

- **In words.**  Somebody asks about an action.  If the answer is that it would
  run, and it is then signed well and sent with nothing in between, it runs.  If
  the answer is no, it does not run, whoever signs it.
- **Not said.**  That the sentences mean what the checks do.  That is tested
  (`LegalKernel/Test/Checks/Sentences.lean`).  An action that has to be relayed
  is answered as if it had been, and the theorem leaves it out.
