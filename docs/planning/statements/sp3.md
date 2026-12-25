<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Statement packet SP3: refutation and admission statements

Remediation plan §4.3.  This packet grows as its units start.  It opens
with AD.2b, which follows AD.2a directly.

## Review record

`status:` is `proposed` until a statement reviewer signs an entry off.

- **2026-12-23.**  The owner approved `verifierAdmissible_iff` and
  `slotsAt_sound` as written.
- **2026-12-23.**  The owner approved the six theorems of DA.6a and the 19
  headlines that DA.6a restated over `LedgerAction`, as written.
- **2026-12-23.**  The owner approved `only_recorded_deposits_credited` and
  `deposit_always_applies` as written.
- **2026-12-23.**  The owner approved `osp_adjudicates_runtimeStep` and
  `slot_step_total` as written.
- **2026-12-23.**  The owner approved `refute_sound`, `refute_complete`,
  `settled_root_true`, `honest_bond_safe`, `true_claim_settles` and
  `refuter_decides` as written, with the five rules that sharpen RF.0's note.
- **2026-12-24.**  The owner approved the three theorems of DG.4a and the
  three of DG.4b as written.
- **2026-12-24.**  The owner approved `only_recorded_deposits_credited` and
  `deposit_always_applies` as AD.8 shortened them.
- **2026-12-24.**  The owner approved DG.3's changes to three definitions
  behind the statements of RF.1 and RF.3. No statement changed:
  `Setting.refuter` judges the root after a segment before the one in front
  of it, `record` keeps the ring's place for the next period free, and
  `postAgain` works on a closed chain (`../refutation_protocol_design.md`
  §8).

## AD.2b: the verifier's admission check

### What the reviewer is asked

1. The check runs on the values a bundle carries and on the policy
   table, and the theorem compares its verdict with the runtime's own
   admission at the true pre-state.
2. The bundle is arbitrary: it may come from a dishonest party.  It has
   to open the step's cells against the pre-root (`bundleShapeOk`), and
   `verifierPreimages` is the finite set on which the hash must not
   collide, exactly as in `verifierPostRootMulti_sound`.
3. The bulk pair is excluded by `FaultProofAdjudicable`.  An action
   whose fields exceed their heads needs no hypothesis: neither side
   admits it.

### `verifierAdmissible_iff`
status: approved · unit: AD.2b · headline

```lean
theorem verifierAdmissible_iff {H : ByteArray → ByteArray} (hH : Hash32 H)
    (verify : PublicKey → ByteArray → Signature → Bool) (T : PolicyTable) (d : ByteArray)
    (es : ExtendedState) (st : SignedAction) (b : MultiBundle)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (verifierPreimages H es st b) (cutHash H))
    (h_adj : FaultProofAdjudicable st.action = true)
    (h_ok : bundleShapeOk H (commitExtendedStateWith H es) st.action st.signer b = true) :
    verifierAdmissible verify T d (bundleValueAt b) st = true ↔
      BridgeAdmissibleWith verify T.toPolicy d es st ∧ stepGatesAdmit es st = true
```

- **Witness.**  The honest bundle for one transfer, which both sides
  admit (`Meta/HashWitnesses.lean`).
- **Consumer.**  AD.4 (`osp_adjudicates_runtimeStep`) and AD.6, the
  Solidity mirror of the check.

### Settled debt

`apply_bridge_admissible_with_budget_eq` gets the witness it owed: the
same transfer.  Its statement does not change.

## DA.1b: what an opened run of a blob decides

### What the reviewer is asked

1. KZG is not formalised.  `VectorCommitment` is any commitment to a
   list of field elements that can be opened at a run of neighbouring
   places.
2. `PositionBindingOn S VC` speaks of the openings listed in `S` and of
   no others, as `CollisionFreeOn` does.  A statement about every proof
   would be false for KZG, where a proof of a false value exists and is
   only hard to find.
3. The run may start before the slots in question, because L1 opens
   whole cells.  It has to cover the `k` slots asked about and nine
   more, or stop at the end of the batch.

### `slotsAt_sound`
status: approved · unit: DA.1b

```lean
theorem slotsAt_sound {Com Proof α : Type} (VC : VectorCommitment Com Proof)
    (c : SlotCodec α) (data values : List Stream) (proof : Proof) (first size s k : Nat)
    (hbind : PositionBindingOn [⟨data, first, values, proof⟩] VC)
    (hopen : VC.verifyOpen (VC.commit data) first values proof = true)
    (hfirst : first ≤ elementsPerSlot * s)
    (hcover : elementsPerSlot * (s + slotsToOpen size s k) ≤ first + values.length)
    (hsize : elementsPerSlot * size ≤ data.length) (hs : s ≤ size) :
    ∀ i < k, slotResult c (openedSlots first values s (slotsToOpen size s k)) i =
      slotResult c ((slotsOfElements data).take size) (s + i)
```

- **Witness.**  A commitment that is the list itself, and a batch opened
  at every segment (suite `encoding-blob-slots`).
- **Consumer.**  DA.2 and RF.2b.

## AD.2c, AD.4: what the verifier says of a slot

### What the reviewer is asked

1. `slotStep` is the definition of truth here.  It reads the slot, puts
   the signer's expected nonce back, runs `runtimeStep`, and leaves the
   state alone where there is no action or the runtime refuses it.
2. `slotPostRoot` returns `none` for one reason: the bundle does not open
   the cells of the action the slot holds.  A refutation that brings such
   a bundle proves nothing and may be sent again.
3. The deployment's table is the runtime's policy (`h_policy`) and admits
   no bulk action (`h_only`), as the `knomosis` binary's always does.
4. The first theorem is about any bundle, so its hash assumption lists
   the submitter's strings.  The second is about the honest one and needs
   only that the keys of the cells do not collide.

### `osp_adjudicates_runtimeStep`
status: approved · unit: AD.4 · headline

```lean
theorem osp_adjudicates_runtimeStep {H : ByteArray → ByteArray} (hH : Hash32 H)
    (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (es : ExtendedState) (idx : Nat) (slots : List Stream) (b : MultiBundle) (r : StateCommit)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (slotPreimages H es slots b) (cutHash H))
    (h : slotPostRoot H cfg.verify T cfg.deploymentId (commitExtendedStateWith H es) idx slots b
      = some r) :
    r = commitExtendedStateWith H (slotStep cfg es idx slots)
```

- **Consumer.**  RF.2b (`refute_sound`).

### `slot_step_total`
status: approved · unit: AD.2c · headline

```lean
theorem slot_step_total {H : ByteArray → ByteArray} (hH : Hash32 H)
    (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (es : ExtendedState) (idx : Nat) (slots : List Stream)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (slotKeyPreimages es slots) H) :
    slotPostRoot H cfg.verify T cfg.deploymentId (commitExtendedStateWith H es) idx slots
        (slotBundle H es slots)
      = some (commitExtendedStateWith H (slotStep cfg es idx slots))
```

- **Consumer.**  RF.2b (`refute_complete`).
- **Witness, for both.**  A transfer in one slot, with the bundle of an
  honest poster (`Meta/HashWitnesses.lean`).

## DA.6a: the L1 inbox

### What the reviewer is asked

1. `LedgerAction` is what the ledger runs: an action, the account it acts
   for, and an origin.  A `signed` origin carries a nonce and a signature.
   A `queued` one carries nothing, because L1 authenticated the caller.
   Nothing a user submits decodes to a queued action; only a reader of the
   L1 inbox makes one.
2. `Lane` is one range of every turn.  It is a parameter, so the theorems
   hold for the sizes SQ.0 fixes, and for deposits and relayed batches too.
   An entry is placed once, when L1 records it.
3. `Inbox.ofCalls` is the queue after a list of L1 calls.  It gives an
   address its account number at its first accepted call.  A call names no
   account, so there is nothing for a caller to forge.
4. The empty key means disabled.  `Authentic` refuses every signature under
   it whatever the verifier answers, and `replaceKey` may set it.

### `batch_slots_disjoint`
status: approved · unit: DA.6a · headline

```lean
theorem batch_slots_disjoint (es : List InboxEntry) :
    ((lane.schedule es).Pairwise fun newer older => older.turn = newer.turn →
        older.first + older.slots ≤ newer.first) ∧
      ∀ turn, usedIn turn (lane.schedule es) ≤ lane.capacity ∧
        ∀ slot, slot < usedIn turn (lane.schedule es) ↔
          ∃ p ∈ lane.schedule es, p.turn = turn ∧ p.first ≤ slot ∧ slot < p.first + p.slots
```

- **Witness.**  Three entries of one block, in a range of 104 slots.

### `forced_included`
status: approved · unit: DA.6a · headline

```lean
theorem forced_included (es : List InboxEntry) (e : InboxEntry)
    (h_order : (es ++ [e]).Pairwise fun a b => a.block ≤ b.block)
    (h_size : e.slots ≤ lane.largest) :
    let p := lane.place (lane.schedule es) e
    e.block + delayBlocks ≤ p.turn * turnBlocks ∧
      p.turn ≤ e.due + backlog e.due (lane.schedule es) / (lane.capacity - lane.largest + 1) ∧
      (lane.accepts (lane.schedule es) e →
        ∀ later, p ∈ lane.schedule (es ++ e :: later))
```

- **Witness.**  A fourth entry behind them.

- **Reading it.**  `e.due` is the first turn that opens 64 blocks after the
  entry.  `backlog` counts the slots already given out from that turn on.
  The last conjunct says an accepted entry keeps its place whatever is
  recorded later.  No hypothesis mentions a sequencer.

### `queued_acts_only_as_caller`
status: approved · unit: DA.6a · headline

```lean
theorem queued_acts_only_as_caller (lane : Lane) (calls : List InboxCall)
    (h_room : 4 + calls.length < 2 ^ 63) :
    ∀ e ∈ (ofCalls lane calls).queue, ∃ c ∈ calls,
      e.action = ⟨c.action, e.action.signer, .queued⟩ ∧
      (∀ addr, (ofCalls lane calls).book.lookup addr = some e.action.signer ↔ addr = c.caller) ∧
      4 ≤ e.action.signer.toNat ∧ e.action.signer.toNat < 2 ^ 63
```

- **Witness.**  Calls from two addresses, one of them calling twice.

### `queued_ignores_nonce`
status: approved · unit: DA.6a · headline

```lean
theorem queued_ignores_nonce (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat)
    (action : Action) (signer : ActorId) (nonces : NonceState) :
    runtimeStep cfg { es with nonces := nonces } idx ⟨action, signer, .queued⟩ =
      (runtimeStep cfg es idx ⟨action, signer, .queued⟩).map fun es' =>
        { es' with nonces := nonces }
```

- **Witness.**  An account whose nonce somebody else has moved.

### `queued_needs_no_budget`
status: approved · unit: DA.6a · headline

```lean
theorem queued_needs_no_budget (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat)
    (action : Action) (signer : ActorId)
    (h : runtimeStep cfg es idx ⟨action, signer, .queued⟩ = .ok es') :
    (∀ a, es'.budgets.balance a = es.budgets.balance a + budgetCreditTo action a) ∧
      ∀ budgets : BudgetState, (∀ a, budgets.balance a ≤ es.budgets.balance a) →
        ∃ es'', runtimeStep cfg { es with budgets := budgets } idx ⟨action, signer, .queued⟩ =
          .ok es''
```

- **Witness.**  An account with no budget at all.

### `disabled_key_never_signs`
status: approved · unit: DA.6a · headline

```lean
theorem disabled_key_never_signs (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat)
    (st : SignedAction) (key : PublicKey) (h_key : es.registry[st.signer]? = some key)
    (h_empty : key.size = 0) :
    runtimeStep cfg es idx st = .error .notAdmissible
```

- **Witness.**  A registered account with the empty key.

- **Consumer, for all six.**  DA.6b (the L1 contract), AD.3 and AD.8
  (deposits and first keys), SQ.1 and BF.8a.

### Headlines whose statement changed

These were approved over `SignedAction` and are now over `LedgerAction`,
so they cover queued actions as well.  Nothing else in them changed but
where noted.

- `apply_bridge_admissible_with_budget_eq`, `runtimeStep_ext`,
  `writeSetComplete_stepFunction`, `deposit_never_reapplied`,
  `incrementalRoot_eq_commitExtendedState`, `chain_solvent`,
  `chain_accounting_equation`, `verifierAdmissible_iff`.
- `vote_counted_once`, `tally_eq_votes_cast`, `enacted_requires_quorum`,
  `treasury_outflow_requires_enactment`.
- `nonce_never_reused`: the accepted *signed* actions have distinct pairs of
  signer and nonce.  A queued action has no nonce to reuse.
- `verifierPostRootMulti_sound`, `verifierPostRootMulti_complete`,
  `verifierPostRootMulti_eq_none_iff`: the verifier takes the whole action,
  because what a step costs depends on its origin.
- `honest_challenger_wins_against_invalid_state_root`,
  `anchored_challenger_wins`, `honest_sequencer_wins`: still about signed
  actions; the arrow is the inclusion of `SignedAction` in `LedgerAction`.

## AD.3: deposits from L1

### What the reviewer is asked

1. The bridge's record is a list of deposits, and a deposit's id is its
   place in it.  The action list names a deposit by id alone, so the poster
   chooses neither the account nor the amount.
2. `BridgeAccepts` is what the bridge checks before it takes a deposit: a
   bridged asset, budget bought with ETH only, the swap pool's part no more
   than the whole fee, and the sum of all deposits of an asset below 2^256.
3. `DepositsFromL1` is what the deployment fixes: its policy is a table in
   which nothing but the bridge makes or destroys a bridged asset, and its
   books start empty.  It says nothing of the bridge's key (AD.8, `sp4.md`).
4. `h_budget` is a limit the bridge cannot see: the account's action budget
   and what the deposit adds stay below 2^64 units of 1 gwei, which is
   about 150 times all the ETH there is.
5. `h_once` says that the list names no deposit twice.  L1 builds the list
   that way: each batch takes the deposits after the last one taken (DG.2).

### `deposit_always_applies`
status: approved · unit: AD.3, shortened by AD.8 · headline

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

- **Witness.**  Three deposits credited out of order, behind an action the
  account queued.

### `only_recorded_deposits_credited`
status: approved · unit: AD.3, shortened by AD.8 · headline

```lean
theorem only_recorded_deposits_credited {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
    {list : List (Nat × ListEntry)}
    (h_deployment : DepositsFromL1 cfg T bridged genesis)
    (h_record : BridgeAccepts bridged record) :
    ∀ id entry, (runList cfg record genesis list).bridge.consumed[id]? = some entry →
      id ∈ depositIds list ∧ record[id]?.map L1Deposit.entry = some entry
```

- **Witness.**  The same list; the books hold the second deposit.

- **Consumer, for both.**  DG.2 (the L1 record), AD.8 (the bridge signs
  nothing) and BF.8b (the exit returns what was never credited).

## RF.2a, RF.2b: what L1 says of a claimed root

### What the reviewer is asked

1. `pre` and `post` are elements of the claim's blob.  L1 holds a zero
   byte and the first 31 bytes of a root (`l1Root`).  An element of any
   other form, or no element at all, is not a root and is refuted with
   nothing shown.
2. The segment is a stretch of the action list, and `runList` is what
   the ledger does with it (AD.3).  So the theorems cover posted slots,
   queue entries and deposits alike.
3. `h_ready` asks for a ledger whose cells fit their widths, that has a
   price for an action and one account with a key, and whose counters
   have room to the end of the segment.  It holds everywhere if it holds
   at genesis (`SegmentReady.run`).  The price and the key put a node at
   the top of the state tree, which is what lets L1 leave out the last
   byte of a root.
4. In `refute_sound` the bundles are anybody's, and `segmentPreimages`
   names the strings they hash, as in `osp_adjudicates_runtimeStep`.  The
   theorem says nothing of `badWitness`, which has no effect on L1.
5. In `refute_complete` the bundles are the honest ones, and only cell
   keys must not collide.  `h_fits` is the width of queued actions and
   deposits, which L1 reads from bytes of that width
   (`fits_of_bridgeAccepts` for deposits).

### `refute_sound`
status: approved · unit: RF.2b · headline

```lean
theorem refute_sound (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (record : List L1Deposit) (es : ExtendedState) (seg : List (Nat × ListEntry))
    (post : ByteArray) (bundles : List MultiBundle) (h_ready : SegmentReady es seg)
    (h_cf : CollisionFreeOn ((stateCellTags es).map cellKeyPreimage ++
      segmentPreimages H cfg record es seg bundles) (cutHash H))
    (h : refuteSegment H cfg.verify T cfg.deploymentId record seg
      (l1Root (commitExtendedStateWith H es)) post bundles ≠ .badWitness) :
    refuteSegment H cfg.verify T cfg.deploymentId record seg
        (l1Root (commitExtendedStateWith H es)) post bundles = .refuted ↔
      post ≠ l1Root (commitExtendedStateWith H (runList cfg record es seg))
```

- **Witness.**  The honest bundles for a segment with one transfer, and the root it
  leaves (`Meta/HashWitnesses.lean`).
- **Consumer.**  RF.3, as the first of the two facts it assumes of a refuter.

### `refute_complete`
status: approved · unit: RF.2b · headline

```lean
theorem refute_complete (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (record : List L1Deposit) (es : ExtendedState) (seg : List (Nat × ListEntry))
    (post : ByteArray) (h_ready : SegmentReady es seg) (h_fits : ∀ e ∈ seg, e.2.Fits record)
    (h_cf : CollisionFreeOn ((stateCellTags es).map cellKeyPreimage ++
      segmentKeyPreimages cfg record es seg) H) :
    refuteSegment H cfg.verify T cfg.deploymentId record seg
        (l1Root (commitExtendedStateWith H es)) post (segmentBundles H cfg record es seg) =
      if post = l1Root (commitExtendedStateWith H (runList cfg record es seg)) then .upheld
      else .refuted
```

- **Witness.**  The same segment, against an element that is no root.
- **Consumer.**  RF.3, as the second; DG.1b mirrors `refuteSegment`.

## RF.1, RF.3: the claim chain

### What the reviewer is asked

1. The machine (`FaultProof/ClaimChain.lean`) is the design approved in
   RF.0.  Five of its rules are new or sharper:
   - bonds are numbered, and a burned number never comes back;
   - closing is refused while the oldest unsettled period can settle,
     where the note had closing settle it;
   - after closing, false claims can still be burned for a day, and then
     every bond that is left is free.  The note left an honest bond with an
     unsettled claim locked for ever;
   - a period without a batch takes no claim, and a claim that waits for
     blobs can be neither refuted nor shown nor settled;
   - a transaction that needs an old period's record is refused once the
     ring has written over it.
2. A root is any type.  `Ledger.after` is what the ledger does with a
   segment, `L.rootAt c p` the true root before period `p`, and
   `Ledger.Idle` says that a turn with no batch does nothing.
3. `Refuter.Decides` is all that is asked of a refuter: after a true root
   it refutes exactly what is not the true root after the segment.
   `refuter_decides` shows it of `refuteSegment`.  Its premise `Sound`
   lists what RF.2b asks for, segment by segment, and that somebody who
   knows the ledger shows the honest bundles.
4. `Watched` is the one assumption about people: when a claim of the
   period at the marker, with the settled root as its start, has stood its
   seven days, no refutation of it is outstanding.
5. `honest_bond_safe` splits the run where the bond is looked at first.
   `Honest` says that the claims under the bond are true all along, which
   its owner alone decides, and `h_kept` that the owner does not take the
   bond back.  Of a claim only the list of rivals can change.
6. `true_claim_settles` gives one step: a settlement, or the end of a
   rival.  That the rivals run out is the cut-off of `showRival` and
   the numbering of bonds, and is not part of the statement.

### `settled_root_true`
status: approved · unit: RF.3 · headline

```lean
theorem settled_root_true (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts : List (Nat × Transaction Root)) (h_R : R.Decides L ((init genesis).run R ts))
    (h_idle : L.Idle ((init genesis).run R ts)) (h_watch : Watched R (init genesis) ts) :
    ∀ p x, ((init genesis).run R ts).settled[p]? = some x →
      x.root = L.rootAt ((init genesis).run R ts) (p + 1)
```

- **Witness.**  A dispute over a ledger of numbers: a true claim, a false one shown as its
  rival, the refutation, and the settlement (`Meta/ClaimWitnesses.lean`).
- **Consumer.**  The bridge's payouts (BF.1, WD.1) and the exit (BF.8a).

### `honest_bond_safe`
status: approved · unit: RF.3 · headline

```lean
theorem honest_bond_safe (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts us : List (Nat × Transaction Root)) (bond : Nat)
    (h_R : R.Decides L ((init genesis).run R (ts ++ us)))
    (h_idle : L.Idle ((init genesis).run R (ts ++ us)))
    (h_watch : Watched R (init genesis) (ts ++ us))
    (h_live : bond ∈ ((init genesis).run R ts).bonds)
    (h_honest : Honest R L ((init genesis).run R (ts ++ us)) bond ((init genesis).run R ts) us)
    (h_kept : ∀ block, (block, .release bond) ∉ us) :
    bond ∈ ((init genesis).run R (ts ++ us)).bonds ∧
      ∀ k ∈ ((init genesis).run R ts).claims, k.bond = bond → k.since.isSome = true →
        ((init genesis).run R (ts ++ us)).marker ≤ k.period →
          ∃ rivals, { k with rivals } ∈ ((init genesis).run R (ts ++ us)).claims
```

- **Witness.**  The true claim in that dispute, from before its rival is refuted.
- **Consumer.**  DG.4b, whose watcher claims under its own bond; RF.4.

### `true_claim_settles`
status: approved · unit: RF.3 · headline

```lean
theorem true_claim_settles (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts : List (Nat × Transaction Root)) (h_R : R.Decides L ((init genesis).run R ts))
    (h_idle : L.Idle ((init genesis).run R ts)) (h_watch : Watched R (init genesis) ts)
    (h_open : ((init genesis).run R ts).closed = none) (k : Claim Root)
    (h_k : k ∈ ((init genesis).run R ts).claims)
    (h_next : k.period = ((init genesis).run R ts).marker)
    (h_true : k.IsTrue L ((init genesis).run R ts)) (block : Nat)
    (h_block : ((init genesis).run R ts).block ≤ block)
    (h_time : k.since.any (· + standBlocks ≤ block) = true) :
    (∃ c, ((init genesis).run R ts).step R block (.settle (some k.bond)) = some c ∧
      c.settled = ((init genesis).run R ts).settled ++
        [⟨L.rootAt ((init genesis).run R ts) (k.period + 1), block, k.elements⟩]) ∨
    ∃ r ∈ k.rivals, r ∈ ((init genesis).run R ts).bonds ∧ ∃ s c,
      ((init genesis).run R ts).step R block (.refute r s) = some c ∧ r ∉ c.bonds
```

- **Witness.**  The same claim after seven days, with the rival still alive.
- **Consumer.**  BF.8a (`exit_only_when_stuck`).

### `refuter_decides`
status: approved · unit: RF.3 · headline

```lean
theorem refuter_decides {shown : SegmentId → List (List MultiBundle)} (h : S.Sound c H shown) :
    (S.refuter H shown).Decides (S.ledger c H) c
```

- **Witness.**  A chain whose first turn holds the transfer of RF.2b's witness.
- **Consumer.**  The three theorems above, which it brings down to the ledger.

## DG.4a: what a watcher shows L1

The refuter's completeness (`refute_complete`) is about the bundles that
`stepMultiBundle` builds, and it builds each proof from every entry of the
state.  The kernel process keeps the state's tree, so it walks down to the
opened cells instead, and these theorems say that the two are equal.  For that
the tree keeps, in a leaf, the hash of the entry's value instead of the leaf's
own hash: a proof has to show it when a neighbour is opened as well.

### What the reviewer is asked

1. **The proof from the tree is the honest one.**  `stepBundle_stateTree`, for
   any hash, and `CommittedState.bundle_of`, for the binary's.  The hypothesis
   is the one `incrementalRoot_eq_commitExtendedState` has: the hash tells the
   state's cell keys apart.
2. **A tree's hash now names the hash function.**
   `incrementalRoot_eq_commitExtendedState` says `.hash H` where it said
   `.hash`.  Nothing else in it changed.

### `stepBundle_stateTree`
status: approved · unit: DG.4a

```lean
theorem stepBundle_stateTree (hH : Hash32 H) (es : ExtendedState) (st : LedgerAction)
    (h_inj : KeyInjectiveOn H (stateCellTags es)) :
    stepBundle H es (stateTree H es) st = stepMultiBundleWith H es st
```

- **Consumer.**  `CommittedState.bundle_of`.

### `CommittedState.bundle_of`
status: approved · unit: DG.4a

```lean
theorem CommittedState.bundle_of (es : ExtendedState) (st : LedgerAction)
    (h_keys : KeyInjectiveOn hashBytes (stateCellTags es)) :
    (CommittedState.of es).bundle st = stepMultiBundle es st
```

- **Consumer.**  The kernel process's `steps` request (`docs/abi.md` §8.2),
  which DG.4b's watcher refutes with.

### `incrementalRoot_eq_commitExtendedState`
status: approved · unit: DG.4a (first approved with CK.5) · headline

```lean
theorem incrementalRoot_eq_commitExtendedState (hH : Hash32 H) (es : ExtendedState)
    (st : LedgerAction) (idx : Nat)
    (h_inj : KeyInjectiveOn H (st.writeCellsAt es ++ stateCellTags es)) :
    (stepTree H es (stepFunction es st idx) st (stateTree H es)).hash H =
      commitExtendedStateWith H (stepFunction es st idx)
```

## DG.4b: the watcher's rule

`knomosis-l1 --watch` compares a claim with the ledger's roots and sends what
is due.  `ClaimChain.watch` is that rule: `burnStart` for a claim that starts
from another root than the settled one, and otherwise `refute` for the first
segment with a false root.  The Rust follows it, held to it by
`claim_watch.json`: 60 random runs of the claim chain with every claim in them.

### What the reviewer is asked

1. **What the watcher sends burns the bond** (`watch_burns`), if the refuter
   decides segments as `refuter_decides` says.
2. **What it leaves alone is true** (`isTrue_of_watch_none`), for a claim that
   could settle next.  The third hypothesis leaves out a claim that starts from
   a false root of a period that has not settled: nobody can burn that yet,
   and it cannot settle before that period does.  The fourth says that the last
   settled root is true, which is `settled_root_true`.
3. **Forgetting is safe** (`sound_forget`): a process that drops the states of
   settled periods still answers with the ledger's own states.

### `watch_burns`
status: approved · unit: DG.4b

```lean
theorem watch_burns {R : Refuter Root} {L : Ledger Root} {c : ClaimChain Root}
    (h_R : R.Decides L c) {k : Claim Root} (h_k : c.claimOf k.bond k.period = some k)
    {t : Transaction Root} (h : watch L c k = some t) : c.act R t = some (c.burn k.bond)
```

- **Consumer.**  `runtime/knomosis-l1/src/watcher.rs`.

### `isTrue_of_watch_none`
status: approved · unit: DG.4b

```lean
theorem isTrue_of_watch_none {L : Ledger Root} {c : ClaimChain Root} {k : Claim Root}
    (h_since : k.since.isSome) (h_m : c.marker ≤ k.period)
    (h_start : k.start = L.rootAt c k.period)
    (h_settled : ∀ r, c.rootBefore k.period = some r → r = L.rootAt c k.period)
    (h : watch L c k = none) : k.IsTrue L c
```

- **Consumer.**  `runtime/knomosis-l1/src/watcher.rs`, which joins and settles
  only such claims.

### `sound_forget`
status: approved · unit: DG.4b

```lean
theorem sound_forget (cfg : RuntimeConfig) (h : History) (count : Nat)
    (hs : h.Sound cfg) : (h.forget count).Sound cfg
```

- **Consumer.**  The kernel process's `forget` request (`docs/abi.md` §8.2).
