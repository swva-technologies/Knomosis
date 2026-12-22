<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Statement packet SP1: the Phase 1a theorem chain

Remediation plan §4.3 and §8.  This packet holds the statements the
Phase 1a proofs will prove: the hash-generic SMT core (HP.4b), verifier
soundness and completeness (VS.1a to VS.8, VS.11) and the settlement
corollaries (GM.3), plus one statement TR.4 introduced
(`adjacent_divBelow_ne`).  No proof in HP.4b, VS or GM.3 starts before
its entry here is `approved` by a statement reviewer (plan §3.2).

Each entry gives the Lean signature as source text, the witness it
will carry, its consumer, and review notes.  The signatures are
written against the names HP.4a and RX.8a will introduce (the `With`
forms below); where those units choose a different spelling, the
statement keeps its meaning and the entry is re-submitted only if a
hypothesis or conclusion changes.  When a theorem lands tagged
`@[headline]`, its elaborated form moves into `headlines.md` and
`statement_check` holds it there.

`status:` is `approved` for every entry a statement reviewer signed off
on 2026-12-21 (review record below), or `superseded` where RX.8 or the
VS proofs have since changed the statement (tables below).

## Vocabulary

Every hash-generic statement takes the same two binders:

```lean
(H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
```

and states collision-freeness only on a named finite list, as
`Bridge.CollisionFreeOn S H` does today.  New definitions this packet
relies on (each a deliverable of the unit named):

| Name | Unit | Meaning |
|---|---|---|
| `smtRootListAuxWith H`, `multiWalkWith H`, `multiSiblingsWith H`, `smtCellKeyWith H`, `cellLeafWith H`, `stateCellEntriesWith H`, `openedOfWith H`, `commitExtendedStateWith H`, `frontierOfWith H`, `pathSortedWith H` | HP.4a | The existing definitions with `hashBytes` replaced by `H`; the existing names are these at `H := hashBytes`, by `rfl` |
| `smtRootPreimagesWith H`, `emptyRootPreimagesWith H`, `stateCommitSmtPreimagesWith H` | HP.4a | The existing pre-image lists over `H` |
| `multiWalkPreimagesWith H d opened sibs` | VS.1a | Every string `multiWalkWith H d opened sibs` hashes, adversary siblings included, in walk order |
| `verifierPreimagesWith H es st b` | VS.6 | Both walks' pre-images for bundle `b`, the cell-identity pre-images of the derived frontier, and `stateCommitSmtPreimagesWith H es es` |
| `verifierPostRootMultiWith H` | HP.4a | `verifierPostRootMulti` over `H` |
| `stepFunction es st idx` | RX.3a | `productionApplyBudget (es.withAdvancedEpoch idx) st idx`, the epoch length read from the committed `budgetPolicy` cell (decided 2026-12-14) |
| `registryOpeningPreimages es signer v p` | GM.3 | The pre-images `verifyStateCellProof` hashes for the registry opening, with the true state's |
| `truthRoot cfg genesis log k` | GM.3 | `commitExtendedState (runtimeReplay cfg genesis (log.take k))` (RX.2) |

## Questions for the reviewer

1. **`stepFunction` takes no `RuntimeConfig`.**  Plan §9.1 writes
   `stepFunction cfg es st idx`, but the same section moves
   `epochLength` into the committed `budgetPolicy` cell so the root
   binds it.  The step then needs nothing from `cfg`, and a `cfg`
   argument would let the statement name an epoch length the chain
   does not commit to.  This packet drops it; RX.3a's text follows if
   the reviewer agrees.
2. **GM.3 before AD.4 carries an admission hypothesis.**  `truthRoot`
   folds `runtimeStep`, which skips an entry it rejects, while the
   verifier always computes the admitted step (or the no-op of a
   failing law precondition).  Until AD.4 proves the verifier
   adjudicates `runtimeStep` itself, the GM.3 corollaries assume the
   disputed entry was admitted (`h_admitted`).  It is a named
   hypothesis, register debt owned by AD.4, not an assumption hidden in
   `truth`.
3. **`CanonicalBounds` and `StateCellsWellFormed` stay hypotheses** on
   the pre-state in VS.6 and GM.3.  BD.3 discharges `CanonicalBounds`
   for reachable states; nothing yet discharges `StateCellsWellFormed`
   for them.  Proposal: BD.3's scope grows to cover it, so GM.3's
   restatement over `runtimeReplay` can drop both in SP2.
4. **VS.8's shape predicate** is new: `bundleShapeOk` names the
   checks `verifierPostRootMulti` makes before the walks, so `none` has
   a characterisation a mirror can test against row by row.
5. **The game's signature check against admission.**  The terminate
   arm adjudicates an entry whose signature fails
   `signatureAdmissible verify gs.deploymentId step registryValue` as
   the no-op `low.commit`, while `truthRoot` skips an entry
   `runtimeStep` rejects.  GM.3 proves the two agree when
   `verify = cfg.verifier`, the deployment ids match and the registry
   opening is sound; the statements carry those as hypotheses rather
   than assuming the agreement.
6. **`adjacent_divBelow_ne`** replaced `adjacent_div_ne`, whose
   conclusion was `False` (TR.4).  It needs a reviewer's confirmation
   that it says what the multiproof's gap count uses.

## Review record (2026-12-21)

The statement reviewer's answers, relayed by the project owner:

1. Approved: `stepFunction` takes no `RuntimeConfig`; RX.3a's text
   follows.
2. Approved: the GM.3 corollaries carry `h_admitted`, register debt
   owned by AD.4.
3. Approved, with BD.3's scope grown: BD.3 discharges both
   `CanonicalBounds` and `StateCellsWellFormed` for reachable states,
   so GM.3's restatement over `runtimeReplay` drops both (SP2).
4. Approved as written: `bundleShapeOkWith`.
5. Approved: the signature-check agreement is carried as hypotheses
   (`verify = cfg.verifier`, matching deployment ids, a sound registry
   opening).
6. Confirmed: `adjacent_divBelow_ne` says what the gap count uses.

Every other entry is approved as written.

## Restated by RX.8 (2026-12-22)

RX.8 replaced the sparse tree by a path-compressed one before the proofs
below started, so some entries changed form.  The packet keeps the text
that was reviewed; the statements in force are in `headlines.md`, each
`proposed` until a reviewer approves it.

| Entry | Statement in force |
|---|---|
| `smtRootListAuxWith_perm_of_eq_under_collision_free` | `smtRoot_perm_of_eq_under_collision_free`; collision-freeness is of the 31-byte `cutHash H` |
| `multiWalkWith_eq_smtRootListAuxWith` | `SmtMultiProof.root_proveCells` |
| `multiSiblingsWith_congr` | `multiSiblings_congr` |
| `multiWalkWith_sound_single` | `verifyStateCell_sound` |
| `multiWalkWith_sound`, `multiWalkWith_siblings_canonical` | `SmtMultiProof.opens_of_root`, one theorem with both conclusions |
| `gapCount_eq_gapCountClosed` | Withdrawn: no verifier uses a closed form any more |

## Restated by the VS proofs (2026-12-22)

Proving the packet changed these entries.  Each statement in force is
`proposed` in `headlines.md` until a reviewer approves it.

| Entry | Statement in force |
|---|---|
| `verifierPostRootMulti_sound` | Same conclusion; one hypothesis added, `Action.fieldsBounded st.action`. Without it the statement is false: a deposit id of 2^256 or more shares a cell key with a smaller one, and a bundle can present the wrong record (`Test/FaultProof/Terminate.lean` has the example). The runtime's width gate refuses such an action. Collision-freeness is of the 31-byte `cutHash H` (RX.8) |
| `verifierPostRootMulti_complete` | Same conclusion, with the same added hypothesis; the collision hypothesis shrinks to the cell keys |
| `verifierPostRootMulti_eq_none_iff` | Same form, with the same added hypothesis. `bundleShapeOk` has two checks instead of seven: the cells are the step's, and their claimed values walk to the pre-root. The others can never refuse, so the statement is stronger |
| `bundleValueAt_of_accepted` | `bundleReads_of_shapeOk`: assumes only that the bundle opens against the pre-root, and also gives the counter |
| `plannedBalances_of_accepted`, `derivedCellValue_of_accepted` | `plannedBalances_of_reads`, `derivedCellValue_of_reads`: for any bundle that reads the state |
| `frontier_covers_writes` | `stepCells_keyInjective`, `stepFunction_off_frontier` and `mem_stepCells_of_live` |
| `honest_bundle_accepted` | Withdrawn: `verifierPostRootMulti_complete` names the bundle |

## Restated by the GM.3 proofs (2026-12-22)

The settlement entries are stated over every `H` with 32-byte outputs,
since a witness needs a hash the kernel can run.  Three points differ
from the packet:

- **The truth function.**  The packet's `runtimeReplay (log.take k)` is
  wrong for a log with a refused entry: the replay's index does not move
  past it, so later entries would run at the wrong index.  `truthRoot`
  runs every entry at its own index and makes a refused one a no-op.  On
  a log the runtime wrote the two agree (`truthState_eq_runtimeReplay`).
- **A width check in the game.**  The batch leaf keeps each field modulo
  its width, so the model's terminal step also refuses an action too wide
  for the layout.  L1 calldata cannot carry one.
- **The signature width.**  `anchored_challenger_wins` assumes the
  committed signature is 65 bytes, the only width the verifier adaptor
  accepts.

| Entry | Statement in force |
|---|---|
| `kernelStepApply_eq_truthRoot` | As approved, for a step that has the entry's action and signer: the verifier reads neither the nonce nor the signature |
| `honest_challenger_wins_against_invalid_state_root` | As approved, without the status, single-step and pending hypotheses: a step that settles implies them. The verifier is `cfg.verify` directly |
| `anchored_challenger_wins` | As approved, with the signature width |
| `terminate_ok_requires_authentication` | Unchanged, over `H` |
| `honest_sequencer_wins` | New: when both ends of the range are true roots, the step built from the state itself is accepted and settles for the sequencer |

---

## HP.4b: the hash-generic SMT core

### `smtRootListAuxWith_perm_of_eq_under_collision_free`
status: superseded · unit: HP.4b

```lean
theorem smtRootListAuxWith_perm_of_eq_under_collision_free
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (d : Nat) (hd : d ≤ smtDepth) (e e' : SmtEntries)
    (hbd : BitsDistinctBelow d e) (hbd' : BitsDistinctBelow d e')
    (henc : EntriesEncodable e) (henc' : EntriesEncodable e')
    (hcf : Bridge.CollisionFreeOn
      (smtRootPreimagesWith H d e ++ smtRootPreimagesWith H d e' ++
        emptyRootPreimagesWith H d) H)
    (heq : smtRootListAuxWith H d e = smtRootListAuxWith H d e') :
    e.Perm e'
```

- **Witness.**  Two distinct two-entry lists that are permutations of
  each other, `H` from `exists_uniformOutputSize_collisionFreeOn` on
  the concrete pre-image list.
- **Consumer.**  `commitExtendedStateWith_determines_cells`; EP.1's
  history-commitment binding.
- **Notes.**  The `hashBytes` form keeps its current statement and
  becomes a one-line instance.  After RX.8a the tree is
  path-compressed; the statement is unchanged, which is RX.8a's exit.

### `multiWalkWith_eq_smtRootListAuxWith`
status: superseded · unit: HP.4b

```lean
theorem multiWalkWith_eq_smtRootListAuxWith
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (entries : SmtEntries) (opened : List OpenedLeaf)
    (hne : opened ≠ [])
    (hcoh : LeavesCoherentWith H smtDepth entries opened)
    (hbd : BitsDistinctBelow smtDepth opened) :
    multiWalkWith H smtDepth opened (multiSiblingsWith H smtDepth entries opened)
      = some (smtRootListAuxWith H smtDepth entries, [])
```

- **Witness.**  A three-entry tree with two opened cells, one present
  and one absent, so both leaf cases and a merge are exercised.
- **Consumer.**  VS.7, `stepMultiFold_eq_commit_post`.
- **Notes.**  No collision hypothesis: completeness holds for every
  `H`.  `hH` is kept only if the proof needs key width; otherwise the
  linter removes it and the entry is updated without re-review.

### `multiSiblingsWith_congr`
status: superseded · unit: HP.4b

```lean
theorem multiSiblingsWith_congr
    (H : ByteArray → ByteArray) (d : Nat) (e e' : SmtEntries)
    (opened : List OpenedLeaf)
    (hagree : AgreeOffOpened opened e e')
    (hbd : BitsDistinctBelow d e) (hbd' : BitsDistinctBelow d e') :
    multiSiblingsWith H d e opened = multiSiblingsWith H d e' opened
```

- **Witness.**  Two entry lists differing only at an opened key.
- **Consumer.**  VS.4, `stepMultiFold_eq_commit_post`.

### `pathSortedWith_frontierOfWith`
status: approved · unit: HP.4b

```lean
theorem pathSortedWith_frontierOfWith
    (H : ByteArray → ByteArray) (ts : List CellTag) :
    pathSortedWith H (frontierOfWith H ts) = true
```

- **Witness.**  No Prop hypotheses.
- **Consumer.**  VS.1b.

### `commitExtendedStateWith_determines_cells`
status: approved · unit: HP.4b

```lean
theorem commitExtendedStateWith_determines_cells
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es es' : ExtendedState)
    (hwf : StateCellsWellFormed es) (hwf' : StateCellsWellFormed es')
    (hcf : Bridge.CollisionFreeOn (stateCommitSmtPreimagesWith H es es') H)
    (heq : commitExtendedStateWith H es = commitExtendedStateWith H es') :
    ∀ t : CellTag, getCellValue es t = getCellValue es' t
```

- **Witness.**  Two states differing in a balance cell's encoding
  history but not its value (so the hypotheses hold with `es ≠ es'` as
  structures).
- **Consumer.**  VS.1a, EP.1.

### `exists_uniformOutputSize_collisionFreeOn`
status: superseded · unit: HP.4b

```lean
theorem exists_uniformOutputSize_collisionFreeOn
    (S : List ByteArray) (hS : S.eraseDups.length ≤ 2 ^ 256) :
    ∃ H : ByteArray → ByteArray,
      (∀ b, (H b).size = 32) ∧ Bridge.CollisionFreeOn S H
```

- **Witness.**  No Prop hypothesis beyond the cardinality bound, which
  `decide` discharges on any concrete list; the theorem is itself the
  witness source for every generic statement in this packet.
- **Consumer.**  Every `@[witness_for]` in HP.4b, VS.10 and EP.1.
- **Notes.**  The bound is necessary: a 32-byte codomain has `2^256`
  values, so no such `H` is injective on more distinct strings.  It
  generalises `exists_uniformOutputSize_collisionFreeOn_of_ne`, which
  covers two strings.
- **Superseded (2026-12-22).**  An existence proof gives an `H` the
  kernel cannot run, and the witnesses' other hypotheses compute with
  it.  `Meta/WitnessHash.lean` gives one concrete 32-byte
  `checksumHash`, and `checksumsSeparate S` decides that it is
  collision-free on `S`.

---

## VS: verifier soundness and completeness

### `multiWalkWith_sound_single`
status: superseded · unit: VS.1a

```lean
theorem multiWalkWith_sound_single
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es : ExtendedState) (hwf : StateCellsWellFormed es)
    (t : CellTag) (v : ByteArray) (sibs : List ByteArray)
    (hcf : Bridge.CollisionFreeOn
      (multiWalkPreimagesWith H smtDepth [(smtCellKeyWith H t, cellLeafWith H t v)] sibs ++
        stateCommitSmtPreimagesWith H es es) H)
    (hw : multiWalkWith H smtDepth [(smtCellKeyWith H t, cellLeafWith H t v)] sibs
      = some (commitExtendedStateWith H es, [])) :
    cellLeafWith H t v = cellLeafWith H t (getCellValue es t)
```

- **Witness.**  A two-cell state; the opened cell once present and
  once canonically absent.
- **Consumer.**  VS.1b (its `m = 1` case), and the fallback route if
  VS.1b's timebox expires.
- **Notes.**  The conclusion is on LEAVES, not values: every
  canonically absent value maps to the empty leaf, and that is the
  strongest true statement.  VS.3 turns it into a value equality using
  the decoder's canonical-form check.  The empty leaf is `H` of the
  empty seed, which `emptyRootPreimagesWith` (inside
  `stateCommitSmtPreimagesWith`) contains, so a forged leaf matching
  it is a collision inside the set rather than a preimage attack the
  hypothesis would not exclude.

### `multiWalkWith_sound`
status: superseded · unit: VS.1b

```lean
theorem multiWalkWith_sound
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es : ExtendedState) (hwf : StateCellsWellFormed es)
    (derived : List CellTag) (cells : List (CellTag × ByteArray))
    (sibs : List ByteArray)
    (hshape : frontierShapeOkWith H derived (cells.map Prod.fst) = true)
    (hcf : Bridge.CollisionFreeOn
      (multiWalkPreimagesWith H smtDepth
          (cells.map fun c => (smtCellKeyWith H c.1, cellLeafWith H c.1 c.2)) sibs ++
        stateCommitSmtPreimagesWith H es es ++
        (cells.map fun c => cellKeyPreimage c.1)) H)
    (hw : multiWalkWith H smtDepth
        (cells.map fun c => (smtCellKeyWith H c.1, cellLeafWith H c.1 c.2)) sibs
      = some (commitExtendedStateWith H es, [])) :
    ∀ c ∈ cells, cellLeafWith H c.1 c.2 = cellLeafWith H c.1 (getCellValue es c.1)
```

- **Witness.**  A four-cell state opening three cells whose keys force
  one merge and two gaps.
- **Consumer.**  VS.2, VS.3.
- **Notes.**  The cell-identity pre-images are in the set so two
  opened tags cannot share a key; `keysSeparated_cellTags` and
  `pathSortedWith_frontierOfWith` give the ascent the induction
  needs.

### `multiWalkWith_siblings_canonical`
status: superseded · unit: VS.2

```lean
theorem multiWalkWith_siblings_canonical
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es : ExtendedState) (hwf : StateCellsWellFormed es)
    (derived : List CellTag) (cells : List (CellTag × ByteArray))
    (sibs : List ByteArray)
    (hshape : frontierShapeOkWith H derived (cells.map Prod.fst) = true)
    (hcf : -- as in `multiWalkWith_sound`
      Bridge.CollisionFreeOn
      (multiWalkPreimagesWith H smtDepth
          (cells.map fun c => (smtCellKeyWith H c.1, cellLeafWith H c.1 c.2)) sibs ++
        stateCommitSmtPreimagesWith H es es ++
        (cells.map fun c => cellKeyPreimage c.1)) H)
    (hw : multiWalkWith H smtDepth
        (cells.map fun c => (smtCellKeyWith H c.1, cellLeafWith H c.1 c.2)) sibs
      = some (commitExtendedStateWith H es, [])) :
    sibs = multiSiblingsWith H smtDepth (stateCellEntriesWith H es)
             (openedOfWith H es (cells.map Prod.fst))
```

- **Witness.**  The VS.1b witness.
- **Consumer.**  VS.4 (the post-side fold reuses the siblings).
- **Notes.**  Equality of the whole list, not of a prefix: `hw`
  requires the walk to consume the wire exactly.

### `bundleValueAt_of_accepted`
status: superseded · unit: VS.3

```lean
theorem bundleValueAt_of_accepted
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (b : MultiBundle) (r' : StateCommit)
    (hwf : StateCellsWellFormed es)
    (hcf : Bridge.CollisionFreeOn (verifierPreimagesWith H es st b) H)
    (hv : verifierPostRootMultiWith H (commitExtendedStateWith H es)
      st.action st.signer idx b = some r') :
    ∀ t ∈ multiFrontierOfWith H st.action st.signer es.bridge.nextWdId,
      bundleValueAt b t = some (getCellValue es t)
```

- **Witness.**  The honest bundle `stepMultiBundle es st` (so VS.3
  generalises `bundleValueAt_stepMultiBundle`), plus a second accepted
  bundle listing the same cells in another order.
- **Consumer.**  VS.4, VS.5.
- **Notes.**  The frontier is stated at the TRUE `nextWdId`; part of
  the proof is that the bundle's claimed `nextWdId` equals it.  From
  leaf equality to value equality uses that `cellLeafWith` is
  injective on canonical encodings, which the shape checks
  (`bundleBalanceReader`'s exact-decode) enforce for the cells whose
  values are decoded.

### `plannedBalances_of_accepted`
status: superseded · unit: VS.4

```lean
theorem plannedBalances_of_accepted
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (b : MultiBundle) (r' : StateCommit)
    (hwf : StateCellsWellFormed es) (hbd : es.CanonicalBounds)
    (hcf : Bridge.CollisionFreeOn (verifierPreimagesWith H es st b) H)
    (hv : verifierPostRootMultiWith H (commitExtendedStateWith H es)
      st.action st.signer idx b = some r') :
    plannedBalances (bundleBalanceReader b) st.action st.signer
      = plannedBalances (stateBalanceReader es) st.action st.signer
```

- **Witness.**  The VS.3 witness with a transfer action.
- **Consumer.**  `derivedCellValue_of_accepted`.

### `derivedCellValue_of_accepted`
status: superseded · unit: VS.4

```lean
theorem derivedCellValue_of_accepted
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (b : MultiBundle) (r' : StateCommit)
    (hwf : StateCellsWellFormed es) (hbd : es.CanonicalBounds)
    (hcf : Bridge.CollisionFreeOn (verifierPreimagesWith H es st b) H)
    (hv : verifierPostRootMultiWith H (commitExtendedStateWith H es)
      st.action st.signer idx b = some r')
    (plan : List ((ResourceId × ActorId) × Nat))
    (hplan : plannedBalances (bundleBalanceReader b) st.action st.signer = some plan) :
    ∀ t ∈ multiFrontierOfWith H st.action st.signer es.bridge.nextWdId,
      derivedCellValue (bundleValueAt b) (getCellValue es .budgetPolicy)
          st.action st.signer idx plan t
        = some (getCellValue (stepFunction es st idx) t)
```

- **Witness.**  The VS.3 witness at an index on each side of an epoch
  boundary.
- **Consumer.**  VS.6.
- **Notes.**  Holds for the policy cell too once RX.3a derives its
  post-value (`advanceEpoch`) instead of copying it; that is why VS.4
  waits for RX.3a.

### `frontier_covers_writes`
status: superseded · unit: VS.5

```lean
theorem frontier_covers_writes
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (b : MultiBundle) (r' : StateCommit)
    (hwf : StateCellsWellFormed es)
    (hcf : Bridge.CollisionFreeOn (verifierPreimagesWith H es st b) H)
    (hv : verifierPostRootMultiWith H (commitExtendedStateWith H es)
      st.action st.signer idx b = some r') :
    bundleNextWdId b = es.bridge.nextWdId ∧
    (∀ t, getCellValue (stepFunction es st idx) t ≠ getCellValue es t →
      t ∈ multiFrontierOfWith H st.action st.signer es.bridge.nextWdId) ∧
    KeyInjectiveOnWith H (.budgetPolicy ::
      verifierWriteCells st.action st.signer es.bridge.nextWdId) ∧
    BitsDistinctBelow smtDepth (stateCellEntriesWith H es) ∧
    BitsDistinctBelow smtDepth (stateCellEntriesWith H (stepFunction es st idx))
```

- **Witness.**  The VS.3 witness; a withdraw action so the
  `nextWdId`-dependent cell is in the frontier.
- **Consumer.**  VS.6 (discharges the side conditions of
  `stepMultiFold_eq_commit_post` once).
- **Notes.**  The `BitsDistinctBelow` facts need the post-state's
  cell identities in the hashed set too; `verifierPreimagesWith`
  includes the identity pre-images of the derived frontier, and the
  post-state's other cells are the pre-state's (second conjunct).

### `verifierPostRootMulti_sound`
status: superseded · unit: VS.6 · headline

```lean
theorem verifierPostRootMulti_sound
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (b : MultiBundle) (r' : StateCommit)
    (hwf : StateCellsWellFormed es)
    (hbd : es.CanonicalBounds)
    (hcf : Bridge.CollisionFreeOn (verifierPreimagesWith H es st b) H)
    (hv : verifierPostRootMultiWith H (commitExtendedStateWith H es)
      st.action st.signer idx b = some r') :
    r' = commitExtendedStateWith H (stepFunction es st idx)
```

- **Witness.**  VS.10: a concrete state, action and bundle meeting
  every hypothesis, `checksumHash` for `H`,
  and one negative control per hypothesis in which dropping it lets a
  constructed collision steer the root.
- **Consumer.**  GM.3, AD.4, EP.4.  Tagged `@[headline]` (tier M,
  "Verifier soundness").
- **Notes.**  The bundle is universally quantified: whatever a
  responder submits, an accepted bundle returns the true post-root.
  `hcf` names the adversary's strings on purpose: acceptance of a false
  root exhibits a collision inside that set.  No opaque verifier, no
  soundness hypothesis; `#print axioms` at the canonical three
  (plan §8, M1 exit).

### `verifierPostRootMulti_complete`
status: superseded · unit: VS.7 · headline

```lean
theorem verifierPostRootMulti_complete
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (hadj : FaultProofAdjudicable st.action = true)
    (hwf : StateCellsWellFormed es)
    (hbd : es.CanonicalBounds)
    (hcf : Bridge.CollisionFreeOn
      (verifierPreimagesWith H es st (stepMultiBundleWith H es st)) H) :
    verifierPostRootMultiWith H (commitExtendedStateWith H es)
        st.action st.signer idx (stepMultiBundleWith H es st)
      = some (commitExtendedStateWith H (stepFunction es st idx))
```

- **Witness.**  The VS.10 state and action.
- **Consumer.**  GM.3 (the honest responder can always settle).
  Tagged `@[headline]` (tier M, "Verifier completeness").
- **Notes.**  The same hypotheses as soundness plus adjudicability,
  so the two read as a matched pair.  `hcf` is needed only for the key
  side conditions; the walk itself is complete for every `H`.

### `verifierPostRootMulti_eq_none_iff`
status: superseded · unit: VS.8

```lean
theorem verifierPostRootMulti_eq_none_iff
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es : ExtendedState) (st : SignedAction) (idx : Nat) (b : MultiBundle)
    (hwf : StateCellsWellFormed es) (hbd : es.CanonicalBounds)
    (hcf : Bridge.CollisionFreeOn (verifierPreimagesWith H es st b) H) :
    verifierPostRootMultiWith H (commitExtendedStateWith H es)
        st.action st.signer idx b = none ↔
      FaultProofAdjudicable st.action = false ∨
      bundleShapeOkWith H (commitExtendedStateWith H es) st.action st.signer b = false
```

- **Witness.**  One bundle per failing conjunct of `bundleShapeOk`,
  plus a non-adjudicable action with the honest bundle.
- **Consumer.**  GM.3, EP.4; MX.3's generated refusal rows.
- **Notes.**  `bundleShapeOkWith` is new (question 4): the conjunction
  of the frontier-shape, pre-value, plan, length, wire-shape, pre-root
  and exact-consumption checks, in the order the verifier makes them.

### `honest_bundle_accepted`
status: superseded · unit: VS.8

```lean
theorem honest_bundle_accepted
    (H : ByteArray → ByteArray) (hH : ∀ b, (H b).size = 32)
    (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (hadj : FaultProofAdjudicable st.action = true)
    (hwf : StateCellsWellFormed es) (hbd : es.CanonicalBounds)
    (hcf : Bridge.CollisionFreeOn
      (verifierPreimagesWith H es st (stepMultiBundleWith H es st)) H) :
    ∃ b : MultiBundle, ∃ r',
      verifierPostRootMultiWith H (commitExtendedStateWith H es)
        st.action st.signer idx b = some r'
```

- **Witness.**  The VS.10 state and action.
- **Consumer.**  EP.4 (an honest edge can always be confirmed).
- **Notes.**  A corollary of VS.7 kept separate because EP.4 needs
  only existence and should not depend on the bundle's form.

### `gapCount_eq_gapCountClosed`
status: superseded · unit: VS.11

```lean
theorem gapCount_eq_gapCountClosed
    (keys : List ByteArray)
    (hsize : ∀ k ∈ keys, k.size = 32)
    (hsorted : PathSortedKeys keys)
    (hne : keys ≠ []) :
    gapCount keys = gapCountClosed keys
```

- **Witness.**  The three-key witness of VS.1b's shape (one merge, two
  gaps), plus a single key (`smtDepth` gaps).
- **Consumer.**  `verifierPostRootMulti`'s length check switches to
  `gapCountClosed`; MX's Solidity row for `SmtMultiVerifier.sol`'s
  exact-length check (audit 22, A22-45).
- **Notes.**  No hash appears: the keys are given.  `PathSortedKeys`
  is strict ascent in path order, which `frontierShapeOk` establishes
  for any accepted frontier.  After RX.8a the closed form changes with
  the compressed tree; the statement does not.

---

## GM.3: settlement over the verifier

The two existing theorems lose `h_truthful` / `h_kernel_truthful`;
`truth` stops being an arbitrary function.  Stated at `hashBytes`
because the game is; the collision hypothesis is on `hashBytes`.

### `kernelStepApply_eq_truthRoot`
status: approved · unit: GM.3

```lean
theorem kernelStepApply_eq_truthRoot
    (cfg : RuntimeConfig) (genesis : ExtendedState) (log : List SignedAction)
    (i : Nat) (step : KernelStep) (r' : StateCommit)
    (h_entry : log[i]? = some step.signedAction)
    (h_pre : step.preStateCommit = truthRoot cfg genesis log i)
    (h_idx : step.l2LogIndex = i)
    (h_admitted : (runtimeStep cfg (runtimeReplay cfg genesis (log.take i)) i
      step.signedAction).isOk)                          -- removed by AD.4
    (hwf : StateCellsWellFormed (runtimeReplay cfg genesis (log.take i)))
    (hbd : (runtimeReplay cfg genesis (log.take i)).CanonicalBounds)
    (hcf : Bridge.CollisionFreeOn
      (verifierPreimagesWith hashBytes (runtimeReplay cfg genesis (log.take i))
        step.signedAction step.bundle) hashBytes)
    (hv : kernelStepApply step = some r') :
    r' = truthRoot cfg genesis log (i + 1)
```

- **Witness.**  A three-entry log (plan §3.2: inductive traces of
  length at least 3) disputed at its last entry.
- **Consumer.**  The two restated settlement theorems below.
- **Notes.**  `h_admitted` is question 2.  The signature question
  (5) does not arise here: `kernelStepApply` is the step VM alone.  The log's element type
  follows RX.2 (`SignedAction` or the log entry that carries one).

### `honest_challenger_wins_against_invalid_state_root` (restated)
status: approved · unit: GM.3 · headline (currently `@[headline_owed … "GM.3"]`)

```lean
theorem honest_challenger_wins_against_invalid_state_root
    (cfg : RuntimeConfig) (genesis : ExtendedState) (log : List SignedAction)
    (verify : PublicKey → ByteArray → Signature → Bool)
    (gs gs' : GameState) (step : KernelStep) (actionProof : SmtCellProof)
    (registryValue : ByteArray) (registryProof : SmtCellProof)
    (h_status : gs.status = .inProgress)
    (h_single_step : gs.range.isSingleStep)
    (h_no_pending : gs.pendingMidpoint = none)
    (h_turn : gs.turn = .sequencer)
    (h_low_true : gs.range.low.commit = truthRoot cfg genesis log gs.range.low.idx)
    (h_disagree : gs.range.high.commit ≠ truthRoot cfg genesis log gs.range.high.idx)
    (h_entry : log[gs.range.low.idx]? = some step.signedAction)
    (h_admitted : (runtimeStep cfg (runtimeReplay cfg genesis (log.take gs.range.low.idx))
      gs.range.low.idx step.signedAction).isOk)          -- removed by AD.4
    (hwf : StateCellsWellFormed (runtimeReplay cfg genesis (log.take gs.range.low.idx)))
    (hbd : (runtimeReplay cfg genesis (log.take gs.range.low.idx)).CanonicalBounds)
    (h_verify : verify = cfg.verifier)
    (h_deployment : gs.deploymentId = cfg.deploymentId)
    (hcf : Bridge.CollisionFreeOn
      (verifierPreimagesWith hashBytes
          (runtimeReplay cfg genesis (log.take gs.range.low.idx))
          step.signedAction step.bundle ++
        registryOpeningPreimages
          (runtimeReplay cfg genesis (log.take gs.range.low.idx))
          step.signedAction.signer registryValue registryProof) hashBytes)
    (h_apply : applyTransitionWith verify gs
      (.terminateOnSingleStep step actionProof registryValue registryProof)
      = .ok gs') :
    gs'.status = .challengerWon
```

- **Witness.**  The `kernelStepApply_eq_truthRoot` log with a
  fabricated high endpoint, the game driven to single-step by honest
  bisection.
- **Consumer.**  EP.4's two-party reduction; `TRUST_MODEL.md`.
- **Notes.**  Compared with today: `truth` is `truthRoot`, the low
  endpoint is required to be true (the bisection invariant), and
  `h_kernel_truthful` is gone (VS.6 discharges it).  `h_sig`,
  `h_auth`, `h_prestate`, `h_idx` and `h_reg` are gone too: in
  `applyTransitionWith`'s terminate arm a failed authentication or a
  failed registry opening is an `.error`, so `h_apply` excludes it,
  and a wrong pre-commit or log index is already a challenger win.
  `h_sig_ok` is replaced by `h_verify` and `h_deployment`: the arm
  adjudicates a bad signature as the no-op `low.commit`, so the game's
  signature check must be the one `runtimeStep` admits by (question
  5), and the registry opening must read the true key, which the
  added `registryOpeningPreimages` make a consequence of the collision
  hypothesis.  `h_entry` ties the game to the log; the anchored form
  below derives the action from the batch's action root instead.

### `anchored_challenger_wins` (restated)
status: approved · unit: GM.3 · headline (currently `@[headline_owed … "GM.3"]`)

```lean
theorem anchored_challenger_wins
    (cfg : RuntimeConfig) (genesis : ExtendedState) (log : List SignedAction)
    (verify : PublicKey → ByteArray → Signature → Bool)
    (gs gs' : GameState) (step : KernelStep)
    (actionProof trueProof : SmtCellProof)
    (registryValue : ByteArray) (registryProof : SmtCellProof)
    (trueSt : SignedAction)
    (h_turn : gs.turn = .sequencer)
    (h_low_true : gs.range.low.commit = truthRoot cfg genesis log gs.range.low.idx)
    (h_disagree : gs.range.high.commit ≠ truthRoot cfg genesis log gs.range.high.idx)
    (h_entry : log[gs.range.low.idx]? = some trueSt)
    (h_committed : verifyActionProof gs.actionsRoot gs.range.low.idx
      (actionLeafValue trueSt) trueProof = true)
    (h_admitted : (runtimeStep cfg (runtimeReplay cfg genesis (log.take gs.range.low.idx))
      gs.range.low.idx trueSt).isOk)                     -- removed by AD.4
    (hwf : StateCellsWellFormed (runtimeReplay cfg genesis (log.take gs.range.low.idx)))
    (hbd : (runtimeReplay cfg genesis (log.take gs.range.low.idx)).CanonicalBounds)
    (h_cf_action : Bridge.CollisionFreeOn
      (actionProofPreimages gs.range.low.idx step.signedAction trueSt
        actionProof trueProof) hashBytes)
    (h_verify : verify = cfg.verifier)
    (h_deployment : gs.deploymentId = cfg.deploymentId)
    (h_cf_step : Bridge.CollisionFreeOn
      (verifierPreimagesWith hashBytes
          (runtimeReplay cfg genesis (log.take gs.range.low.idx))
          step.signedAction step.bundle ++
        registryOpeningPreimages
          (runtimeReplay cfg genesis (log.take gs.range.low.idx))
          step.signedAction.signer registryValue registryProof) hashBytes)
    (h_apply : applyTransitionWith verify gs
      (.terminateOnSingleStep step actionProof registryValue registryProof)
      = .ok gs') :
    gs'.status = .challengerWon
```

- **Witness.**  As above, with the batch's action root built from the
  log.
- **Consumer.**  EP.4; `TRUST_MODEL.md`.
- **Notes.**  `h_truthful` (quantified over every bundle) is gone:
  VS.6 discharges it.  The raw-spelling arguments of today's statement
  (`trueKind`, `trueSigner`, `trueFields`, `trueSig`) become one
  `trueSt`, with `actionProofPreimages` collecting the pre-images
  `actionProof_binds_action` consumes.  The responder's action equals
  `trueSt` by that binding, so the step is adjudicated from the true
  pre-state on the true action.

### `terminate_ok_requires_authentication`
status: approved · unit: GM.3 · headline (currently `@[headline_owed … "GM.3"]`)

Statement unchanged (see `headlines.md`); GM.3 owes it a witness: a
game state and terminate that settle, so the inversion's hypothesis is
inhabited.

---

## Carried from TR.4

### `adjacent_divBelow_ne`
status: approved · unit: TR.4 (review only; already merged as a headline)

```lean
theorem adjacent_divBelow_ne (k₁ k₂ k₃ : ByteArray) (d : Nat)
    (h₁₂ : pathLess k₁ k₂ = true) (h₂₃ : pathLess k₂ k₃ = true)
    (hd : divBelow smtDepth k₁ k₂ = some d) :
    divBelow smtDepth k₂ k₃ ≠ some d
```

- **Witness.**  Merged (`LegalKernel/Meta/Witnesses.lean`).
- **Consumer.**  The multiproof gap count (`gapCountClosed`) and VS.11.
- **Notes.**  Replaces `adjacent_div_ne`, which concluded `False` and
  so had unsatisfiable hypotheses by design.  The reviewer confirms
  that "adjacent divergences in a strictly ascending key list are at
  distinct depths" is what the closed-form gap count needs.
