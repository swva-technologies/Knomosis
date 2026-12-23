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
status: proposed · unit: AD.4 · headline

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
status: proposed · unit: AD.2c · headline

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
