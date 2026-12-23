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
      BridgeAdmissibleWith verify T.toPolicy d es st ∧ budgetGateAdmits es st = true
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
