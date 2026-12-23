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

- **2026-12-23.**  The owner approved the packet's one entry as written.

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
