<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Statement packet SP6: the ledger without the six unused actions, and a room's agent

Remediation plan §4.3 and §9.6; design note `docs/planning/agent_laws_design.md`.

## Review record

`status:` is `proposed` until the owner approves an entry.

## GL.9g: ten statements lose a condition

The kinds `mint`, `burn`, `freezeResource`, `reward`, `distributeOthers` and
`proportionalDilute` are deleted.  Two conditions existed only because of
them, and go:

- **`BridgeBackedPolicy bridged t`**: "the policy table lets nobody create or
  destroy money".  No action can any more, so the statements hold under every
  policy.
- **`FaultProofAdjudicable action`**, and **`T.faultProofOnly = true`** for a
  whole deployment: "the action is not one of the two whose steps cannot be
  proved on L1".  Every action can be now.

What each statement concludes stays word for word.  Each holds in at least
every case it held in before.

| Statement | Loses |
|---|---|
| `Bridge.chain_conserves` | `t`, `hpol`, `hbb` |
| `Bridge.chain_solvent` | `t`, `hpol`, `hbb` |
| `Bridge.chain_accounting_equation` | `t`, `hpol`, `hbb` |
| `FaultProof.verifierPostRootMulti_eq_none_iff` | the case "the action cannot be adjudicated" among the reasons to refuse |
| `FaultProof.verifierPostRootMulti_complete` | `hadj` |
| `FaultProof.verifierAdmissible_iff` | `h_adj` |
| `FaultProof.osp_adjudicates_runtimeStep` | `h_only` |
| `FaultProof.slot_step_total` | `h_only` |
| `FaultProof.refute_sound` | `h_only` |
| `FaultProof.refute_complete` | `h_only` |

### `chain_conserves`
status: proposed · unit: GL.9g · headline

```lean
theorem chain_conserves (cfg : RuntimeConfig) (bridged : List ResourceId)
    (p q : ReplayPoint) (h : RuntimeReachable cfg p q)
    (hgen : BridgeGenesisOk bridged p.state) :
    BridgeGenesisOk bridged q.state
```

`BridgeGenesisOk bridged es` says that for each resource of the list, what was
withdrawn plus what is on the ledger is what was deposited.  So: if that holds
at the start, it holds after any run, whatever the policy.

### `chain_solvent`
status: proposed · unit: GL.9g · headline

```lean
theorem chain_solvent (cfg : RuntimeConfig) (bridged : List ResourceId) (genesis : ExtendedState)
    (hgen : BridgeGenesisOk bridged genesis) (log : List (Nat × LedgerAction))
    (r : ResourceId) (hr : r ∈ bridged) :
    totalWithdrawn (runtimeReplay cfg genesis log) r ≤
      totalDeposited (runtimeReplay cfg genesis log) r
```

### `chain_accounting_equation`
status: proposed · unit: GL.9g · headline

```lean
theorem chain_accounting_equation (cfg : RuntimeConfig) (bridged : List ResourceId)
    (genesis : ExtendedState) (hgen : BridgeGenesisOk bridged genesis)
    (log : List (Nat × LedgerAction)) (r : ResourceId) (hr : r ∈ bridged) :
    let es := runtimeReplay cfg genesis log
    totalDeposited es r = totalWithdrawn es r + bridgeEscrowBalance es r
```

### `verifierPostRootMulti_eq_none_iff`
status: proposed · unit: GL.9g · headline

The right side was "the action cannot be adjudicated, or the bundle is bad".
It is now "the bundle is bad":

```lean
    verifierPostRootMultiWith H (commitExtendedStateWith H es) st idx b = none ↔
      bundleShapeOk H (commitExtendedStateWith H es) st b = false
```

### The other six
status: proposed · unit: GL.9g · headline

Their text is that of SP1, SP3 and SP4 without the one condition in the table
above.  `headlines.md` gets the full text of all ten when they are proved.
