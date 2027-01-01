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

## GL.9g: fourteen statements lose a condition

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
| `Runtime.only_recorded_deposits_credited` | `T`, and the two conditions on it inside `h_deployment` |
| `Runtime.deposit_always_applies` | the same |
| `Runtime.exit_covered` | the same |
| `ClaimChain.Setting.refuter_decides` | the field `provable` of `S.Sound` |

The last four lose theirs through a structure they take as a hypothesis, so
the change shows there and not in their own text.

- `DepositsFromL1 cfg T bridged genesis` said three things: the policy is the
  table `T`, `T` lets nobody create or destroy a bridged asset, and what the
  genesis state is like.  Without the first two it is `DepositsFromL1 bridged
  genesis`, about the genesis state alone.
- `Setting.Sound` had the field `provable : S.table.faultProofOnly = true`.

### `chain_conserves`
status: approved (2027-01-01) · unit: GL.9g · headline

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
status: approved (2027-01-01) · unit: GL.9g · headline

```lean
theorem chain_solvent (cfg : RuntimeConfig) (bridged : List ResourceId) (genesis : ExtendedState)
    (hgen : BridgeGenesisOk bridged genesis) (log : List (Nat × LedgerAction))
    (r : ResourceId) (hr : r ∈ bridged) :
    totalWithdrawn (runtimeReplay cfg genesis log) r ≤
      totalDeposited (runtimeReplay cfg genesis log) r
```

### `chain_accounting_equation`
status: approved (2027-01-01) · unit: GL.9g · headline

```lean
theorem chain_accounting_equation (cfg : RuntimeConfig) (bridged : List ResourceId)
    (genesis : ExtendedState) (hgen : BridgeGenesisOk bridged genesis)
    (log : List (Nat × LedgerAction)) (r : ResourceId) (hr : r ∈ bridged) :
    let es := runtimeReplay cfg genesis log
    totalDeposited es r = totalWithdrawn es r + bridgeEscrowBalance es r
```

### `verifierPostRootMulti_eq_none_iff`
status: approved (2027-01-01) · unit: GL.9g · headline

The right side was "the action cannot be adjudicated, or the bundle is bad".
It is now "the bundle is bad":

```lean
    verifierPostRootMultiWith H (commitExtendedStateWith H es) st idx b = none ↔
      bundleShapeOk H (commitExtendedStateWith H es) st b = false
```

### The other ten
status: approved (2027-01-01) · unit: GL.9g · headline

Their text is that of SP1, SP3 and SP4 without what the table above names.
All fourteen are proved on the branch, and `headlines.md` has their full text,
marked `approved`.
