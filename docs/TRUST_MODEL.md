<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Trust model: what an end user trusts today

This page states what a user of Knomosis has to trust **as the code
stands on `main`**, not as the design intends.  Each line names the
remediation-plan unit (`docs/planning/remediation_plan.md`) that removes
it, or says it is a named assumption that stays.  When a unit lands, it
deletes or rewrites its line in the same pull request.

Nothing is deployed: no contract is live on any network, so today these
are properties of the code, not of a running system.

## Operators and keys

| You trust | Why, today | Removed by |
|---|---|---|
| **One sequencer** | A single key orders and submits every batch (`KnomosisStateRootSubmission.sequencer`, immutable).  It can censor and it can halt. | Not removed: sequencer decentralisation is out of scope (plan §15.1).  Its power is bounded by forced inclusion (DA.6a–c) and exit mode (DA.7a–b) |
| **One attestor key on the withdrawal path** | `KnomosisBridge` pays `withdrawWithProof` against roots signed by the immutable `attestor` (`KnomosisBridge.sol`), not against roots the fault proof has confirmed.  The fault proof is not on the funds path. | BF.1 (withdrawals read the confirmed root), BF.2 (attestor, `submitStateRoot`, `revertToPriorRoot` and the rollback authority removed) |
| **Immutable single-key emergency roles** | `boldAdmin`, `boldCircuitBreaker`, `submissionBreaker`, `faultProofRollbackAuthority` and the migration roles are single addresses fixed at deployment; a lost or stolen key cannot be rotated.  The AMM disaster-recovery role is the one 3-of-N multisig. | BF.3 (inventory; single keys replaced by the multisig pattern or justified), BF.2 (rollback authority) |

## Data availability and censorship

| You trust | Why, today | Removed by |
|---|---|---|
| **The sequencer to publish its log** | L1 receives only `(stateCommit, actionsRoot)` per batch.  Without the sequencer's log nobody can reconstruct the state or dispute a root. | DA.3–DA.5 (actions posted in EIP-4844 blobs and reconstructed from L1 plus a beacon endpoint), DA.9 (this line rewritten to blob retention and the KZG assumptions) |
| **The sequencer to include your transaction** | There is no forced-inclusion queue and no escape hatch. | DA.6a–c (forced inclusion with a D-block deadline), DA.7a–b (exit mode against the last confirmed root) |

## The dispute game

| You trust | Why, today | Removed by |
|---|---|---|
| **That the first challenger is honest** | The dispute game is single-challenger: one game per root.  A spoiler can open the game on a false root and play it badly, locking out an honest challenger.  Until DG ships, one honest observer is not enough. | DG.5 (permanent attack suite over the all-vs-all protocol: spoiler, Sybil rivals, staller) |
| **That the one-step verifier is sound** | `stepMultiFold_eq_commit_post` proves completeness (the honest bundle reaches the honest root); soundness enters `anchored_challenger_wins` as the hypothesis `h_truthful`, which nothing discharges. | VS (`verifierPostRootMulti_sound`, no soundness hypothesis) |
| **That every admitted action was admissible** | Terminate adjudicates execution, not admission: an inadmissible action in a committed batch is not adjudicated as a no-op on L1. | AD (a user-signed `mint` in a committed batch adjudicates as a no-op on all three stacks) |

## Code and mirrors

| You trust | Why, today | Removed by |
|---|---|---|
| **Hand-written Solidity and Rust mirrors** | The L1 verifier and the Rust runtime re-implement the Lean model by hand.  `executeStepToRootMulti` is checked against Lean on twenty corpus probes; no mirror is proved equal to its Lean specification. | MX (generated differential corpus over every adjudicable kind), MV.1 (the L1 verifier path proved equal to its Lean specification; required for M4) |
| **That hash-conditioned theorems are about keccak** | `hashBytes` is an `@[extern] def` whose Lean body is the FNV-1a-64 fallback, so every `CollisionFreeOn S hashBytes` hypothesis is formally a statement about FNV; the compiled binary links keccak-256. | HP (hash opaque everywhere; the SMT core generic over an explicit `H`) |
| **That the host links the production hash** | `knomosis-host` passes `--allow-fallback-hash` to the kernel subprocess unconditionally. | CK.3 |
| **The Lean compiler and the extern shims** | Proofs are about the Lean terms; the binary is what the Lean compiler emits plus the C/Rust adaptors behind `@[extern]` (`knomosis_verify_ecdsa`, the keccak hash).  `hash-check` / `verify-check` and `scripts/verify_release_crypto.sh` check that the production adaptors are linked; nothing proves the compiler or the adaptors correct. | Named assumption; stays (plan §15.1) |
| **The Rust host, gateway, indexer and observer** | They are tested, not verified. | Named assumption; stays (plan §15.1) |

## Named cryptographic assumptions

These stay; they are not formalised (plan §15.1).

- **secp256k1 ECDSA** is EUF-CMA secure (`Authority.Crypto.Verify`,
  an `opaque`).
- **keccak-256** is collision-resistant on the pre-images a theorem
  hashes (`Bridge.CollisionFreeOn`).
- From DA onward: **KZG position binding**, the Ethereum trusted
  setup and the point-evaluation precompile.

## What the kernel itself defends

The kernel's own guarantees hold under the assumptions above and do
not depend on any operator: a transition whose precondition fails
leaves the state unchanged (`impl_noop_if_not_pre`), invariants are
preserved inductively (`invariant_preservation`), execution is
deterministic, and a signed action cannot be replayed
(`replay_impossible`).  Out of scope: compromise of the host operating
system or hardware, a soundness bug in Lean's type checker, and
liveness of the network that carries transactions to the sequencer.
