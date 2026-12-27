<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/dark_logo.png" />
    <source media="(prefers-color-scheme: light)" srcset="assets/light_logo.png" />
    <img src="assets/dark_logo.png" alt="Knomosis logo" width="200" />
  </picture>
</p>

<h1 align="center">Knomosis — A minimal, law-as-code L2</h1>

<p align="center">
  <div align="center">
    Created thoughtfully with the help of:
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>TREAT THIS L2 ACCORDINGLY</strong>
  </div>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/Knomosis/actions/workflows/ci.yml">
    <img alt="Lean CI" src="https://img.shields.io/github/actions/workflow/status/swva-technologies/Knomosis/ci.yml?branch=main&label=Lean%20CI" />
  </a>
  <a href="https://github.com/swva-technologies/Knomosis/actions/workflows/ci-rust.yml">
    <img alt="Rust CI" src="https://img.shields.io/github/actions/workflow/status/swva-technologies/Knomosis/ci-rust.yml?branch=main&label=Rust%20CI" />
  </a>
  <a href="https://github.com/swva-technologies/Knomosis/actions/workflows/ci-solidity.yml">
    <img alt="Solidity CI" src="https://img.shields.io/github/actions/workflow/status/swva-technologies/Knomosis/ci-solidity.yml?branch=main&label=Solidity%20CI" />
  </a>
  <img alt="Version" src="https://img.shields.io/badge/version-v0.14.67-blue" />
  <img alt="Lean" src="https://img.shields.io/badge/Lean-4.37.1-10b981" />
  <img alt="License" src="https://img.shields.io/badge/license-GPL--3.0--or--later-informational" />
</p>

Knomosis is an Ethereum L2 whose dispute path is proved in Lean 4, with mechanically mirrored Solidity (L1) and Rust (host-runtime) implementations.  What it contributes is one unbroken chain of theorems from a published 32-byte state root to the verdict of a dispute: the root determines every cell of the state, a proof that opens against the root reads the real cells, and from those cells alone the verifier decides whether a disputed action was admissible and what state it leaves, exactly as the runtime does.

The **proof-carrying state-transition kernel** underneath is the discipline that makes such a chain possible, not the contribution itself.  It hardcodes no economy: it states legality as a type, so that nothing changes the state without a proof that the change was allowed, and it is kept small enough to read in one sitting.

> **What you trust today:** [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md) lists every operator, key and unverified component an end user relies on as the code stands, and the remediation unit that removes each one.  Nothing is deployed yet.

## What Knomosis guarantees

Each guarantee below cites the theorem or test suite that backs it.  Where the code does not yet back a claim the project makes, the claim is kept and entered as open debt in the audit register ([`docs/audits/register.yaml`](docs/audits/register.yaml)) with the unit that closes it.

**The commitment and verifier chain** (the contribution).  These theorems take collision resistance of the hash as a hypothesis, stated on the finite set of strings each one hashes; the production hash is keccak-256.

- **The state root determines the state.**  Two states behind one published root read identically through every cell (`commitExtendedStateWith_determines_cells`, `LegalKernel/FaultProof/StateCellsInjective.lean`).
- **The verifier computes the true next root.**  The honest bundle is accepted, and any bundle the one-step verifier accepts, whoever built it, yields the true post-state root (`verifierPostRootMulti_sound`, `verifierPostRootMulti_complete`, `LegalKernel/FaultProof/Terminate.lean`).
- **The verifier admits exactly what the runtime admits.**  On any bundle that opens against the pre-root, the admission check on the opened cells and the policy table is the runtime's own (`verifierAdmissible_iff`, `LegalKernel/FaultProof/VerifierAdmission.lean`).  `KnomosisAdmission` is its L1 mirror and agrees on the generated corpus.  `KnomosisRefuter`, which re-runs a disputed segment on L1, asks it.
- **One honest claimant is enough.**  Every settled root is the true one, an honest claimant never loses its bond, and a true claim settles (`settled_root_true`, `honest_bond_safe`, `true_claim_settles`, `LegalKernel/FaultProof/ClaimChainProofs.lean`), because a refutation succeeds only against a false root and every false root has one (`refute_sound`, `refute_complete`, `LegalKernel/FaultProof/Refutation.lean`).  `KnomosisClaimChain` and `KnomosisRefuter` are the L1 mirrors.

**The kernel and what it keeps true** (the discipline).

- **Legality as a type.**  The executable step refines the specification exactly (`impl_refines_spec`, `LegalKernel/Kernel.lean`), and a transition whose precondition fails changes nothing (`impl_noop_if_not_pre`, same file).  These TCB theorems are small by design: they speak about the kernel `State`.  The guarantee for the whole runtime state is that no change happens without an admissibility proof term: every accepted runtime step is one guarded step of an `ExtTransition`, the same shape over `ExtendedState`, whose precondition is the step's admissibility and for which the same theorems are proved (`runtimeStep_ext`, `ext_impl_noop_if_not_pre`, `ext_invariant_preservation`, `LegalKernel/Runtime/ExtTransition.lean`).
- **Invariants are inductive.**  An invariant every law preserves holds on every reachable state (`invariant_preservation`, `invariants_compose`, `LegalKernel/Kernel.lean`).
- **Signed actions cannot be replayed.**  Along every runtime trace no `(signer, nonce)` pair is logged twice (`nonce_never_reused`), and no L1 deposit is credited twice or after it was consumed (`deposit_never_reapplied`, `LegalKernel/Runtime/ReplayProtection.lean`).
- **Only the owner moves a balance.**  The `knomosis` binary's policy table admits a transfer, withdrawal or key replacement only when its signer is the actor whose balance or key it touches (`binaryTable_agrees`, `LegalKernel/Bridge/PolicyTables.lean`).
- **The gas pool always covers the budgets.**  Along every runtime trace the pool holds one gwei for every unspent budget unit, under a policy that lets nobody take its ETH but by selling budget (`pool_covers_unspent_budget`, `LegalKernel/Bridge/GasPoolCover.lean`); the binary's table meets that policy by proof (`binaryTable_poolGuarded`).
- **A deal pays what it says.**  Two people can put money into a deal that the ledger holds, and drawn jurors decide it if they disagree.  A jury's result is one of the two offers (`ruling_is_an_offer`, `LegalKernel/Deals/Book.lean`).  Along every runtime trace only the person drawn votes, closing a deal pays exactly what is held for it, and anybody can close it from 18 days after its last turn (`juror_is_drawn`, `close_pays_what_is_held`, `deal_always_closes`, `LegalKernel/Runtime/DealReachable.lean`).
- **Tiny trusted core.**  Only `LegalKernel/Kernel.lean` and `LegalKernel/RBMapLemmas.lean` are trusted kernel files; `lake exe tcb_audit` fails on any import outside `tcb_allowlist.txt`.
- **No custom axioms.**  The headline theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, checked at build time by `#assert_canonical_axioms` (`LegalKernel/Test/AxiomFootprint.lean`).
- **Supply is conserved by every conservative law** (`total_supply_global`, `LegalKernel/Conservation.lean`).  **Bridge accounting** holds over every runtime trace and every action from a balanced genesis, provided the deployment's policy table authorises no unbacked supply mover on a bridged resource (`BridgeBackedPolicy`): withdrawals plus supply equal deposits, the bridge stays solvent, and the §7.6.4 escrow identity holds (`chain_conserves`, `chain_solvent`, `chain_accounting_equation`, `LegalKernel/Bridge/RuntimeAccounting.lean`).

**The mirrors.**

- **Mechanically mirrored Solidity and Rust.**  The two contracts that decide one step of a dispute, `KnomosisStepVMRoot` and `KnomosisStepLaws`, are proved equal to their Lean specification from their deployed bytes: `contract_correct` (`verification/Knomosis/Contract.lean`).  The other contracts and the Rust host are written by hand and checked against Lean on fixture corpora (`crosscheck-step-vm`, `crosscheck-smt-multi-proof`, `solidity/test/CrossCheck/`, `./scripts/verify_keccak_crossstack.sh`).  Units MV.2 and MV.3 prove the rest of the L1 path, and no deployment holds real money before they close.

The canonical design specification is [`docs/GENESIS_PLAN.md`](docs/GENESIS_PLAN.md). Day-to-day engineering rules and validation workflow are in [`AGENTS.md`](AGENTS.md) / [`CLAUDE.md`](CLAUDE.md).

## Current state at a glance

| Attribute | Value |
|---|---|
| Version | `v0.14.67` |
| Lean toolchain | `v4.37.1` (pinned in `lean-toolchain`) |
| TCB core | `LegalKernel/Kernel.lean`, `LegalKernel/RBMapLemmas.lean` |
| Lean ecosystem dependency policy | Lean core + Std core only in kernel TCB |
| Throughput | about 9 actions per second by design: data availability is the limit, the kernel executes 1,500 to 2,200 ([`docs/throughput.md`](docs/throughput.md)) |
| Primary language stacks | Lean 4, Solidity (Foundry), Rust (stable 1.101 in `runtime/`) |

## Architecture overview

Knomosis is organized as one formal source of truth (Lean) plus two deployment mirrors (Solidity and Rust).

```text
Lean 4 kernel (source of truth)
  ├─ LegalKernel/Kernel.lean + RBMapLemmas.lean (TCB)
  ├─ Laws / Authority / Encoding / DSL / Events
  ├─ Bridge / FaultProof / LocalPolicy
  └─ Lex language + governance tooling
       ↓ byte-equivalent commitments + fixture-verified behavior
Solidity mirror (L1 contracts)         Rust mirror (host runtime)
  ├─ bridge/fault-proof contracts         ├─ network host, L1 follower, indexer
  └─ cross-stack test suites              └─ cross-stack verification crates
```

Key repository surfaces:

- Lean kernel and laws: `LegalKernel/`
- Lex language and tools: `Lex/`
- Solidity contracts/tests: `solidity/`
- Rust runtime workspace: `runtime/`
- System plans/audits/specs: `docs/`

## Quick start

### 1) Setup

```bash
# Recommended (verifies toolchain artifacts)
./scripts/setup.sh

# Optional: setup + full Lean build
./scripts/setup.sh --build
```

### 2) Build and test (Lean)

```bash
source ~/.elan/env
lake build
lake test
```

### 3) Required audit gates

```bash
lake exe count_sorries
lake exe tcb_audit
lake exe stub_audit
lake exe naming_audit
lake exe deferral_audit
lake exe mock_import_audit
lake exe api_stability_audit
lake exe lex_lint
lake exe lex_codegen --check
lake exe lex_codegen --canonical --check
python3 scripts/regenerate_codemaps.py
```

### 4) Runtime smoke test

```bash
.lake/build/bin/knomosis info
.lake/build/bin/knomosis bootstrap /tmp/test.log
.lake/build/bin/knomosis-replay /tmp/test.log
# GP.7.4 worked unified-gas-pool deployment, end-to-end
# (genesis wiring → ETH + BOLD deposits → dual sequencer claim →
#  log persist → replay round-trip):
.lake/build/bin/knomosis gas-pool-demo

# Deploy-readiness gates (security-review F-1 / F-2): both FAIL CLOSED
# on the default build (exit 1) — the FNV-1a-64 hash + Lean-opaque
# verifier fallbacks must never reach production.  They exit 0 once the
# production keccak-256 hash and the secp256k1 verifier are
# @[extern]-linked; `scripts/verify_secp256k1_link.sh` proves the flip.
.lake/build/bin/knomosis hash-check    # exit 1 on the fallback hash
.lake/build/bin/knomosis verify-check  # exit 1 on the fallback verifier;
                                       # exit 0 only when the secp256k1
                                       # adaptor is @[extern]-linked AND
                                       # passes a functional self-test
```

## Solidity and Rust mirrors

### Solidity L1 mirror (`solidity/`)

```bash
cd solidity
./scripts/vendor-deps.sh
forge build
forge test
make test-cross-stack
make snapshot-gas-check   # GP.11.9 gas-benchmark regression gate
```

### Rust host runtime (`runtime/`)

```bash
cd runtime
cargo build --workspace --all-targets
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --all -- --check
```

## Correctness enforcement model

Knomosis uses layered checks so regressions fail fast:

1. **Elaboration and theorem checking** via `lake build` (strict linters; any Lean warning fails CI).
2. **Behavioral regression tests** via `lake test`.
3. **Kernel-integrity gates** (`count_sorries`, `tcb_audit`, `stub_audit`, naming/deferral/mock-import audits, term-level API-stability pins).
4. **Lex governance consistency** (`lex_lint`, `lex_codegen --check`, the canonical-manifest check).
5. **Cross-stack verification** in Solidity and Rust test corpora, plus scheduled lanes that link the production keccak256/secp256k1 adaptors and prove Lean↔EVM byte-equivalence.

Ten CI workflows under `.github/workflows/` run these gates on pull requests (path-filtered per stack, with daily/weekly cross-stack, fuzz, and supply-chain lanes and a tag-triggered release gate); see [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md) §17 for the full reference.

## Trust assumptions

Knomosis isolates two non-Lean cryptographic/runtime assumptions behind opaque declarations:

1. `Authority.Crypto.Verify`: the configured signature system is EUF-CMA secure.
2. `Runtime.Hash.hashBytes`: the production hash adapter (keccak-256) is collision-resistant on the pre-images each theorem hashes (`Bridge.CollisionFreeOn`).

Neither is an axiom, so `#print axioms` on kernel theorems stays at Lean's three built-ins. Kernel theorems and replay guarantees are conditional on these assumptions.

## Documentation map

- Project blueprint: [`docs/GENESIS_PLAN.md`](docs/GENESIS_PLAN.md)
- Developer handbook (setup, inner loop, gates, PR path): [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md)
- On-disk frame formats + CLI ABI: [`docs/abi.md`](docs/abi.md)
- Active plan (post-audit remediation through the Sepolia testnet to a production-ready L2): [`docs/planning/remediation_plan.md`](docs/planning/remediation_plan.md)
- Earlier workstream plans (historical record): [`docs/dev_history/`](docs/dev_history/)
- Ethereum integration plan: [`docs/dev_history/ethereum_integration_plan.md`](docs/dev_history/ethereum_integration_plan.md)
- Fault-proof migration plan: [`docs/dev_history/fault_proof_migration_plan.md`](docs/dev_history/fault_proof_migration_plan.md)
- Workstream-G amendment plan: [`docs/dev_history/ethereum_workstream_g_plan.md`](docs/dev_history/ethereum_workstream_g_plan.md)
- Operator runbooks: [`docs/fault_proof_runbook.md`](docs/fault_proof_runbook.md), [`docs/gas_pool_runbook.md`](docs/gas_pool_runbook.md), [`docs/gateway_runbook.md`](docs/gateway_runbook.md), [`docs/operations_runbook.md`](docs/operations_runbook.md), [`docs/sepolia_deployment_runbook.md`](docs/sepolia_deployment_runbook.md)
- Runtime architecture and operations: [`runtime/README.md`](runtime/README.md)
- Solidity package notes: [`solidity/README.md`](solidity/README.md)

## Contributing

1. Read [`AGENTS.md`](AGENTS.md) first (coding, proof, naming, audit, and validation rules).
2. Build the exact module you changed: `lake build LegalKernel.<Module.Path>` (or `Lex.<Module.Path>`).
3. Run project gates before opening a PR (at least `lake test` + required audits).
4. Keep declaration names content-based and stable (no process-tag names like `phaseX`, `_v2`, `tmp`).

## License

Knomosis source code is released under GPL-3.0-or-later. See [`LICENSE`](LICENSE).

Project artwork that incorporates third-party marks/symbols is documented in
[`THIRD_PARTY_ASSETS.md`](THIRD_PARTY_ASSETS.md), including attribution and
license terms for the Ethereum symbol used in the feather logo.
