# Knomosis — Testnet-Readiness Assessment

**Date:** 2026-06-14 (updated 2026-08-08)
**Status:** Workstream P2 deliverable.  Companion to
`docs/audits/20-production-security-review-and-external-audit-scope.md`
and `docs/economic_incentive_analysis.md`.

> **Scope.**  *Deploying* a public testnet needs infrastructure (RPC,
> funded keys, hosts) outside this repository.  This document is the
> **go/no-go readiness gate** for that deployment: it inventories the
> shipped operational surface, maps it to a deployment topology, and
> gives a checklist + honest gap analysis.  Operational facts verified
> against source on 2026-08-08.

---

## 1. Operational surface (shipped, verified)

| Component | Crate / artefact | Role |
|-----------|------------------|------|
| **Sequencer / network adaptor** | `knomosis-host` | TCP/TLS/Unix listener; admission + bounded queue + two-tier DRR fair scheduler (`--scheduler drr`); `PersistentKernel` over one `knomosis serve` process |
| **L1 follower** | `knomosis-l1` | Reads each turn's queue and deposits from the inbox's logs and gives them to the ledger; posts the turns of the operator's seat in blobs |
| **Event stream** | `knomosis-host --events-listen` | every entry's events within about a second, with marks for what is final and what L1 took back |
| **Indexer** | `knomosis-indexer` | the final events in SQLite; balance / budget / pool views |
| **Gateway** | `knomosis-gateway` | HTTP/JSON + SSE BFF fronting host+indexer for the Licio client (reads / submit / event stream); fail-closed bearer auth |
| **L1 contracts** | `solidity/src/contracts/` | bridge custody, inbox, sequencers' bond, claim chain, refuter, admission and step contracts |
| **Runtime CLI** | `knomosis` / `knomosis-replay` | bootstrap, replay, event extraction |

**Acceptance & runbooks (shipped):** `make e2e` (the whole
system on a local L1), `make devnet`,
`docs/fault_proof_runbook.md`, `docs/gas_pool_runbook.md`,
`docs/fault_proof_design.md`, the F.1.x cross-stack equivalence suite,
and the SVC step-VM + SC SMT cross-stack corpora.

## 2. Deployment topology (target)

```
        L1 (Ethereum testnet)                  L2 (Knomosis)
  ┌──────────────────────────────┐      ┌──────────────────────────┐
  │ KnomosisBridge (custody)      │◄─────┤ knomosis-host (sequencer)│
  │ KnomosisInbox                 │      │   admit → commit         │
  │ KnomosisClaimChain + Refuter  │◄────►│ knomosis-l1              │
  │ KnomosisSequencerBond         │      │ knomosis-indexer (views) │
  └──────────────────────────────┘      └──────────────────────────┘
            ▲   watch + refute                    │ replay/audit
            └──────── `knomosis-l1 --watch` (≥1 independent) ───────┘
```

## 3. Go / no-go readiness checklist

### 3.1 Contracts & parameters
- [ ] The contracts deployed to the testnet and
      **source-verified** on the explorer.
- [ ] Constructor parameters (the claim bond, `MIN_FEE_BPS` / `MAX_FEE_BPS`, deposit limits)
      **sized per `docs/deployment_parameters.md`** (the per-parameter
      sizing guide mapping every immutable constructor value to its
      incentive condition) for
      testnet gas/value assumptions, calibrated with
      `scripts/economic_simulation.py`.

### 3.2 Trust-binding hardening (from the security review)
- [ ] **F-1:** run `knomosis hash-check` in the deploy pipeline — the
      gate is **implemented** (exit 1 on the FNV-1a-64 fallback, exit 0
      on a production-grade hash) — so the 64-bit fallback can **never**
      reach production.
- [ ] **F-2:** verifier-identifier assert — **done** (run
      `knomosis verify-check` in the deploy pipeline; exit 1 on the
      Lean-opaque fallback). Cdylib **SHA-256 artefact pin — done for
      both** adaptors: `scripts/verify_secp256k1_link.sh`
      (`knomosis-verify-secp256k1`) and `scripts/verify_keccak_link.sh`
      (`knomosis-hash-keccak256`) record / `--check` the staticlib
      SHA-256 and prove the fallback→production flip (CI:
      `ci-verify-secp256k1.yml`, `ci-hash-keccak256-link.yml`).
      **Remaining:** run the `--check` pin in the deploy pipeline as a
      required step.

### 3.3 Liveness / watchtower (the IC-3 assumption)
- [ ] ≥2 **independent** archives of blobs (`BLOBS_ADDR`, runbook §6), and a node
      that starts from one of them reaches the same roots.
- [ ] ≥1 **independent** watcher running and funded
      (`knomosis-l1 --watch`, `fault_proof_runbook.md` §6); alerting when settlement falls behind.
- [ ] Re-org tolerance + persistence of the watcher verified against the testnet
      (on a local L1: `runtime/knomosis-l1/tests/live_chaos.rs`).

### 3.4 Acceptance
- [x] **Local devnet** — `make devnet`
      (`solidity/scripts/local_devnet.sh`) starts an anvil node, deploys
      every contract to it by `DeploySepolia.s.sol` and checks that each
      is there.
- [ ] `make deploy-sepolia` deploys the same to a real Sepolia RPC,
      source-verifies on Etherscan, and emits `deployments/sepolia.json`
      (`docs/sepolia_deployment_runbook.md`).  The one-command
      wrapper `scripts/deploy_sepolia_launch.sh` chains the F-1/F-2 gate → forked
      dry-run → confirm → broadcast+verify → manifest; `docs/launch_execution_checklist.md`
      is the execution checklist.
- [ ] The F.1.x cross-stack equivalence + SVC step-VM + SC SMT corpora
      pass against the deployed step-VM / verifiers.
- [ ] `knomosis-kernel-bench` on the target hardware, with the production
      hash and verifier, meets the deployment's target, and the target is
      below the data-availability limit (`docs/throughput.md`).

### 3.5 Operations
- [ ] `docs/fault_proof_runbook.md` + `docs/gas_pool_runbook.md`
      dry-run by the on-call operator end-to-end.
- [x] Key custody: how to make, keep and replace the keys of seats and
      watchers, and what to do if one leaks (`docs/operations_runbook.md` §3).
- [x] Monitoring: `knomosis-l1 --check` reports false claims, late settlement,
      broken promises, a ledger or an L1 node that is behind, addresses short
      of ether and the bridge's limits (`docs/operations_runbook.md` §1, §2).

### 3.6 Pre-mainnet (beyond testnet)
- [ ] Independent external audit complete (scope:
      `docs/audits/20-…`); findings remediated.  An **internal** deep
      review (`docs/audits/21-…`) is done: it found + fixed 5 real
      contract defects (1 Critical, 1 High, 3 Medium/Low).
- [x] **Slow-loris hardening of the TLS handshake path.**  A
      deadline-aware wrapper (`DeadlineStream`) is interposed **under**
      rustls on **both** TLS terminators — `knomosis-host` (`listener.rs`
      `mod tls`) and the gateway (`http::conn` + `http::tls`) — so the
      per-request read deadline bounds the TLS handshake + record I/O (the
      many raw socket reads a single `StreamOwned::read` performs), not
      merely the decoded frames.  It shrinks the socket read timeout to the
      *remaining* budget before every raw read, so a peer trickling
      handshake / record bytes is bounded by `connection_timeout` (host) /
      `REQUEST_READ_DEADLINE` (gateway) instead of held past it; on the
      gateway the keep-alive loop resets that (now rustls-nested) deadline
      per request via `ResetReadDeadline`.  Writes pass through, bounded by
      the socket write timeout, so a long-lived SSE stream is unaffected.
      Covered by unit tests (the deadline check + the shrinking per-read
      cap, host and gateway) on top of the gateway's end-to-end rustls
      handshake / keep-alive / mTLS / SSE suite.
- [x] Adversarial fuzzing of the untrusted-input boundaries (security
      review §4.3).  **Two layers, both CI-wired:**
      (1) *stable proptest* (`ci-rust.yml`) — never-panics property fuzz
      over the reader of the inbox's logs, the host frame reader (the v1 body path AND
      the full Rung-1 negotiated + hinted `read_request` state machine
      `handle_connection` actually calls), and the indexer decoder +
      two-pass dispatch (all-tag + overflow amounts); the SMT verifier
      has adversarial size-discipline tests.
      (2) *coverage-guided libFuzzer* — the `knomosis-fuzz` crate
      (`runtime/fuzz/`) drives `cargo-fuzz` at the host frame reader, the
      reader of the inbox's logs, and the indexer decoder, on the dedicated
      nightly `ci-fuzz.yml` lane (`fuzz-build` API-drift guard on every
      PR + a bounded per-target `fuzz-smoke`, longer on a weekly
      schedule; crash/OOM/hang reproducers uploaded as artifacts).  The
      libFuzzer crate is a separate workspace, `exclude`d from the pinned
      stable `1.97` workspace so `cargo …--workspace` stays green.
- [ ] Open sequencing live: three independent sequencers, then none,
      with relayed batches carrying the chain.  On a local L1 this is
      tested, with three dishonest ones
      (`runtime/knomosis-l1/tests/live_sequencers.rs`, plan SQ.5).

### 3.7 Client integration (Licio / gateway)
- [ ] `knomosis-gateway` fronting host + indexer for the
      Licio BFF (`scripts/knomosis_l2_sepolia_stack.sh` brings up the stack
      from the deployment manifest).
- [ ] Gateway auth-token file present + **not** world-readable (fail-closed
      deny-all without it); reads open the indexer SQLite `SQLITE_OPEN_READ_ONLY`.
- [ ] Server-to-server via the Licio Hono BFF (bearer token held server-side),
      OR browser-direct with `--cors-origin http://localhost:5173` + `--tls-listen`.
- [ ] `/readyz` green (host, event stream and indexer) before Licio
      points at it.  See `docs/sepolia_deployment_runbook.md` §7–§8 and
      `docs/gateway_runbook.md`.

## 4. Status & gaps

**Ready (shipped & verified):** the full operational daemon set, the L1
contract suite (all forge suites green),
the cross-stack corpora, the F.3 acceptance harness, and the two
operator runbooks.  The system is *functionally* deployable to a
testnet today.

**Gaps before a *value-bearing* public testnet** (ordered):
1. The **F-1 / F-2 trust-binding hardening** (security review §7) — the
   single most important pre-deployment code items.
2. ~~A **deployment parameterisation guide** encoding the incentive conditions so
   bonds/caps/stakes/fees are sized, not guessed.~~ **Shipped:**
   `docs/deployment_parameters.md` enumerates every immutable constructor
   parameter and maps it to its IC condition / sizing guidance;
   `scripts/economic_simulation.py` is the calibration harness. *Remaining
   per deployment:* run them against the target gas/value assumptions.
3. ~~**Monitoring/alerting + key-custody** procedures (§3.5).~~ **Shipped:**
   `knomosis-l1 --check` and `docs/operations_runbook.md`.
4. ~~**Adversarial fuzzing** of the untrusted-input boundaries.~~
   **Shipped** (§3.6): stable never-panics proptest (`ci-rust.yml`) +
   coverage-guided cargo-fuzz/libFuzzer (`runtime/fuzz/`, the nightly
   `ci-fuzz.yml` lane) over the host frame reader, the
   reader of the inbox's logs, and the indexer decoder; SMT size-discipline adversarial tests.
5. The **independent external audit** (the §20 scope) — the gate to
   *mainnet*, strongly advisable before a value-bearing testnet.  The
   internal deep review (§21) has remediated 5 contract defects ahead of
   it.

**Recommendation.**  A *shadow / no-value* testnet (the daemons + the
F.3 acceptance suite against deployed contracts, with a watcher) can run
**now** and is the right next operational step — it exercises the whole
stack end-to-end and de-risks the runbooks.  Gating a *value-bearing*
testnet on items 1–2 (and ideally 5) is the responsible sequence.
