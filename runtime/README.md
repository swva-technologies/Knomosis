<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Knomosis Rust host-runtime workspace

This directory houses the **15 workspace crates** that materialise
Knomosis's deployment-supplied substrates (cryptographic adaptors, L1
event watcher), the host-level
services Phase 5 deferred (network adaptor, event subscription,
SQLite storage + indexer, throughput benchmark), and the
browser-facing HTTP/JSON + SSE gateway — plus the separate
nightly-only `fuzz/` cargo-fuzz workspace, which is excluded from
`--workspace`.

The full design rationale lives in
[`docs/dev_history/rust_host_runtime_plan.md`](../docs/dev_history/rust_host_runtime_plan.md);
read it first.  This README is the day-to-day developer guide.

## Status

Every Rust workstream RH-H, RH-A.1, RH-A.2, RH-C, RH-D, RH-E.0,
RH-E.1 and RH-F is **Complete**.  One integration follow-up remains:
`knomosis-indexer`'s `--verify-against-knomosis` wiring, which exits
`NotImplemented` until knomosis-host grows the `getBalance` endpoint
it needs.  Current state:

  * **`knomosis-amount`** — the workspace's 256-bit unsigned
    accounting scalar.  Sits below every other crate (it depends only
    on the arithmetic engine), because both the read side and the
    write side carry balances.  The width is not a safety margin: the
    kernel's `Laws.maxAmount` is exactly `2^256`, so `Amount` holds
    precisely what the kernel admits.
  * **`knomosis-cli-common`** — shared logging / exit-code / paths
    helpers.  Fully implemented (small surface, stable from day
    one).
  * **`knomosis-verify-secp256k1`** — RH-A.1 ECDSA secp256k1
    verifier.  Production cdylib exposing the `knomosis_verify_ecdsa`
    C ABI symbol — the v2 WIRE semantics: raw signing-input bytes
    keccak256-hashed in-adaptor, 65-byte `(r ‖ s ‖ v)` signatures
    validated by recovery (mirroring L1 `ecrecover`).  Strict input
    validation, EIP-2 / BIP-62 low-s canonicalisation, k256 v0.14
    backend.
  * **`knomosis-hash-keccak256`** — RH-A.2 Keccak-256 hash adaptor.
    Production cdylib exposing the `knomosis_hash_bytes` /
    `knomosis_hash_stream` / `knomosis_hash_identifier` C ABI symbols.
    sha3 v0.10 backend (Ethereum-flavoured keccak, NOT FIPS-202).
  * **`knomosis-action`** — the ledger's actions as Rust programs
    write them.  Library.  The `Action` mirror, its CBE encoder, the
    message a signature covers, a signing key, and the policy table's
    decoder, each held to a Lean-authored corpus (`tests/`).
  * **`knomosis-l1`** — the ledger's connection to L1
    (`docs/planning/node_design.md`).  Library + binary.  When a turn
    opens it reads the turn's queue and deposits from the logs of
    `KnomosisInbox`, over a node's JSON-RPC, and gives them to the
    ledger through `knomosis-host --l1-socket`.  What is posted in a turn
    it reads from a beacon node, holding each blob to the hash L1 has, so
    that the ledger's log follows L1 whoever posted.  With `--key-file`, the
    key of a sequencer's seat, it lets the ledger take signed actions in
    that seat's turns, signs a promise for each, and posts them to L1 in
    blobs.  The key's address needs an account on the ledger, which is paid
    for them.  It asks the holders of the other turns for their promises, so
    the ledger runs those actions too before L1 has them.  With `--relay`
    it brings signed actions that no holder has run within a turn to L1 in
    a batch of its own, for which its key needs no seat
    (`docs/planning/open_sequencing_design.md` §9).  It keeps the
    promises on disk (`--promises`), and with `--blobs` every blob that it
    reads, which `--blobs-listen` gives to nodes that come after beacon
    nodes have dropped them.  With `--watch`, in a
    process of its own, it holds the claims about the ledger's roots to
    what the ledger has, and has L1 burn the bonds of false ones; with
    `--claim` it claims and settles every period
    (`docs/fault_proof_runbook.md` §5 and §6).  With `--buy`, in another
    process, it buys withdrawals that the bridge cannot pay yet, inside
    limits that its operator sets (the runbook's §8).  With `--check` it
    looks at all of this once and names what a person has to see to, and
    with `--exit` it prints the calls that have the bridge of a closed chain
    pay somebody (`docs/operations_runbook.md`).
  * **`knomosis-host`** — RH-C network adaptor.  Library + binary.
    Listens on TCP / TLS-on-TCP (via `rustls` + `aws-lc-rs`) /
    Unix-socket and accepts length-prefixed CBE-encoded
    `SignedAction` frames; forwards each to a `Kernel`
    implementation (`MockKernel` for tests, `PersistentKernel` over
    one long-lived `knomosis serve` process) and returns a verdict byte + optional UTF-8 reason.  Bounded
    mpsc queue with `Busy` overflow strategy.  With `--events-listen`
    it streams the events of the log.  In a turn that another sequencer
    holds it sends actions to that one's node, and with `--peer-listen` it
    takes them from other nodes.  See
    `docs/abi.md` §10, §11 and §11B for the wire formats.
  * **`knomosis-kernel-process`** — the client of `knomosis serve`
    (`docs/abi.md` §8.2).  Library.  Starts the process, frames
    requests, bounds each answer in time and size, drains stderr on
    its own thread and replaces a process that fails.  Used by
    `knomosis-host`.
  * **`knomosis-blob`** — action data in EIP-4844 blobs
    (`docs/planning/blob_da_design.md`).  Library.  Makes the
    commitments and proofs L1 checks, with `c-kzg`; what a blob holds is
    written by Lean.  For `knomosis-l1`; the host does not link it.
  * **`knomosis-event-stream`** — RH-D, the host's event stream
    (`docs/abi.md` §11).  Library.  Its frames and a client.  Every
    entry comes at once; marks say what is final and what L1 took back.
  * **`knomosis-storage`** — RH-E.0 storage abstraction.
    Library.  Exposes the `Storage` / `StorageSnapshot` /
    `StorageTransaction` traits plus a SQLite-backed
    `SqliteStorage` implementation (WAL mode, deferred-read
    snapshots, append-only migrations).  Used by
    `knomosis-indexer`.
  * **`knomosis-indexer`** — RH-E.1 SQLite event indexer.
    Library + binary.  Daemon mode reads the final entries of
    the host's event stream and maintains a per-(actor,
    resource) balance view, and the events themselves, in a `knomosis-storage` database;
    `knomosis-indexer query <actor> <resource>` provides ad-hoc
    lookups.  Idempotent restart via a stored cursor; each
    event-batch commits atomically with the cursor advance.
  * **`knomosis-bench`** — RH-F transfer-throughput benchmark.
    Library + binary.  Generates a deterministic fixture of
    pre-funded actors + pre-signed transfer `SignedAction`s,
    spawns an in-process knomosis-host (`--standalone`) or
    connects to an existing one (`--connect`), and drives a
    concurrent workload through it via Unix-socket / TCP.
    Reports p50 / p90 / p99 / p999 latency + sustained
    throughput.  Optional `--report` JSON sidecar + `--baseline`
    regression check + absolute `--target-tps` /
    `--target-p99-ms` gates for CI.  A second binary,
    `knomosis-kernel-bench`, measures the Lean kernel process.
  * **`knomosis-gateway`** — Workstream GW synchronous HTTP/JSON +
    Server-Sent-Events gateway.  Library + binary.  Fronts the
    knomosis-host submit surface and event stream, and the
    knomosis-indexer SQLite read model, for a browser-facing BFF.
    What is not final yet it holds in memory over that model.  Owns its whole HTTP stack — the
    transport-neutral connection handler over the workspace's
    rustls 0.23 (native TLS, optional mTLS + CRL revocation), one
    thread per connection on both the plaintext and TLS listeners,
    no `tiny_http` — and serves the read endpoints, the
    content-negotiated opaque `SignedAction` submit path, and the
    SSE event stream with resume.  See
    `docs/dev_history/gateway_integration_plan.md` and
    `docs/gateway_runbook.md`.
  * **`knomosis-gateway-bench`** — Workstream GW (G4.6) read-path
    throughput / latency benchmark for the gateway.  Seeds a
    read-only indexer fixture, drives a real gateway listener with
    concurrent raw-HTTP clients, and reports throughput + a
    histogram latency summary as a human table + JSON, with
    `--baseline` regression detection.  A manual tool, not a CI
    gate.

Work-unit status (per `docs/dev_history/rust_host_runtime_plan.md`):

| Work unit | Crate(s)                            | Status           |
|-----------|-------------------------------------|------------------|
| RH-H      | (workspace + CI)                    | **Complete**     |
| RH-A.1    | `knomosis-verify-secp256k1`            | **Complete**     |
| RH-A.2    | `knomosis-hash-keccak256`              | **Complete**     |
| RH-B      | `knomosis-l1`, which replaced its watcher (plan unit DA.6c) | **Complete** |
| RH-C      | `knomosis-host`                        | **Complete**     |
| RH-D      | `knomosis-event-stream`, `knomosis-host` | **Complete**     |
| RH-E.0    | `knomosis-storage`                     | **Complete**     |
| RH-E.1    | `knomosis-indexer`                     | **Complete**     |
| RH-F      | `knomosis-bench`                       | **Complete**     |

The two gateway crates arrived later under Workstream GW (plan:
`docs/dev_history/gateway_integration_plan.md`), and `knomosis-amount`
under the amount-widening work (AM.1) that replaced the Rust side's
`u128` balances with the kernel-exact 256-bit scalar.

## Layout

```
runtime/
├── Cargo.toml                       — workspace manifest
├── rust-toolchain.toml              — pinned Rust channel (1.101)
├── deny.toml                        — cargo-deny supply-chain policy
│                                     (the ci-cargo-deny.yml gate)
├── README.md                        — this file
├── knomosis-hash-fallback.c            — pre-existing AR.10 fallback
│                                       (lake-built static library; not
│                                       part of the Cargo workspace)
├── knomosis-verify-fallback.c          — F-2 verify-identifier fallback
│                                       (its own archive; lake-built,
│                                       not part of the Cargo workspace)
│
├── knomosis-amount/                    — shared library  (implemented)
│   ├── Cargo.toml
│   ├── src/lib.rs                   — `Amount`: 256-bit accounting scalar
│   └── tests/property.rs            — `u128`-oracle + full-width properties
│
├── knomosis-cli-common/                — shared library  (implemented)
│   ├── Cargo.toml
│   └── src/
│       ├── lib.rs
│       ├── exit.rs                  — `OperatorExitCode` enum
│       ├── logging.rs               — `tracing-subscriber` wrapper
│       └── paths.rs                 — default socket / addr paths
│
├── knomosis-verify-secp256k1/          — RH-A.1 ECDSA secp256k1 verifier
│   ├── Cargo.toml
│   ├── build.rs                     — finds lean.h, builds C shim
│   ├── c/lean_shim.c                — Lean runtime helpers (non-inline wrappers)
│   ├── src/
│   │   ├── lib.rs                   — crate root, ADAPTOR_IDENTIFIER
│   │   └── verify.rs                — verify() core + knomosis_verify_ecdsa entry
│   └── tests/                       — known_vectors, wycheproof, property
│
├── knomosis-hash-keccak256/            — RH-A.2 Keccak-256 hash adaptor
│   ├── Cargo.toml
│   ├── build.rs                     — finds lean.h, builds C shim
│   ├── c/lean_shim.c                — Lean runtime helpers (non-inline wrappers)
│   ├── src/
│   │   ├── lib.rs                   — crate root, IDENTIFIER
│   │   └── hash.rs                  — keccak256() core + knomosis_hash_* entries
│   └── tests/                       — known_vectors, keccak_kat, property,
│                                       integration
├── knomosis-host/                      — RH-C network adaptor
│   ├── Cargo.toml
│   ├── src/
│   │   ├── lib.rs                   — crate root, public API
│   │   ├── main.rs                  — binary entry point + CLI parser
│   │   ├── config.rs                — CLI flag parsing + validation
│   │   ├── frame.rs                 — wire-frame parser (4-byte BE len)
│   │   ├── events.rs                — the event stream
│   │   ├── kernel.rs                — Kernel trait + MockKernel
│   │   ├── kernel/persistent.rs     — PersistentKernel (`knomosis serve`)
│   │   ├── listener.rs              — TCP / TLS / Unix listener impls
│   │   ├── queue.rs                 — bounded mpsc queue + Busy overflow
│   │   ├── server.rs                — orchestrator wiring
│   │   ├── tls.rs                   — rustls server config loader
│   │   └── verdict.rs               — Verdict enum + VerdictResponse
│   └── tests/
│       ├── integration.rs           — end-to-end TCP request/response
│       ├── integration_unix.rs      — end-to-end Unix-socket tests
│       └── property.rs              — proptest invariants
│
├── knomosis-kernel-process/            — client of `knomosis serve`
│                                       (library)
│
├── knomosis-blob/                      — action data in blobs (library)
│   ├── src/
│   │   └── proofs.rs                — commitments, cell and element proofs
│   └── tests/
│       └── proofs.rs                — compared with `rust_eth_kzg`
│
├── knomosis-action/                   — the ledger's actions (library)
│   ├── src/
│   │   ├── action.rs                — Rust mirror of Lean's Action
│   │   ├── encoding.rs              — CBE encoder for Action / SignedAction
│   │   ├── key.rs                   — a signing key
│   │   ├── policy_table.rs          — decoder of Lean's policy table
│   │   └── typed_action.rs          — the message a signature covers
│   └── tests/
│       ├── cross_stack_policy_table.rs — held to `policy_table.json`
│       ├── lean_encoders.rs         — held to `signing_input.json`
│       └── property.rs              — proptest invariants
├── knomosis-l1/                       — the ledger's connection to L1
│   ├── src/
│   │   ├── rpc.rs                   — an L1 node over HTTP: JSON-RPC, and blobs
│   │   ├── inbox.rs                 — the inbox's logs → a turn's list
│   │   ├── follower.rs              — turn after turn, to the host's socket
│   │   ├── feed.rs                  — what a turn's holder promises, from its node
│   │   ├── promises.rs              — what was promised, on disk
│   │   ├── poster.rs                — posts a seat's turns, and draws
│   │   ├── relayer.rs               — brings what no holder ran to L1
│   │   ├── claims.rs                — the claim chain's claims and calls
│   │   ├── watcher.rs               — refutes false claims, makes true ones
│   │   ├── refutation.rs            — what L1 is shown to run a segment
│   │   ├── buyer.rs                 — buys withdrawals, and collects them
│   │   ├── terms.rs                 — the limits it does that in
│   │   ├── sender.rs                — gets a transaction into L1, whatever it costs
│   │   ├── abi.rs                   — nested tuples, as contracts take them
│   │   ├── transaction.rs           — L1 transactions, with blobs or without
│   │   └── main.rs                  — the command line
│   └── tests/
│       ├── claim_watch.rs           — the watcher's rule, held to `claim_watch.json`
│       ├── inbox_log.rs             — held to `inbox_log.json`
│       ├── live_chaos.rs            — the same while everything goes wrong that can
│       ├── live_claims.rs           — five false claims there, and a true one
│       ├── live_l1.rs               — two sequencers on real contracts, on `anvil`
│       ├── live_postings.rs         — a swap round across two sequencers there, and
│       │                              postings with slots that do nothing
│       ├── live_sequencers.rs       — three dishonest ones there, then none
│       ├── live_stack.rs            — every program, from a deposit to a withdrawal
│       ├── poster.rs                — what is sent, and when
│       ├── relayer.rs               — which actions a relayer sends
│       └── production_kernel.rs     — a user who arrives through L1 alone
├── knomosis-event-stream/              — RH-D the host's event stream: frames
│                                       and a client (library)
├── knomosis-storage/                   — RH-E.0 storage abstraction
│   ├── Cargo.toml
│   ├── src/
│   │   ├── lib.rs                   — umbrella + identifier constants
│   │   ├── storage.rs               — Storage / Snapshot / Transaction traits
│   │   ├── sqlite.rs                — SqliteStorage impl + pragma options
│   │   └── migration.rs             — append-only MIGRATIONS table
│   └── tests/
│       ├── integration.rs           — end-to-end persistence / concurrency
│       └── property.rs              — random KV ops vs BTreeMap oracle
├── knomosis-indexer/                   — RH-E.1 SQLite event indexer
│   ├── Cargo.toml
│   ├── src/
│   │   ├── lib.rs                   — umbrella + identifier constants
│   │   ├── main.rs                  — daemon entry point + CLI dispatch
│   │   ├── config.rs                — daemon/query CLI parsing
│   │   ├── event.rs                 — typed Event enum (23 frozen tags, 0..22)
│   │   ├── decoder.rs               — CBE Event decoder + matching encoder
│   │   ├── balance.rs               — per-(actor, resource) balance view
│   │   ├── cursor.rs                — atomic seq tracker + identifier check
│   │   ├── indexer.rs               — orchestration (atomic batch commit,
│   │   │                              two-pass dispatch)
│   │   ├── daemon.rs                — follows the host's event stream
│   │   └── event_log.rs             — the final events, by entry
│   └── tests/
│       ├── integration.rs           — end-to-end pipeline scenarios
│       ├── property.rs              — decoder roundtrips + balance oracle
│       │                              + decoder fuzz
│       ├── daemon_loop.rs           — the daemon against a mock host
│       └── fault_injection.rs       — cursor-recovery / commit-failure /
│                                      poisoning recovery via FaultyStorage
├── knomosis-bench/                     — RH-F (library + binary)
│   ├── Cargo.toml
│   ├── src/
│   │   ├── lib.rs                   — crate root + constants
│   │   ├── main.rs                  — binary entry point
│   │   ├── bin/knomosis-kernel-bench.rs — the Lean kernel by log length
│   │   ├── config.rs                — CLI flag parser
│   │   ├── fixture.rs               — deterministic actor + transfer fixture
│   │   ├── histogram.rs             — latency histogram + percentile reporter
│   │   ├── report.rs                — JSON report + baseline regression check
│   │   ├── runner.rs                — concurrent benchmark driver
│   │   └── server.rs                — in-process knomosis-host helper
│   └── tests/
│       └── smoke.rs                 — end-to-end smoke (Unix + TCP)
│
├── knomosis-gateway/                   — Workstream GW HTTP/JSON + SSE
│                                       gateway (library + binary; see
│                                       docs/gateway_runbook.md)
├── knomosis-gateway-bench/             — G4.6 gateway read-path
│                                       throughput / latency bench
│                                       (library + binary)
├── fuzz/                            — knomosis-fuzz cargo-fuzz harness:
│                                     a SEPARATE nightly-only workspace,
│                                     excluded from --workspace (the
│                                     ci-fuzz.yml lane; see fuzz/README.md)
│
└── tests/cross-stack/               — fixture corpus
    ├── README.md                    — format + consumption guide
    └── *.cxsf                       — fixture files (added by RH-A.* …)
```

## Build and test

```bash
# From the project root or the runtime/ directory:
cd runtime/

# Build every member crate.  Reads rust-toolchain.toml; first run
# downloads the pinned 1.101 stable channel via rustup.
cargo build --workspace --all-targets

# Run every member crate's tests (~2 000 across the 15 crates).
# `cargo test --workspace` is the canonical query; per-crate
# breakdowns are recorded in CLAUDE.md's "Current development
# status" section.
cargo test --workspace

# Lint gate: every clippy warning is promoted to a hard error.
cargo clippy --workspace --all-targets -- -D warnings

# Format gate: rustfmt against the workspace; --check is the CI
# variant (no in-place edits).
cargo fmt --all -- --check
```

CI (`.github/workflows/ci-rust.yml`) runs all four gates on every
PR that touches `runtime/`.  Lean-only PRs do not trigger the
Rust workflow at all.

### Running the benchmark

`knomosis-bench` (RH-F) materialises the transfer-throughput benchmark
suite per `docs/dev_history/rust_host_runtime_plan.md` §RH-F.  In
`--standalone` mode (default), the binary spawns its own
knomosis-host backed by `MockKernel` on an auto-allocated tempdir
Unix socket; the benchmark itself runs the documented workload
(`actor_count = 1000, transfer_count = 10000`, default workers =
64):

```bash
# Default workload (1000 actors / 10000 transfers / 64 workers).
cargo run --release -p knomosis-bench

# Smaller scale (for CI smoke or interactive iteration).
cargo run --release -p knomosis-bench -- \
    --actor-count 100 --transfer-count 500 --warmup-requests 50 \
    --worker-count 32

# Persist a JSON report for baseline regression detection.
cargo run --release -p knomosis-bench -- \
    --report /tmp/knomosis-bench-baseline.json

# Compare against an existing baseline (exits non-zero on
# > 10% drift).
cargo run --release -p knomosis-bench -- \
    --baseline /tmp/knomosis-bench-baseline.json

# Absolute target check (exits non-zero if the target is missed).
cargo run --release -p knomosis-bench -- \
    --target-tps 5000 --target-p99-ms 50

# Bench an existing knomosis-host instance (no in-process server).
cargo run --release -p knomosis-bench -- \
    --connect tcp:127.0.0.1:7654
```

The binary uses knomosis-host's MockKernel by default (returns Ok
in `O(µs)` per submission); this isolates the host's framing /
queue / worker overhead from any kernel-level cost, so its figure is
transport-only.  `knomosis-kernel-bench BINARY LOG_LENGTH...` measures
the real Lean kernel by log length; the results, and the data
availability that limits a deployment first, are in
[`docs/throughput.md`](../docs/throughput.md).

### Regenerating cross-stack fixtures

Lean writes them: see
[`tests/cross-stack/README.md`](tests/cross-stack/README.md).

### Lean `lean.h` discovery (production cdylib build)

The two crypto-adaptor crates' `build.rs` compiles a small C
shim that bridges Lean's `static inline` runtime API to non-
inline symbols Rust binds to via `extern "C"`.  The shim needs
`lean.h` at build time.  Discovery order:

  1. `LEAN_INCLUDE_DIR` environment variable (explicit override).
  2. `LEAN_SYSROOT` with `include/` appended.
  3. `lean --print-prefix` shell-out, with `include/` appended.
  4. Soft skip with a `cargo:warning=` — the rlib and staticlib
     still build, but the cdylib won't export `knomosis_verify_ecdsa`
     etc. (the production deployment surface).

For production builds, the `lean-ffi` Cargo feature promotes a
missing `lean.h` from soft-skip to hard-fail:

```bash
cargo build --release --features lean-ffi \
    -p knomosis-verify-secp256k1 -p knomosis-hash-keccak256
```

CI runs with Lean installed (via `scripts/setup.sh`), so the
shim builds in the default workflow.

## Cross-stack equivalence

Several Knomosis primitives are implemented in both Lean and Rust:

  * **Hash function** — Lean's `LegalKernel/Runtime/Hash.lean`
    swap-points (`knomosis_hash_bytes` / `knomosis_hash_stream` /
    `knomosis_hash_identifier`) plus the deployment-supplied Rust
    crate (`knomosis-hash-keccak256`, RH-A.2).
  * **ECDSA verification** — Lean's `Authority.Crypto.Verify`
    opaque plus the Rust adaptor (`knomosis-verify-secp256k1`,
    RH-A.1).
  * **CBE encoding of `Action`** — Lean's
    `LegalKernel/Encoding/*.lean` plus the Rust encoder
    (`knomosis-action`).
  * **Event encoding** — Lean's `Encodable Event`
    (`LegalKernel/Encoding/Event.lean`) is the byte authority,
    pinned byte-for-byte by `knomosis-indexer`'s decoder and lifted
    to the gateway's §6.2 JSON envelope by
    `knomosis-gateway/tests/cross_stack_lean_event.rs` (every
    frozen tag 0..=24).

Byte-equality across these stacks is the load-bearing contract.
[`tests/cross-stack/README.md`](tests/cross-stack/README.md) lists each
corpus, who writes it and which test reads it.

## Pinned toolchain

The Rust channel is pinned in `rust-toolchain.toml` to **1.101
stable**, matching the workspace's `rust-version` MSRV.  Bumping
the channel is a workspace-level PR per the engineering plan §7
risk register; sub-streams cannot silently drift the toolchain.

A future bump must update both files in the same PR.

## Adding a new crate

If a future work unit introduces a new crate (uncommon — the RH
plan's crates are all complete, and later workstreams add their own
as scoped: Workstream GW's gateway pair, AM.1's `knomosis-amount`):

  1. Create the directory under `runtime/<crate-name>/`.
  2. Add `<crate-name>` to the `[workspace] members` list in
     `runtime/Cargo.toml`.
  3. Inherit the shared metadata via `version.workspace = true`
     etc.
  4. Add `[lints.clippy]` / `[lints.rust]` blocks matching the
     existing crates' discipline.
  5. Run the four CI gates locally before pushing.

## Audit posture

  * `unsafe_code = "forbid"` is the default for every skeleton
    crate.  Implementing work units that need `unsafe` (RH-A.1's
    C-ABI shim, RH-A.2's pointer-deref boundary) relax this to
    `unsafe_code = "deny"` and restrict `unsafe` blocks to the
    minimum surface.
  * `missing_docs` is a warn-level lint in every library crate.
    CI promotes it to error via `-D warnings`.
  * `clippy::pedantic` is enabled workspace-wide; specific
    pedantic-tier lints (`missing_errors_doc`,
    `missing_panics_doc`, `module_name_repetitions`) are
    explicitly allowed in `Cargo.toml`'s `[lints.clippy]` because
    we already require `missing_docs` at the rustc level and the
    pedantic variants are redundant under that discipline.
