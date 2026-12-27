<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Knomosis — Developer Guide (`DEVELOPMENT.md`)

This document is the **end-to-end developer handbook** for Knomosis: how to
provision a working environment, the day-to-day build/test/audit loop for each
language stack, the conventions every change must follow, and the path a change
takes from local edit to merged pull request.

## Contents

1. [About this document](#1-about-this-document)
2. [At a glance](#2-at-a-glance)
3. [Repository topology](#3-repository-topology)
4. [Prerequisites](#4-prerequisites)
5. [Environment setup](#5-environment-setup)
6. [The Lean inner development loop](#6-the-lean-inner-development-loop)
7. [The Rust workflow](#7-the-rust-workflow-runtime)
8. [The Solidity workflow](#8-the-solidity-workflow-solidity)
9. [Python tooling](#9-python-tooling)
10. [Cross-stack verification & deploy-readiness gates](#10-cross-stack-verification--deploy-readiness-gates)
11. [Coding conventions](#11-coding-conventions)
12. [Testing conventions](#12-testing-conventions)
13. [Worked walkthroughs (adding code)](#13-worked-walkthroughs-adding-code)
14. [Versioning & version bumps](#14-versioning--version-bumps)
15. [Git & branch workflow](#15-git--branch-workflow)
16. [Pull requests & code review](#16-pull-requests--code-review)
17. [Continuous integration reference](#17-continuous-integration-reference)
18. [Trust assumptions & security posture](#18-trust-assumptions--security-posture)
19. [Troubleshooting & FAQ](#19-troubleshooting--faq)
20. [Directory reference](#20-directory-reference)
21. [Keeping documentation in sync](#21-keeping-documentation-in-sync-required-in-the-same-pr)
22. [Further reading](#22-further-reading)

## 1. About this document

Knomosis is a **proof-carrying state-transition kernel** written in Lean 4, with
mechanically mirrored **Solidity** (L1 contracts) and **Rust** (host-runtime)
implementations, plus **Python** developer tooling. Because correctness here is
*mechanised* — guaranteed by Lean theorems and a battery of CI gates rather than
by convention — the development workflow is unusually strict. This guide exists
so that strictness is **predictable**: if you follow it, your change will pass
CI on the first try.

### How this fits with the other canonical documents

Knomosis keeps a deliberate separation of ownership between its top-level
documents. Read this one for *workflow*; defer to the others where they own a
topic:

| Document | Owns | Read it when |
|----------|------|--------------|
| [`GENESIS_PLAN.md`](GENESIS_PLAN.md) | The design: formal model, threat model, phase roadmap. **Authoritative — wins all conflicts.** | Before starting any new feature or workstream. |
| [`../CLAUDE.md`](../CLAUDE.md) / [`../AGENTS.md`](../AGENTS.md) | Engineering conventions and the agent/developer rulebook. (Byte-identical twins.) | For the canonical statement of any rule summarised here. |
| [`../README.md`](../README.md) | The top-level project introduction and quick start. | For a first-contact overview. |
| **`DEVELOPMENT.md`** (this file) | The practical, expanded developer workflow. | Day to day, for setup, the inner loop, and the PR path. |
| [`../runtime/README.md`](../runtime/README.md) / [`../solidity/README.md`](../solidity/README.md) | Stack-specific deep dives. | When working inside `runtime/` or `solidity/`. |

> **Precedence.** Where this guide and `CLAUDE.md` appear to disagree, `CLAUDE.md`
> is authoritative for conventions; where `CLAUDE.md` and the Genesis Plan
> disagree, the **Genesis Plan wins**. This document never introduces a *new*
> rule — it expands and operationalises the rules those documents already set.

## 2. At a glance

| Attribute | Value |
|-----------|-------|
| Project version | `v0.14.2` (Lean + Rust in lockstep; `kernelVersion` in `LegalKernel.lean`) |
| Lean toolchain | `leanprover/lean4:v4.37.1` (pinned in [`../lean-toolchain`](../lean-toolchain)) |
| Rust toolchain | stable **1.101** (pinned in `runtime/rust-toolchain.toml`; MSRV `1.101`) |
| Solidity toolchain | Foundry **v1.11.0** + solc **0.8.36** (`evm_version = osaka`, `via_ir`, `optimizer_runs = 200`) |
| Vendored Solidity deps | OpenZeppelin **v5.7.0**, forge-std **v1.18.0** |
| Kernel TCB | `LegalKernel/Kernel.lean`, `LegalKernel/RBMapLemmas.lean` (Lean core + Std core only) |
| Kernel axioms | exactly `propext`, `Classical.choice`, `Quot.sound` — **no custom axioms** |
| License | GPL-3.0-or-later |

**The single command that provisions everything:**

```bash
./scripts/setup.sh            # idempotent: Lean + Solidity toolchains, SHA-256 verified
source ~/.elan/env            # put lean/lake on PATH for the current shell
```

**The three canonical "did I break anything?" queries:**

```bash
lake test                                   # Lean — ~2 320 tests across 154 suites
(cd runtime  && cargo test --workspace)     # Rust — ~2 130 tests across the 14-crate workspace
(cd solidity && forge test)                 # Solidity — ~630 tests across 53 suites
```

## 3. Repository topology

Knomosis is **one formal source of truth (Lean) plus two deployment mirrors
(Solidity, Rust)**, glued together by cross-stack fixture corpora that prove the
three stacks agree byte-for-byte.

```text
Lean 4 kernel (source of truth)
  ├─ LegalKernel/Kernel.lean + RBMapLemmas.lean   ← the Trusted Computing Base
  ├─ Laws / Authority / Encoding / DSL / Events
  ├─ Bridge / FaultProof / LocalPolicy
  └─ Lex language + governance tooling
        │  byte-equivalent commitments + fixture-verified behaviour
        ▼
Solidity mirror (L1 contracts)          Rust mirror (host runtime)
  solidity/ : bridge, fault-proof,        runtime/ : network host, L1 follower,
              dispute, AMM contracts                  indexer, crypto adaptors
```

| Path | Stack | What lives here |
|------|-------|-----------------|
| `LegalKernel/` | Lean | Kernel (TCB), laws, authority, encoding, bridge, fault-proof, disputes, runtime, tests |
| `Lex/` | Lean | The Lex programming language (DSL macros, audit tools, codegen inputs) |
| `Deployments/` | Lean | Worked example deployments |
| `Tools/` | Lean | Non-Lex audit binaries + shared `Tools.Common` library |
| `Main.lean`, `Replay.lean`, `Tests.lean` | Lean | The `knomosis` CLI, the `knomosis-replay` audit binary, the `lake test` driver |
| `runtime/` | Rust | 14-crate Cargo workspace (host runtime + crypto adaptors + gateway), plus the separate nightly-only `fuzz/` workspace |
| `solidity/` | Solidity | The L1 contracts, their libraries and interfaces (Foundry project) |
| `scripts/` | Bash/Python | `setup.sh`, codemap regen, cross-stack orchestration, economic simulation |
| `codemaps/` | JSON | Generated per-language navigation maps (a CI gate) |
| `docs/` | Markdown | The Genesis Plan, planning docs, audits, runbooks, and this guide |
| `.github/workflows/` | YAML | Ten CI workflows (per-stack gates + cross-stack, fuzz, supply-chain, and release lanes — see [§17](#17-continuous-integration-reference)) |

The per-file purpose is documented in each file's own `/-! … -/` module
docstring; it is intentionally **not** duplicated across documents.

## 4. Prerequisites

Knomosis develops on **Linux** and **macOS** (x86-64 and arm64); CI runs on
`ubuntu-latest`. The one-command `scripts/setup.sh`, however, fetches
**Linux-only** toolchain artefacts (it builds `…-linux…` archive names and the
`solc-static-linux` binary, with no Darwin branch), so it does **not** run on
macOS. macOS contributors provision per stack manually: `elan` + the Lean
toolchain are macOS-native (see
[§5.5](#55-per-stack-manual-setup-when-you-skip-setupsh)), Foundry installs via
`foundryup`, and `solc 0.8.36` via a macOS build or package manager.

**You must have, before running setup:**

- `bash`, `curl`, `git`, and a C toolchain (`cc`/`clang` + system `libc-dev`):
  Lean's compiler links native code, so the C runtime startup objects
  (`crti.o`, `crt1.o`) must be present. `setup.sh` will attempt to repair a
  toolchain missing these, but a working host compiler is assumed.
- `sha256sum` **or** `shasum` (every download is checksum-verified).
- For the optional Solidity stack: nothing extra — `setup.sh` installs Foundry
  and solc for you.
- For the Rust stack: `rustup` (the base container image ships it; otherwise
  install from <https://rustup.rs>). The pinned 1.101 channel is auto-resolved
  from `runtime/rust-toolchain.toml`.

**Disk / network.** A full three-stack setup downloads the Lean toolchain
(~hundreds of MB extracted), Foundry, solc, and the Rust crate cache. The
toolchain binaries `setup.sh` fetches — Lean, `elan`, Foundry, and `solc` — are
each **SHA-256-pinned**; the vendored Solidity libraries (OpenZeppelin v5.7.0,
forge-std v1.18.0) are **version-pinned** git tarballs fetched by
`solidity/scripts/vendor-deps.sh` *without* a checksum, and Cargo verifies
crates against `Cargo.lock`. An outbound network policy must permit
`github.com`, `raw.githubusercontent.com`, `objects.githubusercontent.com`,
`index.crates.io`, and `static.crates.io` (see
[§5.7](#57-remote--claude-code-on-the-web-environments)).

**For a public-testnet deployment ([§10.5](#105-deploying-to-a-public-testnet-sepolia)).**
The build/test stacks above need nothing extra, but *broadcasting* to Sepolia
additionally requires a **funded Sepolia deployer EOA** private key (5
test-ETH cover the nine deploys, ≈214M gas in total, at 20 gwei), a
**Sepolia RPC endpoint**
(`SEPOLIA_RPC_URL`), and — for source-verification — an **Etherscan API key**
(`ETHERSCAN_API_KEY`). See [§5.8](#58-deploy-time-environment-variables) for the
env vars and `docs/sepolia_deployment_runbook.md` for the full procedure.

**Editor.** Any editor works, but the Lean experience is best with the official
**Lean 4 VS Code extension** (or the JetBrains/Emacs/Neovim LSP clients). The
language server consumes the same `lake`-built `.olean` files as the CLI, so a
warm `lake build` makes the editor responsive. Lean editor scratch files
(`*.olean`, `*.ilean`, `.vscode/`, `.idea/`) are git-ignored.

### 4.1 Keeping the versions current

Everything is pinned, so nothing changes by itself, and two things say every
Monday what has a newer stable version:

- **Dependabot** (`.github/dependabot.yml`) opens pull requests for the Rust
  crates, the Rust toolchain and the GitHub Actions, a week after a release.
- **`scripts/check_updates.py`** compares the pins that Dependabot cannot read.
  `.github/workflows/updates.yml` runs it and keeps an issue, "Pinned versions
  that are behind", open while there is one.

A pin that stays behind on purpose is in the script's `HELD` with the reason.
How to move each:

| Pin | Move it by |
|---|---|
| Lean | `lean-toolchain`, the four `LEAN_TOOLCHAIN_SHA256_*` in `scripts/setup.sh` (the loop above them prints the hashes), and the re-audit in `docs/std_dependencies.md`; `verification/lean-toolchain` has to name the same version. Then every gate of `CLAUDE.md`, because a new Lean may read a proof differently |
| Rust | `runtime/rust-toolchain.toml` and `rust-version` in `runtime/Cargo.toml`, with new lock files for `runtime/` and `runtime/fuzz/` |
| Foundry | `FOUNDRY_VERSION` and its two hashes in `scripts/setup.sh`, and the hash in each workflow that installs it. Then `make snapshot-gas` and `./scripts/e2e.sh` |
| OpenZeppelin, forge-std | the tag and the commit in `solidity/scripts/vendor-deps.sh`. Compare the bytes of the contracts before and after, and redo `verification/` if those of the step contracts changed |
| solc | `SOLC_VERSION` and its hashes in `scripts/setup.sh`, `pragma` lines, and the proofs in `verification/`, which are about the bytes it makes. So it moves together with a change of the contracts, unless a fixed bug touches them |
| cargo-deny, cargo-fuzz, the nightly Rust | the version in the workflow that uses it |

## 5. Environment setup

### 5.1 One-command setup (recommended)

```bash
./scripts/setup.sh            # idempotent; installs Lean + Solidity toolchains
./scripts/setup.sh --build    # ...then runs a full all-targets lake build
./scripts/setup.sh --quiet    # suppress informational logs (errors still print)
```

This is the **canonical, SHA-256-verified** path. It is safe to re-run: every
already-present, hash-verified artefact is fast-pathed (~50 ms), so it doubles
as a "is my environment still intact?" check.

### 5.2 What `setup.sh` does, and its integrity model

The script is deliberately security-hardened — the toolchain *is* part of the
trust story:

1. Reads [`../lean-toolchain`](../lean-toolchain) to learn the pinned Lean
   release (`leanprover/lean4:v4.37.1`).
2. **Fast-path:** if the toolchain is already installed *and* the on-disk
   `bin/lean` / `bin/lake` content hashes match the snapshot recorded at install
   time (`.bin_sha256.lock`), it skips straight to the Solidity step. A hash
   mismatch is treated as **fatal** (possible post-install tampering): the
   script refuses to proceed and tells you to `rm -rf` the toolchain directory
   and re-run, which re-downloads from a checksum-verified archive.
3. Otherwise it downloads the toolchain archive **from the GitHub release** (not
   an unauthenticated mirror) and verifies its SHA-256 against the per-arch pin
   baked into the script.
4. Installs `elan` (also SHA-256-pinned to a specific commit, never `master`) so
   you can switch toolchains later.
5. Installs the Solidity toolchain: Foundry v1.11.0 + solc 0.8.36 (each
   checksum-pinned) and vendors OpenZeppelin + forge-std via
   `solidity/scripts/vendor-deps.sh`.  These install to `/usr/local`
   (matching the README + CI) when it is writable, and otherwise fall back to
   `$HOME/.local` — so a **non-root** host still gets the exact pinned
   toolchain instead of silently failing on `mkdir /usr/local/...` and
   drifting to whatever a stray `foundryup` left behind.
6. **Persists the toolchain PATH** (the anti-drift step): it writes an
   auto-detecting activation block to `$CLAUDE_ENV_FILE` (the web session,
   when set) **and** idempotently to `~/.bashrc` (local + the Claude Code
   shell snapshot), so `lake` / `forge` / `cast` / `solc` / `cargo` are on
   `PATH` in every new shell — and sets `FOUNDRY_SOLC` when the user-local
   solc fallback is used.  Opt out with `KNX_SETUP_NO_MODIFY_PATH=1`.
7. Warns if `anvil` cannot run because its glibc requirement (≥ 2.35) exceeds
   the host's (e.g. RHEL 9 / glibc 2.34).  `forge` / `cast` / `solc` are
   unaffected; only the anvil-backed `make devnet` / `make deploy-local` need
   a newer host — use `make deploy-sepolia-dryrun` / `forge script`
   (in-memory) otherwise.
8. Records the binary-integrity snapshot for step 2's future fast-paths.

Every pinned URL/version has a matching SHA-256 constant; **bumping any version
requires recomputing its checksum in the same commit** (the regeneration
commands are documented inline in the script next to each constant).

### 5.3 `setup.sh` flags

| Flag | Effect |
|------|--------|
| *(none)* | Install **both** the Lean and Solidity toolchains. |
| `--build` | After setup, build every Lake target (warms the full build cache). |
| `--quiet` / `-q` | Suppress informational logs. |
| `--skip-solidity` | Lean-only setup (no Foundry/solc). |
| `--solidity-only` | Only install Foundry/solc/vendored deps (skip Lean). |
| `-h` / `--help` | Print usage. |

> The Rust toolchain is **not** installed by `setup.sh` — `cargo` resolves the
> pinned 1.101 channel automatically from `runtime/rust-toolchain.toml` on first
> use. The web SessionStart hook additionally runs `cargo fetch --locked` to
> warm the registry cache (see §5.7).

### 5.4 Activating the toolchains in your shell

`setup.sh` **persists this for you** — it appends an auto-detecting activation
block to `~/.bashrc` (and to `$CLAUDE_ENV_FILE` on the web env), so a **new**
shell already has `lake` / `forge` / `cast` / `solc` / `cargo` on `PATH`.  To
activate them in your *current* shell without opening a new one:

```bash
source ~/.bashrc     # picks up the setup.sh-managed toolchain block
# (equivalently, individually: `source ~/.elan/env` + `source ~/.cargo/env`)
```

The managed block prepends the pinned Foundry install
(`/usr/local/foundry/bin` when installed as root, else
`$HOME/.local/foundry/bin`) ahead of any `foundryup` at `~/.foundry/bin`, and
sets `FOUNDRY_SOLC` when the user-local solc fallback was used.  On the
web/remote environment the same persistence is applied via the SessionStart
hook + `$CLAUDE_ENV_FILE`.

### 5.5 Per-stack manual setup (when you skip `setup.sh`)

If you must bypass the verified installer (you generally should not):

```bash
# Lean toolchain (skips integrity verification):
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain none
elan toolchain install "$(cat lean-toolchain)"

# Solidity (from solidity/):
cd solidity && ./scripts/vendor-deps.sh     # one-time OZ + forge-std vendoring

# Rust (from runtime/):
cd runtime && cargo fetch --locked          # warm the crate cache
```

### 5.6 Verifying the installation

```bash
source ~/.elan/env
lake --version            # expect a Lean 4 / Lake banner
lake build                # build the default LegalKernel library
lake test                 # run the full Lean test driver
.lake/build/bin/knomosis info   # runtime CLI smoke test

(cd runtime  && cargo build --workspace --all-targets && cargo test --workspace)
(cd solidity && forge build && forge test)
```

A green `lake test` + `cargo test --workspace` + `forge test` means you are
ready to develop.

### 5.7 Remote / Claude-Code-on-the-web environments

When running in the managed web/remote execution environment, the container is
**ephemeral and freshly cloned** — anything not committed and pushed is lost
when the container is reclaimed. A [SessionStart hook](../.claude/hooks/session-start.sh)
(registered in [`../.claude/settings.json`](../.claude/settings.json)) runs
**before** the first tool call and provisions all three stacks synchronously, so
`lake`, `forge`, and `cargo` are immediately usable:

- Runs `scripts/setup.sh --quiet` (Lean + Solidity, hash-verified, idempotent).
- Persists `PATH` (Foundry, cargo, elan env) into the session env file.
- Runs `cargo fetch --locked` to warm the Rust registry cache.

The environment's **network policy** (chosen when the environment was created)
governs outbound access; the toolchain hosts above must be permitted. The
options, triggers, and configuration are documented at
<https://code.claude.com/docs/en/claude-code-on-the-web>.

### 5.8 Deploy-time environment variables

`make deploy-sepolia` (and the L2 stack launcher) are driven by environment
variables so no endpoint or secret is committed. The `foundry.toml`
`[rpc_endpoints]` / `[etherscan]` tables resolve the aliases:

| Variable | Used by | Meaning |
|----------|---------|---------|
| `SEPOLIA_RPC_URL` | `--rpc-url sepolia` | Sepolia JSON-RPC endpoint |
| `MAINNET_RPC_URL` | `--rpc-url mainnet` | Mainnet endpoint (mainnet deploys) |
| `ETHERSCAN_API_KEY` | `--verify` | Etherscan v2 key (verifies on every chain) |
| `KNOMOSIS_DEPLOYER_ACCOUNT` / `PRIVATE_KEY` | `make deploy-sepolia` | signer: a forge keystore account name (recommended — key stays off argv) or a raw key (fallback, `ps`-visible; shadow testnet only) |
| `KNOMOSIS_ETH_LIMIT` / `KNOMOSIS_BOLD_TOKEN` / … | `DeploySepolia.s.sol` | the economics, all with testnet-sane defaults, and the genesis root and policy table, which have none (`docs/sepolia_deployment_runbook.md` §4.4). |

The full parameter reference is `docs/sepolia_deployment_runbook.md` §4.4 and
the sizing guidance is `docs/deployment_parameters.md`.

## 6. The Lean inner development loop

[`../lakefile.lean`](../lakefile.lean) is the **single source of truth** for
every build target, executable, and `lean_lib`. Consult it before adding a new
target. Every library and executable is marked `@[default_target]`, so a bare
`lake build` compiles *every* first-party module — no module's warnings can hide.

### 6.1 Module-level build verification (mandatory)

Before committing any `.lean` file, build the **specific module** you touched —
this is the fastest feedback loop and is required by project convention:

```bash
lake build LegalKernel.<Module.Path>     # e.g. lake build LegalKernel.Laws.Transfer
lake build Lex.<Module.Path>             # for Lex DSL / tools / examples / tests
```

### 6.2 Whole-project build & test

```bash
lake build                       # default target (the LegalKernel library)
lake test                        # the @[test_driver] in Tests.lean — full suite
```

`lake test` is the canonical Lean regression query. It catches semantic
regressions that elaboration-only checks miss. **Every change must pass both
`lake build` and `lake test`** before it is committed (this is a hard rule, and
CI enforces it).

> **Strict linters are on, project-wide** (set in `lakefile.lean`):
> `autoImplicit := false`, `relaxedAutoImplicit := false`,
> `linter.unusedVariables := true`, `linter.missingDocs := true`. CI fails the
> build on **any** Lean `warning:` line — including a missing docstring on a
> public surface or an unused binding. Treat warnings as errors locally.

### 6.3 The kernel-integrity audit gates

After any source change, run the relevant gates. These are real `lean_exe`
binaries (so they are themselves type-checked) that mechanically enforce the
project's invariants. CI (`.github/workflows/ci.yml`) runs **all** of them on
every PR; running them locally first saves a round-trip.

```bash
lake exe count_sorries        # zero-sorry gate for kernel-adjacent modules
lake exe tcb_audit            # TCB import-allowlist gate
lake exe stub_audit           # placeholder-stub detection
lake exe naming_audit         # content-name discipline (no provenance tokens)
lake exe deferral_audit       # no-deferrals policy
lake exe mock_import_audit    # no Test/* import in production modules
lake exe api_stability_audit  # term-level API pins must be type-ascribed
lake exe lex_lint             # Lex action-index registry + sidecar discipline
lake exe lex_codegen --check  # Lex codegen-consistency (committed == generated)
lake exe lex_codegen --canonical --check  # Lex canonical-manifest consistency
python3 scripts/regenerate_codemaps.py   # regenerate navigation maps (CI gate)
```

| Gate | What it enforces | What trips it | Allowlist |
|------|------------------|---------------|-----------|
| `count_sorries` | No `sorry` in **proof position** in kernel-adjacent files: `Kernel.lean`, `RBMapLemmas.lean`, `Laws/Transfer.lean` (the `Tools.Common.kernelTcbFiles` set). Masks comments, block comments, strings. | Any `sorry` reaching those files. | — (absolute) |
| `tcb_audit` | The TCB-core files import only modules on [`../tcb_allowlist.txt`](../tcb_allowlist.txt) (currently just `Std.Data.TreeMap`) plus the two TCB files themselves. | An un-allowlisted import in `Kernel.lean` / `RBMapLemmas.lean`. | `tcb_allowlist.txt` (editing it is a §13.6 TCB expansion → two reviewers) |
| `stub_audit` | No placeholder body (`:= ByteArray.empty`, `:= []`, …) paired with a red-flag docstring token (`stub`, `placeholder`, `TODO`, `wire`, …). | The historical `signingInput := ByteArray.empty` class of regression. | `tools/stub_allowlist.txt` |
| `naming_audit` | "Names describe content, never provenance." Scans file names + declaration identifiers for forbidden tokens (`wu1`, `phase0`, `audit`, `f02`, `_v2`, `_old`, `_tmp`, `_todo`, `claude_`, `session_`, …). | A provenance/process token in any identifier or filename. | `tools/naming_allowlist.txt` |
| `deferral_audit` | No-deferrals policy: ship the proof or don't ship the theorem. Scans docstrings/comments for `DEFERRED`, `PARTIAL`, `TODO:`, `FIXME:`, `not yet provable`, etc. | Any deferral marker under `LegalKernel/` or `Tools/`. | **none** — fix it or rewrite the comment |
| `mock_import_audit` | No production module imports a `*.Test.*` module. | `import LegalKernel.Test.*` (etc.) from a production root. | — |
| `api_stability_audit` | Every test-module term-level API pin (`let _proof : T := @theoremName`) carries a full type ascription — an unascribed pin cannot catch a signature change, which is the one job a pin exists for. | A new unascribed `let _ := @theoremName` pin. | none (QG.4 ascribed every historical pin and deleted the allowlist) |
| `lex_lint` | The frozen Lex action-index registry (`Lex/IndexRegistry.txt`) is well-formed, append-only, strictly increasing, and consistent with the codegen-input sidecars under `Lex/Inputs/`. | Registry corruption or a sidecar/registry mismatch. | — |
| `lex_codegen --check` | The committed cross-module artefacts (e.g. `Authority/Action.lean`) match what codegen would regenerate, byte-for-byte. | Editing a generated fence by hand, or forgetting to re-run `lake exe lex_codegen`. | — |
| `lex_codegen --canonical --check` | The committed canonical manifest (`Lex/Inputs/canonical_manifest.txt`) is consistent with the registry + sidecars. | A registry/sidecar change without a `--canonical` regeneration. | — |
| codemap gate | `codemaps/{lean,solidity,rust}/codemap.json` are in sync with tracked source. | A source change without a `regenerate_codemaps.py` re-run. | — |

> **On allowlists.** `stub_audit` and `naming_audit` each read an allowlist for
> rare, explicitly-reviewed exceptions (`tools/stub_allowlist.txt` /
> `tools/naming_allowlist.txt`); both are absent by default — and a missing file
> is treated as an empty allowlist, which is the desired state. `deferral_audit`
> has **no** allowlist at all, by design. Reach for an allowlist entry only when
> a gate has a genuine false positive, and expect a reviewer to question it: the
> correct fix is almost always to change the code, not the allowlist (see
> [§11.7](#117-the-implement-the-improvement-rule)).

### 6.4 Recommended fast-feedback ordering

Order your local loop from cheapest to most expensive so failures surface early:

1. `lake build LegalKernel.<Module>` — the module you just edited (seconds).
2. `lake build` — the whole project (catches downstream breakage + warnings).
3. `lake test` — semantic regressions.
4. The audit gates that touch your change (always `count_sorries` + `tcb_audit`
   for kernel-adjacent work; `naming_audit` + `deferral_audit` for any new
   declarations; `lex_lint` + `lex_codegen --check` for Lex changes).
5. `python3 scripts/regenerate_codemaps.py` — last, then commit the result.

## 7. The Rust workflow (`runtime/`)

The Rust workspace materialises Knomosis's deployment-supplied substrates
(crypto adaptors, L1 watcher) and host services. Its
design deep-dive is [`../runtime/README.md`](../runtime/README.md) and
[`dev_history/rust_host_runtime_plan.md`](dev_history/rust_host_runtime_plan.md).

Run these gates from `runtime/` before pushing any Rust change — they mirror
`.github/workflows/ci-rust.yml`:

```bash
cd runtime
cargo fmt --all -- --check                              # style gate (run first)
cargo build --workspace --all-targets --locked          # compile gate
cargo test --workspace --locked                          # ~2 000 tests, 15 crates
cargo clippy --workspace --all-targets --locked -- -D warnings   # every lint is an error
```

Workspace conventions:

- **Pinned channel:** stable 1.101 in `runtime/rust-toolchain.toml`; MSRV `1.101`
  in `runtime/Cargo.toml` `[workspace.package]`. Bumping the channel is a
  workspace-level PR — sub-streams cannot silently drift it.
- **`--locked`** everywhere: builds use exactly the committed `Cargo.lock`
  (which **is** committed — these are reproducible binaries). A dependency bump
  must regenerate and commit `Cargo.lock`.
- **`unsafe_code = "forbid"`** by default; crates with a genuine FFI boundary
  (the crypto adaptors) relax to `"deny"` and keep `unsafe` minimal.
- **`clippy::pedantic`** workspace-wide; `missing_docs` is a rustc-level lint
  promoted to error by `-D warnings`.
- Centralised dependency versions live in `[workspace.dependencies]`; member
  crates reference them with `dependency.workspace = true`.

The Rust CI workflow is **path-filtered** to `runtime/**`, the Lean sources (its
tests run the compiled `knomosis`) and the corpora Lean writes. To regenerate a cross-stack
fixture corpus, run `lake test` with `KNOMOSIS_FIXTURES_OVERWRITE=1`, or
`./scripts/verify_keccak_crossstack.sh` for the hash-dependent ones: see
`runtime/tests/cross-stack/README.md`.

Two further Rust lanes ride their own workflows rather than the
`--workspace` gates:

- **Supply chain:** `runtime/deny.toml` is the cargo-deny policy
  (licence allowlist, advisories, bans, sources) for **both** the stable
  workspace and the `fuzz/` workspace; `ci-cargo-deny.yml` enforces it on
  any manifest/lockfile change. Run `cargo deny check` locally after a
  dependency change if you have `cargo-deny` installed.
- **Fuzzing:** `runtime/fuzz/` is a **separate**, nightly-only cargo-fuzz
  workspace (excluded from `--workspace` so the stable gates never build
  it); `ci-fuzz.yml` compiles every target on each `runtime/**` change and
  smoke-runs them weekly. Commands and target list: `runtime/fuzz/README.md`.

## 8. The Solidity workflow (`solidity/`)

The Solidity tree is the **L1 mirror** of the kernel: 11 immutable contracts, 16
libraries, 7 interfaces. Its deep-dive is
[`../solidity/README.md`](../solidity/README.md); design rationale is in
[`dev_history/ethereum_integration_plan.md`](dev_history/ethereum_integration_plan.md)
and the fault-proof / SMT / step-VM plans.

```bash
cd solidity
./scripts/vendor-deps.sh        # one-time: vendor OZ v5.7.0 + forge-std v1.18.0
forge build
forge test                      # ~480 tests across 55 suites
make test-cross-stack           # CrossCheck/ only (Lean ↔ Solidity equivalence)
make audit-caps                 # GP.5.2 constitutional fee-split-cap gate
make audit-caps-selftest        # proves the cap gate actually trips
make snapshot-gas-check         # GP.11.9 gas-benchmark regression gate
make snapshot-gas               # regenerate the gas baseline + runbook table
make snapshot-gas-selftest      # self-tests for the gas gate itself
make check-no-roles             # no contract has a privileged role
# (the deploy-* / devnet targets are covered in §10.5)
```

`solidity/foundry.toml` pins the solc **binary path**
(`solc = "/usr/local/bin/solc"`), `evm_version = osaka`, `via_ir = true`
(required: a few functions are stack-too-deep without it), and
`optimizer_runs = 200`. The 0.8.36 compiler version is enforced by `setup.sh`
and CI installing exactly that binary at that path — `foundry.toml` carries no
`solc_version` constraint, so a different compiler placed at
`/usr/local/bin/solc` would be used silently. CI's `forge` job uses
`FOUNDRY_PROFILE=ci` so fuzz tests run at 1000 iterations instead of the local
default of 256.

**Immutability discipline (enforced by tests).** Every contract is deployed
immutably — no proxy, no `initialize`, no generic admin role, no `pause()`.
Whole-system halts use automatic, public-predicate circuit breakers; recovery is
via the fault-proof game, not via code. A
`test_no_admin_surface` assertion on every contract confirms admin selectors
(`pause()`, `transferOwnership(...)`, `upgradeTo(...)`, …) are not callable. Keep
new contracts inside this discipline.

**Constitutional caps.** Fee-split and AMM caps (`MAX_FEE_BPS_CAP`, etc.) are
protected by a dual layer: a source-level grep gate (`make audit-caps`, runs
without a toolchain) and a runtime pin (`test_compileTimeCaps_pinned`). Changing
a cap is a Genesis-Plan §13.6 amendment (two reviewers) and must update the
gate's `CAPS` table in the same PR.

**Gas baseline.** `make snapshot-gas-check` re-runs the deterministic
`BenchmarkGasV1_3` suite under forge `--isolate` and fails on any per-benchmark
gas **increase** beyond 5% over the committed baseline, on benchmark-set drift,
or on a stale runbook table. A deliberate gas change runs `make snapshot-gas`
(regenerates baseline **and** the runbook §9.2 table together) in the same PR.

## 9. Python tooling

Two first-party Python scripts; both run on stdlib only (no `pip install`):

```bash
python3 scripts/regenerate_codemaps.py   # regenerate codemaps/*/codemap.json (CI gate)
python3 scripts/economic_simulation.py   # economic-incentive simulation (IC-6, IC-7)
```

- **`regenerate_codemaps.py`** is deterministic — it reads only tracked source
  (`git ls-files`) and source-independent metadata, runs a built-in self-test of
  its masker/extractor, and is byte-identical on any checkout. Run it before
  every PR and commit the result; CI re-runs it and fails on any diff. See
  [`../codemaps/README.md`](../codemaps/README.md) for the schema.
- **`economic_simulation.py`** is a self-asserting quantitative companion to
  [`economic_incentive_analysis.md`](economic_incentive_analysis.md).

## 10. Cross-stack verification & deploy-readiness gates

The load-bearing contract between the three stacks is **byte-equality**. Two
orchestration scripts and two deploy gates make this checkable.

### 10.1 Keccak-linked cross-stack verification

By default the Lean kernel is **hash-agnostic**: `Runtime.Hash.hashBytes` is an
`@[extern]` swap-point whose default body is a dependency-free FNV-1a-64
fallback, so `lake build`/`lake test` run with no Rust/keccak dependency, and
keccak-gated cross-stack assertions are skipped (`isKeccak256Linked = false`).
To close the loop and prove Lean's hashing equals the EVM's `keccak256`
byte-for-byte:

```bash
./scripts/verify_keccak_crossstack.sh    # links the real keccak adaptor, regenerates
                                         # corpora with isKeccak256Linked = true,
                                         # fails if a committed corpus byte moved,
                                         # runs the contracts on generated corpora
./scripts/verify_keccak_crossstack.sh --full  # the nightly run: every Lean suite, and
                                         # coverage of the step verifier
cd solidity && make corpus-check         # the regeneration and comparison alone
```

`forge test` checks the committed corpora against the EVM's `keccak256`.

This needs all three toolchains, which is why it is its own CI workflow
(`ci-keccak-crossstack.yml`), not a step in `ci.yml`.

### 10.2 Production verifier link proof

```bash
./scripts/verify_secp256k1_link.sh           # build + record + prove the production flip
./scripts/verify_secp256k1_link.sh --check    # build + verify the staticlib SHA-256 snapshot
```

Proves that linking the real secp256k1 adaptor flips `verify-check` from
fallback (exit 1) to production (exit 0). Mirrored by CI's
`ci-verify-secp256k1.yml`.

**The whole system** runs with `cd solidity && make e2e` (`scripts/e2e.sh`),
in some ten minutes, on contracts deployed to a local L1.  It builds the
binary with both production adaptors, unless `KNOMOSIS_PRODUCTION_BINARY` names
one.  First `scripts/knomosis_l2_sepolia_stack.sh` starts every daemon as an
operator would, and a user goes from a deposit to a paid withdrawal through the
gateway.  Then come two sequencers that take turns, three dishonest ones, a swap
round across two of them, postings that nobody should have made, false claims,
and an L1 that takes blocks back.  `./scripts/e2e.sh live_stack` runs one of the
tests alone.

### 10.3 Deploy-readiness gates (F-1 / F-2) — fail-closed by design

The default build links **non-production fallbacks** for the two non-Lean trust
primitives, and two CLI gates assert this loudly so a fallback can never reach
production silently:

```bash
.lake/build/bin/knomosis hash-check     # F-1: exit 1 on the FNV-1a-64 fallback hash
.lake/build/bin/knomosis verify-check   # F-2: exit 1 on the Lean-opaque verifier fallback
```

Both **must exit non-zero on the default build** — `ci.yml` asserts exactly this
fail-closed property. The two gates differ in strength:

- **`hash-check` (F-1)** is an **identifier check**: it exits 0 as soon as the
  linked hash reports a non-fallback identifier (`isProductionHash`). It does
  **not** itself run a functional hash test or prove the implementation is
  genuinely BLAKE3/keccak — linking the real adaptor is what changes that
  identifier. (The byte-equivalence of the linked hash is proven separately by
  the keccak cross-stack workflow, §10.1.)
- **`verify-check` (F-2)** is stronger: it exits 0 only when the secp256k1
  adaptor is linked **and** passes a functional self-test — it calls `Verify`
  on a known-good secp256k1 vector plus a tampered-message negative control.

### 10.4 Runtime smoke tests

```bash
.lake/build/bin/knomosis info
.lake/build/bin/knomosis bootstrap /tmp/test.log
.lake/build/bin/knomosis-replay /tmp/test.log     # reproduces the final StateHash
```

The on-disk frame formats and the full CLI ABI are specified in
[`abi.md`](abi.md).

### 10.5 Deploying to a public testnet (Sepolia)

`solidity/script/DeploySepolia.s.sol` (via `make deploy-sepolia`) deploys
every contract to Sepolia, each in a transaction of its own.  Contracts that
name each other are given addresses computed from the deployer's nonce, which
the script compares once they are there.  It source-verifies on Etherscan
(`--verify`), and emits a machine-readable manifest at
`solidity/deployments/<network>.json`.

**Launch kit (the fast path).** The only
manual inputs are: fund the deployer EOA, fill
`solidity/deploy.sepolia.env.example` with your parameters and signer,
and provide `SEPOLIA_RPC_URL` + `ETHERSCAN_API_KEY`. Then one command runs the
whole flow (F-1/F-2 gate → forked dry-run → confirm → broadcast + verify →
manifest → optional L2 stack):

```bash
cp solidity/deploy.sepolia.env.example solidity/deploy.sepolia.env   # then fill SET-THIS…
./scripts/deploy_sepolia_launch.sh solidity/deploy.sepolia.env
```

The execution-ordered checklist — pre-flight, post-deploy verification,
monitoring/alerting, key-custody/rotation, and watchtower ops — is
`docs/launch_execution_checklist.md`. The underlying make targets:

```bash
cd solidity
make deploy-sepolia-dryrun     # bare in-memory sim (ETH-only; writes the manifest)
# real broadcast (needs SEPOLIA_RPC_URL, a signer [KNOMOSIS_DEPLOYER_ACCOUNT keystore
# or PRIVATE_KEY], ETHERSCAN_API_KEY):
make deploy-sepolia
make deploy-local              # everything, on a live anvil, with a stand-in for BOLD
```

Run the F-1/F-2 trust-binding gates
([§10.3](#103-deploy-readiness-gates-f-1--f-2--fail-closed-by-design)) in the
deploy pipeline first, and size the immutable economics with
`scripts/economic_simulation.py` (see `docs/deployment_parameters.md`). BOLD is
**chain-conditional**: mainnet requires the canonical `BOLD_TOKEN_ADDRESS` pin;
Sepolia accepts an operator-supplied `symbol()=="BOLD"` token
(`KNOMOSIS_BOLD_TOKEN`); unset ⇒ ETH-only. Because a value-bearing BOLD deploy
references a real on-chain token (the bridge constructor cross-checks its
`code`/`symbol()`), the wrapper's dry-run forks Sepolia (`forge script
--fork-url $SEPOLIA_RPC_URL`) rather than using the bare in-memory
`make deploy-sepolia-dryrun`, which has no BOLD token deployed.

Use the pinned Foundry for the real broadcast: older ones do not know
Sepolia's gas prices.  Try it with `make deploy-local` against a local
`anvil --hardfork amsterdam --gas-limit 60000000` first.

### 10.6 L2 stack + Licio gateway bring-up

`scripts/knomosis_l2_sepolia_stack.sh` reads the manifest and launches the L2
daemons (`knomosis-host` → `knomosis-l1` → `knomosis-indexer` → `knomosis-gateway`), then prints the gateway URL + bearer token for
the [Licio](https://github.com/hatter6822/Licio) BFF. Licio (a React PWA + Hono
BFF, no chain of its own) integrates against the **gateway** HTTP/JSON + SSE API
(`docs/api/gateway.openapi.yaml`) — reads, `POST /v1/actions` (opaque
client-signed `SignedAction`s, no key custody), and the `/v1/events/stream` SSE
feed — server-to-server with the token held in the BFF.

The end-to-end operator procedure, the manifest schema, the gateway endpoint
map, and the Licio integration checklist live in
**`docs/sepolia_deployment_runbook.md`**.

## 11. Coding conventions

These are the rules every change is held to. The canonical statement lives in
[`../CLAUDE.md`](../CLAUDE.md); this section operationalises them.

### 11.1 The Trusted Computing Base (TCB)

Only **two files** are trusted kernel core: `LegalKernel/Kernel.lean` and
`LegalKernel/RBMapLemmas.lean`. Everything else is non-TCB,
deployment-facing infrastructure. Their only external dependency is *Lean core +
Std core* (`Std.Data.TreeMap`) — no Mathlib, no batteries, no external Lake
package — so the trusted base equals exactly the Lean core distribution plus
those two files.

- **Two-reviewer rule (absolute).** Any change to `Kernel.lean` or
  `RBMapLemmas.lean` requires **two** reviewers (Genesis Plan §13.6). Law
  modules and tests require one. [`../.github/CODEOWNERS`](../.github/CODEOWNERS)
  auto-requests reviewers for TCB-core files, `tcb_allowlist.txt`,
  `Tools/Common.lean`, the workflows, `lakefile.lean`, and the Genesis Plan.
- Expanding the TCB's import set (editing `tcb_allowlist.txt`) is itself a §13.6
  amendment and must update [`std_dependencies.md`](std_dependencies.md) in the
  same PR.

### 11.2 No `sorry`, no custom axioms (absolute)

- **No `sorry`** in proof position in kernel-adjacent files — `count_sorries`
  blocks the merge.
- **No custom `axiom` declarations.** The kernel may use only Lean's built-ins:
  `propext`, `Classical.choice`, `Quot.sound`. `#print axioms` on any kernel
  theorem must return a subset of those three. Non-Lean assumptions are exposed
  as `opaque` declarations (`Verify`, `hashBytes`), never as axioms, so the axiom set stays pristine.
  Adding an `axiom` is a Genesis-Plan amendment and triggers the two-reviewer
  gate.

### 11.3 Naming discipline

**Names describe content, never provenance.** An identifier or filename must say
*what* a declaration is, never *which process produced it*. The mechanical
`naming_audit` gate (scanning `LegalKernel/` and `Tools/`) keys on **numbered or
suffixed** process markers — representative entries from its `forbiddenTokens`
list (canonical, append-only copy in `Tools/NamingAudit.lean`):

- work-unit / phase / audit stamps: `wu1`…`wu9`, `phase0`…`phase7`,
  `audit1`/`audit2`/`audit_`;
- session / CI provenance prefixes: `session_`, `claude_`, `pr_`;
- temporal / status suffixes: `_v2`…`_v5`, `_tmp`, `_todo`, `_fixme`, `_wip`,
  `_draft`, `_legacy`;
- grab-bag umbrellas: `miscellaneous`, `supplemental`, `auxiliary`, `assorted`;
- deferral packagers: `missing_theorems`, `_round_trip_conditional`.

Because it keys on these *specific* forms, a descriptive name that merely
contains a word like "audit" is fine — which is exactly why the audit binaries
themselves (`tcb_audit`, `naming_audit`) pass the gate. `CLAUDE.md` additionally
ships a broad staged-diff heuristic you can run before committing; it
deliberately over-matches (it will flag even a legitimately descriptive
`audit`), so treat a hit as "look closer", not "certainly wrong":

```bash
git diff --cached -U0 -- '*.lean' \
  | grep -E '^\+(def|theorem|structure|class|instance|abbrev|lemma|noncomputable)' \
  | grep -iE 'workstream|\bws[0-9]|\bwu[0-9]|\bphase[0-9_]|audit|\bf[0-9]{2}\b|\btmp\b|\btodo\b|\bfixme\b|claude_|session_|_v[2-5]\b'
```

Other naming rules:

- Theorems / lemmas: `snake_case` (`impl_refines_spec`).
- Structures / types: `CamelCase` (`Transition`, `Legal`).
- Type variables `α β γ`; states `s`, `s'`; transitions `t`.
- Hypotheses are `h`-prefixed (`hpre`, `hreach`, `h_init`).
- Namespaces: `LegalKernel`, `LegalKernel.Laws`, `LegalKernel.Test`, ….

### 11.4 Proof style

- Prefer tactic mode (`by …`) for non-trivial proofs.
- Use `calc` blocks for equational chains; `have` for named intermediate steps.
- Comment the proof strategy at the top of each non-obvious theorem.
- Avoid `decide` on large finite types (a performance trap).

### 11.5 Documentation & docstrings

- Every `.lean` file begins with a `/-! … -/` module docstring naming the
  Genesis-Plan section it implements.
- Every public `def` / `theorem` / `structure` / `instance` has a `/-- … -/`
  docstring (`linter.missingDocs` makes this a build-time requirement).
- Where a definition tracks a Genesis-Plan section, say so in the docstring.

### 11.6 Decidability discipline (§13.6)

Every `Transition.decPre` field should be definable as
`fun _ => inferInstance` whenever the precondition is built from arithmetic
comparisons, `Nat` operations, and finite conjunctions. See
[`decidability_discipline.md`](decidability_discipline.md) and the worked
`transfer` law (`decPre := fun _ => inferInstance`).

### 11.7 The implement-the-improvement rule

This is the project's most distinctive convention, and it is **mandatory**.

> When any reading of the codebase surfaces a gap between the **code** and the
> **documentation / docstring / comment / type signature / design intent** that
> describes it — and the description is the *better* artefact (a more complete
> behaviour, a stronger invariant, a routed dispatch where the code stubs, an
> API that "should" exist) — the remediation is **always to implement the
> improvement so the description becomes true.**

It is **forbidden** to weaken, dilute, or rewrite documentation to match
inferior code. Concretely: a comment referencing a function `X` that doesn't
exist → *implement `X`*; a stub returning `NotImplemented` where the design says
route to a verified entry point → *wire up the routing*; an invariant maintained
only by convention → *enforce it structurally*. The single legitimate exception
is when the documentation describes a *worse* state than the code (e.g. a stale
`STATUS` marker) — there, updating the docs to match the better code is correct.

In-source `TODO`/`FIXME` are not how debt is tracked: fix it now if scope
permits, otherwise lift it into the debt register
([`planning/deferred_work_index.md`](planning/deferred_work_index.md) or
[`audits/`](audits/)). The `deferral_audit` gate enforces this.

### 11.8 Import discipline

Import by full path within the project (`import LegalKernel.Kernel`). Re-export
top-level definitions via the umbrella module `LegalKernel.lean`. Production
modules must never import a `*.Test.*` module (`mock_import_audit` enforces this).

## 12. Testing conventions

Tests use **two complementary patterns**, and meaningful changes should add both
where applicable:

1. **Value-level.** Assert `==` between an expected and an actual result, to
   catch definitional drift at runtime. Use the micro harness's `assertEq` /
   `assert` (`LegalKernel/Test/Framework.lean`):

   ```lean
   open LegalKernel.Test in
   def myTests : List TestCase :=
     [ { name := "transfer moves the right amount"
       , body := assertEq expected actual "transfer" } ]
   ```

2. **Term-level API stability.** Inside a test body, ascribe a `let _proof`
   binding whose type *is* the theorem signature, so elaboration fails if the
   signature changes:

   ```lean
   -- Elaboration fails if `transfer_conserves` changes shape:
   let _proof : ∀ …, … := @LegalKernel.Laws.transfer_conserves
   ```

Key facts about the harness:

- It is a **deliberately tiny, dependency-free** runner: each test is an
  `IO Unit` that throws `IO.userError` on failure; the umbrella prints a
  PASS/FAIL banner and exits non-zero on any failure. No LSpec, no Plausible —
  Phase 0's acceptance gate is "no external deps beyond Lean core".
- `lake test` runs the `@[test_driver]` in [`../Tests.lean`](../Tests.lean),
  which imports every suite. **Add new suites to `Tests.lean`** or they will not
  run.
- `LegalKernel/Test/MockCrypto.lean` supplies `mockVerify` / `mockSign` for
  happy-path coverage the production *opaque* `Verify` cannot exercise.
- Test growth is monotonic but **not** pinned by a global count gate — there is
  no magic number to bump.

> **Build identifier.** `knomosis info` reports `kernelVersion`
> (`LegalKernel.lean`), which mirrors the `lakefile.lean` `version` field and
> is bumped in lockstep on every PR. There is no separate milestone build tag
> and no value-pinning regression test — the former `kernelBuildTag` was
> removed as redundant once every PR bumps the version.

### Notable Lean suites

Selected; `LegalKernel/Test/` holds the full catalogue.

- `authority-signed-budget` — GP.3.2 admission-gate theorems +
  five-round security hardening regression tests.
- `axiom-footprint` — the presence marker for the build-time
  "No custom axioms (ABSOLUTE)" gate.  The gate itself is
  `#assert_canonical_axioms` in
  `LegalKernel/Test/AxiomFootprint.lean` and has already run by the
  time the suite executes; the case exists so a `lake test`
  transcript records that the check is present, since a silent gate
  and an absent one look identical in the log.
- `encoding-kernelstep` — the `CellTag` CBE codec, swept over every
  constructor off an arity-pinned list rather than a sample.  It
  exists because `CellTag.encode` emitted tags 0..14 while
  `CellTag.decode` handled 0..6, and nothing noticed: the module's
  only theorems were `*_encode_deterministic`
  (`t₁ = t₂ → encode t₁ = encode t₂`, true of every function), and
  no test called the decoder.  Carries the two negative controls
  that stop the sweep passing vacuously — an unknown tag must be
  refused, and no two constructors may share an encoding.
- `gen-distribution` — the mirror-differential generator
  (`LegalKernel/Test/Gen/`, remediation plan MX.1) checked against
  itself: a seed names one case stream, every drawn state is well
  formed, and a fixed 3,000-case stream reaches every live action kind
  both accepted and refused by `runtimeStep`, both kernel-precondition
  outcomes wherever a kind has one, frontiers mixing present and absent
  cells, duplicate-cell shapes for every kind that can make one, and
  epoch boundaries.  `gen-step-corpus` builds on it; when the generator
  changes, this suite says whether it still reaches what that needs.
- `gen-step-corpus` — the generated step-verifier corpus
  (`Test/Gen/StepCorpus.lean`): each case's honest bundle and seventeen
  mutations of it, with `verifierPostRootMulti`'s verdict on each.  The
  suite checks Lean's own verdicts; `verify_keccak_crossstack.sh` has
  the Solidity verifier answer 2,000 cases (50,000 nightly, from a new
  seed).  With `--full`, as the nightly run has it, it also fails if they
  miss a line or branch of the step verifier: run that after changing the
  verifier.
  `KNOMOSIS_STEP_CASES` and `KNOMOSIS_STEP_SEED` choose others.  The
  twenty committed probes of `step_vm.json` are the smoke test a bare
  `forge test` runs.
- `gen-claim-runs` — random runs of the claim chain
  (`Test/Gen/ClaimRuns.lean`): the suite checks that every transaction is
  taken and refused somewhere and that a watched run settles nothing
  false.  `verify_keccak_crossstack.sh` replays 500 runs (10,000 nightly,
  from a new seed) on `KnomosisClaimChain` and compares what can be seen
  of it after every transaction.  `KNOMOSIS_CLAIM_RUNS` and
  `KNOMOSIS_CLAIM_SEED` choose others.
- `gen-segments` — random disputed segments (`Test/Gen/Segments.lean`): the
  suite checks that they hold every kind of batch and action, and actions
  that run past the segment or are cut off by the end of their batch;
  `faultproof-refutation` checks Lean's verdicts on them.
  `verify_keccak_crossstack.sh` replays 1,000 (20,000 nightly, from a new
  seed) on `KnomosisRefuter`.  `KNOMOSIS_SEGMENTS` and
  `KNOMOSIS_SEGMENT_SEED` choose others.
- `gen-l1-runs` — random runs of the inbox, the claims and the refuter
  together (`Test/Gen/L1Runs.lean`), over the ledger's own states: the suite
  checks that every call is taken and refused somewhere and that a watched
  run settles nothing false.  `verify_keccak_crossstack.sh` replays 500
  (10,000 nightly, from a new seed) on the three contracts.
  `KNOMOSIS_L1_RUNS` and `KNOMOSIS_L1_SEED` choose others.
- `faultproof-hash-generic` — the hash-generic SMT layer: a second 32-byte
  hash builds a different tree, whose honest proof reaches its own root
  and whose verifier accepts its own bundle, so nothing in the layer
  silently reads the global hash.
- `faultproof-terminate` — the openings-only verifier
  (`verifierPostRootMulti`) against the sequencer's fold on nineteen
  probes, plus the forgeries it must refuse: a forged pre-value, a wire
  short by one sibling, a mask bit set past the last gap, a bundle
  whose cells are not the step's, the two bulk variants.  And the one
  case the multiproof ACCEPTS that its chained predecessor refused: a
  permuted bundle reaches the identical root.  The calldata claim is
  measured here rather than asserted — 13 312 → 3 596 bytes over the
  probe set.
- `faultproof-frontier` / `faultproof-multiproof` — the merged walk's
  own suites: the same-cell case first (a duplicate is not
  representable), the walk against the reference root, and the proof's
  exact shape.
- `crosscheck-smt-multi-proof` — the non-degenerate cross-stack pin for
  the MERGED walk (`smt_multi_proof.json`): probes covering merges at
  two depths, an absent cell written, a present cell swept to absent, a
  neighbour opened as a witness, one opening every live cell, and the
  forged proofs both sides must refuse.
- `faultproof-cell-writes` — the write-list machinery: a later write
  to the same cell wins (the self-transfer shape), a write moves the
  published root and restoring the value restores it, each chain link
  opens against its OWN state (with the stale pre-state path shown to
  differ), and the negative control — an INCOMPLETE write set does not
  reproduce the post-state, so `WriteSetComplete` is a hypothesis
  something actually exercises.
- `faultproof-write-sets` — `WriteSetComplete` per action and the
  honest sequencer's bundle: the fold lands on the published root for
  every variant shape including `withdraw`'s state-keyed pending cell
  and both bulk variants; a bulk write set covers every cell the
  advance moves and over-declares none; and a FORGED post-value does
  not reach the honest root.
- `faultproof-substep` — the bulk decomposition, and the pin that a
  bulk step's post-state is a function of the pre-state ROOT: a live
  zero-balance entry is not a recipient (it has no leaf, so crediting
  it would let two root-identical pre-states reach different
  post-roots), the PRECONDITION is root-determined for the same reason
  (`BulkBounded` counts the recipient list, so under the retired rule a
  state carrying 300 swept-to-zero actors sat over the cap while its
  twin sat under it — one advances, one no-ops), both bulk laws agree
  on a state holding one, and — the negative control — the retired rule
  is rebuilt in the test and shown to fork the post-root on the same
  fixture pair, so nothing above passes vacuously.  Carries the closed
  form of finding C-3, which this suite recorded as an open obligation
  until v0.13.0: the `2^128` pair that used to share a root while
  reaching different post-roots is now root-DISTINCT, and the residual
  collision — any fixed-width encoder aliases at its own modulus — is
  unreachable rather than merely wider, since `Laws.AmountBounded` is
  exactly `< Laws.maxAmount` and so excludes precisely the first
  colliding value.
- `faultproof-bounds-reachable` — the C-3 discharge: the amount ceiling
  is exhibited as a real constraint (a state AT it is representable and
  unbounded) before anything is proved about it, then the laws are shown
  refusing to reach one — a crossing credit is a NO-OP, not a truncated
  write.  Includes the self-transfer corner that a conjunct stated over
  the pre-state would wrongly refuse.
- `events-extract` — per-action event emission, including the bulk-law
  path, which had no coverage at all until `Events.affectedActors` was
  found to be a fourth spelling of the recipient rule.  Its three cases
  build the post-state by APPLYING the kernel rather than by hand, so
  the events are checked against what the law did rather than against a
  fixture that agrees by construction.
- `faultproof-state-cells-injective` — cell determination, the
  well-formedness side conditions checked on a real state, and the
  write algebra: a single write lands on the post-state's published
  root (both leaf branches), the ordered multi-write fold lands on the
  last state's root, and a stale opening replayed after an earlier
  write is rejected.
- `crosscheck-step-vm` — the step VM's cross-stack corpus: encoders,
  derived writes, write sets and whole steps with their proofs.
- `faultproof-smt` — the compressed tree: hash kinds, floating leaves,
  order independence.
- `encoding-injectivity` — EI.2–EI.8 injectivity ladder.
- `bridge-gas-pool-cover` — a run that sells budget and pays posters, after
  which the gas pool still covers every budget.
- `crosscheck-swap-records` — the cells of the swap pool, rounds and orders
  along a run, as the indexer has to hold them.
- `swaps-rounds`, `runtime-swap-reachable` — swap rounds, alone and through
  the runtime.
- `crosscheck-deal-records` — the cells of jury pools, places, deals and
  ballots along a run, as the indexer has to hold them.
- `deals-laws`, `runtime-deal-reachable` — deals and juries, alone and
  through the runtime.
- `runtime-exit` — what the bridge pays once the chain is closed.
- `faultproof-state-root` — the published root moves with every
  sub-state, and the bridge mirror fields round-trip.
- `bridge-chain-accounting` — CA §7.6.4 / §7.6.5 chain conservation,
  solvency, and the unconditional escrow identity (closes m-16).

## 13. Worked walkthroughs (adding code)

These are the common change shapes. Each ends in the same place: green local
gates, a focused commit, and a PR (pushing further commits updates the open PR
rather than creating a new one).

### 13.1 Adding or changing a kernel law

A "law" is a `Transition` value with a precondition, a decidability witness, and
an executable effect, accompanied by the theorems that make it admissible. Use
[`LegalKernel/Laws/Transfer.lean`](../LegalKernel/Laws/Transfer.lean) as the
template — it is the canonical §4.11 worked example.

1. Create `LegalKernel/Laws/<YourLaw>.lean` with the license + module docstring
   header, then `import LegalKernel.Kernel` (and `LegalKernel.Conservation` if
   the law must conserve supply).
2. Define the `Transition`: `pre`, `decPre := fun _ => inferInstance` (when the
   precondition is decidable arithmetic), and `apply_impl`.
3. Prove the law's invariants (e.g. conservation) and provide the typeclass
   instances downstream code consumes (`IsConservative`, `LocalTo`,
   `FreezePreserving`, …).
4. Add the law to the `LegalKernel.lean` umbrella re-export.
5. Add a test suite under `LegalKernel/Test/Laws/<YourLaw>.lean` (value-level +
   term-level), and **import it in `Tests.lean`**.
6. Local gates: `lake build LegalKernel.Laws.<YourLaw>` → `lake build` →
   `lake test` → `count_sorries` → `naming_audit` → `deferral_audit` →
   `regenerate_codemaps.py`.

> Changing the `transfer` law specifically touches a `count_sorries`-gated file;
> treat it with kernel-level care.

### 13.2 Adding a Lex action (codegen path)

The Lex action-index registry is **append-only and frozen**; new actions extend
it through a disciplined codegen flow (Workstream LX). The registry is
`Lex/IndexRegistry.txt`; codegen inputs are JSON sidecars under `Lex/Inputs/`.

1. Append the new action to the registry and add its codegen-input JSON under
   `Lex/Inputs/` (strictly increasing `action_index`; respect reserved ranges).
2. Run the generator to regenerate the cross-module artefacts (it edits inside
   `-- BEGIN LEX-GENERATED` / `-- END LEX-GENERATED` fences in
   `Authority/Action.lean`, `Encoding/Action.lean`, `Events/Extract.lean`,
   `Authority/SignedAction.lean`):

   ```bash
   lake exe lex_codegen           # regenerate the fenced artefacts
   lake exe lex_codegen --check   # verify committed == generated
   lake exe lex_lint              # registry + sidecar discipline
   ```

3. `lakefile.lean` registers the registry and `Lex/Inputs/` as build inputs, so
   `lake build` re-fires when either changes — rebuild and run `lake test`.
4. If the action has L1/host mirrors, propagate to the Solidity step-VM handler
   and the Rust encoders/indexer **in the same PR** (cross-stack lockstep), and
   widen the cross-stack corpus.

Never hand-edit inside the generated fences — `lex_codegen --check` will reject
it. The Lex pretty-printer (`lake exe lex_format <file>`) and semantic-diff
(`lake exe lex_diff <before> <after>`) help review registry-touching PRs.

### 13.3 Adding a Rust crate (uncommon)

The documented architecture is complete, so new crates are rare. If one is truly
needed:

1. Create `runtime/<crate-name>/` and add it to `[workspace] members` in
   `runtime/Cargo.toml`.
2. Inherit shared metadata (`version.workspace = true`, etc.) and add
   `[lints.clippy]` / `[lints.rust]` blocks matching the existing crates'
   discipline (`unsafe_code = "forbid"`, pedantic clippy).
3. Run all four gates (fmt, build, test, clippy) before pushing.
4. Bump `Cargo.lock` (committed) and the codemaps.

### 13.4 Adding a Solidity contract

1. Add `solidity/src/contracts/<Name>.sol`, keeping the immutability discipline
   (no proxy / `initialize` / admin role / `pause()`).
2. Add a `test_no_admin_surface` assertion and a per-contract `*.t.sol` suite;
   add cross-stack `CrossCheck/*.t.sol` if it mirrors Lean behaviour.
3. If it introduces a constitutional constant, extend `make audit-caps` and add
   a runtime `test_*_pinned` (a §13.6 change → two reviewers).
4. If it changes gas, run `make snapshot-gas` and commit the new baseline +
   runbook table.
5. `forge build` → `forge test` → `make test-cross-stack` → `make audit-caps` →
   `make snapshot-gas-check`.

## 14. Versioning & version bumps

Knomosis uses **semver**, and **every PR bumps the patch component by default**
(unless the change is doc-only within an in-progress workstream that will bump on
its own PR — standalone doc-only PRs still bump). Use minor for new
backwards-compatible functionality; major for breaking changes.

The Lean and Rust versions move **in lockstep to the same value in every PR**:

| Surface | Bump location |
|---------|---------------|
| Lean kernel | [`../lakefile.lean`](../lakefile.lean) — `package knomosis where version := v!"X.Y.Z"` |
| Rust workspace | `runtime/Cargo.toml` — `[workspace.package] version = "X.Y.Z"` (members inherit) |
| Solidity | `solidity/foundry.toml` `version` field *if present* (currently none) |
| README banner | [`../README.md`](../README.md) — the version badge + the "at a glance" table |

After a Rust bump, `Cargo.lock` regenerates automatically and **must be
committed**. Current version: `v0.14.2` (Lean + Rust).

## 15. Git & branch workflow

- **Branch off the default branch** for any change; never commit straight to
  `main`. Use a descriptive branch name.
- **One commit per completed work unit.** Every commit must pass `lake build`
  **and** `lake test`. Commit messages may reference a workstream/WU number —
  process markers are allowed in commit messages (just not in identifiers).
- **Push** with upstream tracking, retrying only on transient network errors:

  ```bash
  git push -u origin <branch-name>
  # On network failure only, retry up to 4× with exponential backoff: 2s, 4s, 8s, 16s.
  ```

- For fetch/pull, prefer specific branches (`git fetch origin <branch>`,
  `git pull origin <branch>`), with the same backoff on transient failures.
- **Do not open a pull request unless it is explicitly requested.**

> **Pre-commit checklist (Lean change):** `lake build LegalKernel.<Module>` →
> `lake build` (no warnings) → `lake test` → `count_sorries` + `tcb_audit` +
> `naming_audit` + `deferral_audit` + `api_stability_audit` +
> `mock_import_audit` (+ `lex_lint` / `lex_codegen --check` for Lex) →
> `regenerate_codemaps.py` → stage → name-discipline grep → commit.

## 16. Pull requests & code review

- **Reviewers.** TCB-core changes need **two** reviewers (§13.6); everything else
  needs one. `CODEOWNERS` routes the requests automatically. Full merge-blocking
  is a branch-protection rule (repo-admin territory); the two-reviewer rule is
  also enforced as a process rule by maintainers.
- **PR authoring policy (absolute).** Never put an agent-harness session
  permalink (the `session_…` URLs some agent harnesses emit, or any equivalent)
  in a PR summary, description, body, or review comment — they are opaque to
  readers, rot when sessions expire, and leak provenance. Scrub the body before
  creating/updating a PR. Use Genesis-Plan section numbers, headline theorem
  names + file paths, and workstream-plan documents under `docs/` as references
  instead. (This restriction is scoped to PR-facing text; it does not apply to
  local commit messages.)
- **What a green PR looks like.** All applicable CI workflows pass (§17); the
  version is bumped; codemaps are regenerated; docs that the change affects are
  updated in the same PR (§21).
- **Be frugal with external comments.** Comment on a PR only when a reply is
  genuinely necessary.

## 17. Continuous integration reference

Ten workflows live in [`../.github/workflows/`](../.github/workflows/). The
single-stack workflows are **path-filtered**, so a PR triggers only the stacks it
touches (the Lean `ci.yml` always runs); the two link-proof lanes and the
keccak cross-stack lane also run on a daily schedule, the fuzz and cargo-deny
lanes weekly, and all five on `workflow_dispatch`.  A disabled workflow is
silent, so `ci.yml`'s `workflows-active` job fails any PR while one is not
`active`.

Jobs that need Lean start with `.github/actions/setup-lean`, which restores
the modules `ci.yml` compiled on `main`, so a pull request compiles only what it
changed.  The release gate restores nothing.

| Workflow | Triggers on | Gates |
|----------|-------------|-------|
| `ci.yml` | every PR (always) | `workflows-active` job (every workflow `active` per the API) · `lake build` (full project) · strict-warnings gate · `lake test` · F-1/F-2 fail-closed assertion · `count_sorries` · `tcb_audit` · `stub_audit` · `lex_lint` · `lex_codegen --check` · `lex_codegen --canonical --check` · `api_stability_audit` · `naming_audit` · `deferral_audit` · codemap-sync · `mock_import_audit` |
| `ci-rust.yml` | `runtime/**` (+ shared fixtures, Lean sources) | `cargo fmt --check` · `cargo build --workspace --all-targets --locked` · `lake build knomosis` · `cargo test --workspace --locked` with `KNOMOSIS_REQUIRE_BINARY=1`, so the `real_knomosis_*` tests fail rather than skip · fee-split fixture drift · `cargo clippy -- -D warnings` |
| `ci-fuzz.yml` | `runtime/**` + weekly schedule | Nightly-toolchain libFuzzer lane: fuzz-lockfile freshness · `cargo +nightly fuzz build` (all targets, the API-drift guard) · per-target smoke runs. |
| `ci-cargo-deny.yml` | `runtime/**` manifests / lockfiles / `deny.toml`, weekly | `cargo deny check` on **both** the stable workspace and the `fuzz/` workspace (licences, advisories, bans, sources). |
| `codeql.yml` | every push / PR to `main`, weekly | CodeQL over the Rust, C, Python and workflow code that ships.  Test code is left out: `#[cfg(test)]` modules by an extractor option, `runtime/*/tests/` by `paths-ignore`. |
| `ci-solidity.yml` | `solidity/**` (+ gas runbook) | **caps-audit job:** `make audit-caps` + self-test + gas-gate self-tests + runbook sync (toolchain-free, fast). **forge job:** vendor deps · `forge build` · Solidity strict-warnings gate · `forge test` (CI profile, fuzz 1000) · method-selector cross-stack pin · `make snapshot-gas-check` |
| `ci-gateway.yml` | `docs/api/**` + gateway crate | Redocly lint of the gateway OpenAPI contract (`docs/api/gateway.openapi.yaml`) — the BFF-facing protocol gate. (The gateway's Rust gates ride `ci-rust.yml`.) |
| `ci-keccak-crossstack.yml` | `**.lean`, the adaptor, `solidity/{src,test}/**`, daily | Links the real keccak adaptor, regenerates the Lean↔EVM corpora, which must equal the committed ones, and runs the contracts on generated corpora (all three toolchains); daily also every Lean suite under keccak and the step verifier's coverage. |
| `ci-verify-secp256k1.yml` | verifier surface, protocol files, daily | Proves linking the real secp256k1 adaptor flips `verify-check` to exit 0 with the production identifier + functional self-test. Then the whole system on deployed contracts (`e2e.sh`). |
| `ci-hash-keccak256-link.yml` | hash-adaptor surface, daily | Proves linking the real keccak256 hash adaptor flips `hash-check` to exit 0, and records/verifies the staticlib SHA-256 pin. |
| `ci-release-gate.yml` | version tags (`v*`) + dispatch | F-1/F-2 release gate: builds ONE `knomosis` with BOTH production adaptors linked and requires `hash-check` AND `verify-check` to pass on that single binary. |

Operational notes:

- All third-party actions are **pinned to a full-length commit SHA** (GitHub
  supply-chain guidance); the adjacent comment records the human-readable tag.
  Bump the SHA and the comment together.
- Concurrency is set so a force-push cancels the superseded run.
- Workflow tokens are read-only except `ci-rust.yml`'s narrow `actions: write`
  (build-artifact cache only — never repo contents).
- The strict-warnings gate re-runs `lake build` and fails on any `warning:`
  line; since every target is `@[default_target]`, no module's warnings can hide.

## 18. Trust assumptions & security posture

Knomosis's guarantees rest on a small, explicit set of non-Lean assumptions —
each isolated behind an `opaque` declaration (**not** an axiom), so
`#print axioms` on any kernel theorem stays at
`propext, Classical.choice, Quot.sound`. The two headline assumptions:

1. **`Authority.Crypto.Verify`** — the deployment-supplied signature scheme is
   EUF-CMA secure. `@[extern "knomosis_verify_ecdsa"]` routes the compiled call
   to the secp256k1 adaptor (fail-closed reject-all fallback for tests); the
   logical value stays opaque, preserving the assumption.
2. **`Runtime.Hash.hashBytes`** — the production hash function (BLAKE3 via
   `@[extern]`; FNV-1a-64 fallback for tests) is collision-resistant.

`#print axioms` confirms each `opaque` is a definitional black box, not an
axiom. Kernel theorems and replay
guarantees are *conditional* on these assumptions — and on nothing else.

**Reporting a kernel-soundness bug.** A logic bug in the kernel (e.g. a
counterexample to `impl_noop_if_not_pre`, or a state advance bypassing the `if`
in `step_impl`) is the highest-severity class. Open an issue with the
`kernel-soundness` label; such reports **gate any in-flight PR**, and the
two-reviewer rule applies to the fix. Non-kernel issues (laws, tooling, docs)
follow the standard tracker workflow.

## 19. Troubleshooting & FAQ

| Symptom | Likely cause & fix |
|---------|--------------------|
| `lake: command not found`, or `forge` is the wrong version | The toolchain isn't activated in this shell (or a stray `foundryup` is shadowing the pin). `setup.sh` persists an activation block to `~/.bashrc`; run `source ~/.bashrc` or open a new shell. If it was never installed, run `./scripts/setup.sh`. |
| `setup.sh` aborts with a SHA-256 mismatch on the toolchain | Possible tampering or a partial download. `rm -rf ~/.elan/toolchains/<toolchain-dir>` and re-run `./scripts/setup.sh` to reinstall from a verified archive. |
| `lake build` link errors about `crti.o` / `crt1.o` | The Lean archive shipped without CRT startup stubs. `setup.sh` tries to repair this; otherwise install your system `libc-dev`. |
| CI fails the strict-warnings gate but the build "succeeded" locally | A Lean `warning:` (often a missing docstring on a public surface, or an unused variable). Re-run `lake build` and read the warnings — they are merge-blocking. |
| `count_sorries` fails | A `sorry` reached `Kernel.lean`, `RBMapLemmas.lean`, or `Laws/Transfer.lean`. Finish the proof — there is no allowlist. |
| `tcb_audit` fails | A new import in a TCB-core file. Either remove it or pursue a §13.6 TCB expansion (two reviewers + `tcb_allowlist.txt` + `std_dependencies.md`). |
| `naming_audit` fails | A provenance/process token in an identifier or filename. Rename to describe *content*. Pre-check with the staged-diff grep in §11.3. |
| `deferral_audit` fails | A `TODO:`/`DEFERRED`/`PARTIAL`-class marker. Implement it, or lift it into the debt register and rewrite the comment without deferral language. |
| `lex_codegen --check` fails | You hand-edited a generated fence or forgot to regenerate. Run `lake exe lex_codegen` and commit. |
| codemap gate fails | Run `python3 scripts/regenerate_codemaps.py` and commit the result. |
| `forge build` can't find the pinned solc | `foundry.toml` pins `/usr/local/bin/solc`. Re-run `./scripts/setup.sh` — it installs solc (under `~/.local/bin/solc` on a non-root host) and sets `FOUNDRY_SOLC` to it — then `source ~/.bashrc`. |
| `anvil` fails: `version 'GLIBC_2.35' not found` | The host glibc is < 2.35 (e.g. RHEL 9 / glibc 2.34); modern Foundry's `anvil` needs ≥ 2.35. `forge` / `cast` / `solc` still work — use `make deploy-sepolia-dryrun` / `forge script` (in-memory) instead of `make devnet` / `deploy-local`, or run anvil on a glibc ≥ 2.35 host / container. |
| `cargo` builds a different toolchain | Run from inside `runtime/` so `rust-toolchain.toml` (1.101) applies; use `--locked`. |
| `hash-check` / `verify-check` exit 1 | **Expected** on the default build — they fail closed on the fallback primitives. They flip to 0 only with the production adaptors linked (§10.2/§10.3). |
| Cross-stack keccak assertions are "skipped" | Expected under the FNV fallback; run `./scripts/verify_keccak_crossstack.sh` to execute them against real keccak. |

## 20. Directory reference

```text
knomosis/
├── lakefile.lean            Lake config — source of truth for all targets
├── lean-toolchain           pinned Lean version
├── tcb_allowlist.txt        TCB import allowlist (tcb_audit)
├── Main.lean / Replay.lean  the knomosis CLI / knomosis-replay binary
├── Tests.lean               @[test_driver] — imports every test suite
├── LegalKernel.lean         umbrella re-export + kernelVersion
├── Lex.lean / Deployments.lean   umbrella modules
├── LegalKernel/             kernel (TCB) + laws + authority + encoding +
│                            events + runtime + disputes + bridge + faultproof +
│                            localpolicy + Test/
├── Lex/                     the Lex language (DSL, Tools, Bin, Inputs, Examples, Test)
├── Deployments/Examples/    worked example deployments
├── Tools/                   audit-binary libraries + Tools.Common
├── solidity/                Foundry L1 mirror (contracts, libs, interfaces, tests)
├── runtime/                 Rust host-runtime Cargo workspace (15 crates
│                            + the separate nightly-only fuzz/ workspace)
├── scripts/                 setup.sh, codemap regen, cross-stack scripts, econ sim
├── codemaps/                generated per-language navigation maps (CI gate)
├── .github/workflows/       ten CI workflows
├── .github/CODEOWNERS       review routing (TCB two-reviewer surface)
├── .claude/                 SessionStart hook + settings (web/remote provisioning)
└── docs/                    GENESIS_PLAN.md, abi.md, planning/, audits/, runbooks,
                             and this DEVELOPMENT.md
```

Per-file purpose lives in each file's `/-! … -/` module docstring; the module
dependency graph and the headline-theorem catalogue are in `CLAUDE.md`.

## 21. Keeping documentation in sync (required in the same PR)

When a change affects behaviour, theorems, or formalisation status, update — in
the **same PR**:

1. [`GENESIS_PLAN.md`](GENESIS_PLAN.md) — if the architecture, formal model,
   threat model, or roadmap changes.
2. [`../README.md`](../README.md) — if project status, build commands, or
   quickstart change.
3. [`../CLAUDE.md`](../CLAUDE.md) **and** [`../AGENTS.md`](../AGENTS.md) — if
   conventions, build commands, or the current-status summary change. **Keep
   these two byte-identical** (they are twins; CI/readers rely on it).

Ownership boundaries: the Genesis Plan owns the design; `CLAUDE.md` owns
engineering conventions; `README.md` owns the introduction; this file owns the
practical workflow. Do **not** extend per-audit or per-WU completion narratives
in `CLAUDE.md` or here — those belong in commit messages, PR descriptions, and
the planning/audit docs. These documents describe the *current state*, not the
path that produced it.

## 22. Further reading

- Design blueprint: [`GENESIS_PLAN.md`](GENESIS_PLAN.md) (≈4 200 lines — read in
  chunks via its table of contents).
- On-disk frame formats + CLI ABI: [`abi.md`](abi.md).
- Std-core dependency audit: [`std_dependencies.md`](std_dependencies.md).
- Decidability discipline: [`decidability_discipline.md`](decidability_discipline.md).
- Active plan: [`planning/remediation_plan.md`](planning/remediation_plan.md)
  (post-audit remediation through the Sepolia testnet; the single planning index).
- Earlier workstream plans: [`dev_history/`](dev_history/) (Ethereum integration,
  fault-proof migration, unified gas pool, Lex, Rust host runtime, encoder
  injectivity, …), kept as the historical record.
- Audit reports & open questions: [`audits/`](audits/),
  [`planning/open_questions.md`](planning/open_questions.md),
  [`planning/deferred_work_index.md`](planning/deferred_work_index.md).
- Operator runbooks: [`fault_proof_runbook.md`](fault_proof_runbook.md),
  [`gas_pool_runbook.md`](gas_pool_runbook.md),
  [`gateway_runbook.md`](gateway_runbook.md),
  [`sepolia_deployment_runbook.md`](sepolia_deployment_runbook.md).
- Deployment readiness: [`testnet_readiness.md`](testnet_readiness.md),
  [`launch_execution_checklist.md`](launch_execution_checklist.md),
  [`deployment_parameters.md`](deployment_parameters.md).
- Stack guides: [`../runtime/README.md`](../runtime/README.md),
  [`../solidity/README.md`](../solidity/README.md).

---

*This guide owns the practical developer workflow. Where it and `CLAUDE.md`
disagree on a convention, `CLAUDE.md` is authoritative; where `CLAUDE.md` and the
Genesis Plan disagree, the Genesis Plan wins.*
