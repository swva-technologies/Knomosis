<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# CLAUDE.md — Knomosis project guidance

This file owns engineering conventions and the day-to-day developer /
agent workflow.  The design specification is `docs/GENESIS_PLAN.md`
(it wins where the two disagree); the top-level introduction is
`README.md`; the developer handbook is `docs/DEVELOPMENT.md`; the
active plan is `docs/planning/remediation_plan.md`.  `AGENTS.md` is a
byte-identical twin of this file, and CI keeps it so and keeps this
file under 500 lines.  Workstream narratives that used to live here
are in `docs/dev_history/claude_md_reference.md` and git history.

## What this project is

Knomosis is a **proof-carrying state transition system** built in
Lean 4: a small, parametric, law-free kernel where "legality" is a
Lean type, every state change carries a machine-checkable proof of
admissibility, and global properties (determinism, refinement,
no-silent-illegality, invariant preservation) are inductive theorems
rather than trust in operators.  The kernel is the discipline; the
contribution is the proved chain from a published state root to a
dispute's verdict.  Around it: an Ethereum L2 (Solidity
bridge, an inbox for actions, bonded claims about state roots and a
refuter that deletes a false one in one transaction), and a Rust host runtime
(host with its event stream, L1 follower, indexer, gateway).

The active work is `docs/planning/remediation_plan.md`: post-audit
remediation through a Sepolia testnet (M4) to a production-ready,
secure L2 (M5), with publication only after M5.  Phase 7,
parameterised laws and G2.1c are frozen until M4.  What a user trusts
today is stated in `docs/TRUST_MODEL.md`; every open audit finding and
claim debt is in `docs/audits/register.yaml`.

## Build and run

```bash
# Setup: SHA-256-verified, idempotent (--build also builds everything).
./scripts/setup.sh [--build] [--quiet]
source ~/.elan/env

# Lean.
lake build                          # default target (LegalKernel lib)
lake build LegalKernel.<Module>     # one module (fastest feedback)
lake test                           # full test suite (@[test_driver] in Tests.lean)

# Lean gates (all run in CI; each tool's module docstring says what it checks).
lake exe count_sorries              # no sorry in proof position, every file
lake exe tcb_audit                  # TCB import allowlist
lake exe stub_audit                 # placeholder-body stubs
lake exe naming_audit               # content-name discipline
lake exe deferral_audit             # no-deferrals policy
lake exe mock_import_audit          # no test import in production
lake exe api_stability_audit        # every API pin carries a full type ascription
lake exe decl_registry --list       # every theorem with module + @[headline]/@[api] tags (QG.0)
lake exe axiom_sweep                # axiom footprint of EVERY non-test theorem; no axiom
                                    #   declared in any module, tests included (QG.1)
lake exe vacuity_gate               # every @[headline] has a non-vacuity witness (QG.2)
lake exe consumer_report --check    # no new unconsumed theorem (shrink-only ratchet)
lake exe headline_table --check     # the headline tables below match the tags (TR.4)
lake exe statement_check            # headline statements match docs/planning/statements/ (QG.10)
python3 scripts/regenerate_codemaps.py   # codemaps/ (CI fails on drift)
python3 scripts/check_audit_register.py  # audit register + the generated AR roadmap row
                                         # (--write-roadmap regenerates the row)
python3 scripts/check_updates.py         # pinned versions that are behind (weekly: updates.yml)
# Runtime smoke test.
.lake/build/bin/knomosis info
.lake/build/bin/knomosis hash-check   # deploy gate: exit 1 on the FNV fallback hash
.lake/build/bin/knomosis verify-check # deploy gate: exit 1 unless secp256k1 is linked
                                      #   and passes its functional self-test
.lake/build/bin/knomosis policy-table # the deployment's policy table and hash
                                      #   (the deploy manifest's KNOMOSIS_POLICY_TABLE)
.lake/build/bin/knomosis genesis-root # the root before the first action
                                      #   (KNOMOSIS_GENESIS_STATE_COMMIT)
.lake/build/bin/knomosis bootstrap /tmp/test.log
.lake/build/bin/knomosis-replay /tmp/test.log

# Solidity (solidity/README.md).
cd solidity && ./scripts/vendor-deps.sh   # one-time
cd solidity && forge build && forge test
cd solidity && make test-cross-stack      # F.1.x equivalence suite
cd solidity && make corpus-check          # regenerate every Lean-emitted corpus under keccak; fail on drift
cd solidity && make audit-caps            # fee-split cap gate (+ audit-caps-selftest)
cd solidity && make check-no-roles        # no contract compares its caller with an address, outside a short list
cd solidity && make snapshot-gas-check    # gas-benchmark gate (snapshot-gas regenerates)
cd solidity && make devnet                # live anvil deploy + verify
cd solidity && make e2e                   # the whole system on a local L1 (~10 min)
cd solidity && make deploy-sepolia-dryrun # in-memory full-suite deploy + manifest
cd solidity && make deploy-sepolia        # REAL broadcast: see docs/sepolia_deployment_runbook.md
./scripts/knomosis_l2_sepolia_stack.sh    # L2 daemon stack + gateway for the Licio BFF

# Cross-stack and production-crypto gates.
./scripts/verify_keccak_crossstack.sh     # Lean <-> EVM byte equivalence under keccak
./scripts/verify_secp256k1_link.sh [--check]  # verifier link proof + SHA-256 pin
./scripts/verify_keccak_link.sh [--check]     # hash-adaptor link proof + SHA-256 pin
./scripts/verify_release_crypto.sh        # both adaptors in one binary (release gate)
python3 scripts/economic_simulation.py    # incentive envelope (IC-6, IC-7)
./verification/check.sh                   # proofs about the L1 contracts' bytes (verification/README.md)

# Rust (runtime/README.md; toolchain pinned in runtime/rust-toolchain.toml).
cd runtime && cargo build --workspace --all-targets
cd runtime && cargo test --workspace
cd runtime && cargo clippy --workspace --all-targets -- -D warnings
cd runtime && cargo fmt --all -- --check
cd runtime && cargo +nightly fuzz build   # separate workspace (runtime/fuzz/), ci-fuzz.yml
cd runtime && cargo run -p knomosis-gateway -- --help   # contract: docs/api/gateway.openapi.yaml
```

`lakefile.lean` is the source of truth for every build target,
executable and `lean_lib`; `runtime/Cargo.toml` and
`solidity/foundry.toml` for the other stacks.

**Toolchain.**  Lean 4 v4.37.1 (pinned in `lean-toolchain`).  Bumping
it requires recomputing the four `LEAN_TOOLCHAIN_SHA256_*` constants in
`scripts/setup.sh` in the same PR.  Rust stable 1.101; no `tokio`;
`unsafe_code = "forbid"` by default; `clippy::pedantic`.

## Module build verification (mandatory)

Before committing any `.lean` file, build the specific module
(`lake build LegalKernel.<Path>`), then run
`lake test` and the gates above.  What the less obvious gates guard:

* **Axiom footprint** (`LegalKernel/Test/AxiomFootprint.lean`) is a
  build-time command: every `@[headline]` / `@[headline_owed]` theorem
  is checked by `#assert_headline_axioms`, so a custom axiom or a
  `sorry` (which introduces `sorryAx`) is a BUILD error.  `axiom_sweep`
  extends the same check to every non-test theorem.
* **Vacuity**: a headline whose hypotheses cannot hold proves nothing.
  Every `@[headline]` has a `@[witness_for]` exhibiting them; a
  headline whose witness needs later machinery is
  `@[headline_owed tier "property" "UNIT"]` and is register debt owned
  by that unit.
* **API pins**: every test pin is `let _ : T := @thm` with the full
  type, so a signature change fails elaboration.
* **Consumers**: `consumer_report --check` fails on any new theorem
  that is neither tagged nor used outside its module.

## Source layout

```
knomosis/
├── lakefile.lean, lean-toolchain, tcb_allowlist.txt
├── Main.lean / Replay.lean / Tests.lean   -- CLI, replay binary, test driver
├── LegalKernel.lean                       -- umbrella module
├── LegalKernel/
│   ├── Kernel.lean, RBMapLemmas.lean      -- the TCB (Std core only)
│   ├── Conservation.lean, Laws/           -- economic invariants; one law per file
│   ├── Authority/, Encoding/, Events/, Runtime/,
│   │   LocalPolicy/, Bridge/, FaultProof/ -- see each module's /-! -/ docstring
│   ├── Meta/                              -- @[headline]/@[api]/@[witness_for] attributes,
│   │                                         headline tagging and witnesses
│   └── Test/                              -- one suite per module
├── Tools/, tools/                         -- audit binaries; ratchet baseline / allowlists
├── codemaps/                              -- generated navigation maps (CI gate)
├── solidity/                              -- L1 contracts (solidity/README.md)
├── verification/                          -- proofs about the contracts' bytes; a package and toolchain of its own
├── runtime/                               -- Rust host runtime (runtime/README.md)
├── scripts/                               -- setup, codemaps, register gate, cross-stack scripts
├── .github/workflows/                     -- ci.yml plus per-stack lanes
└── docs/                                  -- GENESIS_PLAN.md, DEVELOPMENT.md, TRUST_MODEL.md,
                                              abi.md, api/, audits/, planning/, runbooks
```

Per-file purpose lives in each file's `/-! ... -/` module docstring;
`docs/DEVELOPMENT.md` §20 has the directory reference.  The kernel has
**zero** external Lean-package dependencies: the TCB is the Lean core
distribution plus `Kernel.lean` and `RBMapLemmas.lean`, and
`Tools.Common.tcbInternalImports` lists the only project modules they
may import.  Everything else is non-TCB.  Layering:
`RBMapLemmas` → `Kernel` → `Conservation` → `Laws.*`; inside
`Authority`, Crypto → Action → Identity → Nonce → LocalPolicy →
TypedAction → SignedAction; `Encoding` builds CBOR/Encodable, then Action →
SignedAction → State, with `*Injective` siblings.

**Trust assumptions** surface as ordinary declarations, never axioms,
so `#print axioms` stays within `propext`, `Classical.choice`,
`Quot.sound`:

1. `Authority.Crypto.Verify` is `opaque` (EUF-CMA assumed);
   `@[extern "knomosis_verify_ecdsa"]` routes the compiled call to the
   secp256k1 adaptor, with a fail-closed reject-all fallback.
2. `Runtime.Hash.hashBytes` is built on the `opaque` digest
   `Runtime.hashDigest` (`hashBytes_size`: always 32 bytes, from the
   `Digest` type; `@[extern "knomosis_hash_bytes"]` routes the compiled
   call to keccak-256 or the FNV fallback); collision resistance is the explicit hypothesis
   `Bridge.CollisionFreeOn S hashBytes` on the finite set the theorem
   hashes.  Global injectivity would be refutable and so vacuous;
   `Meta/HashWitnesses.lean` shows that `CollisionFreeOn` can be met.

## Working with large files and agents

* `docs/GENESIS_PLAN.md` is about 7,800 lines: read it in chunks
  (`offset`/`limit`) using its table of contents.  Read the region
  around an edit target first so `old_string` matches exactly.
* Prefer Edit to Write for existing files, one logical change per Edit;
  create a large new file with a short Write followed by appends.
* Cap search output (`head_limit`, `files_with_matches` first, scoped
  paths; pipe long command output through `head`/`tail` or a file).
* Background agents: never delegate a write to a file the foreground
  may touch; partition files strictly; prefer read-only delegation;
  check their results before acting on shared state.

## Implement-the-improvement rule

When an audit, review or any reading of the codebase finds the code
falling short of the documentation, docstring, comment, type signature
or design intent that describes it, and the description is the
*better* state (more complete behaviour, a more symmetric API, a
stronger invariant, a routed dispatch where the code is a stub, a
function that should exist and does not), the remedy is **always** to
implement the improvement.  Weakening, qualifying or rewriting the
description to match inferior code is **forbidden**.  Concretely:

- A reference to a missing function `X` → implement `X`.
- A docstring describing more than the implementation does → complete
  the implementation.
- A stub where the design routes to a verified entry point → wire it.
- Two call paths handling one condition asymmetrically → make them
  symmetric.
- An invariant held only by convention → enforce it structurally
  (record field, refinement type, smart constructor, opaque type).
- A computed-and-proven structure nothing consumes → wire it into the
  consumer so the proof carries through to runtime.
- A deferral buried in a source comment → fix it, or lift it into the
  debt register (`docs/audits/register.yaml`,
  `docs/planning/deferred_work_index.md`); never an in-source TODO.
- A capability claim over a non-functional path → make the path work.

The one exception is documentation describing a **worse** state than
the code (a stale "staged" marker, a deprecation the project reversed):
there the document is the inferior artefact and is corrected.  Audit
reports and plans follow the same rule; when the right implementation
is out of scope, the release waits and the gap is register debt with a
closure target, never a weaker claim.

## Key conventions

- **Two-reviewer rule (ABSOLUTE)** for `LegalKernel/Kernel.lean` and
  `LegalKernel/RBMapLemmas.lean` (Genesis Plan §13.6; `.github/CODEOWNERS`
  requests them).  Laws and tests need one reviewer.
- **No `sorry` (ABSOLUTE)** in proof position anywhere; `count_sorries`
  and the axiom gates enforce it.
- **No custom axioms (ABSOLUTE).**  Only `propext`, `Classical.choice`,
  `Quot.sound`.  An `axiom` is a Genesis Plan amendment.
- **Std core only in the TCB.**  Adding Mathlib or batteries is a TCB
  expansion (§13.6); any kernel import change updates both
  `tcb_allowlist.txt` and `docs/std_dependencies.md` in the same PR.
- **Strict linters.**  `autoImplicit := false`,
  `linter.missingDocs := true`, `linter.unusedVariables := true`; CI
  fails on any Lean `warning:` line, and every target is a default
  target so no module's warnings can hide.
- **Decidability (§13.6).**  `Transition.decPre` should be
  `fun _ => inferInstance` whenever the precondition is arithmetic
  comparisons, `Nat` operations and finite conjunctions.
- **Names describe content, never provenance.**  Theorems
  `snake_case`, types `CamelCase`, hypotheses `h`-prefixed, states
  `s`/`s'`, transitions `t`.  Forbidden in identifiers: `wu`, `phase`,
  `audit`, `finding`, `f02`, `claude_`, `session_`, `old`, `new`, `v2`,
  `legacy`, `tmp`, `todo`, `fixme` (`naming_audit` enforces it):
  ```bash
  git diff --cached -U0 -- '*.lean' \
    | grep -E '^\+(def|theorem|structure|class|instance|abbrev|lemma|noncomputable)' \
    | grep -iE 'workstream|\bws[0-9]|\bwu[0-9]|\bphase[0-9_]|audit|\bf[0-9]{2}\b|\btmp\b|\btodo\b|\bfixme\b|claude_|session_|_v[2-5]\b'
  ```
- **Proof style.**  Tactic mode for non-trivial proofs; `calc` for
  equational chains; named `have`s; a strategy comment on each
  non-obvious theorem; no `decide` on large finite types.
- **Documentation.**  Every `.lean` file opens with a `/-! ... -/`
  docstring naming the Genesis Plan section it implements; every public
  declaration has a `/-- ... -/` docstring.
- **Imports** by full path (`import LegalKernel.Kernel`); re-export
  through the umbrella `LegalKernel.lean`.
- **Tests** use two patterns: value-level `==` assertions, and
  term-level API pins with a full type ascription.  `MockCrypto.lean`
  supplies `mockVerify` / `mockSign` for paths the opaque `Verify`
  cannot exercise.
- **Git.**  One commit per completed work unit; every commit passes
  `lake build` and `lake test`.
- **Version bump per PR (DEFAULT: patch).**  Lean and Rust move in
  lockstep: `lakefile.lean` `version`, `LegalKernel.lean`
  `kernelVersion`, `runtime/Cargo.toml` `[workspace.package] version`
  (commit the regenerated `Cargo.lock` and `runtime/fuzz/Cargo.lock`), `solidity/foundry.toml` if it
  has one, the gateway contract's `info.version` in
  `docs/api/gateway.openapi.yaml`, and the `README.md` badge and version row.
  Standalone doc-only PRs bump too; doc edits inside a workstream PR do not.

## Type-level design properties

The Genesis Plan promises a small set of type-level guarantees
(§1, §5).  Every guarantee is mechanised by a real Lean theorem
(no `sorry`, no custom axioms — only `propext`, `Classical.choice`,
`Quot.sound`).  The table is GENERATED from the `@[headline]` and
`@[headline_owed]` attributes (`LegalKernel/Meta/Attributes.lean`) by
`lake exe headline_table`; CI runs it with `--check`.  Every
`@[headline]` has a non-vacuity witness the vacuity gate checks
(`lake exe vacuity_gate`); to add a row, tag the theorem and give it a
`@[witness_for]`, never edit the table by hand.

<!-- headline-table:begin (generated by `lake exe headline_table`; do not edit) -->

| Tier | Property | Headline theorem | File |
|------|----------|------------------|------|
| TCB | Refinement | `impl_refines_spec` | `Kernel.lean` |
| TCB | No silent illegality | `impl_noop_if_not_pre` | `Kernel.lean` |
| TCB | Certified ≡ executable | `apply_certified_eq_step_impl` | `Kernel.lean` |
| TCB | Invariant preservation | `invariant_preservation` | `Kernel.lean` |
| TCB | Compositionality | `invariants_compose` | `Kernel.lean` |
| TCB | Reachability | `Reachable.refl`, `Reachable.trans` | `Kernel.lean` |
| TCB | Per-law-set invariant | `invariant_preservation_via_laws` | `Kernel.lean` |
| TCB | RBMap lemmas | `RBMap.find?_insert_self`, `RBMap.find?_insert_other`, `RBMap.sumValues_insert_absent`, `RBMap.sumValues_insert_present` | `RBMapLemmas.lean` |
| Phase 2 | Global supply preservation | `total_supply_global` | `Conservation.lean` |
| Phase 2 | Transfer conserves supply | `Laws.transfer_conserves` | `Laws/Transfer.lean` |
| Phase 4 | CBE round-trip | `Encoding.action_roundtrip`, `Encoding.signedAction_roundtrip` | `Encoding/Action.lean`, `Encoding/SignedAction.lean` |
| Phase 4 | CBE injectivity | `Encoding.action_encode_injective`, `Encoding.signedAction_encode_injective` | `Encoding/Action.lean`, `Encoding/SignedAction.lean` |
| E-A | One signed message names one action | `Authority.signingInputWith_injective` | `Authority/TypedAction.lean` |
| LP | Meta-action independence | `Authority.localPolicy_meta_action_independent` | `Authority/SignedAction.lean` |
| EI.2–7 | Encoder injectivity ladder | `Encoding.BalanceMap.encode_injective`, `Encoding.State.encode_injective`, `Encoding.NonceState.encode_injective`, `Encoding.Bridge.PendingWithdrawal.encode_injective`, `Encoding.Bridge.BridgeState.encode_injective` | `Encoding/StateInjective.lean`, `Encoding/BridgeInjective.lean` |
| C-3 | Credits stay under the head's modulus, inductively | `FaultProof.balancesBounded_apply_impl` | `FaultProof/BoundsReachable.lean` |
| C-3 | Trace-length bound on the 8-byte heads | `FaultProof.expectsNonce_le_of_reachableIn` | `FaultProof/BoundsReachable.lean` |
| C-3 | CanonicalBounds.base_amt is discharged, not assumed | `FaultProof.canonicalBounds_base_amt_of_reachable` | `FaultProof/BoundsReachable.lean` |
| B-3 | Production-faithful semantic core | `FaultProof.apply_bridge_admissible_with_budget_eq` | `FaultProof/ProductionApply.lean` |
| GP | The gas pool always covers the unspent budgets | `Bridge.pool_covers_unspent_budget` | `Bridge/GasPoolCover.lean` |
| KR.6 | No silent illegality over the extended state | `Runtime.ext_impl_noop_if_not_pre` | `Runtime/ExtTransition.lean` |
| KR.6 | Refinement over the extended state | `Runtime.ext_impl_refines_spec` | `Runtime/ExtTransition.lean` |
| KR.6 | Invariant preservation over the extended state | `Runtime.ext_invariant_preservation` | `Runtime/ExtTransition.lean` |
| KR.6 | Every runtime step is a guarded extended transition | `Runtime.runtimeStep_ext` | `Runtime/ExtTransition.lean` |
| DA | A queued action ignores nonces | `Runtime.queued_ignores_nonce` | `Runtime/QueuedAction.lean` |
| DA | A queued action needs no budget | `Runtime.queued_needs_no_budget` | `Runtime/QueuedAction.lean` |
| DA | A disabled key signs nothing | `Runtime.disabled_key_never_signs` | `Runtime/QueuedAction.lean` |
| AD | Only its owner changes a key | `Runtime.key_changes_only_by_owner` | `Runtime/KeyOwner.lean` |
| CA | Chain bridge conservation | `Bridge.chain_conserves` | `Bridge/RuntimeAccounting.lean` |
| CA | Chain bridge solvency | `Bridge.chain_solvent` | `Bridge/RuntimeAccounting.lean` |
| CA | §7.6.4 escrow identity | `Bridge.chain_accounting_equation` | `Bridge/RuntimeAccounting.lean` |
| DA | An inbox slot has one entry | `Bridge.Lane.batch_slots_disjoint` | `Bridge/InboxSchedule.lean` |
| DA | Nobody can keep an inbox entry out | `Bridge.Lane.forced_included` | `Bridge/InboxSchedule.lean` |
| B-3 | The root is order-independent | `FaultProof.smtRoot_perm` | `FaultProof/Smt.lean` |
| M | Adjacent divergences are distinct | `FaultProof.adjacent_divBelow_ne` | `FaultProof/Frontier.lean` |
| M | Path order is a strict total order | `FaultProof.pathLess_total`, `FaultProof.pathLess_trans` | `FaultProof/Frontier.lean` |
| M | An empty bundle is refused | `FaultProof.frontierShapeOk_nil_of_cons` | `FaultProof/Frontier.lean` |
| M | Cell keys always diverge | `FaultProof.keysSeparated_cellTags` | `FaultProof/Frontier.lean` |
| M | The frontier is strictly ascending | `FaultProof.pathSorted_frontierOf` | `FaultProof/Frontier.lean` |
| M | Its keys are distinct | `FaultProof.frontierOf_keys_nodup` | `FaultProof/Frontier.lean` |
| B-3 | SMT root injectivity | `FaultProof.smtRoot_perm_of_eq_under_collision_free` | `FaultProof/SmtInjective.lean` |
| M | The wire is blind to entries off the frontier | `FaultProof.multiSiblings_congr` | `FaultProof/SmtWalk.lean` |
| M | The wire is blind to the leaves | `FaultProof.multiSiblings_key_congr` | `FaultProof/SmtWalk.lean` |
| M | The wire round-trips | `FaultProof.expandMultiProof_buildMultiProof` | `FaultProof/SmtProof.lean` |
| M | An honest wire passes the shape check | `FaultProof.isWellFormedFor_buildMultiProof` | `FaultProof/SmtProof.lean` |
| M | An honest proof walks to the root | `FaultProof.SmtMultiProof.root_proveCells` | `FaultProof/SmtProof.lean` |
| M | A verified proof opens the tree's own cells | `FaultProof.SmtMultiProof.opens_of_root` | `FaultProof/SmtProof.lean` |
| M | One root opens a cell one way | `FaultProof.SmtMultiProof.opened_unique` | `FaultProof/SmtProof.lean` |
| M | One proof, both roots | `FaultProof.SmtMultiProof.root_of_agree` | `FaultProof/SmtProof.lean` |
| B-3 | Published root determines every cell | `FaultProof.commitExtendedStateWith_determines_cells` | `FaultProof/StateCellsInjective.lean` |
| B-3 | Root observes exactly the cells | `FaultProof.commitExtendedStateWith_eq_of_cells_agree` | `FaultProof/StateCellsInjective.lean` |
| M | One wire, two roots | `FaultProof.multiFold_eq_commit_pre`, `FaultProof.multiFold_eq_commit_post` | `FaultProof/MultiProof.lean` |
| B-3 | Writing one cell leaves the rest | `FaultProof.getCellValue_setCell_ne` | `FaultProof/CellStore.lean` |
| B-3 | setCell round-trips the reader | `FaultProof.getCellValue_setCell_getCellValue` | `FaultProof/CellWrites.lean` |
| B-3 | A step's write set is complete | `FaultProof.writeSetComplete_stepFunction` | `FaultProof/StepWriteSets.lean` |
| M | An alias cannot fork the plan | `FaultProof.plannedBalances_alias_consistent` | `FaultProof/Terminate.lean` |
| M | Verifier soundness | `FaultProof.verifierPostRootMulti_sound` | `FaultProof/Terminate.lean` |
| M | Refusal means a bad bundle | `FaultProof.verifierPostRootMulti_eq_none_iff` | `FaultProof/Terminate.lean` |
| M | Verifier completeness | `FaultProof.verifierPostRootMulti_complete` | `FaultProof/Terminate.lean` |
| AD | The verifier admits what the runtime admits | `FaultProof.verifierAdmissible_iff` | `FaultProof/VerifierAdmission.lean` |
| AD | The verifier decides what the runtime does with a slot | `FaultProof.osp_adjudicates_runtimeStep` | `FaultProof/SlotVerifier.lean` |
| AD | Every slot has a verdict | `FaultProof.slot_step_total` | `FaultProof/SlotVerifier.lean` |
| Phase 3 | No signed action is logged twice | `Runtime.nonce_never_reused` | `Runtime/ReplayProtection.lean` |
| E-C | No L1 deposit is credited twice | `Runtime.deposit_never_reapplied` | `Runtime/ReplayProtection.lean` |
| AD | Only a deposit made on L1 is credited | `Runtime.only_recorded_deposits_credited` | `Runtime/L1Deposits.lean` |
| AD | A deposit the bridge took is always credited | `Runtime.deposit_always_applies` | `Runtime/L1Deposits.lean` |
| DA | A queued action acts for its caller alone | `Bridge.Inbox.queued_acts_only_as_caller` | `Bridge/Inbox.lean` |
| SQ | A list of sequencers has no empty place | `Bridge.draw_has_no_empty_place` | `Bridge/Seats.lean` |
| SQ | Nobody who knows the draw can change it | `Bridge.holder_fixed` | `Bridge/Seats.lean` |
| SQ | A closed turn is fixed | `Runtime.L1Inbox.order_from_l1` | `Runtime/ActionList.lean` |
| SQ | No sequencer has a say in what the inbox takes | `Runtime.L1Inbox.entries_ignore_sequencers` | `Runtime/ActionList.lean` |
| SQ | Every queued action runs, whoever has the turn | `Runtime.L1Inbox.queued_runs` | `Runtime/ActionList.lean` |
| SQ | Every deposit runs, whoever has the turn | `Runtime.L1Inbox.deposit_runs` | `Runtime/ActionList.lean` |
| DA | Every relayed batch runs, whoever has the turn | `Runtime.L1Inbox.relayed_included` | `Runtime/ActionList.lean` |
| SQ | Only a turn's holder posts in it, once and in time | `Runtime.L1Inbox.posted_by_holder` | `Runtime/ActionList.lean` |
| JL | Nobody chooses the random number | `Runtime.L1Inbox.draw_from_fixed_block` | `Runtime/ActionList.lean` |
| SQ | A poster gets no more than was charged | `Runtime.L1Inbox.poster_pay_le_charges` | `Runtime/PosterPay.lean` |
| SQ | A poster gets its cost and a tenth, no more | `Runtime.L1Inbox.poster_pay_le_cost_plus_margin` | `Runtime/PosterPay.lean` |
| SQ | Nobody pays more than they signed for | `Runtime.charge_le_signed_max` | `Runtime/SignedLimits.lean` |
| SQ | Past its limits an action does nothing | `Runtime.past_limits_is_noop` | `Runtime/SignedLimits.lean` |
| BD.3 | Reached states have well-formed cells | `Runtime.stateCellsWellFormed_of_runtimeReachable` | `Runtime/CanonicalReachable.lean` |
| BD.3 | Reached states keep the canonical bounds | `Runtime.canonicalBounds_of_runtimeReachable` | `Runtime/CanonicalReachable.lean` |
| GL.2 | A vote counts once | `Runtime.vote_counted_once` | `Runtime/GovernanceReachable.lean` |
| GL.2 | A tally is the votes cast | `Runtime.tally_eq_votes_cast` | `Runtime/GovernanceReachable.lean` |
| GL.2 | Enacted means quorum and threshold met | `Runtime.enacted_requires_quorum` | `Runtime/GovernanceReachable.lean` |
| GL.2 | Only an enacted payout and the room's agent take money from a treasury | `Runtime.treasury_outflow_requires_enactment` | `Runtime/GovernanceReachable.lean` |
| SR | One price for a round, inside the band | `Runtime.round_price_uniform` | `Runtime/SwapReachable.lean` |
| SR | An order gets its minimum | `Runtime.order_gets_its_minimum` | `Runtime/SwapReachable.lean` |
| SR | An accepted order settles, once | `Runtime.accepted_order_settles` | `Runtime/SwapReachable.lean` |
| SR | Swaps cost the pool nothing | `Runtime.round_conserves` | `Runtime/SwapReachable.lean` |
| JL | A jury's result is one of the two offers | `Deals.Deal.ruling_is_an_offer` | `Deals/Book.lean` |
| JL | A final result stays | `Deals.Deal.result_final` | `Deals/Book.lean` |
| JL | The loser pays the jury | `Deals.Deal.loser_pays` | `Deals/Book.lean` |
| JL | The court holds the money of every open deal | `Runtime.court_holds_what_it_owes` | `Runtime/DealReachable.lean` |
| JL | Anyone can close a deal 24 days after its last turn | `Runtime.deal_always_closes` | `Runtime/DealReachable.lean` |
| JL | A deal pays exactly what is held for it | `Runtime.close_pays_what_is_held` | `Runtime/DealReachable.lean` |
| JL | Who may judge a deal is fixed when it is opened | `Runtime.jury_fixed_at_opening` | `Runtime/DealReachable.lean` |
| JL | Only a drawn juror votes, and never in its own case | `Runtime.juror_is_drawn` | `Runtime/DealReachable.lean` |
| JL | A juror votes once in a deal | `Runtime.juror_votes_once` | `Runtime/DealReachable.lean` |
| JL | A jury's count is the ballots cast | `Runtime.tally_is_ballots` | `Runtime/DealReachable.lean` |
| GL.9 | Only a vote sets a room's agent and its limits | `Runtime.agent_limits_only_by_vote` | `Runtime/AgentReachable.lean` |
| GL.9 | An agent never pays more than its budget allows | `Runtime.agent_spends_within_budget` | `Runtime/AgentReachable.lean` |
| GL.9 | Every trade for a room is the agent's, within what was voted | `Runtime.agent_trades_within_limits` | `Runtime/AgentReachable.lean` |
| GL.9 | A stopped agent pays and trades nothing | `Runtime.paused_agent_moves_nothing` | `Runtime/AgentReachable.lean` |
| GL.9 | No member gets two shares of one payment | `Runtime.share_paid_once` | `Runtime/SharesReachable.lean` |
| GL.9 | Every member who is owed a share can be paid it | `Runtime.share_always_paid` | `Runtime/SharesReachable.lean` |
| CK.5 | The incremental root is the published root | `FaultProof.incrementalRoot_eq_commitExtendedState` | `FaultProof/StateTree.lean` |
| RF | An answer about a claimed root is right | `FaultProof.refute_sound` | `FaultProof/Refutation.lean` |
| RF | Every false root can be refuted | `FaultProof.refute_complete` | `FaultProof/Refutation.lean` |
| LI | The answer before signing is what then happens | `Runtime.question_right` | `Runtime/Question.lean` |
| BF | L1 pays only withdrawals of the ledger | `FaultProof.withdrawal_claim_sound` | `FaultProof/WithdrawalClaim.lean` |
| BF | Every pending withdrawal can be paid | `FaultProof.withdrawal_claim_complete` | `FaultProof/WithdrawalClaim.lean` |
| WD | Each withdrawal is paid once, to its owner | `FaultProof.PayoutBook.withdrawal_paid_once` | `FaultProof/WithdrawalSale.lean` |
| WD | A seller gives up no more than it agreed to | `FaultProof.PayoutBook.sale_price_fair` | `FaultProof/WithdrawalSale.lean` |
| WD | A sale moves nothing of the bridge's | `FaultProof.PayoutBook.sale_leaves_escrow` | `FaultProof/WithdrawalSale.lean` |
| BF | The exit pays only what the ledger owes | `Runtime.ExitClaim.exit_claim_sound` | `Runtime/Exit.lean` |
| BF | Everything the ledger owes can be claimed at the exit | `Runtime.ExitClaim.exit_claim_complete` | `Runtime/Exit.lean` |
| BF | The exit pays each thing once | `Runtime.ExitBook.exit_paid_once` | `Runtime/Exit.lean` |
| RF | Every settled root is true | `FaultProof.ClaimChain.settled_root_true` | `FaultProof/ClaimChainProofs.lean` |
| RF | An honest claimant loses nothing | `FaultProof.ClaimChain.honest_bond_safe` | `FaultProof/ClaimChainProofs.lean` |
| RF | A true claim settles | `FaultProof.ClaimChain.true_claim_settles` | `FaultProof/ClaimChainProofs.lean` |
| BF | The exit opens only when the chain is stuck | `FaultProof.ClaimChain.exit_only_when_stuck` | `FaultProof/ClaimChainExit.lean` |
| BF | The bridge holds enough for everything the exit pays | `Runtime.exit_covered` | `Runtime/ExitCover.lean` |
| RF | The ledger's own refuter decides every segment | `FaultProof.ClaimChain.Setting.refuter_decides` | `FaultProof/ClaimChainRefuter.lean` |

<!-- headline-table:end -->

The full catalogue is `lake exe decl_registry --list`.  Modifying a
TCB-tier property triggers the two-reviewer gate; any other needs one.

## Implementation roadmap

| Code | Area | Status |
|------|------|--------|
| 0–6 | Genesis Plan phases: foundations, runtime, disputes | Complete |
| E, LP | Ethereum integration A–G; actor-scoped policies | Complete (Lean side) |
| H, SC, SVC | One-step verifier over an SMT multiproof, which the L1 refuter runs | Complete; proved sound and complete; the two-party game is deleted (DG.1c) |
| RH, GW | Rust host runtime; HTTP/JSON + SSE gateway | Complete; G2.1c submit pipelining frozen until M4 |
| SB, AX | L2 AMM, which clears in swap rounds (SR); L1-AMM excision (the L2 pool is the one venue; `Action` 8–12, 17, 18, 21–25 and `Event` 5–7, 13–15, 18, 19, 21–23 are permanent holes) | Complete |
| JL | Deals whose money the ledger holds, and drawn juries that decide them (`docs/planning/jury_design.md`) | Complete, Licio's half included |
| CA, EI | Chain-level bridge accounting; encoder injectivity | Complete; accounting over runtime traces is plan workstream CB |
| GP, FQ | Gas pool, budgets, AMM; fair queuing | GP.10 ratification open |
| AR | Audit remediation | In progress: 126 findings (audits 19 to 22): 106 closed, 13 superseded, 4 accepted, 3 open (0 critical, high or major), each open one owned by a plan unit; generated from `docs/audits/register.yaml` |
| — | Post-audit remediation (`docs/planning/remediation_plan.md`) | Phase 0 complete; Phase 1 in progress; M1 to M5 ahead |
| 7 | Genesis Plan phase 7: advanced capabilities | Frozen until M4 |

Read `docs/planning/remediation_plan.md` before starting new work.
Per-workstream history is in `docs/dev_history/` (including
`claude_md_reference.md`) and in git history.

## Documentation rules

When behaviour, theorems or formalisation status change, update in the
same PR: `docs/GENESIS_PLAN.md` (architecture, formal model, threat
model, roadmap), `README.md` (status, build commands, quickstart), and
this file plus `AGENTS.md` (conventions, commands, status).  Keep this
file a description of the current state: per-audit and per-unit
narratives go in commit messages and PR descriptions, never here.

## Pull request authoring policy (ABSOLUTE)

PR titles, bodies and review comments never contain agent-session
permalinks (`https://claude.ai/code/session_*` or equivalent): readers
cannot open them, they rot, and they leak provenance.  Cite Genesis
Plan sections, headline theorems with file paths, or documents under
`docs/` instead.  Before creating or updating a PR, scan the body for
`https?://(?:www\.)?claude\.ai/code/session_[A-Za-z0-9]+` and strip
every match.  Commit messages are out of scope.

## Current development status

The version (`kernelVersion` in `LegalKernel.lean`, mirrored from
`lakefile.lean`, currently `0.14.75`) is the single build identifier,
surfaced by `knomosis info`.  Approximate test counts (only monotonic
growth is expected; nothing pins them):

| Surface | Tests | Canonical query |
|---------|-------|-----------------|
| Lean | ~1 380 in 133 suites | `lake test` |
| Rust | ~1 210 across 15 crates | `cd runtime && cargo test --workspace` |
| Solidity | ~470 in 59 forge suites | `cd solidity && forge test` |

A bare `lake test` runs on the FALLBACK hash, where hash-dependent assertions
report `SKIPPED`; `./scripts/verify_keccak_crossstack.sh` runs them under
keccak.  `docs/DEVELOPMENT.md` §12 describes the notable suites.

## Vulnerability reporting

Knomosis is research-stage software.  A kernel logic bug (a
counterexample to `impl_noop_if_not_pre`, or a state advance bypassing
the `if` in `step_impl`) goes in an issue labelled `kernel-soundness`;
it gates in-flight PRs and its fix needs two reviewers.  Everything
else uses the standard issue tracker.
