-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Lake
open Lake DSL

/--
Knomosis — A Legal Kernel.

Phase 0 of the Genesis Plan (`docs/GENESIS_PLAN.md`, §12) lays down the
build skeleton: a pinned Lean toolchain, a Lake package, the trusted-core
kernel module, the canonical `transfer` law, and a CI pipeline.  The
kernel is intentionally `Std`-only — no Mathlib dependency, no external
Lean packages — so that the trusted computing base equals exactly the
Lean core distribution plus this repository.
-/
package knomosis where
  -- Lockstep with the Rust workspace version
  -- (`runtime/Cargo.toml`'s `[workspace.package] version`).  Bumped
  -- on every PR per the patch-version-bump policy in `CLAUDE.md`.
  version := v!"0.14.74"
  -- `verification/` builds this package with another toolchain, and
  -- names a directory of its own for that.
  buildDir := ((get_config? buildDir).map System.FilePath.mk).getD defaultBuildDir
  -- Per-package Lean options.  Phase 0's hygiene gate:
  --
  -- * `autoImplicit := false` — every universe / type variable must
  --   be declared explicitly; Lean must not auto-introduce them
  --   (Genesis Plan §13.6, "Decidability discipline" in CLAUDE.md).
  -- * `relaxedAutoImplicit := false` — same rule, even for "section
  --   variables", which are otherwise auto-bound under the relaxed
  --   form.
  -- * `linter.unusedVariables := true` — surfaces dead bindings.
  -- * `linter.missingDocs := true` — every public surface must have
  --   a `/-- … -/` docstring.  CLAUDE.md mandates this; promoting it
  --   to a build-time check prevents drift.
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.missingDocs, true⟩
  ]

/-- AR.10 — default fallback static library for the hash-adaptor C
    ABI symbols (`knomosis_hash_bytes`, `knomosis_hash_stream`,
    `knomosis_hash_identifier`).  Compiles
    `runtime/knomosis-hash-fallback.c` and packages it as a static
    library that Lake links into every executable in the package
    (`knomosis`, `knomosis-replay`, the audit binaries, the test driver)
    so the @[extern] swap-points resolve even when no production
    implementation is linked.  Production deployments override the
    symbols by linking a real BLAKE3-256 (or keccak256)
    implementation library AHEAD of this fallback in their link
    order. -/
extern_lib knomosisHashFallback (pkg : NPackage __name__) := do
  -- Opt-in keccak-linked cross-stack verification build: when
  -- `KNOMOSIS_HASH_BACKEND=keccak256`, link the pre-built
  -- `knomosis-hash-keccak256` adaptor staticlib (which exports the same
  -- three `knomosis_hash_*` C-ABI symbols, backed by real keccak256 via
  -- the `sha3` crate) IN PLACE OF the FNV-1a-64 fallback.  The staticlib
  -- is built out-of-band by `scripts/verify_keccak_crossstack.sh`
  -- (`cargo build -p knomosis-hash-keccak256 --features lean-ffi`) and
  -- its absolute path passed via `KNOMOSIS_KECCAK_STATICLIB`.  This is a
  -- SINGLE-archive swap — exactly one library defines the hash symbols,
  -- so there is no link-order / `--whole-archive` / duplicate-symbol
  -- race.  The default path (no env var) is byte-identical to the FNV
  -- fallback build below.
  match (← IO.getEnv "KNOMOSIS_HASH_BACKEND") with
  | some "keccak256" =>
    match (← IO.getEnv "KNOMOSIS_KECCAK_STATICLIB") with
    | some kPath => inputBinFile (System.FilePath.mk kPath)
    | none =>
      error
        ("KNOMOSIS_HASH_BACKEND=keccak256 requires KNOMOSIS_KECCAK_STATICLIB " ++
         "(absolute path to a libknomosis_hash_keccak256.a built with " ++
         "`cargo build -p knomosis-hash-keccak256 --features lean-ffi`)")
  | _ =>
    let srcPath : System.FilePath := pkg.dir / "runtime" / "knomosis-hash-fallback.c"
    let oFile := pkg.buildDir / "runtime" / "knomosis-hash-fallback.o"
    let srcJob ← inputTextFile srcPath
    let weakArgs := #["-I", (← getLeanIncludeDir).toString, "-fPIC"]
    let oJob ← buildO oFile srcJob weakArgs #[] (← getLeanc)
    buildStaticLib (pkg.staticLibDir / nameToStaticLib "knomosis-hash-fallback") #[oJob]

/-- Security-review F-2 — default fallback static library for the
    `knomosis_verify_identifier` C ABI symbol (the @[extern] backing
    `LegalKernel.Bridge.verifyImplementationIdentifier`).

    By default compiles `runtime/knomosis-verify-fallback.c`, whose
    forwarder returns the Lean fallback identifier `"lean-opaque-fallback"`
    — so `knomosis verify-check` (the F-2 deploy gate) exits 1.  A
    production deployment swaps in a real secp256k1 adaptor by setting
    `KNOMOSIS_VERIFY_STATICLIB` to the absolute path of a
    `libknomosis_verify_secp256k1.a` built with
    `cargo build -p knomosis-verify-secp256k1 --features lean-ffi`
    (which exports a real `knomosis_verify_identifier` returning the
    production identifier `"ecdsa-secp256k1-low-s/EVM-compatible/v2"`, so
    `verify-check` exits 0).

    Like the hash fallback above this is a SINGLE-archive swap — exactly
    one library defines `knomosis_verify_identifier`, so there is no
    link-order / duplicate-symbol race, and the swap is INDEPENDENT of
    the hash archive's swap (the two trust-binding symbol groups are
    separated, so a deployment can link a production keccak256 hash AND a
    production secp256k1 verifier with no clash).  `scripts/verify_secp256k1_link.sh`
    drives the production-linked build + the `verify-check` exit-0
    assertion end-to-end. -/
extern_lib knomosisVerifyFallback (pkg : NPackage __name__) := do
  match (← IO.getEnv "KNOMOSIS_VERIFY_STATICLIB") with
  | some vPath => inputBinFile (System.FilePath.mk vPath)
  | none =>
    let srcPath : System.FilePath := pkg.dir / "runtime" / "knomosis-verify-fallback.c"
    let oFile := pkg.buildDir / "runtime" / "knomosis-verify-fallback.o"
    let srcJob ← inputTextFile srcPath
    let weakArgs := #["-I", (← getLeanIncludeDir).toString, "-fPIC"]
    let oJob ← buildO oFile srcJob weakArgs #[] (← getLeanc)
    buildStaticLib (pkg.staticLibDir / nameToStaticLib "knomosis-verify-fallback") #[oJob]

/-- The trusted core: kernel module, plus the law set that the deployment
    chooses to admit.  See `LegalKernel.lean` for the umbrella import. -/
@[default_target]
lean_lib LegalKernel where
  roots := #[`LegalKernel]

/-- Test driver: a thin executable that imports every test module and
    fails (non-zero exit) if any property check raises. `lake test`
    invokes this binary via the `@[test_driver]` attribute. -/
@[default_target, test_driver]
lean_exe Tests where
  root := `Tests
  supportInterpreter := true

/-- The Phase-5 `knomosis` runtime executable (WU 5.1).  Multiplexes
    the runtime subcommands (`info`, `serve`, `replay`, `bootstrap`,
    `snapshot` and `replay-up-to`) against an
    append-only log file at the path supplied on the command line.  See `Main.lean` for the
    dispatcher and `docs/abi.md` for the on-disk byte layouts. -/
@[default_target]
lean_exe knomosis where
  root := `Main

/-- The Phase-5 `knomosis-replay` executable (WU 5.5).  A focused,
    audit-oriented binary that reads a log file and prints the
    final state hash without writing to the log.  An auditor running
    this on a separate machine reproduces the runtime's `StateHash`
    byte-for-byte (Genesis Plan §13.2 acceptance). -/
@[default_target]
lean_exe «knomosis-replay» where
  root := `Replay

/-- Shared utilities for the Phase 1 audit executables: the kernel-TCB
    file list, the TCB allowlist path, and a safe file reader.  Kept
    in its own `lean_lib` so both `tcb_audit` and `count_sorries` can
    depend on it without re-declaring constants in lockstep. -/
lean_lib ToolsCommon where
  roots := #[`Tools.Common]

/-- Content-name-discipline audit library.  Exposes
    `Tools.NamingAudit` for the `naming_audit` executable. -/
lean_lib NamingAuditLib where
  roots := #[`Tools.NamingAudit]

/-- No-deferrals-policy audit library.  Exposes
    `Tools.DeferralAudit` for the `deferral_audit` executable. -/
lean_lib DeferralAuditLib where
  roots := #[`Tools.DeferralAudit]

/-- Zero-sorry audit library.  Exposes `Tools.CountSorries` for the
    `count_sorries` executable AND for the test driver's self-tests —
    without a `lean_lib` the module has no installed `.olean`, so the
    gate's own matcher could not be tested. -/
lean_lib CountSorriesLib where
  roots := #[`Tools.CountSorries]

/-- Stub-detection audit library.  Exposes `Tools.StubAudit` for the
    `stub_audit` executable and the test driver's self-tests. -/
lean_lib StubAuditLib where
  roots := #[`Tools.StubAudit]

/-- Term-level API-stability audit library.  Exposes
    `Tools.ApiStabilityAudit` for the `api_stability_audit`
    executable and the test driver's self-tests. -/
lean_lib ApiStabilityAuditLib where
  roots := #[`Tools.ApiStabilityAudit]

/-- WU 1.11 (Phase 1) TCB-audit executable.  Enumerates the *direct
    imports* of the trusted-core source files (`Kernel.lean`,
    `RBMapLemmas.lean`) and compares each to the allowlist at
    `tcb_allowlist.txt`.  Fails (non-zero exit) on any un-allowlisted
    import; CI consumes the exit code to block PRs that expand the
    TCB without going through the §13.6 amendment process. -/
@[default_target]
lean_exe tcb_audit where
  root := `Tools.TcbAudit
  supportInterpreter := true

/-- WU 1.12 (Phase 1) `count_sorries` executable.  Counts `sorry`
    occurrences in proof position across the project; fails (non-zero
    exit) if any kernel-TCB module has a non-zero count.  CI runs
    this as a hard gate after `lake build` so a `sorry` reaching
    `Kernel.lean` or `RBMapLemmas.lean` blocks the build. -/
@[default_target]
lean_exe count_sorries where
  root := `CountSorries
  supportInterpreter := true

/-- Audit-3.8 stub-detection executable.  Walks every `.lean` file
    under `LegalKernel/` and flags lines whose code body matches a
    placeholder pattern (`:= ByteArray.empty`, `:= []`, etc.) AND
    whose preceding docstring contains red-flag tokens (`stub`,
    `placeholder`, `TODO`, `wire`, etc.).  Allowlist:
    `tools/stub_allowlist.txt`.  CI runs this after `tcb_audit` so
    a future placeholder-stub regression (like the historical
    `signingInput := ByteArray.empty`) blocks merge automatically. -/
@[default_target]
lean_exe stub_audit where
  root := `StubAudit
  supportInterpreter := true

/-- The Lean event decoder as a process, for the Rust tests and the fuzz
    target that compare the indexer's decoder with it (remediation plan
    MX.7). -/
@[default_target]
lean_exe event_decode_oracle where
  root := `Tools.EventDecodeOracle

/-- Term-level API-stability gate.  CLAUDE.md promises that every
    post-Phase-0 theorem carries a term-level test "whose elaboration
    fails if the theorem signature changes".  The type ascription is
    what delivers that; `let _ := @thm` pins only that the name
    exists, so reordering hypotheses or weakening a conclusion still
    elaborates and the test still reports PASS.

    This gate flags the unascribed form under `LegalKernel/Test/**`,
    with no allowlist (QG.4 ascribed the historical
    pins and deleted it).

    Exit semantics:
      * 0 — no unascribed pin.
      * 1 — at least one unascribed pin. -/
@[default_target]
lean_exe api_stability_audit where
  root := `ApiStabilityAudit
  supportInterpreter := true

/-- Content-name discipline enforcer.  Scans every `.lean` file
    under `LegalKernel/` and `Tools/` for file names + declaration
    identifiers containing provenance / process tokens (per
    `CLAUDE.md`'s "Names describe content, never provenance"
    rule).  Forbidden tokens include `missing`, `deferred`,
    `supplemental`, `helpers`, `misc`, `wu1`/`wu2`/..., `phase0`/
    `phase1`/..., `audit1`/`audit2`/..., `_old`, `_new`, `_v2`,
    `_tmp`, `_todo`, `_fixme`, etc.  Exact list at
    `Tools/NamingAudit.lean` (`forbiddenTokens`).

    Exit semantics:
      * 0 — every file + identifier is content-driven.
      * 1 — at least one forbidden-token match found.

    Allowlist (rare exceptions): `tools/naming_allowlist.txt`. -/
@[default_target]
lean_exe naming_audit where
  root := `NamingAudit
  supportInterpreter := true

/-- No-deferrals-policy audit.  Scans every `.lean` file under
    `LegalKernel/` and `Tools/` for deferral markers in
    docstrings, comments, or status tables — `DEFERRED`,
    `PARTIAL`, `deferred to follow-up`, `round-trip-conditional`,
    `multi-day work`, `not yet provable`, `TODO:`, `FIXME:`,
    etc.  Premise: deferrals weaken the project's no-shortcuts
    discipline; either ship the proof or don't ship the theorem.

    Exit semantics:
      * 0 — no deferral markers.
      * 1 — at least one marker found.

    Allowlist: `tools/deferral_allowlist.txt`. -/
@[default_target]
lean_exe deferral_audit where
  root := `DeferralAudit
  supportInterpreter := true

/-- Declaration-registry library (remediation plan QG.0): loads the
    compiled environment and answers which theorems exist, where, and
    which carry `@[headline]` / `@[witness_for]` / `@[api]`.  Shared by
    the `decl_registry` executable, the gates built on it, and the test
    driver's self-tests. -/
lean_lib DeclRegistryLib where
  roots := #[`Tools.DeclRegistry]

/-- QG.0 — `lake exe decl_registry --list` prints every theorem with
    its module and tags; `--headlines` prints the headline set. -/
@[default_target]
lean_exe decl_registry where
  root := `DeclRegistry
  supportInterpreter := true

/-- QG.1 — axiom-sweep library (`collectAxioms` over every non-test
    theorem), shared by the executable and the test driver. -/
lean_lib AxiomSweepLib where
  roots := #[`Tools.AxiomSweep]

/-- QG.1 — `lake exe axiom_sweep` fails on any non-test theorem whose
    axiom footprint leaves `propext` / `Classical.choice` /
    `Quot.sound` (a `sorry` shows up as `sorryAx`). -/
@[default_target]
lean_exe axiom_sweep where
  root := `AxiomSweep
  supportInterpreter := true

/-- QG.2 — vacuity-gate library: every headline with Prop hypotheses
    needs a `@[witness_for]` of the mechanically derived type. -/
lean_lib VacuityGateLib where
  roots := #[`Tools.VacuityGate]

/-- QG.2 — `lake exe vacuity_gate [--report-only]`. -/
@[default_target]
lean_exe vacuity_gate where
  root := `VacuityGate
  supportInterpreter := true

/-- TR.4 — headline-table library: renders the type-level-properties
    table of `CLAUDE.md` from the headline attributes. -/
lean_lib HeadlineTableLib where
  roots := #[`Tools.HeadlineTable]

/-- TR.4 — `lake exe headline_table [--check]`. -/
@[default_target]
lean_exe headline_table where
  root := `HeadlineTable
  supportInterpreter := true

/-- QG.10 — statement-check library: each headline's elaborated
    statement against its reviewed text. -/
lean_lib StatementCheckLib where
  roots := #[`Tools.StatementCheck]

/-- QG.10 — `lake exe statement_check [--write]`. -/
@[default_target]
lean_exe statement_check where
  root := `StatementCheck
  supportInterpreter := true

/-- QG.3 — consumer-report library: theorems with no reference from
    another non-test module that are neither headline nor API. -/
lean_lib ConsumerReportLib where
  roots := #[`Tools.ConsumerReport]

/-- QG.3 — `lake exe consumer_report [--fail | --summary]`. -/
@[default_target]
lean_exe consumer_report where
  root := `ConsumerReport
  supportInterpreter := true

/-- AR.9 / M-10 — production-import-of-test-module audit.  Scans
    every `.lean` file in the production source roots
    (`LegalKernel/`, `Tools/`, plus the top-level driver files) for
    `import LegalKernel.Test.*` or `import Tools.Test.*` lines.  Any
    match is reported as a CI-blocking violation.

    The historical hazard this closes: `LegalKernel/Test/MockCrypto.lean`
    docstring claimed the existing `stub_audit` flagged production
    imports — but `stub_audit` is about placeholder bodies, not
    imports.  This new gate mechanically enforces the documented
    contract.

    Exit semantics:
      * 0 — no production module imports a Test module.
      * 1 — at least one violation found. -/
@[default_target]
lean_exe mock_import_audit where
  root := `Tools.MockImportAudit
  supportInterpreter := true
