-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel
import LegalKernel.FaultProof.TerminateBundle
import LegalKernel.Runtime.HexFormat
import Deployments.Examples.GasPoolExample

/-!
Phase-5 `knomosis` runtime CLI.

The Phase-5 / Workstream-D binary multiplexes seven subcommands via
its first argument (plus the `help` alias):

  * `knomosis info`         — print the kernel build tag.
  * `knomosis process LOG IN [OUT]`
                        — process the binary `SignedAction` records in
                          `IN` against the (initially empty) genesis
                          state, persisting log entries to `LOG`.  If
                          `OUT` is provided, the final state's hash is
                          written to it (handy for CI).
  * `knomosis replay LOG`   — replay `LOG` against the empty genesis state
                          using the `unrestricted` policy and print the
                          final state hash.  Equivalent to
                          `knomosis-replay LOG`.
  * `knomosis bootstrap LOG` — load + truncate `LOG`, replay it, then print
                          the runtime state and final hash.  Used by
                          ops to verify a log file is parseable.
  * `knomosis snapshot LOG SNAP_PATH`
                        — load + replay `LOG`, then write a snapshot
                          of the final state to `SNAP_PATH`.
  * `knomosis withdrawal-proof SNAP_PATH ID`  (Workstream D.2)
                        — load `SNAP_PATH`, extract the canonical
                          withdrawal proof for `ID`, and print the
                          hex-encoded leaf + sibling path to stdout.
                          Suitable for piping into `KnomosisBridge.sol`'s
                          L1 redemption call.
  * `knomosis gas-pool-demo`  (Workstream GP.7.4)
                        — run the worked unified-gas-pool deployment
                          end-to-end (genesis wiring → ETH + BOLD
                          `depositWithFee` → dual sequencer claim →
                          log persist → replay round-trip).
                          Self-contained; uses the example's demo crypto.
  * `knomosis help`         — show the per-subcommand usage text.

The CLI uses the `unrestricted` `AuthorityPolicy` (every signer can
issue every action) and an empty genesis state — sufficient for
demoing the end-to-end flow without committing to a particular
deployment's authority configuration.  Production deployments wire
their own `policy` via a Lean-level configuration module.

Genesis Plan §12 WU 5.1 acceptance criteria:

  * "single transfer round-trip" — exercised by `knomosis process` with a
    one-record input file containing a transfer.
  * "log-replay produces matching post-state hashes" — exercised by
    `knomosis replay` on the same log file, comparing against the hash
    `knomosis process` printed.
-/

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Runtime
open LegalKernel.Runtime.HexFormat
open LegalKernel.Encoding

/-- Decode a stream of concatenated `SignedAction` CBE records.
    Walks the stream, decoding one record at a time, until the
    stream is exhausted or a decode error occurs.  Termination
    measure: the input stream's length strictly decreases (each
    successful `SignedAction.decode` consumes ≥ 9 bytes — the CBE
    head of the embedded action — so `rest.length < s.length`).

    For Phase 5 we pre-fuel the loop with the input length + 1 to
    avoid needing a Lean termination proof on the `Encodable.decode`
    boundary; production deployments wire a real streaming parser.

    Fuel-exhaustion handling: the empty-stream case takes priority
    over fuel-exhaustion — so `(0, [], acc)` returns success.  But
    `(0, byte::_, _)` is unreachable in practice (fuel was set to
    a strict upper bound on iteration count) and surfaces a clear
    `invalidLength` error if hit, rather than silently truncating
    the input.  This makes the function's contract honest: either
    the entire stream parses or we report exactly why we stopped. -/
def decodeSignedActionStream :
    Nat → Stream → List SignedAction → Except DecodeError (List SignedAction)
  | _,        [],     acc => .ok acc.reverse
  | 0,        _ :: _, _   =>
    .error (.invalidLength "decodeSignedActionStream: fuel exhausted (internal bug)")
  | fuel + 1, s,      acc =>
    match Encodable.decode (T := SignedAction) s with
    | .ok (sa, rest) => decodeSignedActionStream fuel rest (sa :: acc)
    | .error e       => .error e

/-- Read a binary file containing concatenated `SignedAction` CBE
    records (no framing — each record is decoded by `SignedAction.decode`
    on the residual stream until the buffer is exhausted).  Returns
    the parsed actions in order, or an error if any record fails to
    decode.  Pre-fuels the recursion with `bytes.size + 1` so the
    function is structurally recursive. -/
def readSignedActionsFromFile (path : System.FilePath) :
    IO (Except DecodeError (List SignedAction)) := do
  let bytes ← IO.FS.readBinFile path
  let lst := bytes.toList
  pure (decodeSignedActionStream (lst.length + 1) lst [])

/-- Subcommand: `knomosis info`.  Prints the runtime version and the
    hash-implementation identity (Audit-3.1).  Operators reading
    this output can tell at a glance whether a binary is running
    with the Lean fallback hash (FNV-1a-64 padded to 32 bytes —
    NOT for production) or a production-grade implementation. -/
def cmdInfo : IO UInt32 := do
  IO.println s!"knomosis: legal-kernel runtime"
  IO.println s!"  version:   {LegalKernel.kernelVersion}"
  IO.println s!"  proof-carrying state-transition kernel (see CLAUDE.md for milestone status)"
  IO.println s!"  hash:        {hashImplementationIdentifier ()}"
  if isProductionHash then
    IO.println s!"  hash-grade:  production"
  else
    IO.println s!"  hash-grade:  fallback (FNV-1a-64 padded to 32, NOT FOR PRODUCTION)"
  pure 0

/-- `knomosis policy-table [genesis flags]`: print the deployment's
    policy table (PT.2) as its canonical encoding and its
    `PolicyTable.hash`, the value a deployment manifest records.  The
    hash is keccak-256 only on a keccak-linked binary; on the FNV
    fallback the command refuses unless `--allow-fallback-hash` is given
    (tests), and then marks the hash as not for a manifest. -/
def cmdPolicyTable (t : PolicyTable) (allowFallbackHash : Bool) : IO UInt32 := do
  if !Bridge.isKeccak256Linked then
    if allowFallbackHash then
      IO.eprintln "warning: FNV fallback hash; this policy-table hash must not go in a manifest"
    else
      IO.eprintln "error: policy-table needs the keccak-256 hash adaptor; this binary runs the FNV fallback (--allow-fallback-hash to print anyway)"
      return 1
  IO.println s!"encoding 0x{bytesHex (Encoding.PolicyTable.encodeAsBytes t)}"
  IO.println s!"hash 0x{bytesHex (Encoding.PolicyTable.hash t)}"
  return 0

/-- Subcommand: `knomosis hash-check`.  The **deployment gate** for
    security-review finding F-1
    (`docs/audits/20-production-security-review-and-external-audit-scope.md`).
    Unlike `info` (which only reports) and `warnIfFallbackHash` (which
    only warns), this *fails closed*: it exits `0` iff the binary is
    linked against a production-grade hash (BLAKE3 / keccak via
    `@[extern]`), and exits `1` if it is running the FNV-1a-64 fallback
    (64-bit collision resistance — unsafe for the state-commitment
    scheme, which a fault-proof adversary could forge with ~2³² work).
    Deployment / release pipelines MUST gate on this; CI and dev builds
    intentionally run the fallback and are expected to report non-zero. -/
def cmdHashCheck : IO UInt32 := do
  IO.println s!"hash:       {hashImplementationIdentifier ()}"
  if isProductionHash then
    IO.println "hash-grade: production — OK"
    pure 0
  else
    IO.eprintln "FATAL: running the FNV-1a-64 fallback hash (64-bit \
                 collision resistance); NOT FOR PRODUCTION.  Link the \
                 BLAKE3 / keccak @[extern] binding before deploying \
                 (security-review F-1)."
    pure 1

/-- The compressed secp256k1 public key of the `verify-check` functional
    self-test vector: the verifying key for secret key `0x01…01`. -/
def verifySelfTestPk : ByteArray :=
  ⟨#[0x03,0x1b,0x84,0xc5,0x56,0x7b,0x12,0x64,0x40,0x99,0x5d,0x3e,0xd5,0xaa,0xba,0x05,
     0x65,0xd7,0x1e,0x18,0x34,0x60,0x48,0x19,0xff,0x9c,0x17,0xf5,0xe9,0xd5,0xdd,0x07,0x8f]⟩

/-- The RAW message bytes of the self-test vector (`0x00…01`).  Under
    the v2 wire semantics the adaptor keccak256-hashes the raw bytes
    itself — this constant is the pre-image, not a digest. -/
def verifySelfTestMsg : ByteArray := ⟨(Array.replicate 31 (0 : UInt8)).push 1⟩

/-- A tampered message (`0x00…02`) — the self-test's negative control:
    the good signature must NOT verify against it. -/
def verifySelfTestMsgTampered : ByteArray := ⟨(Array.replicate 31 (0 : UInt8)).push 2⟩

/-- The 65-byte wire signature `(r ‖ s ‖ v)` of the self-test vector:
    signing `keccak256 verifySelfTestMsg` with secret key `0x01…01`
    (RFC 6979, low-s, `v = 27 + recovery id`).  The production
    `knomosis_verify_ecdsa` adaptor (v2 wire semantics —
    `verify_signed_message`) ACCEPTS `(pk, msg, sig)`; the fail-closed
    fallback REJECTS it.  Hardcoded (not hex-decoded) because
    `decodeHexString` is defined later in this module; the Rust side
    re-derives and pins these exact bytes
    (`knomosis-verify-secp256k1`'s `lean_vector_bytes_pinned`), so a
    drift on either side breaks that build. -/
def verifySelfTestSig : ByteArray :=
  ⟨#[0x39,0x72,0xb8,0x89,0xbe,0x2c,0x40,0x55,0x50,0x46,0xbd,0x8c,0x23,0xe5,0x45,0x4c,
     0x04,0xa8,0xb8,0xcb,0xea,0x3f,0xa5,0xb6,0xe5,0xb3,0xc2,0x82,0x37,0x5c,0x6e,0xd7,
     0x25,0xdc,0x29,0xde,0x12,0xbc,0x83,0xdf,0xdc,0x12,0x0b,0x20,0x84,0x50,0xf1,0x87,
     0x26,0x68,0xba,0x69,0xc2,0x44,0xe9,0xec,0x9a,0x6a,0xe6,0x13,0x27,0x6a,0x98,0xee,
     0x1c]⟩

/-- Subcommand: `knomosis verify-check`.  The signature-verifier
    counterpart of `hash-check` (security-review F-2).  Exits `0` iff a
    production-grade ECDSA-secp256k1 verifier is linked AND it actually
    verifies; `1` if the Lean-opaque fallback is in effect or the linked
    adaptor fails the functional self-test.

    Two complementary checks (PR #126 review):

      1. **Identifier** — `Bridge.isProductionVerify` confirms the linked
         adaptor reports the production identifier (not the fallback).
      2. **Functional self-test** — actually CALLS `Authority.Crypto.Verify`
         (now `@[extern "knomosis_verify_ecdsa"]`) on a known-good
         secp256k1 vector + a tampered-message negative control, proving
         the real `Verify` path routes through the linked adaptor rather
         than merely that an identifier string was linked.  The
         fail-closed fallback rejects every signature, so the self-test's
         `goodAccepted` is `false` under the fallback. -/
def cmdVerifyCheck : IO UInt32 := do
  IO.println s!"verify:       {Bridge.verifyImplementationIdentifier ()}"
  let goodAccepted := Verify verifySelfTestPk verifySelfTestMsg verifySelfTestSig
  let tamperedRejected :=
    !(Verify verifySelfTestPk verifySelfTestMsgTampered verifySelfTestSig)
  if Bridge.isProductionVerify then
    if goodAccepted && tamperedRejected then
      IO.println "verify-grade: production — OK (functional self-test passed)"
      pure 0
    else
      IO.eprintln s!"FATAL: the verifier identifier reports production, but the \
                     Verify functional self-test FAILED (good-vector accepted: \
                     {goodAccepted}; tampered-vector rejected: {tamperedRejected}). \
                     The linked knomosis_verify_ecdsa adaptor is not routing \
                     correctly through Authority.Crypto.Verify (security-review F-2)."
      pure 1
  else
    IO.eprintln "FATAL: no production signature verifier linked (the \
                 Lean-opaque fallback rejects all signatures — \
                 fail-closed but non-functional).  Link the \
                 knomosis-verify-secp256k1 @[extern] binding before \
                 deploying (security-review F-2)."
    pure 1

/-- Audit-3.1: emit a single-line stderr warning at the start of
    every chain-touching subcommand if the binary is running with
    the Lean fallback hash and the operator did not explicitly opt
    in via `--allow-fallback-hash`.  Returns immediately on
    production-grade implementations. -/
def warnIfFallbackHash (allowFallback : Bool) : IO Unit := do
  if !isProductionHash && !allowFallback then
    IO.eprintln "WARN: running with non-production hash; \
                 pass --allow-fallback-hash to suppress this warning"

/-- Subcommand: `knomosis process LOG IN [OUT]`.  Loads `LOG` (truncating
    any partial tail), replays it, then processes each `SignedAction`
    in `IN`, appending log entries to `LOG`.  If `OUT` is provided,
    writes the final state hash to it. -/
def cmdProcess (logPath : System.FilePath) (inputPath : System.FilePath)
    (outputPath : Option System.FilePath)
    (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 := do
  let run := cfg.runtimeConfig deploymentId
  -- 1. Bootstrap: load existing log (if any), truncate partial tail.
  IO.println s!"bootstrapping from log {logPath}"
  match (← bootstrap run.policy cfg.genesis logPath deploymentId
            run.pricing) with
  | .error e =>
    IO.eprintln s!"bootstrap failed: {repr e}"
    pure 1
  | .ok (rs, frameErr?) =>
    if let some err := frameErr? then
      IO.eprintln s!"warning: truncated partial tail ({repr err})"
    IO.println s!"bootstrap OK ({rs.logIndex} entries)"
    -- Bootstrap succeeded, so the configuration is the log's: record it
    -- for every later command (`LogConfig.resolve`).
    cfg.writeSidecarsIfAbsent logPath
    -- 2. Read the input SignedAction stream.
    match (← readSignedActionsFromFile inputPath) with
    | .error e =>
      IO.eprintln s!"input parse failed: {repr e}"
      pure 1
    | .ok actions =>
      IO.println s!"processing {actions.length} action(s)"
      -- 3. Process each action.
      let (rs', results) ← processBatch rs actions
      let mut failures := 0
      let mut idx := 0
      for r in results do
        match r with
        | .ok pr =>
          IO.println s!"  [{idx}] OK ({pr.events.length} events)"
        | .error e =>
          IO.println s!"  [{idx}] FAIL ({repr e})"
          -- GP.6.2: surface a machine-parseable rejection token on
          -- stderr so the knomosis-host CommandKernel maps an
          -- exhausted-budget rejection to the wire-stable
          -- "InsufficientBudget" reason (OQ-GP-3) instead of a
          -- generic "exited with status N".  The `knomosis-reason: `
          -- prefix is the CommandKernel↔knomosis contract
          -- (docs/abi.md §10.2.2); base-admissibility failures emit
          -- no token (the host keeps its existing generic reason).
          match e with
          | .budgetRejected => IO.eprintln "knomosis-reason: InsufficientBudget"
          | .notAdmissible => pure ()
          failures := failures + 1
        idx := idx + 1
      -- 4. Print final hash.
      let finalHash := hashEncodable rs'.state
      IO.println s!"final state hash: {bytesHex finalHash}"
      -- 5. Optionally write hash to output file.
      if let some out := outputPath then
        IO.FS.writeBinFile out (ByteArray.mk finalHash.toList.toArray)
        IO.println s!"wrote final hash to {out}"
      if failures = 0 then pure 0 else pure 1

/-- Subcommand: `knomosis replay LOG`.  Replays `LOG` and prints the
    final state hash.  AR.2.6: `deploymentId` is threaded so the
    replay's admissibility check uses the same domain-separated
    signing input as the runtime that produced the log. -/
def cmdReplay (logPath : System.FilePath)
    (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 := do
  let run := cfg.runtimeConfig deploymentId
  IO.println s!"replaying log {logPath}"
  let (entries, _, frameErr?) ← readAllEntries logPath
  if let some err := frameErr? then
    IO.eprintln s!"warning: log has partial tail ({repr err})"
  IO.println s!"  parsed {entries.length} entries"
  match replayWith run.verify run.deploymentId run.policy cfg.genesis entries
          run.pricing with
  | .ok finalState =>
    IO.println s!"  final state hash: {bytesHex (hashEncodable finalState)}"
    pure 0
  | .error e =>
    IO.eprintln s!"  replay failed: {repr e}"
    pure 1

/-- Subcommand: `knomosis bootstrap LOG`.  Validates `LOG` parseability,
    truncates partial tails, and reports the final state.  AR.2.6:
    `deploymentId` is threaded into the `RuntimeState`. -/
def cmdBootstrap (logPath : System.FilePath)
    (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 := do
  let run := cfg.runtimeConfig deploymentId
  IO.println s!"bootstrapping from log {logPath}"
  match (← bootstrap run.policy cfg.genesis logPath deploymentId
            run.pricing) with
  | .error e =>
    IO.eprintln s!"bootstrap failed: {repr e}"
    pure 1
  | .ok (rs, frameErr?) =>
    if let some err := frameErr? then
      IO.eprintln s!"warning: truncated partial tail ({repr err})"
    IO.println s!"bootstrap OK"
    IO.println s!"  log index: {rs.logIndex}"
    IO.println s!"  prev hash: {bytesHex rs.prevHash}"
    IO.println s!"  state hash: {bytesHex (hashEncodable rs.state)}"
    pure 0

/-- Subcommand: `knomosis snapshot LOG SNAP_PATH`.  Replays `LOG`, then
    writes a snapshot to `SNAP_PATH`.  AR.2.6: `deploymentId` is
    threaded into the bootstrap step. -/
def cmdSnapshot (logPath : System.FilePath) (snapPath : System.FilePath)
    (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 := do
  let run := cfg.runtimeConfig deploymentId
  IO.println s!"taking snapshot from log {logPath}"
  match (← bootstrap run.policy cfg.genesis logPath deploymentId
            run.pricing) with
  | .error e =>
    IO.eprintln s!"bootstrap failed: {repr e}"
    pure 1
  | .ok (rs, _) =>
    let snap := takeSnapshot rs.state rs.prevHash rs.logIndex
    saveSnapshot snapPath snap
    IO.println s!"  state hash:  {bytesHex snap.stateHash}"
    IO.println s!"  log index:   {snap.logIndex}"
    IO.println s!"  wrote {snapPath}"
    pure 0

/-- Replay the first `idx` entries of the log and hand the log and the
    state reached to `k`.  The replay is `replayWith`, the check the
    `replay` command runs, so an exported state is one the runtime
    reached (`replayWith_ok_eq_runtimeReplay`): an entry that is not
    admissible, or whose recorded post-state hash differs, refuses the
    export (exit 1).  Exit 2 when `idx` is past the end of the log. -/
def withReplayedPrefix (cmd : String) (logPath : System.FilePath) (idx : Nat)
    (cfg : LogConfig) (deploymentId : ByteArray)
    (k : List LogEntry → ExtendedState → IO UInt32) : IO UInt32 := do
  let run := cfg.runtimeConfig deploymentId
  let (entries, _, frameErr?) ← readAllEntries logPath
  if let some err := frameErr? then
    IO.eprintln s!"warning: log has partial tail ({repr err})"
  if idx > entries.length then
    IO.eprintln s!"knomosis {cmd}: idx {idx} > log length {entries.length}"
    return 2
  match replayWith run.verify run.deploymentId run.policy cfg.genesis
          (entries.take idx) run.pricing with
  | .error e =>
    IO.eprintln s!"knomosis {cmd}: replay failed: {repr e}"
    return 1
  | .ok st => k entries st

/-- Subcommand: `knomosis replay-up-to LOG IDX`.  Replays the log
    prefix `entries[0..idx]` against the genesis state via
    `replayWith Verify deploymentId` and writes the resulting
    `commitExtendedState` output (32-byte hex, no `0x` prefix,
    terminated by `\n`) to stdout.

    **Purpose.**  The off-chain `knomosis-faultproof-observer` Rust
    crate's `SubprocessTruthOracle` shells out to this subcommand
    to obtain the canonical state commit at an arbitrary log
    index — closes the RH-G.4 plan deliverable that previously
    deferred the Lean side.

    **Exit codes.**
      * 0 — success; commit printed to stdout.
      * 2 — `idx` not a Nat OR `idx > entries.length`.
      * (Log read errors propagate as Lean IO exceptions, which
        the runtime translates to a non-zero exit; the precise
        code is platform-dependent.)

    **Idempotency / determinism.**  Pure replay over the log
    prefix; two invocations against the same log + idx produce
    the same commit byte-for-byte. -/
def cmdReplayUpTo (logPath : System.FilePath) (idxStr : String)
    (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 := do
  let some idx := idxStr.toNat?
    | IO.eprintln s!"knomosis replay-up-to: idx '{idxStr}' is not a Nat"
      return 2
  withReplayedPrefix "replay-up-to" logPath idx cfg deploymentId fun _ st => do
    -- Exactly 64 hex characters and a newline: the observer's
    -- `SubprocessTruthOracle` parses this output.
    IO.println (bytesHex (LegalKernel.FaultProof.commitExtendedState st))
    return 0

/-- Subcommand: `knomosis export-terminate-bundle LOG IDX
    [PREV_END END]`.

    Replays the log prefix `entries[0..idx]` to obtain the
    pre-state for the action at log index `idx`, decodes that
    action (via `entries[idx]`), and emits the canonical
    terminate-on-single-step bundle as a single line of JSON.

    Workstream SB: with the optional `PREV_END END` batch bounds,
    the JSON additionally carries the action's batch-inclusion
    binding — the bounds, the SMT key, the leaf commit, the
    signature the leaf binds, and the inclusion wire against the
    batch's actions root — everything the batched
    `terminateOnSingleStep` needs to authenticate the disputed
    action against the submitted record.

    The off-chain observer (`knomosis-faultproof-observer`) consumes
    this JSON to construct calldata for the L1 contract's
    `terminateOnSingleStep(uint256, uint8, bytes, uint64,
    CellProof[], bytes32)` entry point.

    Output: a single JSON object on stdout containing
    `action_kind`, `action_fields_hex`, `signer`,
    `expected_post_commit_hex`, and `cell_proofs` (an array of
    cell-proof objects).  See
    `LegalKernel/FaultProof/TerminateBundle.lean` for the
    canonical wire format.

    Exit codes:
    * 0 — success.
    * 1 — the log does not replay.
    * 2 — idx out of range, malformed bounds, or a setting that
      differs from the log's. -/
def cmdExportTerminateBundle (logPath : System.FilePath) (idxStr : String)
    (batchArgs? : Option (String × String))
    (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 := do
  let some idx := idxStr.toNat?
    | IO.eprintln s!"knomosis export-terminate-bundle: idx '{idxStr}' is not a Nat"
      return 2
  -- With batch bounds, the bundle also carries the action's inclusion
  -- proof against the batch's actions root (Workstream SB).
  let batchBounds? ← match batchArgs? with
    | none => pure none
    | some (prevEndStr, endStr) =>
      match prevEndStr.toNat?, endStr.toNat? with
      | some prevEnd, some endIdx => pure (some (prevEnd, endIdx))
      | _, _ =>
        IO.eprintln s!"knomosis export-terminate-bundle: batch bounds \
                      '{prevEndStr}' '{endStr}' are not Nats"
        return 2
  withReplayedPrefix "export-terminate-bundle" logPath idx cfg deploymentId
      fun entries preState => do
    let some entry := entries[idx]?
      | IO.eprintln s!"knomosis export-terminate-bundle: idx {idx} >= log length \
                      {entries.length}"
        return 2
    let batch? ← match batchBounds? with
      | none => pure none
      | some (prevEnd, endIdx) =>
        match LegalKernel.FaultProof.TerminateBundle.buildBatchBinding
            entries prevEnd endIdx idx with
        | some b => pure (some b)
        | none =>
          IO.eprintln s!"knomosis export-terminate-bundle: idx {idx} is \
                        not inside batch [{prevEnd}, {endIdx}) of a \
                        {entries.length}-entry log"
          return 2
    IO.println
      (LegalKernel.FaultProof.TerminateBundle.formatTerminateBundleJson
        s!"log[{idx}]"
        (LegalKernel.FaultProof.TerminateBundle.buildTerminateBundle preState entry idx)
        batch?)
    return 0

/-- Subcommand: `knomosis export-batch LOG PREV_END END`
    (Workstream SB).

    Emits the two values a batched `submitStateRoot` consumes for the
    batch covering log indices `[PREV_END, END)` — the post-state
    commit after the batch's last entry (`commitExtendedState` of the
    replayed state) and the batch's actions root
    (`FaultProof.actionsRoot`) — plus the bounds, as one JSON line.

    One log read, one prefix replay, one root fold: O(N + B·depth)
    for an N-entry log and a B-entry batch — never a per-index
    subprocess loop.

    Exit codes:
    * 0 — success.
    * 1 — the log does not replay.
    * 2 — malformed / out-of-range bounds, or a setting that differs
      from the log's. -/
def cmdExportBatch (logPath : System.FilePath) (prevEndStr endStr : String)
    (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 := do
  let some prevEnd := prevEndStr.toNat? | badBounds
  let some endIdx := endStr.toNat? | badBounds
  if prevEnd ≥ endIdx then
    IO.eprintln s!"knomosis export-batch: empty batch \
                  [{prevEnd}, {endIdx}) — END must exceed PREV_END"
    return 2
  withReplayedPrefix "export-batch" logPath endIdx cfg deploymentId
      fun entries postState => do
    IO.println
      (LegalKernel.FaultProof.TerminateBundle.formatBatchExportJson prevEnd endIdx
        (LegalKernel.FaultProof.commitExtendedState postState)
        (LegalKernel.FaultProof.actionsRoot prevEnd ((entries.take endIdx).drop prevEnd)))
    return 0
where
  /-- The exit for bounds that are not numbers. -/
  badBounds : IO UInt32 := do
    IO.eprintln s!"knomosis export-batch: bounds '{prevEndStr}' '{endStr}' are not Nats"
    return 2

/-- Subcommand: `knomosis export-action-proof LOG PREV_END END IDX`
    (Workstream SB).

    Emits the standalone batch-inclusion proof for the action at log
    index `IDX` within the batch `[PREV_END, END)`: the action's own
    wire data (kind, fields, signer, signature — the leaf binds all
    four) plus the compressed inclusion wire against the batch's
    actions root.

    NO replay and NO gas-pool check: the actions root is a function
    of the log entries alone (actions + signatures), never of the
    state, so this command is state-config-independent.

    Exit codes:
    * 0 — success.
    * 1 — log parse error.
    * 2 — malformed bounds, or `IDX` outside the batch. -/
def cmdExportActionProof (logPath : System.FilePath)
    (prevEndStr endStr idxStr : String) : IO UInt32 := do
  match prevEndStr.toNat?, endStr.toNat?, idxStr.toNat? with
  | some prevEnd, some endIdx, some idx =>
    let (entries, _, frameErr?) ← readAllEntries logPath
    if let some err := frameErr? then
      IO.eprintln s!"warning: log has partial tail ({repr err})"
    match LegalKernel.FaultProof.TerminateBundle.buildBatchBinding
        entries prevEnd endIdx idx with
    | none =>
      IO.eprintln s!"knomosis export-action-proof: idx {idx} is not inside \
                    batch [{prevEnd}, {endIdx}) of a {entries.length}-entry log"
      pure 2
    | some binding =>
      match entries[idx]? with
      | none =>
        IO.eprintln "knomosis export-action-proof: internal error (binding built but list access failed)"
        pure 1
      | some entry =>
        IO.println
          (LegalKernel.FaultProof.TerminateBundle.formatActionProofExportJson
            binding entry)
        pure 0
  | _, _, _ =>
    IO.eprintln s!"knomosis export-action-proof: arguments '{prevEndStr}' \
                  '{endStr}' '{idxStr}' are not Nats"
    pure 2

/-- Format a `WithdrawalProof` as a hex-encoded summary string —
    leaf bytes + index + 64 sibling hashes.  Suitable for piping to
    a Solidity test driver via stdout. -/
def formatWithdrawalProof (proof : LegalKernel.Bridge.WithdrawalProof) : String :=
  let leafHex := bytesHex proof.leaf
  let sibsHex := proof.siblings.toList.map bytesHex
  let lines :=
    s!"leaf    : {leafHex}\n" ++
    s!"index   : {proof.index}\n" ++
    s!"siblings:\n" ++
    String.join (sibsHex.map (fun s => s!"  {s}\n"))
  lines

/-- Subcommand: `knomosis withdrawal-proof SNAPSHOT_FILE WITHDRAWAL_ID`.
    Reads the snapshot file, extracts the withdrawal proof for the
    given id, and prints a hex-encoded summary to stdout.  Exits
    non-zero if the snapshot fails to load or the id is not in the
    snapshot's pending set. -/
def cmdWithdrawalProof (snapPath : System.FilePath) (idStr : String) :
    IO UInt32 := do
  match idStr.toNat? with
  | none =>
    IO.eprintln s!"withdrawal-proof: '{idStr}' is not a valid Nat"
    pure 2
  | some idx =>
    match (← loadSnapshot snapPath) with
    | .error e =>
      IO.eprintln s!"snapshot load failed: {repr e}"
      pure 1
    | .ok snap =>
      match LegalKernel.Bridge.extractProof snap idx with
      | none =>
        IO.eprintln s!"withdrawal-proof: id {idx} is not in snapshot's pending set"
        pure 1
      | some proof =>
        IO.println (formatWithdrawalProof proof)
        IO.println s!"root    : {bytesHex snap.bridgeWithdrawalRoot}"
        pure 0

set_option maxRecDepth 2048 in
/-- Print the CLI help text.  One `do` block of `println`s; it outgrew
    the default elaboration depth, hence the raised limit. -/
def cmdHelp : IO UInt32 := do
  IO.println "knomosis — Phase-5 runtime CLI"
  IO.println ""
  IO.println "Usage:"
  IO.println "  knomosis [GLOBAL_FLAGS] info"
  IO.println "  knomosis hash-check"
  IO.println "        (deployment gate: exit 0 iff a production-grade hash"
  IO.println "         is linked; exit 1 on the FNV-1a-64 fallback — F-1)"
  IO.println "  knomosis verify-check"
  IO.println "        (deployment gate: exit 0 iff a production-grade"
  IO.println "         signature verifier is linked; exit 1 on the"
  IO.println "         Lean-opaque fallback — F-2)"
  IO.println "  knomosis [GLOBAL_FLAGS] policy-table"
  IO.println "        (print the deployment policy table the genesis flags select:"
  IO.println "         its canonical encoding and PolicyTable.hash, the value a"
  IO.println "         deployment manifest records; keccak-linked binary only)"
  IO.println "  knomosis [GLOBAL_FLAGS] process          LOG IN [OUT]"
  IO.println "  knomosis [GLOBAL_FLAGS] replay           LOG"
  IO.println "  knomosis [GLOBAL_FLAGS] bootstrap        LOG"
  IO.println "  knomosis [GLOBAL_FLAGS] snapshot         LOG SNAP_PATH"
  IO.println "  knomosis [GLOBAL_FLAGS] withdrawal-proof SNAP_PATH ID"
  IO.println "  knomosis [GLOBAL_FLAGS] replay-up-to      LOG IDX"
  IO.println "  knomosis [GLOBAL_FLAGS] export-terminate-bundle LOG IDX [PREV_END END]"
  IO.println "  knomosis [GLOBAL_FLAGS] export-batch      LOG PREV_END END"
  IO.println "  knomosis [GLOBAL_FLAGS] export-action-proof LOG PREV_END END IDX"
  IO.println "  knomosis [GLOBAL_FLAGS] extract-events    --log LOG"
  IO.println "  knomosis gas-pool-demo"
  IO.println "  knomosis help"
  IO.println ""
  IO.println "Global flags:"
  IO.println "  --allow-fallback-hash"
  IO.println "        Suppress the WARN-on-startup line emitted when the binary"
  IO.println "        is running with the Lean fallback hash function (FNV-1a-64"
  IO.println "        padded to 32 bytes).  Use only for explicit test runs."
  IO.println "  --deployment-id <hex>"
  IO.println "        Domain-separation tag threaded into every signing input."
  IO.println "  --budget-policy bounded"
  IO.println "        Enable the per-actor epoch-budget admission gate (GP.6.2)."
  IO.println "        Refine with the three sub-flags below; omitting all four"
  IO.println "        keeps the deny-all genesis default (.bounded 0 1 0 0)."
  IO.println "  --free-tier <N>"
  IO.println "        Per-epoch budget floor a normalised actor cell is raised to."
  IO.println "  --action-cost <C>"
  IO.println "        Per-action budget debit (clamped to >= 1; default 1)."
  IO.println "  --current-epoch <E>"
  IO.println "        Base epoch index (default 0).  NOTE: a fresh actor is"
  IO.println "        granted the free tier only when the EFFECTIVE epoch is"
  IO.println "        >= 1 (an empty cell's last-seen epoch is 0 and is floored"
  IO.println "        only when strictly earlier than the effective epoch)."
  IO.println "  --epoch-length <N>"
  IO.println "        Admitted log entries per budget epoch (default 0 = no"
  IO.println "        advancement).  With N > 0 the effective epoch advances by"
  IO.println "        one every N admitted actions, lazily replenishing each"
  IO.println "        actor's free tier (OQ-GP-4, L2-action-clock).  Seeds the"
  IO.println "        genesis budget policy, which the state root commits to,"
  IO.println "        so replay and the fault-proof verifier reproduce every"
  IO.println "        epoch.  A non-default budget policy is persisted to the"
  IO.println "        `<LOG>.budgetcfg` sidecar; a log-touching command with a"
  IO.println "        different one is refused, and with no budget flag the"
  IO.println "        policy is read back."
  IO.println "  --gas-pool-eth-cap <N>"
  IO.println "        Enable the GP.7.4 unified-gas-pool genesis wiring with an"
  IO.println "        ETH-leg (resource 0) per-action drain cap of N.  Declares"
  IO.println "        gasPoolPolicy for gasPoolActor at genesis AND intersects"
  IO.println "        gasPoolAuthorityPolicy into the deployment policy, so a"
  IO.println "        pool-control key may sign only a capped transfer to the"
  IO.println "        sequencer (and no meta-action / off-leg / victim-sender)."
  IO.println "  --gas-pool-bold-cap <N>"
  IO.println "        The BOLD-leg (resource 1) per-action drain cap.  Supplying"
  IO.println "        EITHER gas-pool flag enables the wiring; a missing cap"
  IO.println "        defaults to 0 (that leg cannot drain).  The config is"
  IO.println "        persisted to a `<LOG>.gaspoolcfg` sidecar and cross-checked"
  IO.println "        on every log-touching command (it participates in the"
  IO.println "        log's post-state hashes), like the budget config."
  IO.println "  --wei-per-budget-unit-eth <N>"
  IO.println "        Enable GP.9.1 refund-on-exit at the ETH leg (resource 0):"
  IO.println "        the trusted weiPerBudgetUnit a `claimBudgetRefund` action is"
  IO.println "        pinned to (use the SAME rate the GP.5.1 deposit grant used)."
  IO.println "        Omitting it keeps refunds DISABLED at ETH (the fail-safe"
  IO.println "        default — a refund must then carry rate 0, a zero payout the"
  IO.println "        gate rejects)."
  IO.println "  --wei-per-budget-unit-bold <N>"
  IO.println "        The BOLD-leg (resource 1) refund rate (default 0: refunds"
  IO.println "        disabled there)."
  IO.println "  --budget-unit-price-eth <N>"
  IO.println "  --budget-unit-price-bold <N>"
  IO.println "        CB.6 mint price floor: the least gas a top-up pays per"
  IO.println "        budget unit minted on that leg (default 1; 0 is refused)."
  IO.println "  --max-refund-per-action-eth <N>"
  IO.println "  --max-refund-per-action-bold <N>"
  IO.println "        CB.6 cap on one claimBudgetRefund's payout on that leg"
  IO.println "        (default 0, which admits no refund: enabling refunds"
  IO.println "        takes a cap)."
  IO.println "        The six pricing values are persisted to a"
  IO.println "        `<LOG>.budgetpricingcfg` sidecar.  A log-touching command"
  IO.println "        with none of the six flags reads the price list back from"
  IO.println "        it; one with any of them must match it (they decide which"
  IO.println "        top-ups and refunds are admissible)."
  IO.println "  --amm-reserve"
  IO.println "        Enable the Workstream-SB AMM-reserve genesis wiring:"
  IO.println "        declares ammReservePolicy for ammReserveActor (ActorId 3)"
  IO.println "        at genesis AND intersects ammReserveAuthorityPolicy plus"
  IO.println "        reserveSwapBindingPolicy into the deployment policy, so"
  IO.println "        the reserve key can sign NOTHING (it is a pure"
  IO.println "        counterparty) and a user-signed reserveSwap (25) must"
  IO.println "        name its own"
  IO.println "        signer as `user` and the canonical reserve as its"
  IO.println "        counterparty.  Off by default (genesis unchanged)."
  IO.println "        Persisted to <LOG>.ammreservecfg; a later command on the"
  IO.println "        log without the flag reads the setting back."
  IO.println "  --genesis-key ACTOR:PUBKEYHEX"
  IO.println "        Register ACTOR's 33-byte SEC1-compressed secp256k1 key in"
  IO.println "        the genesis key registry (repeat once per actor).  With"
  IO.println "        none, no signer is registered and nothing is admissible."
  IO.println "        Persisted to <LOG>.genesiskeys; a later command on the log"
  IO.println "        must repeat the same keys or omit the flag, in which case"
  IO.println "        the registry is read back from the sidecar."
  IO.println ""
  IO.println "Where:"
  IO.println "  LOG       path to the append-only transition log."
  IO.println "  IN        path to a binary file of concatenated SignedAction CBE records."
  IO.println "  OUT       optional path to write the final state hash (32 bytes)."
  IO.println "  SNAP_PATH path to write or read the snapshot file."
  IO.println "  ID        a `WithdrawalId` (Nat) to look up in the snapshot."
  IO.println "  IDX       a `LogIndex` (Nat) for the replay-up-to subcommand."
  IO.println "  PREV_END  a batch's exclusive lower bound: the entry count already"
  IO.println "            covered by earlier submissions (Workstream SB).  The"
  IO.println "            batch covers log indices [PREV_END, END)."
  IO.println "  END       the batch's exclusive upper bound (= its covered entry"
  IO.println "            count, and the L1 record's index)."
  IO.println ""
  IO.println "See docs/abi.md for the on-disk and on-wire byte layouts."
  pure 0

/-- AR.2.6 / M-1.  Convert a hex character to its 0..15 nibble
    value, or `none` if non-hex.  Shared hex-decoding helper for
    the `--deployment-id` flag parsers in `Main` and `Replay`. -/
def hexCharToNibble (c : Char) : Option Nat :=
  if c ≥ '0' && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if c ≥ 'a' && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if c ≥ 'A' && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

/-- AR.2.6 / M-1.  Decode a hex string (no `0x` prefix; even-length;
    lowercase or uppercase) into a `ByteArray`.  Returns `none` on
    odd length or any non-hex character. -/
def decodeHexString (s : String) : Option ByteArray := Id.run do
  let cs := s.toList
  if cs.length % 2 ≠ 0 then return none
  let mut bytes : List UInt8 := []
  let mut idx : Nat := 0
  let csA := cs.toArray
  while idx < cs.length do
    let hi := hexCharToNibble (csA[idx]!)
    let lo := hexCharToNibble (csA[idx + 1]!)
    match hi, lo with
    | some h, some l => bytes := bytes ++ [(h * 16 + l).toUInt8]
    | _, _ => return none
    idx := idx + 2
  return some (ByteArray.mk bytes.toArray)

/-! ## `extract-events` subcommand (RH-D / WU GP.6.3)

The stdin/stdout streaming driver the off-chain
`knomosis-event-subscribe::SubprocessExtractor` shells out to.  The
wire protocol (per `docs/abi.md` §11 / the Rust extractor docstring):

  * **Request** (one per log frame): `8-byte BE seq ‖ 4-byte BE
    payload-length N ‖ N bytes` where the N bytes are a CBE-encoded
    `LogEntry` (the on-disk frame payload).
  * **Response**: `8-byte BE seq (echoed) ‖ 4-byte BE event-count K ‖
    K × (4-byte BE event-length ‖ Event.encode bytes)`.

The driver is *stateful*: it threads the running `ExtendedState` and
predecessor hash across requests, reconstructing each frame's post-
state via `extractEventsStepWith` (the production bridge-aware
admission path) so the emitted events are byte-identical to the
runtime's `Loop.processPure` output.  Clean stdin EOF at a frame
boundary terminates with exit 0; a replay/decode failure exits 1 (no
silent gaps — the Rust side treats the resulting EOF as an extractor
error and halts the daemon). -/

/-- Cap on a single request's payload length (16 MiB).  Defends the
    subprocess against a malformed producer claiming an enormous frame
    before any allocation. -/
def maxExtractFrameBytes : Nat := 16 * 1024 * 1024

-- The pure wire-framing helpers (`beU64` / `beU32` / `beToNat` /
-- `encodeExtractResponse`) live in `LegalKernel.Runtime.EventStream`
-- (a library module) so they are unit-testable; they are in scope
-- here via `open LegalKernel.Runtime`.

/-- Read exactly `need` bytes from `h`, looping over short reads.
    Returns `none` on a CLEAN EOF observed at a frame boundary (no
    bytes read yet), so the driver can terminate normally; throws on
    an EOF observed mid-frame (a truncated request). -/
partial def readExactOrEof (h : IO.FS.Stream) (need : Nat)
    (acc : ByteArray := ByteArray.empty) : IO (Option ByteArray) := do
  if acc.size ≥ need then
    return some acc
  let chunk ← h.read (USize.ofNat (need - acc.size))
  if chunk.size == 0 then
    if acc.size == 0 then
      return none
    else
      throw <| IO.userError
        s!"extract-events: stdin EOF after {acc.size}/{need} bytes (truncated request)"
  readExactOrEof h need (acc ++ chunk)

/-- The streaming request/response loop.  Threads `(state, prevHash,
    idx)` across stdin frames; returns the process exit code. -/
partial def extractEventsLoop
    (stdin stdout : IO.FS.Stream) (deploymentId : ByteArray)
    (policy : AuthorityPolicy) (pricing : BudgetPricing)
    (state : ExtendedState) (prevHash : ContentHash) (idx : Nat) : IO UInt32 := do
  match (← readExactOrEof stdin 12) with
  | none => return 0   -- clean EOF at a frame boundary: done.
  | some header =>
    let seq := beToNat header 0 8
    let len := beToNat header 8 4
    if len > maxExtractFrameBytes then
      IO.eprintln s!"extract-events: frame at seq {seq} claims {len} bytes (> {maxExtractFrameBytes} cap)"
      return 1
    match (← readExactOrEof stdin len) with
    | none =>
      IO.eprintln s!"extract-events: stdin EOF before payload at seq {seq} (expected {len} bytes)"
      return 1
    | some payload =>
      match LogEntry.decode payload.toList with
      | .error e =>
        IO.eprintln s!"extract-events: LogEntry decode failed at seq {seq}: {repr e}"
        return 1
      | .ok (entry, residual) =>
        if !residual.isEmpty then
          IO.eprintln s!"extract-events: {residual.length} trailing byte(s) in frame at seq {seq}"
          return 1
        else
          match extractEventsStepWith Verify deploymentId policy state prevHash entry idx
                  pricing with
          | .error err =>
            IO.eprintln s!"extract-events: replay failed at idx {idx} (seq {seq}): {repr err}"
            return 1
          | .ok (newState, events) =>
            -- Pure, unit-tested wire encoding (see EventStream).
            stdout.write (encodeExtractResponse seq events)
            stdout.flush
            extractEventsLoop stdin stdout deploymentId policy pricing
              newState (LogEntry.hash entry) (idx + 1)

/-- Subcommand: `knomosis extract-events --log LOG`.  Streams the
    deployment-facing `Event`s for each `LogEntry` frame supplied on
    stdin, in the wire format documented above.

    **State seed.**  Replay starts from `genesis` (the demo genesis +
    any configured budget policy) at `zeroHash` — the fresh-deployment
    case.  A snapshot-seeded deployment would need the seed threaded
    in (a future extension; the off-chain extractor today feeds frames
    from the start of the log).

    **Configuration.**  The `<LOG>` path names the log whose settings
    the replay runs under (`LogConfig.resolve`); the frames come from
    stdin.

    **Verification.**  Replay re-checks each signed action via the
    production `Verify` (real verifier at link time; the Lean-level
    opaque returns `false`, so the dev binary rejects signed frames —
    `lake test` exercises the verify-parameterised core with
    `mockVerify`). -/
def cmdExtractEvents (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 := do
  let run := cfg.runtimeConfig deploymentId
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  extractEventsLoop stdin stdout deploymentId run.policy
    run.pricing cfg.genesis zeroHash 0

/-- Parsed global-flag bundle.  Carries the boolean / optional flag
    values plus the residual argument list (with recognised global
    flags stripped) for the subcommand dispatcher.

    GP.6.2 adds the budget-policy flags (`--budget-policy bounded`,
    `--free-tier N`, `--action-cost C`, `--current-epoch E`) so the
    `knomosis-host` `CommandKernel` can configure the per-actor budget
    admission gate that GP.3.2 wired into `processSignedActionWith` /
    `replayWith`.  Without a budget flag the genesis budget policy
    stays at the `ExtendedState.empty` default (`.bounded 0 1 0`),
    preserving the pre-GP.6.2 behaviour byte-for-byte. -/
structure GlobalFlags where
  /-- `--allow-fallback-hash` present (suppress the fallback-hash
      startup warning). -/
  allowFallbackHash : Bool := false
  /-- `--deployment-id <hex>` decoded value, if supplied. -/
  deploymentId : Option ByteArray := none
  /-- Raw `--budget-policy <mode>` value, if supplied (the only
      recognised mode is `"bounded"`). -/
  budgetMode : Option String := none
  /-- `--free-tier <n>` value, if supplied and a valid `Nat`. -/
  freeTier : Option Nat := none
  /-- `--action-cost <n>` value, if supplied and a valid `Nat`. -/
  actionCost : Option Nat := none
  /-- `--current-epoch <n>` value, if supplied and a valid `Nat`. -/
  currentEpoch : Option Nat := none
  /-- `--epoch-length <n>` value (GP.6.2 epoch advancement): admitted
      log entries per budget epoch.  `none` / `0` disables
      advancement (the epoch stays at `currentEpoch`). -/
  epochLength : Option Nat := none
  /-- `--gas-pool-eth-cap <n>` value (GP.7.4): the ETH-leg (resource 0)
      per-action drain cap.  Supplying this OR `--gas-pool-bold-cap`
      enables the gas-pool genesis wiring (`gasPoolPolicy` declared for
      `gasPoolActor` + `gasPoolAuthorityPolicy` intersected into the
      deployment policy); a missing cap defaults to `0` (that leg cannot
      drain). -/
  gasPoolEthCap : Option Nat := none
  /-- `--gas-pool-bold-cap <n>` value (GP.7.4): the BOLD-leg (resource 1)
      per-action drain cap.  See `gasPoolEthCap`. -/
  gasPoolBoldCap : Option Nat := none
  /-- `--wei-per-budget-unit-eth <n>` value (GP.9.1): the trusted ETH-leg
      (resource 0) refund exchange rate the `claimBudgetRefund` admission
      gate pins each refund's `weiPerBudgetUnit` to.  `none` / `0` keeps
      refunds DISABLED at ETH (the fail-safe default); a deployment that
      offers refunds supplies the SAME rate its GP.5.1 deposit grant
      used. -/
  refundRateEth : Option Nat := none
  /-- `--wei-per-budget-unit-bold <n>` value (GP.9.1): the BOLD-leg
      (resource 1) refund exchange rate.  See `refundRateEth`. -/
  refundRateBold : Option Nat := none
  /-- `--budget-unit-price-eth <n>` value (CB.6): the least wei a
      top-up pays per budget unit minted on the ETH leg.  Default `1`;
      `0` is refused. -/
  mintPriceEth : Option Nat := none
  /-- `--budget-unit-price-bold <n>` value (CB.6): the BOLD-leg mint
      price.  See `mintPriceEth`. -/
  mintPriceBold : Option Nat := none
  /-- `--max-refund-per-action-eth <n>` value (CB.6): the most one
      `claimBudgetRefund` may pay out on the ETH leg.  Default `0`,
      which admits no refund, so enabling refunds takes a cap. -/
  refundCapEth : Option Nat := none
  /-- `--max-refund-per-action-bold <n>` value (CB.6): the BOLD-leg
      per-action refund cap.  See `refundCapEth`. -/
  refundCapBold : Option Nat := none
  /-- `--amm-reserve` presence (Workstream SB / GP.11.6): opt the
      deployment into the AMM-reserve genesis wiring — declare
      `ammReservePolicy` for `ammReserveActor`, intersect
      `ammReserveAuthorityPolicy` AND `reserveSwapBindingPolicy` into
      the deployment policy.  Off by default (the genesis stays
      byte-identical to the pre-SB one). -/
  ammReserveEnabled : Bool := false
  /-- `--genesis-key ACTOR:PUBKEYHEX` values, in command-line order:
      the genesis key registry (`GenesisKeySidecar`).  Without one, no
      signer is registered and no signed action is admissible. -/
  genesisKeySpecs : List String := []
  /-- First malformed numeric budget flag encountered, if any (e.g.
      `--free-tier ten`).  Recorded rather than silently dropped so
      `main` can FAIL loudly instead of running under a different
      budget config than the operator intended (which would also be
      persisted to the sidecar).  Mirrors the Rust host parser, which
      already rejects invalid numeric budget flags. -/
  budgetFlagError : Option String := none
  /-- Residual args with recognised global flags stripped. -/
  rest : List String := []

namespace GlobalFlags

/-- The genesis budget policy implied by the parsed flags, if any.

    A policy is assembled when `--budget-policy bounded` is supplied
    OR any of the four sub-flags is present (with `bounded` the only
    mode).  `BudgetPolicy.mkBounded` clamps `actionCost` to `>= 1`,
    matching the Lean smart constructor and the Rust mirror.

    A non-`"bounded"` `--budget-policy` value yields `none` (the
    operator is warned in `main` and the genesis default applies). -/
def budgetPolicy? (g : GlobalFlags) : Option BudgetPolicy :=
  match g.budgetMode with
  | some "bounded" =>
    some (BudgetPolicy.mkBounded (g.freeTier.getD 0) (g.actionCost.getD 1) (g.currentEpoch.getD 0)
      (g.epochLength.getD 0))
  | some _ => none
  | none =>
    if g.freeTier.isSome || g.actionCost.isSome || g.currentEpoch.isSome ||
        g.epochLength.isSome then
      some (BudgetPolicy.mkBounded (g.freeTier.getD 0) (g.actionCost.getD 1) (g.currentEpoch.getD 0)
      (g.epochLength.getD 0))
    else
      none

/-- The deployment's opt-in gas-pool config implied by the flags
    (GP.7.4).  `some ⟨ethCap, boldCap⟩` when EITHER `--gas-pool-eth-cap`
    or `--gas-pool-bold-cap` is supplied (a missing cap defaults to `0`,
    i.e. that leg cannot drain); `none` when neither is supplied (the gas
    pool is disabled, preserving the pre-GP.7.4 genesis byte-for-byte). -/
def gasPoolConfig? (g : GlobalFlags) : Option Bridge.GasPoolConfig :=
  match g.gasPoolEthCap, g.gasPoolBoldCap with
  | none, none => none
  | _, _ =>
    some { maxDrainPerActionEth := g.gasPoolEthCap.getD 0
         , maxDrainPerActionBold := g.gasPoolBoldCap.getD 0 }

/-- `true` iff a `--budget-policy` value other than `"bounded"` was
    supplied (used to emit an operator warning). -/
def hasUnknownBudgetMode (g : GlobalFlags) : Bool :=
  match g.budgetMode with
  | some m => m != "bounded"
  | none => false

/-- The budget price list the flags give, if any of the six pricing
    flags is present (GP.9.1, CB.6).  A missing refund rate or cap is `0`
    (refunds off on that leg), a missing mint price is `1`; a zero mint
    price is an error. -/
def pricing? (g : GlobalFlags) : Except String (Option BudgetPricing) :=
  if g.refundRateEth.isSome || g.refundRateBold.isSome || g.mintPriceEth.isSome ||
      g.mintPriceBold.isSome || g.refundCapEth.isSome || g.refundCapBold.isSome then
    some <$> BudgetPricing.ofFlags
      (g.refundRateEth.getD 0) (g.refundRateBold.getD 0)
      (g.mintPriceEth.getD 1) (g.mintPriceBold.getD 1)
      (g.refundCapEth.getD 0) (g.refundCapBold.getD 0)
  else
    .ok none

/-- The log settings the flags give; a setting without a flag is absent,
    for `LogConfig.resolve` to read back.  An error names a malformed or
    repeated `--genesis-key`, or a zero mint price: running under another
    configuration than the operator meant would also persist it. -/
def logConfig (g : GlobalFlags) : Except String LogConfig := do
  return { budgetPolicy := g.budgetPolicy?
           gasPool      := g.gasPoolConfig?
           ammReserve   := if g.ammReserveEnabled then some {} else none
           pricing      := ← g.pricing?
           genesisKeys  := ← GenesisKeySidecar.parseEntries g.genesisKeySpecs }

end GlobalFlags

/-- GP.6.2: record a numeric budget flag into the flag bundle, or note
    a parse error.  On a valid `Nat` the `setter` stamps the parsed
    value; on a malformed value (e.g. `--free-tier ten`) the error is
    recorded in `budgetFlagError` (the first one is kept) so `main` can
    fail loudly rather than silently running under a defaulted budget
    config.  Mirrors the Rust host's strict numeric-flag parsing. -/
def recordNatFlag (g : GlobalFlags) (flag n : String)
    (setter : GlobalFlags → Nat → GlobalFlags) : GlobalFlags :=
  match n.toNat? with
  | some v => setter g v
  | none =>
    let msg := s!"{flag} expects a non-negative integer, got '{n}'"
    { g with budgetFlagError := g.budgetFlagError.orElse (fun _ => some msg) }

/-- Pre-parse global flags from the argument list.  Returns the
    [`GlobalFlags`] bundle (flag values + residual args).
    Audit-3.1 introduced `--allow-fallback-hash`; AR.2.6 added
    `--deployment-id <hex>`; GP.6.2 adds the budget-policy flags.

    Recognised global flags are stripped from anywhere in the
    argument list (the dispatcher matches the residual `rest`), so
    they may appear before or after the subcommand. -/
def parseGlobalFlags (args : List String) : GlobalFlags :=
  let rec go (xs : List String) : GlobalFlags :=
    match xs with
    | [] => {}
    | "--allow-fallback-hash" :: rest => { go rest with allowFallbackHash := true }
    | "--deployment-id" :: hex :: rest => { go rest with deploymentId := decodeHexString hex }
    | "--budget-policy" :: mode :: rest => { go rest with budgetMode := some mode }
    | "--free-tier" :: n :: rest => recordNatFlag (go rest) "--free-tier" n (fun g v => { g with freeTier := some v })
    | "--action-cost" :: n :: rest => recordNatFlag (go rest) "--action-cost" n (fun g v => { g with actionCost := some v })
    | "--current-epoch" :: n :: rest => recordNatFlag (go rest) "--current-epoch" n (fun g v => { g with currentEpoch := some v })
    | "--epoch-length" :: n :: rest => recordNatFlag (go rest) "--epoch-length" n (fun g v => { g with epochLength := some v })
    | "--gas-pool-eth-cap" :: n :: rest => recordNatFlag (go rest) "--gas-pool-eth-cap" n (fun g v => { g with gasPoolEthCap := some v })
    | "--gas-pool-bold-cap" :: n :: rest => recordNatFlag (go rest) "--gas-pool-bold-cap" n (fun g v => { g with gasPoolBoldCap := some v })
    | "--wei-per-budget-unit-eth" :: n :: rest => recordNatFlag (go rest) "--wei-per-budget-unit-eth" n (fun g v => { g with refundRateEth := some v })
    | "--wei-per-budget-unit-bold" :: n :: rest => recordNatFlag (go rest) "--wei-per-budget-unit-bold" n (fun g v => { g with refundRateBold := some v })
    | "--budget-unit-price-eth" :: n :: rest => recordNatFlag (go rest) "--budget-unit-price-eth" n (fun g v => { g with mintPriceEth := some v })
    | "--budget-unit-price-bold" :: n :: rest => recordNatFlag (go rest) "--budget-unit-price-bold" n (fun g v => { g with mintPriceBold := some v })
    | "--max-refund-per-action-eth" :: n :: rest => recordNatFlag (go rest) "--max-refund-per-action-eth" n (fun g v => { g with refundCapEth := some v })
    | "--max-refund-per-action-bold" :: n :: rest => recordNatFlag (go rest) "--max-refund-per-action-bold" n (fun g v => { g with refundCapBold := some v })
    | "--amm-reserve" :: rest => { go rest with ammReserveEnabled := true }
    | "--genesis-key" :: spec :: rest =>
      let g := go rest
      { g with genesisKeySpecs := spec :: g.genesisKeySpecs }
    | x :: rest =>
      let g := go rest
      { g with rest := x :: g.rest }
  go args

/-- AR.2.6 / M-1.  Emit a stderr warning when `--deployment-id` is
    absent.  The dev-mode `knomosis` binary continues to use the
    empty sentinel, but the operator is nudged to wire up a
    production deploymentId. -/
def warnIfNoDeploymentId (did : Option ByteArray) : IO Unit :=
  match did with
  | some _ => pure ()
  | none =>
    IO.eprintln
      "warning: --deployment-id <hex> not supplied; using empty sentinel (dev mode)"

/-- The log path a subcommand reads or writes, if it takes one: the
    subcommands whose genesis must match the log's. -/
def logPathOf? : List String → Option String
  | "process" :: log :: _ :: _ => some log
  | ["replay", log] | ["bootstrap", log] | ["snapshot", log, _] => some log
  | "replay-up-to" :: log :: _ => some log
  | "export-terminate-bundle" :: log :: _ => some log
  | "export-batch" :: log :: _ => some log
  | ["extract-events", "--log", log] => some log
  | _ => none

/-- The Phase-5 `knomosis` runtime CLI's entry point.  Dispatches on the
    first argument; falls through to `cmdHelp` on missing / unknown
    subcommands.  Global flags are pre-parsed before the subcommand
    dispatcher (Audit-3.1 + AR.2.6). -/
def main (args : List String) : IO UInt32 := do
  let flags := parseGlobalFlags args
  -- GP.6.2: a malformed numeric budget flag (e.g. `--free-tier ten`)
  -- is a hard error, not a silently-ignored default — running under
  -- the wrong budget config would also persist that config to the
  -- sidecar.  Mirrors the Rust host's strict numeric-flag parsing.
  match flags.budgetFlagError with
  | some msg =>
    IO.eprintln s!"error: {msg}"
    return 2
  | none => pure ()
  let given ← match flags.logConfig with
    | .error msg =>
      IO.eprintln s!"error: {msg}"
      return 2
    | .ok c => pure c
  -- On a log-touching subcommand the settings are the log's: a flag must
  -- agree with its sidecar, and a setting without a flag is read back.
  let cfg ← match logPathOf? flags.rest with
    | none => pure given
    | some log =>
      match ← given.resolve (System.FilePath.mk log) with
      | .error msg =>
        IO.eprintln s!"error: {msg}"
        return 2
      | .ok c => pure c
  let allowFallbackHash := flags.allowFallbackHash
  let depId? := flags.deploymentId
  let depId : ByteArray := depId?.getD ByteArray.empty
  if flags.hasUnknownBudgetMode then
    IO.eprintln
      "warning: --budget-policy accepts only 'bounded'; ignoring unrecognised value (using genesis default budget policy)"
  match flags.rest with
  | [] => cmdHelp
  | ["info"] => cmdInfo
  | ["policy-table"] => cmdPolicyTable cfg.policyTable allowFallbackHash
  | ["hash-check"] => cmdHashCheck
  | ["verify-check"] => cmdVerifyCheck
  | ["help"] => cmdHelp
  | ["gas-pool-demo"] => do
    -- GP.7.4 worked deployment: runs the unified-gas-pool example
    -- end-to-end (genesis wiring → ETH + BOLD deposits → dual sequencer
    -- claim → log persist → replay round-trip).  Self-contained: it
    -- uses the example's own deterministic demo crypto + a fixed
    -- deployment id, so the global crypto / budget flags don't apply.
    warnIfFallbackHash allowFallbackHash
    Deployments.Examples.GasPoolExample.runGasPoolExample
  | "process" :: log :: inp :: tail =>
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    let out := match tail with
      | []      => none
      | o :: _  => some (System.FilePath.mk o)
    cmdProcess (System.FilePath.mk log) (System.FilePath.mk inp) out cfg depId
  | ["replay", log]   => do
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    cmdReplay (System.FilePath.mk log) cfg depId
  | ["bootstrap", log] => do
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    cmdBootstrap (System.FilePath.mk log) cfg depId
  | ["snapshot", log, snap] => do
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    cmdSnapshot (System.FilePath.mk log) (System.FilePath.mk snap) cfg depId
  | ["withdrawal-proof", snap, idStr] => do
    warnIfFallbackHash allowFallbackHash
    cmdWithdrawalProof (System.FilePath.mk snap) idStr
  | ["replay-up-to", log, idxStr] => do
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    cmdReplayUpTo (System.FilePath.mk log) idxStr cfg depId
  | ["export-terminate-bundle", log, idxStr] => do
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    cmdExportTerminateBundle (System.FilePath.mk log) idxStr none cfg depId
  | ["export-terminate-bundle", log, idxStr, prevEndStr, endStr] => do
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    cmdExportTerminateBundle (System.FilePath.mk log) idxStr
      (some (prevEndStr, endStr)) cfg depId
  | ["export-batch", log, prevEndStr, endStr] => do
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    cmdExportBatch (System.FilePath.mk log) prevEndStr endStr cfg depId
  | ["export-action-proof", log, prevEndStr, endStr, idxStr] => do
    warnIfFallbackHash allowFallbackHash
    cmdExportActionProof (System.FilePath.mk log) prevEndStr endStr idxStr
  | ["extract-events", "--log", _] => do
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    cmdExtractEvents cfg depId
  | _ => do
    IO.eprintln "knomosis: unrecognised arguments; try `knomosis help`."
    pure 2
