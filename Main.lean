-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel
import LegalKernel.Runtime.HexFormat
import Deployments.Examples.GasPoolExample

/-!
Phase-5 `knomosis` runtime CLI.

The Phase-5 / Workstream-D binary multiplexes its subcommands via
its first argument (plus the `help` alias):

  * `knomosis info`         — print the kernel build tag.
  * `knomosis serve [--read-only] LOG`
                        — hold `LOG`'s state in memory and answer framed
                          requests on stdin with frames on stdout
                          (`Runtime/Serve.lean`, `docs/abi.md` §8.2).
  * `knomosis replay LOG`   — replay `LOG` against the empty genesis state
                          using the `unrestricted` policy and print the
                          final state root.  Equivalent to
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
  * `knomosis policy-table` — print the deployment's policy table and hash.
  * `knomosis genesis-root` — print the state root before the first action,
                          under the genesis flags given.
  * `knomosis gas-pool-demo`  (Workstream GP.7.4)
                        — run the worked unified-gas-pool deployment
                          end-to-end (genesis wiring → ETH and BOLD
                          deposits → sequencer claim → log persist →
                          replay round-trip).
                          Self-contained; uses the example's demo crypto.
  * `knomosis help`         — show the per-subcommand usage text.

The CLI uses the `unrestricted` `AuthorityPolicy` (every signer can
issue every action) and an empty genesis state — sufficient for
demoing the end-to-end flow without committing to a particular
deployment's authority configuration.  Production deployments wire
their own `policy` via a Lean-level configuration module.

Genesis Plan §12 WU 5.1 acceptance criteria:

  * "single transfer round-trip" — exercised by `knomosis serve` in
    `runtime/knomosis-l1-ingest/tests/lean_budget_over_wire.rs`.
  * "log-replay produces matching post-state hashes" — exercised by
    `knomosis replay` on the same log file, comparing against the
    root `knomosis serve` answers.
-/

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Runtime
open LegalKernel.Runtime.HexFormat
open LegalKernel.Encoding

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

/-- Whether `command` may print a hash that goes into a deployment.  Only a
    keccak-linked binary may, or one told to with `--allow-fallback-hash`. -/
def mayPrintHash (command : String) (allowFallbackHash : Bool) : IO Bool := do
  if Bridge.isKeccak256Linked then return true
  if allowFallbackHash then
    IO.eprintln s!"warning: FNV fallback hash; what {command} prints must not go into a deployment"
    return true
  IO.eprintln s!"error: {command} needs the keccak-256 hash adaptor; this binary runs the FNV fallback (--allow-fallback-hash to print anyway)"
  return false

/-- `knomosis genesis-root [genesis flags]`: print the state root of the
    ledger before its first action, which the L1 claim chain is deployed
    with (`KNOMOSIS_GENESIS_STATE_COMMIT`). -/
def cmdGenesisRoot (genesis : ExtendedState) (allowFallbackHash : Bool) : IO UInt32 := do
  unless ← mayPrintHash "genesis-root" allowFallbackHash do return 1
  IO.println s!"0x{bytesHex (FaultProof.commitExtendedState genesis)}"
  return 0

/-- `knomosis policy-table [genesis flags]`: print the deployment's
    policy table (PT.2) as its canonical encoding and its
    `PolicyTable.hash`, the value a deployment manifest records.  The
    hash is keccak-256 only on a keccak-linked binary; on the FNV
    fallback the command refuses unless `--allow-fallback-hash` is given
    (tests), and then marks the hash as not for a manifest. -/
def cmdPolicyTable (t : PolicyTable) (allowFallbackHash : Bool) : IO UInt32 := do
  unless ← mayPrintHash "policy-table" allowFallbackHash do return 1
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

/-- Read the log and hand its entries to `k`.  Warns about a torn append
    at its end, which is not part of the log; refuses a log with any other
    bad frame (exit 1). -/
def withLogEntries (cmd : String) (logPath : System.FilePath)
    (k : List LogEntry → IO UInt32) : IO UInt32 := do
  match ← readAllEntries logPath with
  | .error c =>
    IO.eprintln s!"knomosis {cmd}: log refused at byte {c.offset}: {repr c.error}"
    return 1
  | .ok (entries, _, torn?) =>
    if let some err := torn? then
      IO.eprintln s!"warning: log has partial tail ({repr err})"
    k entries

/-- Subcommand: `knomosis replay LOG`.  Replays `LOG` and prints the
    final state root.  AR.2.6: `deploymentId` is threaded so the
    replay's admissibility check uses the same domain-separated
    signing input as the runtime that produced the log. -/
def cmdReplay (logPath : System.FilePath)
    (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 := do
  let run := cfg.runtimeConfig deploymentId
  IO.println s!"replaying log {logPath}"
  withLogEntries "replay" logPath fun entries => do
  IO.println s!"  parsed {entries.length} entries"
  match replayWith run.verify run.deploymentId run.policy cfg.genesis entries with
  | .ok finalState =>
    IO.println s!"  final state root: {bytesHex finalState.root}"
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
  match (← bootstrap run.policy cfg.genesis logPath deploymentId) with
  | .error e =>
    IO.eprintln s!"bootstrap failed: {repr e}"
    pure 1
  | .ok (rs, frameErr?) =>
    if let some err := frameErr? then
      IO.eprintln s!"warning: truncated partial tail ({repr err})"
    IO.println s!"bootstrap OK"
    IO.println s!"  log index: {rs.logIndex}"
    IO.println s!"  prev hash: {bytesHex rs.prevHash}"
    IO.println s!"  state root: {bytesHex rs.root}"
    pure 0

/-- Subcommand: `knomosis snapshot LOG SNAP_PATH`.  Replays `LOG`, then
    writes a snapshot to `SNAP_PATH`.  AR.2.6: `deploymentId` is
    threaded into the bootstrap step. -/
def cmdSnapshot (logPath : System.FilePath) (snapPath : System.FilePath)
    (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 := do
  let run := cfg.runtimeConfig deploymentId
  IO.println s!"taking snapshot from log {logPath}"
  match (← bootstrap run.policy cfg.genesis logPath deploymentId) with
  | .error e =>
    IO.eprintln s!"bootstrap failed: {repr e}"
    pure 1
  | .ok (rs, _) =>
    let snap := takeSnapshot rs.toCommittedState rs.prevHash rs.logIndex
    saveSnapshot snapPath snap
    IO.println s!"  state root:  {bytesHex snap.stateHash}"
    IO.println s!"  log index:   {snap.logIndex}"
    IO.println s!"  wrote {snapPath}"
    pure 0

/-- The subcommand that asks one question of a log (`Runtime.LogQuery`),
    by name and arguments; an error on an argument that is not a number,
    `none` on any other command line. -/
def parseLogQuery : List String → Option (Except String (String × String × LogQuery))
  | "replay-up-to" :: log :: args =>
    build "replay-up-to" log args fun
      | [idx] => some (.stateRoot idx)
      | _ => none
  | _ => none
where
  /-- Read the arguments as numbers and build the question. -/
  build (cmd log : String) (args : List String) (question : List Nat → Option LogQuery) :
      Option (Except String (String × String × LogQuery)) :=
    match args.mapM String.toNat? with
    | some idxs => (question idxs).map fun q => .ok (cmd, log, q)
    | none => some (.error s!"knomosis {cmd}: arguments {args} are not Nats")

/-- Subcommand `replay-up-to LOG IDX`: answer one question about the log
    as one line on stdout, the text `knomosis serve` replies with.  Exit 1
    if the log does not replay, 2 if the index is outside it. -/
def cmdLogQuery (cmd : String) (logPath : System.FilePath) (q : LogQuery)
    (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 :=
  withLogEntries cmd logPath fun entries => do
  -- One question, so nothing is kept for the next.
  let history : History := { genesis := cfg.genesis, interval := 0, entries := entries.toArray }
  match q.answer (cfg.runtimeConfig deploymentId) history with
  | .ok (text, _) =>
    IO.println text
    return 0
  | .error e =>
    IO.eprintln s!"knomosis {cmd}: {e.message}"
    return match e with
      | .replay _ => 1
      | .outOfRange _ => 2

/-- Subcommand: `knomosis serve [--read-only] LOG`: hold the log's state
    in memory and answer framed requests on stdin with frames on stdout,
    until stdin ends (`Runtime.Serve`; docs/abi.md §8.2).  With
    `--read-only`, answer questions about a log another process writes. -/
def cmdServe (logPath : System.FilePath) (readOnly : Bool)
    (cfg : LogConfig) (deploymentId : ByteArray) : IO UInt32 := do
  let run := cfg.runtimeConfig deploymentId
  let input ← IO.getStdin
  let output ← IO.getStdout
  if readOnly then
    Serve.run input output (← Serve.openFollower run cfg.genesis logPath)
  else
    match ← Serve.openWriter run cfg.genesis logPath with
    | .error e =>
      IO.eprintln s!"knomosis serve: {e}"
      return 1
    | .ok server =>
      -- The log replayed, so the configuration is the log's: record it for
      -- every later command (`LogConfig.resolve`).
      cfg.writeSidecarsIfAbsent logPath
      Serve.run input output server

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
  IO.println "  knomosis [GLOBAL_FLAGS] genesis-root"
  IO.println "        (print the state root before the first action, which the L1"
  IO.println "         claim chain is deployed with; keccak-linked binary only)"
  IO.println "  knomosis [GLOBAL_FLAGS] serve [--read-only] LOG"
  IO.println "        (hold the log's state in memory and answer framed requests"
  IO.println "         on stdin with frames on stdout, docs/abi.md section 8.2;"
  IO.println "         --read-only follows a log another process writes)"
  IO.println "  knomosis [GLOBAL_FLAGS] replay           LOG"
  IO.println "  knomosis [GLOBAL_FLAGS] bootstrap        LOG"
  IO.println "  knomosis [GLOBAL_FLAGS] snapshot         LOG SNAP_PATH"
  IO.println "  knomosis [GLOBAL_FLAGS] withdrawal-proof SNAP_PATH ID"
  IO.println "  knomosis [GLOBAL_FLAGS] replay-up-to      LOG IDX"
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
  IO.println "  --action-cost <N>"
  IO.println "        Budget units every action costs its signer (default 1; 0 is"
  IO.println "        refused).  One unit is one gwei of prepaid ETH.  Part of the"
  IO.println "        genesis state: a cost other than 1 is persisted to the"
  IO.println "        `<LOG>.actioncost` sidecar, a log-touching command with a"
  IO.println "        different one is refused, and without the flag the cost is"
  IO.println "        read back."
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

/-- The streaming request/response loop.  Threads `(cs, prevHash,
    idx)` across stdin frames; returns the process exit code. -/
partial def extractEventsLoop
    (stdin stdout : IO.FS.Stream) (deploymentId : ByteArray)
    (policy : AuthorityPolicy)
    (cs : CommittedState) (prevHash : ContentHash) (idx : Nat) : IO UInt32 := do
  match (← Serve.readExactOrEof stdin 12) with
  | none => return 0   -- clean EOF at a frame boundary: done.
  | some header =>
    let seq := beToNat header 0 8
    let len := beToNat header 8 4
    if len > maxExtractFrameBytes then
      IO.eprintln s!"extract-events: frame at seq {seq} claims {len} bytes (> {maxExtractFrameBytes} cap)"
      return 1
    match (← Serve.readExactOrEof stdin len) with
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
          match extractEventsStepWith Verify deploymentId policy cs prevHash entry idx with
          | .error err =>
            IO.eprintln s!"extract-events: replay failed at idx {idx} (seq {seq}): {repr err}"
            return 1
          | .ok (next, events) =>
            -- Pure, unit-tested wire encoding (see EventStream).
            stdout.write (encodeExtractResponse seq events)
            stdout.flush
            extractEventsLoop stdin stdout deploymentId policy
              next (LogEntry.hash entry) (idx + 1)

/-- Subcommand: `knomosis extract-events --log LOG`.  Streams the
    deployment-facing `Event`s for each `LogEntry` frame supplied on
    stdin, in the wire format documented above.

    **State seed.**  Replay starts from `genesis` (the demo genesis +
    any configured action cost) at `zeroHash` — the fresh-deployment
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
    (.of cfg.genesis) zeroHash 0

/-- Parsed global-flag bundle.  Carries the boolean / optional flag
    values plus the residual argument list (with recognised global
    flags stripped) for the subcommand dispatcher. -/
structure GlobalFlags where
  /-- `--allow-fallback-hash` present (suppress the fallback-hash
      startup warning). -/
  allowFallbackHash : Bool := false
  /-- `--deployment-id <hex>` decoded value, if supplied. -/
  deploymentId : Option ByteArray := none
  /-- `--action-cost <n>` value, if supplied and a valid `Nat`. -/
  actionCost : Option Nat := none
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
  /-- The first malformed numeric flag, if any (`--action-cost ten`).
      `main` refuses it: running under another configuration than the
      operator meant would also persist it. -/
  numericFlagError : Option String := none
  /-- Residual args with recognised global flags stripped. -/
  rest : List String := []

namespace GlobalFlags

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

/-- The log settings the flags give; a setting without a flag is absent,
    for `LogConfig.resolve` to read back.  An error names a malformed or
    repeated `--genesis-key`, or a zero action cost: running under another
    configuration than the operator meant would also persist it. -/
def logConfig (g : GlobalFlags) : Except String LogConfig := do
  if g.actionCost = some 0 then
    throw "--action-cost must be at least 1"
  return { actionCost   := g.actionCost
           gasPool      := g.gasPoolConfig?
           ammReserve   := if g.ammReserveEnabled then some {} else none
           genesisKeys  := ← GenesisKeySidecar.parseEntries g.genesisKeySpecs }

end GlobalFlags

/-- Record a numeric flag: `setter` stamps a valid value, and the first
    malformed one is kept in `numericFlagError` for `main` to refuse. -/
def recordNatFlag (g : GlobalFlags) (flag n : String)
    (setter : GlobalFlags → Nat → GlobalFlags) : GlobalFlags :=
  match n.toNat? with
  | some v => setter g v
  | none =>
    let msg := s!"{flag} expects a non-negative integer, got '{n}'"
    { g with numericFlagError := g.numericFlagError.orElse (fun _ => some msg) }

/-- Pre-parse global flags from the argument list.  Returns the
    [`GlobalFlags`] bundle (flag values + residual args).
    Audit-3.1 introduced `--allow-fallback-hash`; AR.2.6 added
    `--deployment-id <hex>`.

    Recognised global flags are stripped from anywhere in the
    argument list (the dispatcher matches the residual `rest`), so
    they may appear before or after the subcommand. -/
def parseGlobalFlags (args : List String) : GlobalFlags :=
  let rec go (xs : List String) : GlobalFlags :=
    match xs with
    | [] => {}
    | "--allow-fallback-hash" :: rest => { go rest with allowFallbackHash := true }
    | "--deployment-id" :: hex :: rest => { go rest with deploymentId := decodeHexString hex }
    | "--action-cost" :: n :: rest => recordNatFlag (go rest) "--action-cost" n (fun g v => { g with actionCost := some v })
    | "--gas-pool-eth-cap" :: n :: rest => recordNatFlag (go rest) "--gas-pool-eth-cap" n (fun g v => { g with gasPoolEthCap := some v })
    | "--gas-pool-bold-cap" :: n :: rest => recordNatFlag (go rest) "--gas-pool-bold-cap" n (fun g v => { g with gasPoolBoldCap := some v })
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
  | ["replay", log] | ["bootstrap", log] | ["snapshot", log, _] => some log
  | "replay-up-to" :: log :: _ => some log
  | ["serve", log] | ["serve", "--read-only", log] => some log
  | ["extract-events", "--log", log] => some log
  | _ => none

/-- The Phase-5 `knomosis` runtime CLI's entry point.  Dispatches on the
    first argument; falls through to `cmdHelp` on missing / unknown
    subcommands.  Global flags are pre-parsed before the subcommand
    dispatcher (Audit-3.1 + AR.2.6). -/
def main (args : List String) : IO UInt32 := do
  let flags := parseGlobalFlags args
  match flags.numericFlagError with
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
  match flags.rest with
  | [] => cmdHelp
  | ["info"] => cmdInfo
  | ["policy-table"] => cmdPolicyTable cfg.policyTable allowFallbackHash
  | ["genesis-root"] => cmdGenesisRoot cfg.genesis allowFallbackHash
  | ["hash-check"] => cmdHashCheck
  | ["verify-check"] => cmdVerifyCheck
  | ["help"] => cmdHelp
  | ["gas-pool-demo"] => do
    -- GP.7.4 worked deployment: runs the unified-gas-pool example
    -- end-to-end (genesis wiring → ETH and BOLD deposits → sequencer
    -- claim → log persist → replay round-trip).  Self-contained: it
    -- uses the example's own deterministic demo crypto + a fixed
    -- deployment id, so the global crypto and cost flags don't apply.
    warnIfFallbackHash allowFallbackHash
    Deployments.Examples.GasPoolExample.runGasPoolExample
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
  | ["serve", "--read-only", log] => do
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    cmdServe (System.FilePath.mk log) true cfg depId
  | ["serve", log] => do
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    cmdServe (System.FilePath.mk log) false cfg depId
  | ["extract-events", "--log", _] => do
    warnIfFallbackHash allowFallbackHash
    warnIfNoDeploymentId depId?
    cmdExtractEvents cfg depId
  | args =>
    match parseLogQuery args with
    | some (.ok (cmd, log, q)) =>
      warnIfFallbackHash allowFallbackHash
      warnIfNoDeploymentId depId?
      cmdLogQuery cmd (System.FilePath.mk log) q cfg depId
    | some (.error msg) =>
      IO.eprintln msg
      return 2
    | none =>
      IO.eprintln "knomosis: unrecognised arguments; try `knomosis help`."
      return 2
