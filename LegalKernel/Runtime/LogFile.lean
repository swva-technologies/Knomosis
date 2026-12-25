-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.LogFile — append-only log file format and IO.

Phase 5 WU 5.2 + WU 5.3.  The runtime's persistent transition log is
an append-only file of framed `LogEntry` records (Genesis Plan §8.7).
Each entry chains to the previous via `prevHash`, making the log
tamper-evident.

Frame layout (20 + N bytes per record):

  ```
  +---------+-------------+-------------------+-----------+
  | magic   | length      | payload (CBE)     | trailer   |
  | 4 bytes | 8 LE bytes  | length bytes      | 8 LE bytes|
  +---------+-------------+-------------------+-----------+
  ```

  * `magic` — the ASCII bytes `"KNO"` and the format version
    `logFormatVersion`.  Marks the start of every record; a mismatch
    signals a corrupt file, and another version a log this build does
    not read.
  * `length` — 8-byte little-endian payload byte count.
  * `payload` — the `LogEntry`'s canonical CBE encoding (see
    `LogEntry.encode` below).
  * `trailer` — FNV-1a-64 hash of the payload, 8 LE bytes.  The
    trailer is what makes torn writes detectable: a partial write
    that completes the magic + length but truncates inside the
    payload (or omits the trailer) fails the hash check on read.

Crash-consistency (WU 5.3): on startup, `loadAndTruncate` drops the
partial frame a crashed append left at the end of the file, so the
runtime appends after a sequence of complete frames.  Only a torn append
is dropped (`isTornAppend`).  Any other bad frame may have accepted
entries after it, so the log is refused and the file left as it is.

This module is **not** part of the trusted computing base.  Bugs
here can lose log entries (a denial-of-service from the deployment's
perspective) but cannot violate any kernel invariant.  The log is
deployment-facing observability, not a kernel-correctness gate.
-/

import LegalKernel.Authority.SignedAction
import LegalKernel.Encoding.SignedAction
import LegalKernel.Encoding.State
import LegalKernel.Runtime.Hash

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Encoding

/-! ## Frame magic

`"KNO"` in ASCII, then the format version.  Distinct from any UTF-8 prefix the Lean default
runtime emits, distinct from any CBE type tag (which are 0x00..0x05
and 0x80..0xFF in Phase 4).  The collision space is small but the
trailer hash provides defense-in-depth against accidental matches. -/

/-- Frame magic byte 1: 'K' (0x4B). -/
def frameMagic0 : UInt8 := 0x4B

/-- Frame magic byte 2: 'N' (0x4E). -/
def frameMagic1 : UInt8 := 0x4E

/-- Frame magic byte 3: 'O' (0x4F). -/
def frameMagic2 : UInt8 := 0x4F

/-- The version of the log format, the fourth byte of every frame.
    Version 4 gives a signed action what it was charged and whom that
    paid. -/
def logFormatVersion : UInt8 := 4

/-- The 4-byte frame magic header as a `Stream`.  Prefixes every
    encoded `LogEntry` frame on disk. -/
def frameMagicBytes : Stream :=
  [frameMagic0, frameMagic1, frameMagic2, logFormatVersion]

/-! ## LogEntry — the on-disk record

Genesis Plan §8.7's transition log enumerates `(prev_state, transition,
post_state)` triples.  At the runtime layer (Phase 5) we record:

  * `prevHash`      — the `LogEntryHash` of the predecessor (or
                       `zeroHash` for the first entry).  Chains the
                       log into a Merkle list (§8.8.4).
  * `position`      — its place in the ledger's list.
  * `action`        — the action, signed by its actor or taken from the
                       L1 inbox.
  * `postStateHash` — the `StateHash` of the post-application
                       extended state.  Lets the replay tool
                       cross-check on each step.

We deliberately do NOT record the pre-state hash: it equals the
predecessor's `postStateHash`, so storing both would be redundant
and create a consistency obligation the chain doesn't otherwise
have.  The first entry's pre-state hash is implicit (= the genesis
hash). -/

/-- A single record in the runtime's transition log.

    Phase-5 design notes:

    * `prevHash` and `postStateHash` are `ContentHash` (= `ByteArray`).
      Every hash is a fixed 32-byte content hash; the FNV-1a-64
      fallback emits an 8-byte little-endian digest right-padded with
      24 zero bytes to reach 32 bytes (see `padTo32` in
      `LegalKernel/Runtime/Hash.lean`), and the production BLAKE3-256
      `@[extern]` adaptor emits 32 bytes directly.  Production
      deployments swap the hash function via the runtime adaptor
      without changing this structure.
    * No timestamp field: deployments that need timestamps emit
      `Event.timeRecorded` events through `extractEvents`; the
      transition log itself is timestamp-free for replay-stability
      (a runtime restart picks up at the same logical state
      regardless of wall-clock time). -/
structure LogEntry where
  /-- The previous entry's `LogEntryHash`, or `zeroHash` for the
      first entry of a fresh log. -/
  prevHash      : ContentHash
  /-- The action's place in the ledger's list: its turn times the slots of
      a turn, plus its slot.  It grows from entry to entry. -/
  position      : Nat
  /-- The action that was applied to produce this entry. -/
  action        : LedgerAction
  /-- The `StateHash` of the post-application `ExtendedState`. -/
  postStateHash : ContentHash
  deriving Repr

/-! ## LogEntry encoding (CBE)

Field order: `[prevHash, position, action, postStateHash]`.  Each
`ContentHash` is encoded as a CBE byte string.  An action starts with
its origin: 0, a `SignedAction` and its terms, 1, the action and its
account, 2, as 0 but from a relayed batch, or 3, as 1 but from L1's
record of deposits.  Only the log reads these forms. -/

/-- Encode an action with its origin. -/
def encodeLedgerAction (st : LedgerAction) : Stream :=
  match st.origin with
  | .signed nonce sig terms limits =>
    Encodable.encode (T := Nat) (if terms.relayed then 2 else 0) ++
      Encodable.encode (T := SignedAction) ⟨st.action, st.signer, nonce, sig, limits⟩ ++
      Encodable.encode (T := Nat) terms.charge ++
      Encodable.encode (T := Nat) terms.poster.toNat ++ Encodable.encode (T := Nat) terms.pay
  | .queued =>
    Encodable.encode (T := Nat) 1 ++ Encodable.encode (T := Action) st.action ++
      Encodable.encode (T := Nat) st.signer.toNat
  | .deposited =>
    Encodable.encode (T := Nat) 3 ++ Encodable.encode (T := Action) st.action ++
      Encodable.encode (T := Nat) st.signer.toNat

/-- Decode an account number. -/
def decodeAccount (s : Stream) : Except DecodeError (ActorId × Stream) := do
  let (account, s) ← Encodable.decode (T := Nat) s
  if account < 2 ^ 64 then return (UInt64.ofNat account, s)
  else throw (.invalidLength s!"account {account} does not fit 8 bytes")

/-- Decode an action with its origin. -/
def decodeLedgerAction (s : Stream) : Except DecodeError (LedgerAction × Stream) := do
  let (origin, s) ← Encodable.decode (T := Nat) s
  match origin with
  | 0 | 2 =>
    let (st, s) ← Encodable.decode (T := SignedAction) s
    let (charge, s) ← Encodable.decode (T := Nat) s
    let (poster, s) ← decodeAccount s
    let (pay, s) ← Encodable.decode (T := Nat) s
    return (st.toLedger { charge, poster, pay, relayed := origin = 2 }, s)
  | 1 | 3 =>
    let (action, s) ← Encodable.decode (T := Action) s
    let (signer, s) ← decodeAccount s
    return (⟨action, signer, if origin = 3 then .deposited else .queued⟩, s)
  | other => throw (.invalidConstructorIndex other)

instance instEncodableLedgerAction : Encodable LedgerAction where
  encode := encodeLedgerAction
  decode := decodeLedgerAction

/-- Encode a `LogEntry` to its canonical byte stream. -/
def LogEntry.encode (e : LogEntry) : Stream :=
  Encodable.encode (T := ByteArray)     e.prevHash ++
  Encodable.encode (T := Nat)           e.position ++
  Encodable.encode (T := LedgerAction)  e.action ++
  Encodable.encode (T := ByteArray)     e.postStateHash

/-- Decode a `LogEntry` from the front of a byte stream. -/
def LogEntry.decode (s : Stream) : Except DecodeError (LogEntry × Stream) :=
  do
    let (prevHash, s) ← Encodable.decode (T := ByteArray) s
    let (position, s) ← Encodable.decode (T := Nat) s
    let (action, s) ← Encodable.decode (T := LedgerAction) s
    let (postStateHash, s) ← Encodable.decode (T := ByteArray) s
    return ({ prevHash, position, action, postStateHash }, s)

instance instEncodableLogEntry : Encodable LogEntry where
  encode := LogEntry.encode
  decode := LogEntry.decode

/-- The first position after a log's entries. -/
def nextPosition (entries : List LogEntry) : Nat :=
  (entries.getLast?.map (·.position + 1)).getD 0

/-- Compute the `LogEntryHash` of a `LogEntry`: chain the predecessor
    hash with the action and its position.  Genesis Plan §8.8.4:

      `LogEntryHash := H(encode position || encode action || encode previousLogEntryHash)`

    Both operands are CBE-encoded (so `previousLogEntryHash` carries
    its 9-byte bytestring header before its raw bytes — the same as
    any other ByteArray-typed field in CBE).  `Runtime/Hash.lean` says
    which hash `H` is. -/
def LogEntry.hash (e : LogEntry) : ContentHash :=
  hashStream (Encodable.encode (T := Nat) e.position ++
                Encodable.encode (T := LedgerAction) e.action ++
                Encodable.encode (T := ByteArray) e.prevHash)

/-! ## Frame encoding

Wrap a `LogEntry` (or its already-encoded payload) in the
`magic + length + payload + trailer` frame format.  Frames are the
unit of crash-consistency: a frame is either fully present (and
parses) or detectably incomplete (and is truncated on next startup). -/

/-- The trailer for a frame: the FNV-1a-64 hash of the payload, as
    8 little-endian bytes (a `Stream` directly, avoiding the
    `ByteArray ↔ List` round-trip). -/
def frameTrailer (payload : Stream) : Stream :=
  natToBytesLE (fnv1a64Stream payload).toNat 8

/-- Produce the on-disk byte sequence for a `LogEntry`. -/
def encodeFrame (e : LogEntry) : Stream :=
  let payload := LogEntry.encode e
  let plen    := payload.length
  frameMagicBytes ++
    natToBytesLE plen 8 ++
    payload ++
    frameTrailer payload

/-- The exact on-disk byte width of a frame whose payload has the
    given length.  Used by the loader to know how far to advance. -/
def frameWidth (payloadLen : Nat) : Nat :=
  4 + 8 + payloadLen + 8

/-! ## Frame parsing

`truncated` is incomplete input, which is what a crashed append leaves.
The other errors are frames that are there and wrong: another format, or
corruption. -/

/-- Errors a single-frame decode can produce. -/
inductive FrameError where
  /-- Input ran out before a complete frame was assembled.  This is
      the "torn write" case: the writer crashed before flushing.
      Recovery: truncate to the byte offset before this frame. -/
  | truncated
  /-- The frame does not start with `"KNO"`.
      Indicates either a corrupt log file or an attempt to load a
      file that was not a Knomosis log. -/
  | badMagic (got : List UInt8)
  /-- The frame is of another log format version. -/
  | version (got : UInt8)
  /-- The payload's recorded FNV-1a-64 trailer did not match the
      computed hash of the bytes between magic+length and the
      trailer.  Indicates a non-truncation corruption. -/
  | badTrailer
  /-- The payload bytes parsed as a CBE record but produced a
      `DecodeError`.  Wraps the underlying error for diagnostics. -/
  | payload (e : DecodeError)
  deriving Repr

/-- Check a frame's first four bytes. -/
def checkFrameMagic (b0 b1 b2 b3 : UInt8) : Except FrameError Unit :=
  if b0 = frameMagic0 ∧ b1 = frameMagic1 ∧ b2 = frameMagic2 then
    if b3 = logFormatVersion then .ok () else .error (.version b3)
  else
    .error (.badMagic [b0, b1, b2, b3])

/-- Decode one frame from the front of `s`, returning the parsed
    `LogEntry` and the residual stream.  Errors cleanly distinguish
    truncation (legitimate torn-write) from genuine corruption.

    Pipeline:
      1. Consume the 4-byte magic header (`badMagic` or `version` on
         mismatch).
      2. Consume the 8-byte LE length (`truncated` on EOF).
      3. Split off `plen` payload + 8 trailer bytes (`truncated`
         if the input is shorter than required).
      4. Verify the FNV-1a-64 trailer (`badTrailer` on mismatch).
      5. Decode the payload as a `LogEntry` (`payload` on parse
         error or trailing bytes inside the payload). -/
def decodeFrame (s : Stream) : Except FrameError (LogEntry × Stream) :=
  match s with
  | b0 :: b1 :: b2 :: b3 :: rest =>
    match checkFrameMagic b0 b1 b2 b3 with
    | .error e => .error e
    | .ok () =>
      match natFromBytesLE rest 8 with
      | .ok (plen, rest₁) =>
        if plen ≤ rest₁.length ∧ 8 ≤ rest₁.length - plen then
          let payload       := rest₁.take plen
          let after_payload := rest₁.drop plen
          let trailer_bytes := after_payload.take 8
          let rest₂         := after_payload.drop 8
          if trailer_bytes = frameTrailer payload then
            match LogEntry.decode payload with
            | .ok (e, [])     => .ok (e, rest₂)
            | .ok (_, _ :: _) => .error (.payload (.trailingBytes 1))
            | .error de       => .error (.payload de)
          else
            .error .badTrailer
        else
          .error .truncated
      | .error _ => .error .truncated
  | _ => .error .truncated

/-- Read a little-endian `Nat` of `width` bytes at `off`.  `none` if
    the range runs past the end. -/
def natAtLE (bytes : ByteArray) (off width : Nat) : Option Nat :=
  if off + width ≤ bytes.size then
    some ((List.range width).foldr
      (fun i acc => acc * 256 + (bytes.get! (off + i)).toNat) 0)
  else
    none

/-- Decode one frame starting at byte offset `off`.  Returns the entry
    and the offset of the NEXT frame.

    Byte-for-byte the same layout as `decodeFrame`: 4-byte magic,
    8-byte LE payload length, payload, 8-byte trailer.  Only the
    payload is converted to a `List UInt8`, because that is what
    `LogEntry.decode` consumes; everything else is read by index. -/
def decodeFrameAt (bytes : ByteArray) (off : Nat) :
    Except FrameError (LogEntry × Nat) :=
  if off + 4 > bytes.size then
    .error .truncated
  else
    match checkFrameMagic (bytes.get! off) (bytes.get! (off + 1)) (bytes.get! (off + 2))
        (bytes.get! (off + 3)) with
    | .error e => .error e
    | .ok () =>
      match natAtLE bytes (off + 4) 8 with
      | none => .error .truncated
      | some plen =>
        let payloadStart := off + 12
        let trailerStart := payloadStart + plen
        let frameEnd := trailerStart + 8
        if frameEnd > bytes.size then
          .error .truncated
        else
          let payload :=
            (List.range plen).map (fun i => bytes.get! (payloadStart + i))
          let trailerBytes :=
            (List.range 8).map (fun i => bytes.get! (trailerStart + i))
          if trailerBytes = frameTrailer payload then
            match LogEntry.decode payload with
            | .ok (e, [])     => .ok (e, frameEnd)
            | .ok (_, _ :: _) => .error (.payload (.trailingBytes 1))
            | .error de       => .error (.payload de)
          else
            .error .badTrailer

/-- Internal offset-based loader.  Fuel bounds the iteration count;
    each successful frame consumes at least 20 bytes (4 magic + 8
    length + 0 payload + 8 trailer), so `bytes.size + 1` can never run
    out.  Fuel exhaustion is reported as `truncated` so the caller's
    error path stays uniform. -/
def decodeAllFramesFrom' (bytes : ByteArray) :
    Nat → Nat → List LogEntry → List LogEntry × Nat × Option FrameError
  | 0,        off, acc =>
    if off ≥ bytes.size then (acc.reverse, off, none)
    else (acc.reverse, off, some .truncated)
  | fuel + 1, off, acc =>
    if off ≥ bytes.size then
      (acc.reverse, off, none)
    else
      match decodeFrameAt bytes off with
      | .ok (e, next) =>
        -- `decodeFrameAt` always advances (a frame is ≥ 20 bytes), but
        -- guard anyway so a future layout change cannot spin.
        if next ≤ off then (acc.reverse, off, some .truncated)
        else decodeAllFramesFrom' bytes fuel next (e :: acc)
      | .error err => (acc.reverse, off, some err)

/-- Decode every frame in `bytes`, reading by offset rather than by
    list traversal.  Same result shape as `decodeAllFrames`: the
    entries in order, the offset of the first incomplete / corrupt
    frame, and the error that stopped parsing. -/
def decodeAllFramesFrom (bytes : ByteArray) :
    List LogEntry × Nat × Option FrameError :=
  decodeAllFramesFrom' bytes (bytes.size + 1) 0 []

/-! ## Offset-based multi-frame loader (the file-reading path)

The `Stream`-based loader below is the specification form: it is what
the round-trip tests and the frame proofs elaborate against.  It is
NOT what should read a file.

`Stream = List UInt8`, so `List.length` is O(n).  `decodeFrame`
evaluates `rest₁.length` twice in its bounds guard, and
`decodeAllFrames'` computes `s.length - rest.length` to advance the
consumed counter — every one of those walks the whole remaining
stream.  Over F frames in an N-byte file that is O(N x F), on input
whose framing an untrusted peer controls: a log of many small frames
made startup quadratic.

The offset form below reads the same bytes out of a `ByteArray`, where
`size` is O(1) and indexing is O(1), and converts only the per-frame
payload slice to a list (which the `LogEntry` decoder needs).  The two
agree by construction — they share the frame layout constants — and
`decodeAllFramesFrom_agrees_with_decodeAllFrames` in the test suite
pins that agreement on real corpora.

## Stream-level multi-frame loader

Read as many complete frames as possible from `s`.  Returns the
parsed entries (in order) and the byte offset of the first
incomplete / corrupt frame (or `s.length` if every byte parsed
cleanly).

Termination: each successful `decodeFrame` consumes at least
`4 (magic) + 8 (length) + 0 (empty payload) + 8 (trailer) = 20`
bytes, so the residual stream is strictly shorter than the input.
We use a fuel parameter equal to the input length to make
termination structural; the fuel never actually runs out
(consumption is ≥ 1 byte per iteration). -/

/-- Internal recursive loader: consume frames until input runs out,
    a truncation occurs, or a corruption is detected.  Tracks the
    *consumed byte count* alongside the entries so the caller knows
    where to truncate the file.

    Pre-fueled with `s.length + 1` so the recursion is structural
    (Lean cannot infer termination on `decodeFrame`'s residual
    bound without an explicit measure).  In practice fuel never
    runs out because each `decodeFrame` iteration consumes ≥ 20
    bytes (frame header + trailer); we set fuel = `s.length + 1`
    which is a strict upper bound on iteration count.

    Fuel-exhaustion handling: the empty-stream case takes priority
    over fuel-exhaustion — `(0, [], …)` returns clean (no error).
    The unreachable case `(0, byte :: _, …)` surfaces a synthetic
    `truncated` so the caller's error path is uniform; in practice
    this is never hit. -/
def decodeAllFrames' :
    Nat → Stream → Nat → List LogEntry →
    List LogEntry × Nat × Option FrameError
  | _,        [],     consumed, acc => (acc.reverse, consumed, none)
  | 0,        _ :: _, consumed, acc => (acc.reverse, consumed, some .truncated)
  | fuel + 1, s,      consumed, acc =>
    match decodeFrame s with
    | .ok (e, rest) =>
      let used := s.length - rest.length
      decodeAllFrames' fuel rest (consumed + used) (e :: acc)
    | .error err =>
      (acc.reverse, consumed, some err)

/-- Decode a complete byte stream as a sequence of frames.  Returns:

      * the entries successfully parsed (in order),
      * the byte offset of the first incomplete / corrupt frame (or
        `s.length` if every byte parsed cleanly),
      * the frame error that stopped parsing (or `none` if the
        stream ran out cleanly).

    The byte offset is what the runtime writes to truncate the file
    to discard the partial tail. -/
def decodeAllFrames (s : Stream) : List LogEntry × Nat × Option FrameError :=
  decodeAllFrames' (s.length + 1) s 0 []

/-! ## Encoding multi-frame streams

Concatenate the frame encodings of a list of entries.  Used by the
snapshot tool (WU 5.12) to emit a fresh log starting from a snapshot
state. -/

/-- Encode a list of `LogEntry`s as the on-disk byte sequence.
    Flat concatenation of the per-entry frames. -/
def encodeAllFrames (entries : List LogEntry) : Stream :=
  entries.foldr (fun e acc => encodeFrame e ++ acc) []

/-! ## File-level operations (IO)

  * `appendEntry` — append one entry to an existing file.
  * `readAllEntries` — read the whole file: the entries, and whether a
    torn append follows them.
  * `loadAndTruncate` — the runtime startup path: read, drop the torn
    append, return the entries. -/

/-- A log with a bad frame that is not a torn append. -/
structure LogCorruption where
  /-- The byte offset of the frame. -/
  offset : Nat
  /-- What is wrong with it. -/
  error  : FrameError
  deriving Repr

/-- Whether every byte from `off` to the end of the file is zero. -/
def zeroFrom (bytes : ByteArray) (off : Nat) : Bool :=
  Nat.all (bytes.size - off) fun i _ => bytes.get! (off + i) == 0

/-- Whether a complete frame starts anywhere from `off` on. -/
def completeFrameFrom (bytes : ByteArray) (off : Nat) : Bool :=
  Nat.any (bytes.size - off) fun i _ => (decodeFrameAt bytes (off + i)) matches .ok _

/-- Whether the frame at `off`, which stopped the loader with this
    error, is what a crashed append leaves at the end of a file: a frame
    cut short, or one the filesystem made room for without writing its
    last bytes, which then read as zero.

    Each case looks at the frame itself, not at the end of the file
    alone, so damage or another format further up is never excused by a
    crash that followed it.  A frame that seems cut short because its
    length field is damaged still has complete frames after it. -/
def isTornAppend (bytes : ByteArray) (off : Nat) : FrameError → Bool
  | .truncated => ! completeFrameFrom bytes (off + 1)
  | .badMagic _ | .version _ => cutThenZero frameMagicBytes off
  | .badTrailer =>
      match natAtLE bytes (off + 4) 8 with
      | some plen =>
        let trailer := frameTrailer
          ((List.range plen).map fun i => bytes.get! (off + 12 + i))
        cutThenZero trailer (off + 12 + plen)
      | none => false
  | .payload _ => false
where
  /-- `want` is written at `pos` up to some byte, and the file is zero
      from there on. -/
  cutThenZero (want : Stream) (pos : Nat) : Bool :=
    (List.range want.length).any fun k =>
      (List.range k).all (fun i => some (bytes.get! (pos + i)) == want[i]?) &&
        zeroFrom bytes (pos + k)

/-- Decode a log file's bytes: the entries, the length of the file they
    take, and the error of the torn append after them, if any. -/
def decodeLog (bytes : ByteArray) :
    Except LogCorruption (List LogEntry × Nat × Option FrameError) :=
  match decodeAllFramesFrom bytes with
  | (entries, consumed, some err) =>
    if isTornAppend bytes consumed err then .ok (entries, consumed, some err)
    else .error ⟨consumed, err⟩
  | result => .ok result

/-- Append entries (as complete frames) to the file at
    `path`.  Creates the file if it does not exist.  Atomic at the
    Lean-runtime level (one `IO.FS.Handle.write` call); kernel-level
    atomicity depends on the filesystem.  Production deployments
    SHOULD `fsync` after append; the Lean fallback skips fsync (no
    standard-library API). -/
def appendEntries (path : System.FilePath) (entries : List LogEntry) : IO Unit := do
  let h ← IO.FS.Handle.mk path .append
  h.write (ByteArray.mk (encodeAllFrames entries).toArray)

/-- Append one `LogEntry`. -/
def appendEntry (path : System.FilePath) (e : LogEntry) : IO Unit := appendEntries path [e]

/-- Read the entire log file at `path` and decode it (`decodeLog`).

    A non-existent file is treated as an empty log.  The runtime startup path uses this to
    initialise an empty deployment. -/
def readAllEntries (path : System.FilePath) :
    IO (Except LogCorruption (List LogEntry × Nat × Option FrameError)) := do
  let present ← path.pathExists
  if present then
    let bytes ← IO.FS.readBinFile path
    -- Offset-based: `decodeAllFrames` on `bytes.toList` walks the
    -- remaining stream several times per frame, which is O(N x F) on
    -- a file whose framing an untrusted peer controls.  See the
    -- offset-loader section above.
    pure (decodeLog bytes)
  else
    pure (.ok ([], 0, none))

/-- Open the file at `path` for writing with the cursor after its first `len` bytes,
    or at its end if it is shorter.  Core exposes no seek, so the cursor
    gets there by reading. -/
partial def openAt (path : System.FilePath) (len : Nat) : IO IO.FS.Handle := do
  let handle ← IO.FS.Handle.mk path .readWrite
  let rec skip (left : Nat) : IO Unit := do
    if left > 0 then
      let read ← handle.read (USize.ofNat (min left (1024 * 1024)))
      if ! read.isEmpty then
        skip (left - read.size)
  skip len
  return handle

/-- Truncate the log file at `path` to the first `len` bytes, in place:
    the retained bytes are never rewritten, so a crash cannot lose them.
    Used by `loadAndTruncate` to discard the partial tail of a crashed
    write. -/
def truncateFile (path : System.FilePath) (len : Nat) : IO Unit := do
  (← openAt path len).truncate

/-- The runtime startup path: read the log and drop the torn append at
    its end, if there is one.  Returns the entries, and the torn frame's
    error when one was dropped.

    Crash-consistency invariant (WU 5.3): after `loadAndTruncate`
    returns entries, the file on disk is exactly the byte sequence of
    their frames, so `appendEntry` adds the next one after them.  On a
    `LogCorruption` the file is untouched. -/
def loadAndTruncate (path : System.FilePath) :
    IO (Except LogCorruption (List LogEntry × Option FrameError)) := do
  match ← readAllEntries path with
  | .error c => pure (.error c)
  | .ok (entries, consumed, torn?) =>
    if torn?.isSome then
      truncateFile path consumed
    pure (.ok (entries, torn?))

/-! ## Chain integrity helpers

A correctly-chained log has every entry's `prevHash` equal to the
predecessor's `LogEntry.hash`.  These helpers let the replay tool
verify the chain end-to-end. -/

/-- Verify that the entries in `entries` form a valid chain rooted
    at `seedHash` (typically `zeroHash` for a fresh deployment).
    Returns `true` iff every entry's `prevHash` matches its
    predecessor's `LogEntry.hash` (or `seedHash` for the first
    entry).

    Failures here indicate either a corrupt log file (the trailer
    check should have caught most cases) or a deliberate forgery.
    The replay tool consumes this as a hard gate before any state
    advance. -/
def verifyChain (seedHash : ContentHash) (entries : List LogEntry) : Bool :=
  let rec go (prev : ContentHash) : List LogEntry → Bool
    | [] => true
    | e :: rest =>
      if e.prevHash.toList == prev.toList then
        go (LogEntry.hash e) rest
      else
        false
  go seedHash entries

/-! ## Determinism / round-trip lemmas

Foundational properties for downstream tests / proofs.  The full
abstract round-trip (`decodeAllFrames (encodeAllFrames es) = (es,
…, none)`) requires inducting through the frame format; we prove the
single-frame case and use value-level tests to verify the multi-frame
case. -/

/-- The 4-byte frame magic header has length 4. -/
private theorem frameMagicBytes_length : frameMagicBytes.length = 4 := rfl

/-- `frameTrailer` is exactly 8 bytes wide. -/
theorem frameTrailer_length (payload : Stream) :
    (frameTrailer payload).length = 8 := by
  unfold frameTrailer
  rw [natToBytesLE_length]

/-- The encoded frame's length equals `frameWidth` of the payload
    length.  Documents the on-disk-width contract for the snapshot
    tool. -/
theorem encodeFrame_length (e : LogEntry) :
    (encodeFrame e).length = frameWidth (LogEntry.encode e).length := by
  unfold encodeFrame frameWidth
  rw [List.length_append, List.length_append, List.length_append,
      frameMagicBytes_length, natToBytesLE_length, frameTrailer_length]

end Runtime
end LegalKernel
