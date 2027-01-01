-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.Serve: the long-lived kernel process behind
`knomosis serve` (docs/abi.md §8.2; remediation plan CK.1).

One process holds the runtime state, the log and the states kept along it
(`Runtime.History`), and answers framed requests: submit an action, make
the log follow what L1 has of a turn (`Runtime.Follow`), or one of the log
questions of `Runtime.LogQuery`, or give a reader the events of the next entries
(`Runtime.EventStream`), or a watcher what it needs to judge a claim
(`Runtime.Disputed`), or the owner of a withdrawal what L1 pays it for,
or a buyer which ones there are (`Runtime.Withdrawal`).  An action can be submitted once the
turn's entries from L1's inbox are in the log, because it goes behind
them.  An action takes the time its written cells take,
whatever the length of the log.

What L1 has finalised of a turn cannot change any more.  Once the server is
told so it never cuts the log there again, whoever asks, and a file next to
the log keeps that for a restart.

At each multiple of `keptInterval` the server also saves a snapshot next
to the log, on a thread of its own.  A restart replays from it, so the
log's length costs a restart only the reading of the file.  Another one stays
where the last settled claims end, a week back, for the questions about the
states since.  A snapshot
is the operator's own file, like the log's settings: the server takes one
only if its state has the root the log records at that point, and only if
an entry follows it, whose replay then checks the deployment id and the
policy.  Without a usable one it replays from genesis.

This module is non-TCB.
-/

import LegalKernel.Runtime.SlotPrice
import LegalKernel.Bridge.InboxSchedule
import LegalKernel.Encoding.PolicyTable
import LegalKernel.Runtime.Disputed
import LegalKernel.Runtime.EventStream
import LegalKernel.Runtime.Follow
import LegalKernel.Runtime.LogQuery
import LegalKernel.Runtime.Loop
import LegalKernel.Runtime.Posting
import LegalKernel.Runtime.Question
import LegalKernel.Runtime.Relay
import LegalKernel.Runtime.ExitCalls

namespace LegalKernel
namespace Runtime

/-- A number as 8 big-endian bytes. -/
def beU64 (n : Nat) : ByteArray :=
  ⟨.ofFn (n := 8) fun i => UInt8.ofNat (n >>> (8 * (7 - i.val)))⟩

/-- A number as 4 big-endian bytes. -/
def beU32 (n : Nat) : ByteArray :=
  ⟨.ofFn (n := 4) fun i => UInt8.ofNat (n >>> (8 * (3 - i.val)))⟩

/-- The big-endian number in the `len` bytes of `bs` from `off` on.  Bytes
    past the end read as zero. -/
def beToNat (bs : ByteArray) (off len : Nat) : Nat :=
  (List.range len).foldl (fun acc i => acc * 256 + (bs.get! (off + i)).toNat) 0

namespace Serve

open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.FaultProof (stepAbi)

/-! ## The wire format

A frame is a 4-byte big-endian length and that many bytes.  A request is
a kind byte and its body, a reply a status byte and its body; a number is
8 bytes big-endian unless it says otherwise. -/

/-- The longest request a server reads: more than the longest turn, which
    has 3,272 slots of 128 bytes.  A longer frame ends the process, for no
    client sends one. -/
def maxRequestBytes : Nat := 512 * 1024

/-- A request. -/
inductive Request where
  /-- Kind 0: process this CBE-encoded `SignedAction`. -/
  | submit (action : ByteArray)
  /-- Kind 1: answer a question about the log. -/
  | query (q : LogQuery)
  /-- Kind 2: `list` is what L1 has of turn `turn` before its slot `stop`.
      Actions may be submitted behind it for `lease` seconds more, at
      `fees`.  `draws` are what L1 drew for the last periods, and `list` is
      without the entries that name another draw. -/
  | follow (turn stop lease : Nat) (fees : PostingFees) (draws : List (Nat × UInt64))
    (list : List (Nat × ReadEntry))
  /-- Kind 3: what does the holder of `turn` post, whose first slot is
      `first`, from the slot `used` of its posting on?  The answer is the
      field elements, in hex, to the end of the last action. -/
  | posting (turn first used : Nat)
  /-- Kind 4: L1 has finalised what it has of every turn before `turn`, so
      the log keeps its entries of them for good. -/
  | settle (turn : Nat)
  /-- Kind 5: the events of the entries from `cursor` on. -/
  | events (cursor : EventCursor)
  /-- Kind 9: which of `wanted` would run in a batch relayed to `turn`, whose
      place costs `waits` steps more, at `fees`?  The answer is their numbers
      in the request and the batch's field elements, in hex. -/
  | relay (turn waits : Nat) (fees : PostingFees) (wanted : List Relayable)
  /-- Kind 11: the roots of `turn` that a true claim has, the one before it
      first. -/
  | roots (turn : Nat)
  /-- Kind 12: what a refutation of a segment of `turn` shows of the state,
      whose list is `list`. -/
  | steps (turn segment : Nat) (list : List (Nat × ReadEntry))
  /-- Kind 13: L1 has settled the claims of the first `periods` periods, so
      nobody will ask for `steps` of them, and it pays the withdrawals in the
      state after them. -/
  | confirmed (periods : Nat)
  /-- Kind 14: the call that has L1 pay the withdrawal `id`. -/
  | withdrawal (id : Bridge.WithdrawalId)
  /-- Kind 15: the withdrawals from number `first` on that are in settled
      turns, as L1 takes them and in hex, at most `recordsAtOnce`. -/
  | made (first : Bridge.WithdrawalId)
  /-- Kind 16: what L1's bridge pays `account` and `owner`, who has it, once the
      chain is closed.  `deposits` are entries of the inbox: turn, slot and
      action.  The answer has the last settled root and then a line for each of
      the payments behind the first `skipped`, at most `owedAtOnce`: what for,
      the resource, the amount and the call, in hex. -/
  | owed (account : ActorId) (skipped : Nat) (owner : Bridge.EthAddress)
    (deposits : List (Nat × Nat × Action))
  /-- Kind 17: would this CBE-encoded `SignedAction` run now?  Its signature is
      not looked at, and nothing is logged.  The answer is `Outlook.json`. -/
  | outlook (action : ByteArray)
  deriving DecidableEq

/-- The bytes of a posted slot's field elements. -/
def slotLength : Nat := 32 * Encoding.elementsPerSlot

/-- Read the slot whose elements begin at `off`. -/
def readSlot (frame : ByteArray) (off : Nat) : Stream :=
  slotOfElements <| (List.range Encoding.elementsPerSlot).map fun k =>
    (frame.extract (off + 32 * k) (off + 32 * (k + 1))).data.toList

/-- Read what a turn has before slot `last` from `off` on, in the order of
    the slots:

    * 0, posted slots: the first slot, a 4-byte count and the slots' field
      elements as the blobs have them, the first slot being the first of a
      blob;
    * 1, an entry of the inbox: the slot, the account, a 4-byte length and the
      action in its short form.  The inbox records a deposit under the
      bridge's account, which no caller has;
    * 2, a relayed batch: the first slot, a 4-byte count, the relayer's
      account, the two fees of its block, 16 bytes of what the inbox took for
      its place, and the slots.

    Each uses up a unit of `fuel`.  `priced` gives the posted slots their
    rates. -/
def readList (frame : ByteArray) (turn last : Nat) :
    Nat → Nat → Nat → Option (List (Nat × ReadEntry))
  | 0, _, _ => none
  | fuel + 1, slot, off =>
    if off = frame.size then some []
    else if frame.size < off + 13 then none
    else
      let kind := frame.get! off
      let first := beToNat frame (off + 1) 8
      let position := turn * Governance.slotsPerTurn + first
      let bytes (at_ len : Nat) : Stream := (frame.extract at_ (at_ + len)).data.toList
      let slotsAt (at_ count : Nat) : List Stream :=
        (List.range count).map fun i => readSlot frame (at_ + slotLength * i)
      if first < slot then none
      else if kind = 0 then
        let count := beToNat frame (off + 9) 4
        let stop := off + 13 + slotLength * count
        if last < first + count ∨ frame.size < stop then none
        else
          (readEntries [] (postedFrom {} position 0 (slotsAt (off + 13) count)) ++ ·) <$>
            readList frame turn last fuel (first + count) stop
      else if kind = 1 then
        let account := beToNat frame (off + 9) 8
        let len := beToNat frame (off + 17) 4
        let stop := off + 21 + len
        if last ≤ first ∨ frame.size < stop then none
        else
          let rest := readList frame turn last fuel (first + 1) stop
          -- L1 records whatever bytes a caller sends.  Those that are not
          -- one action do nothing.
          match readShortAction (bytes (off + 21) len) with
          | some (action, []) =>
            let account := UInt64.ofNat account
            ((position, if account = Bridge.bridgeActor then .deposit action else .queued account action) :: ·)
              <$> rest
          | _ => rest
      else if kind = 2 then
        let count := beToNat frame (off + 9) 4
        let fees : PostingFees :=
          { poster := UInt64.ofNat (beToNat frame (off + 13) 8)
            gas := beToNat frame (off + 21) 8
            baseFee := beToNat frame (off + 29) 8
            blobBaseFee := beToNat frame (off + 37) 8
            relay? := some (beToNat frame (off + 45) 16) }
        let stop := off + 61 + slotLength * count
        if last < first + count ∨ frame.size < stop then none
        else
          (readEntries [] (postedFrom (fees.rates count) position 0 (slotsAt (off + 61) count)) ++ ·) <$>
            readList frame turn last fuel (first + count) stop
      else none

/-- Read `count` draws from `off` on, each a period and the lowest 8 bytes of
    what L1 drew for it. -/
def readDraws (frame : ByteArray) (off count : Nat) : List (Nat × UInt64) :=
  (List.range count).map fun i =>
    (beToNat frame (off + 16 * i) 8, UInt64.ofNat (beToNat frame (off + 16 * i + 8) 8))

/-- Read signed actions from `off` to the end of the frame, each behind its
    4-byte length, and number them from `n` on.  One that does not decode is
    left out.  Each uses up a unit of `fuel`. -/
def readActions (frame : ByteArray) : Nat → Nat → Nat → Option (List Relayable)
  | 0, _, _ => none
  | fuel + 1, n, off =>
    if frame.size = off then some []
    else
      let stop := off + 4 + beToNat frame off 4
      if frame.size < stop then none
      else
        let rest := readActions frame fuel (n + 1) stop
        match Encodable.decodeAllBytes (T := SignedAction) (frame.extract (off + 4) stop) with
        | .ok st => ((n, st) :: ·) <$> rest
        | .error _ => rest

/-- Read deposits from `off` to the end of the frame: each has its turn, its slot
    and its action, in the short form and behind its 4-byte length.  Each uses up
    a unit of `fuel`. -/
def readDeposits (frame : ByteArray) : Nat → Nat → Option (List (Nat × Nat × Action))
  | 0, _ => none
  | fuel + 1, off =>
    if frame.size = off then some []
    else
      let stop := off + 20 + beToNat frame (off + 16) 4
      if frame.size < stop then none
      else match readShortAction (frame.extract (off + 20) stop).data.toList with
        | some (action, []) =>
          ((beToNat frame off 8, beToNat frame (off + 8) 8, action) :: ·) <$>
            readDeposits frame fuel stop
        | _ => none

/-- A turn's list at what its holder's slots cost: that of a posting of
    `posted` slots, or, while they are only promised, of one that ends with
    the action.  The
    first byte of a slot is the number that its action fills. -/
def priced (rates : Nat → SlotRates) (posted : Nat) (list : List (Nat × ReadEntry)) :
    List (Nat × ReadEntry) :=
  let first := (list.find? (·.2.byHolder)).elim 0 (·.1)
  list.map fun (position, entry) => (position, match entry with
    | .posted { relayed := false, .. } slots =>
      let filled := ((slots.head?.bind List.head?).getD 0).toNat
      .posted (rates (if posted = 0 then position - first + filled else posted)) slots
    | entry => entry)

/-- Read a request; `none` if the kind is unknown or the body is not the
    length its kind has. -/
def Request.decode (frame : ByteArray) : Option Request :=
  let arg (i : Nat) : Nat := beToNat frame (1 + 8 * i) 8
  if frame.size = 0 then none
  else match frame.get! 0, frame.size - 1 with
    | 0, _ => some (.submit (frame.extract 1 frame.size))
    | 1, 8 => some (.query (.stateRoot (arg 0)))
    | 2, _ | 12, _ =>
      let stop := beToNat frame 9 4
      let fees : PostingFees :=
        { poster := UInt64.ofNat (beToNat frame 21 8), gas := beToNat frame 29 8
          baseFee := beToNat frame 37 8, blobBaseFee := beToNat frame 45 8 }
      let count := beToNat frame 53 4
      let first := 57 + 16 * count
      if frame.size < first ∨ Bridge.drawPeriods < count ∨ Governance.slotsPerTurn < stop then none
      else (readList frame (arg 0) stop (stop + 1) 0 first).map fun list =>
        let draws := readDraws frame 57 count
        let list := (priced fees.rates (beToNat frame 17 4) list).map fun e =>
          (e.1, e.2.drawn (draws.lookup ·) (arg 0))
        if frame.get! 0 = 2 then .follow (arg 0) stop (beToNat frame 13 4) fees draws list
        else .steps (arg 0) (beToNat frame 13 4) list
    | 3, 16 => some (.posting (arg 0) (beToNat frame 9 4) (beToNat frame 13 4))
    | 4, 8 => some (.settle (arg 0))
    | 5, 8 => some (.events (.start (arg 0)))
    | 5, 40 => some (.events (.behind (arg 0) (frame.extract 9 41)))
    | 9, _ =>
      let fees : PostingFees :=
        { poster := UInt64.ofNat (arg 2), gas := arg 3, baseFee := arg 4, blobBaseFee := arg 5 }
      if frame.size < 49 ∨ Bridge.horizonTurns < arg 1 then none
      else .relay (arg 0) (arg 1) fees <$> readActions frame frame.size 0 49
    | 11, 8 => some (.roots (arg 0))
    | 13, 8 => some (.confirmed (arg 0))
    | 14, 8 => some (.withdrawal (arg 0))
    | 15, 8 => some (.made (arg 0))
    | 16, _ =>
      if frame.size < 37 then none
      else do
        some (.owed (UInt64.ofNat (arg 0)) (arg 1)
          (← Bridge.EthAddress.ofBytes (frame.extract 17 37))
          (← readDeposits frame frame.size 37))
    | 17, _ => some (.outlook (frame.extract 1 frame.size))
    | _, _ => none

/-- What a request came to.  The status bytes of a submission are the
    host's verdict bytes (docs/abi.md §10.2). -/
inductive Status where
  /-- Accepted, or answered. -/
  | ok
  /-- The action is not admissible, or the question has no answer. -/
  | refused
  /-- The request or the action in it does not decode. -/
  | malformed
  /-- Not now, but later.  No action can be placed, because no turn is open
      or the open one is full, or the action has to be relayed, and nothing
      else is said of it.  Or the
      events asked for are being worked out. -/
  | busy
  deriving DecidableEq, Repr

/-- The status byte. -/
def Status.byte : Status → UInt8
  | .ok => 0
  | .refused => 1
  | .malformed => 2
  | .busy => 3

/-- A reply: a status and a UTF-8 text, the answer or the reason. -/
structure Reply where
  /-- What the request came to. -/
  status : Status
  /-- The answer, or the reason there is none. -/
  body   : ByteArray

/-- A reply with a text body. -/
def Reply.text (status : Status) (body : String) : Reply := ⟨status, body.toUTF8⟩

/-- The reply's frame. -/
def Reply.frame (r : Reply) : ByteArray :=
  beU32 (1 + r.body.size) ++ ByteArray.mk #[r.status.byte] ++ r.body

/-- Read exactly `need` bytes, looping over short reads.  `none` at a
    clean end of the stream (nothing read yet); an end in the middle is an
    error. -/
partial def readExactOrEof (h : IO.FS.Stream) (need : Nat) (acc : ByteArray := .empty) :
    IO (Option ByteArray) := do
  if acc.size ≥ need then
    return some acc
  let chunk ← h.read (USize.ofNat (need - acc.size))
  if chunk.isEmpty then
    if acc.isEmpty then return none
    throw <| IO.userError s!"input ended after {acc.size} of {need} bytes"
  readExactOrEof h need (acc ++ chunk)

/-! ## The snapshot next to the log -/

/-- How many entries lie between two kept states, and so the most a
    question or a restart replays. -/
def keptInterval : Nat := 256

/-- The log's snapshot file. -/
def snapshotPath (logPath : System.FilePath) : System.FilePath :=
  logPath.toString ++ ".snapshot"

/-- The snapshot file that stays where the last settled claims end. -/
def confirmedPath (logPath : System.FilePath) : System.FilePath :=
  logPath.toString ++ ".confirmed"

/-- Replace a snapshot file, whole or not at all, by the state `cs` after
    the first `count` entries, the last of which hashes to `seedHash`. -/
@[noinline] def replaceSnapshot (path : System.FilePath) (cs : CommittedState)
    (seedHash : ContentHash) (count : Nat) : IO Unit := do
  let partly : System.FilePath := path.toString ++ ".partial"
  saveSnapshot partly (takeSnapshot cs seedHash count)
  IO.FS.rename partly path

/-- The snapshot's state and the multiple of `interval` it stands at, if
    the log's entry before it records its root and another entry follows
    it. -/
def usableSnapshot (entries : Array LogEntry) (interval : Nat) (snap : Snapshot) :
    Except String (Nat × CommittedState) := do
  let idx := snap.logIndex
  let some next := entries[idx]?
    | throw s!"it stands at entry {idx} of a {entries.size}-entry log"
  if idx = 0 ∨ idx % interval ≠ 0 then
    throw s!"it stands at entry {idx}, not at a multiple of {interval}"
  match entries[idx - 1]? with
  | some last =>
    if next.prevHash ≠ snap.seedHash ∨ LogEntry.hash last ≠ snap.seedHash ∨
        last.postStateHash ≠ snap.stateHash then
      throw "it is not of this log"
  | none => throw "it is not of this log"
  match restoreSnapshot snap with
  | .ok (cs, _, _) => return (idx / interval, cs)
  | .error e => throw s!"{repr e}"

/-- The history of a log just read, seeded with the snapshots next to it that
    are usable. -/
def loadHistory (genesis : ExtendedState) (logPath : System.FilePath)
    (entries : Array LogEntry) (interval : Nat) : IO History := do
  let mut kept := {}
  for path in [confirmedPath logPath, snapshotPath logPath] do
    if ← path.pathExists then
      let read ← loadSnapshot path
      match (read.mapError fun e => s!"{repr e}") >>= usableSnapshot entries interval with
      | .ok (j, cs) => kept := kept.insert j cs
      | .error why => IO.eprintln s!"warning: {path} ignored: {why}"
  return { genesis, interval, entries, kept }

/-! ## What is settled -/

/-- The file that says which turns are settled. -/
def settledPath (logPath : System.FilePath) : System.FilePath :=
  logPath.toString ++ ".settled"

/-- Its text for the turns before `turn`: the turn, the deployment and the
    hash of the last entry before it.  They tie it to the log. -/
def settledText (cfg : RuntimeConfig) (h : History) (turn : Nat) : String :=
  let count := h.countBefore (turn * Governance.slotsPerTurn)
  s!"{turn} {HexFormat.bytesHex cfg.deploymentId} {HexFormat.bytesHex (h.prevHashAt count)}\n"

/-- The first turn that is not settled.  A file that is not of this log says
    nothing. -/
def loadSettled (cfg : RuntimeConfig) (h : History) (logPath : System.FilePath) : IO Nat := do
  let path := settledPath logPath
  if ! (← path.pathExists) then return 0
  let text ← IO.FS.readFile path
  let turn := ((text.splitOn " ").head?.bind String.toNat?).getD 0
  if text = settledText cfg h turn then return turn
  IO.eprintln s!"warning: {path} ignored, it is not of this log"
  return 0

/-! ## The server -/

/-- A server's state. -/
structure Server where
  /-- What the runtime steps under. -/
  cfg     : RuntimeConfig
  /-- The log and the states kept along it. -/
  history : History
  /-- The state after the last entry. -/
  rs      : RuntimeState
  /-- The last snapshot being saved. -/
  saving  : Task (Except IO.Error Unit) := .pure (.ok ())
  /-- How many entries that snapshot stands after. -/
  saved   : Nat := 0
  /-- The turn to follow next.  Every turn before it has its entries from
      L1's inbox in the log.  At a start that is not known of the last turn
      the log has, for its writing may have been cut short. -/
  turn    : Nat
  /-- The first turn that is not settled.  It is never after `turn`. -/
  settled : Nat
  /-- How many periods have settled claims, as far as L1 has said, and the
      state after them. -/
  confirmed : Option (Nat × CommittedState) := none
  /-- Until when actions may be submitted into the turn before that one, in
      milliseconds of the monotonic clock. -/
  openTo  : Nat := 0
  /-- What L1 drew for the last periods, as far as the last turn followed
      said. -/
  draws : List (Nat × UInt64) := []
  /-- The last request to follow a turn that was done, without its lease. -/
  told    : ByteArray := .empty
  /-- Where the readers of the events are. -/
  readers : List EventReader := []
  /-- The log, locked for as long as this holds it. -/
  lock    : IO.FS.Handle

/-- Serve and write the log at `logPath`: lock it against a second
    writer, drop a torn append, replay, and be ready for the next
    action. -/
def openLog (cfg : RuntimeConfig) (genesis : ExtendedState) (logPath : System.FilePath)
    (interval : Nat := keptInterval) : IO (Except String Server) := do
  let lock ← IO.FS.Handle.mk logPath .append
  if ! (← lock.tryLock) then
    return .error "another process is writing this log"
  match ← loadAndTruncate logPath with
  | .error c => return .error s!"log refused at byte {c.offset}: {repr c.error}"
  | .ok (entries, torn?) =>
    if let some e := torn? then
      IO.eprintln s!"warning: truncated partial tail ({repr e})"
    let entries := entries.toArray
    let history ← loadHistory genesis logPath entries interval
    match history.stateAt cfg entries.size with
    | .error e => return .error s!"replay failed: {repr e}"
    | .ok (cs, history) =>
      let rs : RuntimeState :=
        { cs with
          policy := cfg.policy, prevHash := history.prevHashAt entries.size
          logIndex := entries.size, next := nextSlot entries.toList, logPath
          deploymentId := cfg.deploymentId }
      let settled ← loadSettled cfg history logPath
      let turn := max settled ((entries.back?.elim 0 (·.position)) / Governance.slotsPerTurn)
      return .ok { cfg, history, rs, turn, settled, lock }

/-- Save a kept state of the log to `path`, once the last save is done. -/
def startSave (sv : Server) (path : System.FilePath) (j : Nat) (cs : CommittedState) :
    IO Server := do
  let count := j * sv.history.interval
  let seedHash := sv.history.prevHashAt count
  -- `replaceSnapshot` takes the state, not the snapshot, and is not
  -- inlined: the compiler would encode a snapshot named here before it
  -- starts the task, and the action would wait for it.
  let saving ← IO.bindTask sv.saving fun before => do
    if let .error e := before then IO.eprintln s!"warning: snapshot not saved: {e}"
    IO.asTask (replaceSnapshot path cs seedHash count)
  return { sv with saving }

/-- Save the last kept state with an entry after it, unless it is saved or
    a save is going on. -/
def saveKept (sv : Server) : IO Server := do
  let j := (sv.history.entries.size - 1) / sv.history.interval
  let count := j * sv.history.interval
  if count = 0 ∨ count = sv.saved ∨ ! (← IO.hasFinished sv.saving) then return sv
  let some cs := sv.history.kept[j]? | return sv
  return { ← startSave sv (snapshotPath sv.rs.logPath) j cs with saved := count }

/-- The sequence number of the log's last entry (docs/abi.md §11.1), 0 while
    it has none. -/
def lastSeq (sv : Server) : Nat := sv.history.entries.back?.elim 0 (·.position + 1)

/-- Why `st` can go into no turn now, if so.  It can go into the one that is
    open, and into no other: the entries of a later one are not known yet. -/
def closed? (sv : Server) (st : SignedAction) : IO (Option String) := do
  if sv.openTo ≤ (← IO.monoMsNow) then return some "NoTurnOpen"
  return if sv.turn ≤ sv.rs.placeOf st / Governance.slotsPerTurn then some "TurnFull" else none

/-- Would this action run?  While it can go into no turn there is no answer,
    as `submit` has none.  One that waits for a relayer needs no open turn. -/
def outlook (sv : Server) (action : ByteArray) : IO Reply := do
  match Encodable.decodeAllBytes (T := SignedAction) action with
  | .error e => return .text .malformed s!"{repr e}"
  | .ok st =>
    if !st.limits.relayOnly then
      if let some why ← closed? sv st then return .text .busy why
    return .text .ok (sv.rs.outlook (sv.draws.lookup ·) st).json

/-- Process one submitted action, if a turn is open to it.  The answer
    is the number of its entry.  A refusal says whether the nonce is spent,
    since the action may then be in the log already.  A "relay only" action
    waits for a relayer. -/
def submit (sv : Server) (action : ByteArray) : IO (Server × Reply) := do
  match Encodable.decodeAllBytes (T := SignedAction) action with
  | .error e => return (sv, .text .malformed s!"{repr e}")
  | .ok st =>
    if st.limits.relayOnly then return (sv, .text .busy "RelayOnly")
    if let some why ← closed? sv st then return (sv, .text .busy why)
    if !trueDraw (sv.draws.lookup ·) (sv.rs.placeOf st / Governance.slotsPerTurn) st.action then
      return (sv, .text .refused "FalseDraw")
    match ← processSignedActionWith sv.cfg.verify sv.cfg.deploymentId sv.rs st with
    | .ok r =>
      let sv ← saveKept { sv with
        history := sv.history.push r.entry r.state.toCommittedState, rs := r.state }
      return (sv, .text .ok s!"{lastSeq sv}")
    | .error e =>
      if st.nonce < expectsNonce sv.rs.state st.signer then
        return (sv, .text .refused "NonceSpent")
      return (sv, .text .refused <| match e with
        | .budgetRejected => "InsufficientBudget"
        | .pastLimits => "PastLimits"
        | .notAdmissible => "NotAdmissible")

/-- How many entries two logs that share the first `count` have in common.
    An entry names the one before it, so equal hashes are equal logs. -/
def agree (old new : Array LogEntry) (count : Nat) : Nat :=
  if h : count < old.size ∧ count < new.size then
    if LogEntry.hash old[count] = LogEntry.hash new[count] then agree old new (count + 1)
    else count
  else count
termination_by old.size - count

/-- Where the log stands: the turn to send next, the first turn that is not
    settled and the number of entries. -/
def standing (sv : Server) : Reply :=
  .text .ok s!"{sv.turn} {sv.settled} {sv.history.entries.size}"

/-- Settle the turns before `turn`, as far as the log has followed them. -/
def settle (sv : Server) (turn : Nat) : IO (Server × Reply) := do
  let turn := min turn sv.turn
  if turn ≤ sv.settled then return (sv, standing sv)
  let path := settledPath sv.rs.logPath
  let partly : System.FilePath := path.toString ++ ".partial"
  IO.FS.writeFile partly (settledText sv.cfg sv.history turn)
  IO.FS.rename partly path
  let sv := { sv with settled := turn }
  return (sv, standing sv)

/-- L1 has settled the claims of the first `periods` periods: keep the state
    that it pays withdrawals from, and drop those that only disputes asked for.
    To say it again, or before the log has come so far, does nothing. -/
def confirm (sv : Server) (periods : Nat) : IO (Server × Reply) := do
  let turn := periods * Bridge.periodTurns
  if periods = 0 ∨ sv.turn < turn ∨ sv.confirmed.any (periods ≤ ·.1) then
    return (sv, standing sv)
  let count := sv.history.countBefore (turn * Governance.slotsPerTurn)
  match sv.history.stateAt sv.cfg count with
  | .error e => return (sv, .text .refused s!"replay failed: {repr e}")
  | .ok (cs, history) =>
    let sv := { sv with history := history.forget count, confirmed := some (periods, cs) }
    let j := count / history.interval
    let sv ← match history.kept[j]? with
      | some cs => startSave sv (confirmedPath sv.rs.logPath) j cs
      | none => pure sv
    return (sv, standing sv)

/-- Take actions into `turn` for `lease` seconds more, if it is the newest. -/
def renew (sv : Server) (turn lease : Nat) : IO Server := do
  if turn + 1 < sv.turn then return sv
  return { sv with openTo := (← IO.monoMsNow) + lease * 1000 }

/-- Make the log follow what L1 has of `turn` before slot `stop`
    (`History.follow`): cut it where it parts from that, and append what the
    list and the later actions left.  If this is the newest turn, actions
    may be submitted behind `stop` for `lease` seconds more, at `fees`.

    The answer is `standing`.  A turn past the one wanted does nothing, so a
    client that is told of an earlier turn goes on from there, after a
    restart as well.  Neither does a settled one.  `told` is the request
    without its lease. -/
def follow (sv : Server) (turn stop lease : Nat) (fees : PostingFees)
    (draws : List (Nat × UInt64)) (list : List (Nat × ReadEntry)) (told : ByteArray) : IO (Server × Reply) := do
  if sv.turn < turn ∨ turn < sv.settled then return (sv, standing sv)
  let sv ← renew sv turn lease
  let rs := sv.rs
  let first := turn * Governance.slotsPerTurn
  -- What is posted or promised begins where the holder's blobs do.
  let blobs := (list.find? (·.2.byHolder)).elim (first + stop) (·.1)
  match sv.history.follow sv.cfg rs.toCommittedState first (first + stop) list with
  | .error e => return (sv, .text .refused s!"replay failed: {repr e}")
  | .ok (stays, history, cs) =>
    let old := sv.history.entries
    let stays := agree old history.entries stays
    if stays < old.size then
      let dropped := (old.extract stays old.size).foldl (fun n e => n + (encodeFrame e).length) 0
      truncateFile rs.logPath ((← rs.logPath.metadata).byteSize.toNat - dropped)
    let size := history.entries.size
    appendEntries rs.logPath (history.entries.extract stays size).toList
    let rs := { rs with
      toCommittedState := cs, prevHash := history.prevHashAt size, logIndex := size
      next := max rs.next (max (first + stop) (nextSlot history.entries.toList))
      blobs := if sv.turn ≤ turn + 1 then blobs else rs.blobs
      rates := if sv.turn ≤ turn + 1 then fees.rates else rs.rates }
    let sv ← saveKept { sv with
      history, rs, told, turn := max sv.turn (turn + 1)
      draws := if sv.turn ≤ turn + 1 then draws else sv.draws
      saved := if stays < sv.saved then 0 else sv.saved }
    return (sv, standing sv)

/-- Answer one request.  To say again what was said last of the newest turn
    only renews its lease. -/
def handle (sv : Server) (frame : ByteArray) : IO (Server × Reply) := do
  let said := frame.extract 0 13 ++ frame.extract 17 frame.size
  if 17 ≤ frame.size && said == sv.told then
    let sv ← renew sv (beToNat frame 1 8) (beToNat frame 13 4)
    return (sv, standing sv)
  match Request.decode frame with
  | none => return (sv, .text .malformed "unknown request")
  | some (.submit action) => submit sv action
  | some (.outlook action) => return (sv, ← outlook sv action)
  | some (.follow turn stop lease fees draws list) =>
    follow sv turn stop lease fees draws list said
  | some (.settle turn) => settle sv turn
  | some (.posting turn first used) =>
    match sv.history.posting turn first used with
    | some slots =>
      let elements := (slots.flatMap slotToElements).flatten
      return (sv, .text .ok (HexFormat.bytesHex ⟨elements.toArray⟩))
    | none => return (sv, .text .refused "the turn's actions do not fit its blobs")
  | some (.relay turn waits fees wanted) =>
    let rates (slots : Nat) : SlotRates :=
      { fees with relay? := some (relayFee (L1Inbox.wholeSegments slots) fees.baseFee waits) }.rates slots
    let wanted := wanted.filter (trueDraw (sv.draws.lookup ·) turn ·.2.action)
    let chosen := relayChoice sv.cfg turn rates sv.rs.state wanted
    let elements := ((relaySlots chosen).flatMap slotToElements).flatten
    return (sv, .text .ok <|
      " ".intercalate (chosen.map (toString ·.1) ++ [HexFormat.bytesHex ⟨elements.toArray⟩]))
  | some (.events cursor) =>
    match sv.history.events sv.cfg sv.readers (sv.settled * Governance.slotsPerTurn) cursor with
    | .ok (text?, readers, history) =>
      let sv := { sv with readers, history }
      return (sv, match text? with
        | some text => .text .ok text
        | none => .text .busy "replaying")
    | .error e => return (sv, .text .refused s!"replay failed: {repr e}")
  | some (.roots turn) =>
    if sv.turn ≤ turn then return (sv, notFollowed)
    return (sv, .text .ok (" ".intercalate ((sv.history.turnRoots turn).map HexFormat.bytesHex)))
  | some (.steps turn segment list) =>
    if sv.turn ≤ turn then return (sv, notFollowed)
    match sv.history.segmentSteps sv.cfg turn segment list with
    | .ok (steps, history) =>
      let table := Encoding.PolicyTable.encodeAsBytes Bridge.binaryTable
      let lines := steps.map fun (position, b) =>
        s!"{position % Governance.slotsPerTurn} {HexFormat.bytesHex (stepAbi b).encode}"
      return ({ sv with history }, .text .ok <|
        "\n".intercalate (HexFormat.bytesHex table :: lines))
    | .error e => return (sv, .text .refused s!"replay failed: {repr e}")
  | some (.confirmed periods) => confirm sv periods
  | some (.withdrawal id) =>
    let shown := sv.confirmed.bind fun (periods, cs) =>
      (cs.withdrawal id).map fun (wd, proof) => withdrawalCall (periods - 1) wd proof
    return (sv, match shown with
      | some call => .text .ok (HexFormat.bytesHex call)
      | none => .text .refused "not in a settled period")
  | some (.made first) =>
    let made := withdrawalsMade sv.rs.state.bridge first (sv.settled * Governance.slotsPerTurn)
    return (sv, .text .ok (String.join (made.map (fun wd => HexFormat.bytesHex (withdrawalAbi wd).encode))))
  | some (.owed account skipped owner deposits) =>
    let deposits := deposits.filterMap fun (turn, first, action) => InboxDeposit.of turn first action
    -- Before anything settles, that is the state that the ledger starts from.
    let now := UInt64.ofNat ((sv.confirmed.map (·.1)).getD 0 * Bridge.periodTurns)
    let settled : Except ReplayError (CommittedState × History) := match sv.confirmed with
      | some (_, cs) => .ok (cs, sv.history)
      | none => sv.history.stateAt sv.cfg 0
    match settled with
    | .ok (cs, history) =>
      let lines := (owedAt cs now account owner deposits skipped owedAtOnce).map fun o =>
        s!"{o.what} {o.resource} {o.amount} {HexFormat.bytesHex o.call}"
      return ({ sv with history }, .text .ok ("\n".intercalate (HexFormat.bytesHex cs.root :: lines)))
    | .error e => return (sv, .text .refused s!"replay failed: {repr e}")
  | some (.query q) =>
    match q.answer sv.cfg sv.history with
    | .ok (text, history) => return ({ sv with history }, .text .ok text)
    | .error e => return (sv, .text .refused s!"replay failed: {repr e}")
where
  /-- The log has not come so far. -/
  notFollowed : Reply := .text .refused "the log has not followed that turn"

/-- Answer requests until the input ends. -/
partial def loop (input output : IO.FS.Stream) (sv : Server) : IO UInt32 := do
  let some head ← readExactOrEof input 4 | finish
  let len := beToNat head 0 4
  if len > maxRequestBytes then
    IO.eprintln s!"serve: a request claims {len} bytes (at most {maxRequestBytes})"
    return 1
  let some frame ← readExactOrEof input len | throw <| IO.userError "input ended after a length"
  let (sv, reply) ← handle sv frame
  output.write reply.frame
  output.flush
  loop input output sv
where
  /-- At the end of the input, let a snapshot in progress reach the
      disk. -/
  finish : IO UInt32 := do
    if let .error e ← IO.wait sv.saving then
      IO.eprintln s!"warning: snapshot not saved: {e}"
    return 0

/-- Say the server is ready, with the number of entries it holds and that of
    the last of them, then answer requests. -/
def run (input output : IO.FS.Stream) (sv : Server) : IO UInt32 := do
  output.write (Reply.frame ⟨.ok, beU64 sv.history.entries.size ++ beU64 (lastSeq sv)⟩)
  output.flush
  loop input output sv

end Serve
end Runtime
end LegalKernel
