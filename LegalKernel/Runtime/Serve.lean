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
(`Runtime.History`), and answers framed requests: submit an action, or
one of the log questions of `Runtime.LogQuery`.  An action costs the
cells it writes, whatever the length of the log.

At each multiple of `keptInterval` the server also saves a snapshot next
to the log, on a thread of its own.  A restart replays from it, so the
log's length costs a restart only the reading of the file.  The snapshot
is the operator's own file, like the log's settings: the server takes one
only if its state has the root the log records at that point, and only if
an entry follows it, whose replay then checks the deployment id and the
policy.  Without a usable one it replays from genesis.

A read-only server follows a log another process writes and answers
questions about it.

This module is non-TCB.
-/

import LegalKernel.Runtime.EventStream
import LegalKernel.Runtime.LogQuery
import LegalKernel.Runtime.Loop

namespace LegalKernel
namespace Runtime
namespace Serve

open LegalKernel.Authority
open LegalKernel.Encoding

/-! ## The wire format

A frame is a 4-byte big-endian length and that many bytes.  A request is
a kind byte and its body, a reply a status byte and its body; an index is
8 bytes big-endian. -/

/-- The longest request a server reads.  An action is at most 2,048
    bytes; a longer frame ends the process, for no client sends one. -/
def maxRequestBytes : Nat := 64 * 1024

/-- A request. -/
inductive Request where
  /-- Kind 0: process this CBE-encoded `SignedAction`. -/
  | submit (action : ByteArray)
  /-- Kinds 1 to 4: answer a question about the log. -/
  | query (q : LogQuery)
  deriving DecidableEq

/-- Read a request; `none` if the kind is unknown or the body is not the
    length its kind has. -/
def Request.decode (frame : ByteArray) : Option Request :=
  let arg (i : Nat) : Nat := beToNat frame (1 + 8 * i) 8
  if frame.size = 0 then none
  else match frame.get! 0, frame.size - 1 with
    | 0, _ => some (.submit (frame.extract 1 frame.size))
    | 1, 8 => some (.query (.stateRoot (arg 0)))
    | 2, 8 => some (.query (.terminateBundle (arg 0) none))
    | 2, 24 => some (.query (.terminateBundle (arg 0) (some (arg 1, arg 2))))
    | 3, 16 => some (.query (.batchExport (arg 0) (arg 1)))
    | 4, 24 => some (.query (.actionProof (arg 0) (arg 1) (arg 2)))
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
  deriving DecidableEq, Repr

/-- The status byte. -/
def Status.byte : Status → UInt8
  | .ok => 0
  | .refused => 1
  | .malformed => 2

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

/-- Replace the snapshot file, whole or not at all. -/
@[noinline] def replaceSnapshot (rs : RuntimeState) : IO Unit := do
  let path := snapshotPath rs.logPath
  let partly : System.FilePath := path.toString ++ ".partial"
  saveSnapshot partly (takeSnapshot rs.toCommittedState rs.prevHash rs.logIndex)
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

/-- The history of a log just read, seeded with the snapshot next to it
    when there is a usable one. -/
def loadHistory (genesis : ExtendedState) (logPath : System.FilePath)
    (entries : Array LogEntry) (interval : Nat) : IO History := do
  let fresh : History := { genesis, interval, entries }
  if ! (← (snapshotPath logPath).pathExists) then
    return fresh
  let read ← loadSnapshot (snapshotPath logPath)
  match (read.mapError fun e => s!"{repr e}") >>= usableSnapshot entries interval with
  | .ok (j, cs) => return { fresh with kept := fresh.kept.insert j cs }
  | .error why =>
    IO.eprintln s!"warning: snapshot ignored, replaying from genesis: {why}"
    return fresh

/-! ## The server -/

/-- Where the log's new entries come from. -/
inductive Source where
  /-- This process writes them: the state after the last one, the last
      snapshot being saved, and the log, locked for as long as this
      holds it. -/
  | writer (rs : RuntimeState) (saving : Task (Except IO.Error Unit)) (lock : IO.FS.Handle)
  /-- Another process does: the log's path, where the entries read so far
      end, and the log open there, unless a part of an append was read
      too. -/
  | follower (logPath : System.FilePath) (offset : Nat) (log : Option IO.FS.Handle)

/-- A server's state. -/
structure Server where
  /-- What the runtime steps under. -/
  cfg     : RuntimeConfig
  /-- The log and the states kept along it. -/
  history : History
  /-- Where new entries come from. -/
  source  : Source

/-- Serve and write the log at `logPath`: lock it against a second
    writer, drop a torn append, replay, and be ready for the next
    action. -/
def openWriter (cfg : RuntimeConfig) (genesis : ExtendedState) (logPath : System.FilePath)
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
          logIndex := entries.size, logPath, deploymentId := cfg.deploymentId
          pricing := cfg.pricing }
      return .ok { cfg, history, source := .writer rs (.pure (.ok ())) lock }

/-- Serve questions about the log another process writes at `logPath`. -/
def openFollower (cfg : RuntimeConfig) (genesis : ExtendedState) (logPath : System.FilePath)
    (interval : Nat := keptInterval) : IO Server :=
  return { cfg, history := { genesis, interval, entries := #[] }
           source := .follower logPath 0 (← IO.FS.Handle.mk logPath .read) }

/-- Save the state `rs`, one entry ago the newest, if it ends an interval
    and the last save is done. -/
def saveKept (interval : Nat) (rs : RuntimeState) (saving : Task (Except IO.Error Unit)) :
    IO (Task (Except IO.Error Unit)) := do
  if rs.logIndex = 0 ∨ rs.logIndex % interval ≠ 0 ∨ ! (← IO.hasFinished saving) then
    return saving
  if let .error e := saving.get then
    IO.eprintln s!"warning: snapshot not saved: {e}"
  -- `replaceSnapshot` takes the state, not the snapshot, and is not
  -- inlined: the compiler would encode a snapshot named here before it
  -- starts the task, and the action would wait for it.
  IO.asTask (replaceSnapshot rs)

/-- Process one submitted action. -/
def submit (sv : Server) (action : ByteArray) : IO (Server × Reply) := do
  let .writer rs saving lock := sv.source
    | return (sv, .text .refused "ReadOnly")
  match Encodable.decodeAllBytes (T := SignedAction) action with
  | .error e => return (sv, .text .malformed s!"{repr e}")
  | .ok st =>
    match ← processSignedActionWith sv.cfg.verify sv.cfg.deploymentId rs st with
    | .ok r =>
      let saving ← saveKept sv.history.interval rs saving
      return ({ sv with
          history := sv.history.push r.entry r.state.toCommittedState
          source := .writer r.state saving lock }, .text .ok "")
    | .error .budgetRejected => return (sv, .text .refused "InsufficientBudget")
    | .error .notAdmissible => return (sv, .text .refused "NotAdmissible")

/-- Take in what the writer appended since the last look.  An append seen
    in part is read again from its start at the next look: a writer that
    restarts after a crash removes it and writes another in its place. -/
def catchUp (sv : Server) : IO Server := do
  let .follower logPath offset log := sv.source | return sv
  let log ← match log with
    | some log => pure log
    | none => openAt logPath .read offset
  let bytes ← log.readBinToEnd
  match decodeLog bytes with
  | .error c => throw <| IO.userError <|
      s!"log refused after entry {sv.history.entries.size}: {repr c.error}"
  | .ok (entries, consumed, _) =>
    -- After a partial append the log is opened again at the next look, not
    -- now: the handle would keep the bytes there today in its buffer.
    let log := if consumed = bytes.size then some log else none
    return { sv with
      history := { sv.history with entries := sv.history.entries ++ entries.toArray }
      source := .follower logPath (offset + consumed) log }

/-- Answer one request. -/
def handle (sv : Server) (frame : ByteArray) : IO (Server × Reply) := do
  match Request.decode frame with
  | none => return (sv, .text .malformed "unknown request")
  | some (.submit action) => submit sv action
  | some (.query q) =>
    let sv ← catchUp sv
    match q.answer sv.cfg sv.history with
    | .ok (text, history) => return ({ sv with history }, .text .ok text)
    | .error e => return (sv, .text .refused e.message)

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
    if let .writer _ saving _ := sv.source then
      if let .error e ← IO.wait saving then
        IO.eprintln s!"warning: snapshot not saved: {e}"
    return 0

/-- Say the server is ready, with the number of entries it holds, then
    answer requests. -/
def run (input output : IO.FS.Stream) (sv : Server) : IO UInt32 := do
  output.write (Reply.frame ⟨.ok, beU64 sv.history.entries.size⟩)
  output.flush
  loop input output sv

end Serve
end Runtime
end LegalKernel
