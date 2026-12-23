-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Runtime.Serve: the long-lived kernel process
(`Runtime.Serve`), driven through its frames, and the
states a history keeps (`Runtime.History`).
-/

import LegalKernel
import LegalKernel.Test.Framework
import LegalKernel.Test.Runtime.LoopHappyPath

namespace LegalKernel.Test.Runtime
namespace Serve

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.Runtime
open LegalKernel.Runtime.Serve
open LegalKernel.Test
open LegalKernel.Test.Runtime.LoopHappyPath (es0 testDeploymentId)

/-- A signature that names its message, so one made for another
    deployment does not verify. -/
def sign (msg : ByteArray) : Signature := hashBytes msg ++ ByteArray.mk (Array.replicate 33 0)

/-- What the servers here run under. -/
def cfg : RuntimeConfig :=
  { verify := fun _ msg sig => sig == sign msg, policy := .unrestricted, deploymentId := testDeploymentId }

/-- The interval between kept states here. -/
def interval : Nat := 4

/-- `n` transfers of 1 by actor 10, each signed for the state the ones
    before it reach. -/
def transfers (n : Nat) : List SignedAction :=
  (List.range n).map fun k =>
    let action : Action := .transfer 1 10 20 1
    ⟨action, 10, k, sign (signingInput action 10 k testDeploymentId)⟩

/-- An action's bytes. -/
def bytesOf (st : SignedAction) : ByteArray := Encodable.encodeBytes (T := SignedAction) st

/-- The bytes of a request. -/
def request (kind : UInt8) (body : ByteArray) : ByteArray := ByteArray.mk #[kind] ++ body

/-- The bytes of a question. -/
def question (kind : UInt8) (args : List Nat) : ByteArray :=
  request kind (args.foldl (fun acc n => acc ++ beU64 n) .empty)

/-- Run a server on these requests; its exit code and replies, the ready
    frame's entry count first. -/
def talk (sv : Server) (requests : List ByteArray) : IO (UInt32 × Nat × List (UInt8 × String)) := do
  let input ← IO.mkRef { data := requests.foldl (fun acc r => acc ++ beU32 r.size ++ r) .empty }
  let output ← IO.mkRef {}
  let code ← run (.ofBuffer input) (.ofBuffer output) sv
  let bytes := (← output.get).data
  let mut replies := []
  let mut at_ := 0
  while at_ < bytes.size do
    let len := beToNat bytes at_ 4
    replies := (bytes.get! (at_ + 4), bytes.extract (at_ + 5) (at_ + 4 + len)) :: replies
    at_ := at_ + 4 + len
  match replies.reverse with
  | (0, count) :: rest =>
    return (code, beToNat count 0 8, rest.map fun (s, b) => (s, String.fromUTF8! b))
  | _ => throw <| IO.userError "no ready frame"

/-- Run `body` with a log path in a directory of its own. -/
def withLog (body : System.FilePath → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun dir => body (dir / "log")

/-- A writer on `log`; an error fails the test. -/
def writer (log : System.FilePath) : IO Server := do
  match ← openWriter cfg es0 log interval with
  | .ok sv => return sv
  | .error e => throw <| IO.userError s!"writer refused: {e}"

/-- Submit `n` transfers to a fresh log and end the session. -/
def writeLog (log : System.FilePath) (n : Nat) : IO Unit := do
  let (code, _, replies) ← talk (← writer log) ((transfers n).map (request 0 ∘ bytesOf))
  assertEq (0 : UInt32) code "exit code"
  assertEq (List.replicate n ((0 : UInt8), "")) replies "every transfer accepted"

/-- The log's entries. -/
def entriesOf (log : System.FilePath) : IO (Array LogEntry) := do
  match ← readAllEntries log with
  | .ok (entries, _, none) => return entries.toArray
  | _ => throw <| IO.userError "log does not read back whole"

/-- The root entry `i` records, in hex. -/
def rootAt (entries : Array LogEntry) (i : Nat) : String :=
  ((entries[i]?.map (·.postStateHash)).map HexFormat.bytesHex).getD "none"

/-- The answer of the one-question subcommands: a replay from genesis
    that keeps nothing. -/
def coldAnswer (entries : Array LogEntry) (q : LogQuery) : Except String String :=
  match q.answer cfg { genesis := es0, interval := 0, entries } with
  | .ok (text, _) => .ok text
  | .error e => .error e.message

/-- Every request kind reads back; every other shape is refused. -/
def requestsDecode : TestCase := {
  name := "requests decode by kind and body length"
  body := do
    let ok (frame : ByteArray) (r : Request) (what : String) :=
      assert (Request.decode frame = some r) what
    ok (request 0 "abc".toUTF8) (.submit "abc".toUTF8) "submit"
    ok (question 1 [7]) (.query (.stateRoot 7)) "state root"
    ok (question 2 [7]) (.query (.terminateBundle 7 none)) "bundle"
    ok (question 2 [7, 4, 2 ^ 63]) (.query (.terminateBundle 7 (some (4, 2 ^ 63)))) "bundle in batch"
    ok (question 3 [4, 8]) (.query (.batchExport 4 8)) "batch"
    ok (question 4 [4, 8, 7]) (.query (.actionProof 4 8 7)) "action proof"
    for (frame, what) in [(.empty, "empty"), (question 1 [], "no index"), (question 1 [1, 2], "two"),
        (question 2 [1, 2], "half a batch"), (question 5 [1], "unknown kind")] do
      assert (Request.decode frame).isNone what
}

/-- A session: submissions are logged, refusals name their reason and
    leave the log alone, and every question gets the answer a replay from
    genesis gives. -/
def sessionMatchesColdReplay : TestCase := {
  name := "a session's answers are those of a replay from genesis"
  body := withLog fun log => do
    let sts := transfers 10
    let questions := (List.range 11).map LogQuery.stateRoot ++
      [.terminateBundle 6 none, .terminateBundle 6 (some (5, 9)), .batchExport 5 9,
       .actionProof 5 9 6, .batchExport 9 9, .actionProof 5 9 9, .terminateBundle 10 none,
       .stateRoot 11, .batchExport 5 11]
    let encode : LogQuery → ByteArray
      | .stateRoot i => question 1 [i]
      | .terminateBundle i none => question 2 [i]
      | .terminateBundle i (some (p, s)) => question 2 [i, p, s]
      | .batchExport p s => question 3 [p, s]
      | .actionProof p s i => question 4 [p, s, i]
    let refused := (sts.take 1).map (request 0 ∘ bytesOf) ++ [request 0 "junk".toUTF8, request 9 .empty]
    let overBudget := (transfers 11).drop 10 |>.map (request 0 ∘ bytesOf)
    let (code, held, replies) ← talk (← writer log)
      (sts.map (request 0 ∘ bytesOf) ++ refused ++ overBudget ++ questions.map encode)
    assertEq (0 : UInt32) code "exit code"
    assertEq 0 held "a new log holds nothing"
    assertEq (List.replicate 10 ((0 : UInt8), "")) (replies.take 10) "accepted"
    let rest := replies.drop 10
    assertEq (some ((1 : UInt8), "NotAdmissible")) rest[0]? "a replayed action"
    assertEq (some (2 : UInt8)) (rest[1]?.map (·.1)) "bytes that are no action"
    assertEq (some ((2 : UInt8), "unknown request")) rest[2]? "an unknown kind"
    assertEq (some ((1 : UInt8), "InsufficientBudget")) rest[3]? "past the budget"
    let entries ← entriesOf log
    assertEq 10 entries.size "only the accepted actions are logged"
    let cold := questions.map fun q => match coldAnswer entries q with
      | .ok text => ((0 : UInt8), text)
      | .error e => ((1 : UInt8), e)
    assertEq cold (rest.drop 4) "answers"
    assertEq 5 ((rest.drop 4).filter (·.1 == 1)).length "the last five have no answer"
}

/-- A state is kept at each multiple of the interval, and reaching an
    index keeps the ones on the way. -/
def keptStates : TestCase := {
  name := "a history keeps the state at every interval it passes"
  body := withLog fun log => do
    writeLog log 10
    let h : History := { genesis := es0, interval, entries := ← entriesOf log }
    match h.stateAt cfg 10 with
    | .error e => throw <| IO.userError s!"{repr e}"
    | .ok (_, h) =>
      assertEq [1, 2] h.kept.keys "kept at 4 and 8"
      -- A verifier that refuses everything shows where a replay starts.
      let refusing := { cfg with verify := fun _ _ _ => false }
      assert (h.stateAt refusing 8 matches .ok _) "a kept state needs no replay"
      assert (h.stateAt refusing 9 matches .error (.notAdmissible 8)) "replay starts at 8"
      assert (h.stateAt refusing 3 matches .error (.notAdmissible 0)) "replay starts at 0"
}

/-- A restart replays from the snapshot a session left, to the same
    state, and goes on. -/
def restartFromSnapshot : TestCase := {
  name := "a restart starts from the saved snapshot and continues"
  body := withLog fun log => do
    writeLog log 6
    assert (← (snapshotPath log).pathExists) "the session saved a snapshot"
    let entries ← entriesOf log
    match ← loadSnapshot (snapshotPath log) with
    | .error e => throw <| IO.userError s!"{repr e}"
    | .ok snap =>
      assertEq 4 snap.logIndex "at the interval"
      assert (usableSnapshot entries interval snap matches .ok (1, _)) "usable"
      assert (usableSnapshot (entries.extract 0 4) interval snap matches .error _)
        "with no entry after it, nothing would check the deployment id"
      assert (usableSnapshot entries 3 snap matches .error _) "not at a multiple of 3"
      let other := entries.modify 3 ({ · with postStateHash := zeroHash })
      assert (usableSnapshot other interval snap matches .error _) "another log's"
      assert (usableSnapshot entries interval
        { snap with encodedState := Encodable.encodeBytes (T := ExtendedState) es0 }
          matches .error _) "a state without the recorded root"
    let sv ← writer log
    assertEq 6 sv.history.entries.size "entries"
    let next := (transfers 7).drop 6 |>.map (request 0 ∘ bytesOf)
    let (_, held, replies) ← talk sv (next ++ [question 1 [7]])
    assertEq 6 held "ready with the log's entries"
    let entries ← entriesOf log
    assertEq [((0 : UInt8), ""), (0, rootAt entries 6)] replies
      "the next action is accepted on top"
}

/-- A snapshot does not let a server run a log under another deployment
    id, and an unusable one is only slower. -/
def snapshotIsChecked : TestCase := {
  name := "a snapshot cannot change what a log means"
  body := withLog fun log => do
    writeLog log 6
    let foreign := { cfg with deploymentId := ByteArray.mk #[1] }
    assert ((← openWriter foreign es0 log interval) matches .error _) "another deployment"
    IO.FS.writeBinFile (snapshotPath log) "junk".toUTF8
    let sv ← writer log
    assertEq [1] sv.history.kept.keys "replayed from genesis"
}

/-- One writer at a time. -/
def oneWriter : TestCase := {
  name := "a second writer on a log is refused"
  body := withLog fun log => do
    let first ← writer log
    assert ((← openWriter cfg es0 log interval) matches .error _) "while the first runs"
    let _ ← talk first []
}

/-- A follower sees the entries another process appends, once they are
    whole, and takes no actions. -/
def followerReads : TestCase := {
  name := "a read-only server follows the log"
  body := withLog fun log => do
    writeLog log 5
    let whole ← IO.FS.readBinFile log
    let entries ← entriesOf log
    let cut := whole.size - 7
    let root (i : Nat) := rootAt entries (i - 1)
    IO.FS.writeBinFile log (whole.extract 0 cut)
    let mut sv ← openFollower cfg es0 log interval
    let ask (sv : Server) (i : Nat) := handle sv (question 1 [i])
    let (sv₁, r) ← ask sv 4
    assertEq (root 4) (String.fromUTF8! r.body) "a whole entry"
    let (sv₁, r) ← ask sv₁ 5
    assert (r.status = .refused) "an entry still being written"
    let h ← IO.FS.Handle.mk log .append
    h.write (whole.extract cut whole.size)
    h.flush
    let (sv₁, r) ← ask sv₁ 5
    assertEq (root 5) (String.fromUTF8! r.body) "the same entry, once whole"
    let (_, r) ← handle sv₁ (request 0 .empty)
    assertEq "ReadOnly" (String.fromUTF8! r.body) "no submissions"
}

/-- A follower that has seen a torn append reads the shorter entry a
    restarted writer puts in its place. -/
def followerSurvivesRecovery : TestCase := {
  name := "a read-only server follows a writer that recovered from a crash"
  body := withLog fun log => do
    writeLog log 3
    let whole ← IO.FS.readBinFile log
    let entries ← entriesOf log
    let some third := entries[2]? | throw <| IO.userError "no third entry"
    let two := whole.size - (encodeFrame third).length
    -- A torn append longer than the third entry: its header promises more.
    let torn := ByteArray.mk (frameMagicBytes ++ natToBytesLE 5000 8 ++ List.replicate 4000 7).toArray
    IO.FS.writeBinFile log (whole.extract 0 two ++ torn)
    let sv ← openFollower cfg es0 log interval
    let ask (sv : Server) (i : Nat) := handle sv (question 1 [i])
    let (sv, r) ← ask sv 3
    assert (r.status = .refused) "the append is torn"
    let .ok (_, some _) ← loadAndTruncate log | throw <| IO.userError "no torn append dropped"
    let h ← IO.FS.Handle.mk log .append
    h.write (whole.extract two whole.size)
    h.flush
    let (_, r) ← ask sv 3
    assertEq (rootAt entries 2) (String.fromUTF8! r.body) "the entry in its place"
}

/-- A frame longer than any request ends the process, and so does an end
    of input inside one. -/
def badFrames : TestCase := {
  name := "an oversized or cut request frame ends the server"
  body := withLog fun log => do
    let session (input : ByteArray) : IO UInt32 := do
      loop (.ofBuffer (← IO.mkRef { data := input })) (.ofBuffer (← IO.mkRef {})) (← writer log)
    assertEq (1 : UInt32) (← session (beU32 (maxRequestBytes + 1))) "oversized"
    for cut in [beU32 5, beU32 5 ++ "abc".toUTF8, ByteArray.mk #[0, 0]] do
      let ended ← try let _ ← session cut; pure false catch _ => pure true
      assert ended "cut"
}

/-- The statements the server rests on. -/
def apiStable : TestCase := {
  name := "history API signatures are stable"
  body := do
    let _ : ∀ (cfg : RuntimeConfig) (h h' : History) (idx : Nat) (cs : CommittedState),
        h.Sound cfg → idx ≤ h.entries.size → h.stateAt cfg idx = .ok (cs, h') →
        replayPrefix cfg h.genesis h.entries idx = .ok cs ∧ h'.Sound cfg ∧
          h'.entries = h.entries := @History.stateAt_eq_replayWith
    let _ : ∀ (cfg : RuntimeConfig) (genesis : ExtendedState) (interval : Nat)
        (entries : Array LogEntry), History.Sound cfg { genesis, interval, entries } :=
      @History.sound_ofEntries
    let _ : ∀ (cfg : RuntimeConfig) (h : History) (st : SignedAction) (cs : CommittedState)
        (es' : ExtendedState), h.Sound cfg →
        replayPrefix cfg h.genesis h.entries h.entries.size = .ok cs →
        runtimeStep cfg cs.state h.entries.size st = .ok es' →
        let next := cs.advance es' st
        let h' := h.push (acceptedEntry (h.prevHashAt h.entries.size) st next) next
        h'.Sound cfg ∧ replayPrefix cfg h'.genesis h'.entries h'.entries.size = .ok next :=
      @History.sound_push_accepted
}

/-- All tests. -/
def tests : List TestCase :=
  [requestsDecode, sessionMatchesColdReplay, keptStates, restartFromSnapshot, snapshotIsChecked,
   oneWriter, followerReads, followerSurvivesRecovery, badFrames, apiStable]

end Serve
end LegalKernel.Test.Runtime
