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
(`Runtime.Serve`), driven through its frames, the states a history keeps
(`Runtime.History`), and a log that follows L1's list (`Runtime.Follow`).
-/

import LegalKernel
import LegalKernel.Runtime.ReplayCli
import LegalKernel.Test.Framework
import LegalKernel.Test.Runtime.LoopHappyPath

namespace LegalKernel.Test.Runtime
namespace Serve

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.Runtime
open LegalKernel.Runtime.Serve
open LegalKernel.FaultProof
open LegalKernel.Governance (segmentSlots)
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
def transfers (n : Nat) (limits : Limits := {}) : List SignedAction :=
  (List.range n).map fun k =>
    let action : Action := .transfer 1 10 20 1
    ⟨action, 10, k, sign (signingInput action 10 k limits testDeploymentId), limits⟩

/-- An action's bytes. -/
def bytesOf (st : SignedAction) : ByteArray := Encodable.encodeBytes (T := SignedAction) st

/-- The bytes of a request. -/
def request (kind : UInt8) (body : ByteArray) : ByteArray := ByteArray.mk #[kind] ++ body

/-- The bytes of a question. -/
def question (kind : UInt8) (args : List Nat) : ByteArray :=
  request kind (args.foldl (fun acc n => acc ++ beU64 n) .empty)

/-- An inbox entry of a turn: its slot, its account and its action's
    bytes. -/
def entryBytes (slot account : Nat) (action : Stream) : ByteArray :=
  ByteArray.mk #[1] ++ beU64 slot ++ beU64 account ++ beU32 action.length ++
    ByteArray.mk action.toArray

/-- A relayed batch: its first slot, what L1 says of its price, and its
    slots. -/
def relayBytes (slot : Nat) (fees : PostingFees) (slots : List Stream) : ByteArray :=
  ByteArray.mk #[2] ++ beU64 slot ++ beU32 slots.length ++ beU64 fees.poster.toNat ++
    beU64 fees.gas ++ beU64 fees.baseFee ++ beU64 fees.blobBaseFee ++
    beU64 (fees.relay?.getD 0 / 2 ^ 64) ++ beU64 (fees.relay?.getD 0 % 2 ^ 64) ++
    ByteArray.mk (slots.flatMap slotToElements).flatten.toArray

/-- L1 charges nothing. -/
def noFees : PostingFees := ⟨0, 0, 0, 0, none⟩

/-- What a slot then costs: the least there is. -/
def least : SlotRates := { price := 1 }

/-- The start of a request to follow a turn up to slot `stop`, in which
    `posted` slots were posted at `fees`, and what L1 drew by period. -/
def turnHead (turn stop lease : Nat) (posted : Nat := 0) (fees := noFees)
    (draws : List (Nat × UInt64) := []) : ByteArray :=
  draws.foldl (init := question 2 [turn] ++ beU32 stop ++ beU32 lease ++ beU32 posted ++
      beU64 fees.poster.toNat ++ beU64 fees.gas ++ beU64 fees.baseFee ++ beU64 fees.blobBaseFee ++
      beU32 draws.length)
    fun acc (period, random) => acc ++ beU64 period ++ beU64 random.toNat

/-- The request to follow `turn` up to `stop`, whose list is runs of posted
    slots and inbox entries, each at its slot, behind what `list` holds. -/
def turnFrame (turn : Nat) (parts : List (Nat × (List Stream ⊕ Nat × Action)))
    (stop : Nat := 3272) (lease : Nat := 0) (fees := noFees) (list : ByteArray := .empty)
    (draws : List (Nat × UInt64) := []) : ByteArray :=
  let posted := (parts.map fun (_, part) => part.elim List.length fun _ => 0).sum
  parts.foldl (init := turnHead turn stop lease posted fees draws ++ list) fun acc (slot, part) => acc ++ match part with
    | .inl slots => ByteArray.mk #[0] ++ beU64 slot ++ beU32 slots.length ++
        ByteArray.mk (slots.flatMap slotToElements).flatten.toArray
    | .inr (account, action) => entryBytes slot account (encodeShortAction action)

/-- Run a server on these requests; its exit code and replies, the ready
    frame's entry count first.  That frame also names the last entry. -/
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
  | (0, ready) :: rest =>
    assertEq (sv.history.entries.back?.elim 0 (·.position + 1)) (beToNat ready 8 8) "last entry"
    return (code, beToNat ready 0 8, rest.map fun (s, b) => (s, String.fromUTF8! b))
  | _ => throw <| IO.userError "no ready frame"

/-- Run `body` with a log path in a directory of its own. -/
def withLog (body : System.FilePath → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun dir => body (dir / "log")

/-- Open turn `turn` for a minute, behind no entries. -/
def opened (turn : Nat) : ByteArray := turnFrame turn [] (stop := 0) (lease := 60)

/-- A server on `log`, with the log's last turn open; an error fails the
    test. -/
def serverOn (log : System.FilePath) : IO Server := do
  match ← openLog cfg es0 log interval with
  | .ok sv =>
    let (sv, _) ← handle sv (opened sv.turn)
    -- A snapshot still being written would keep the directory from going.
    let _ ← IO.wait sv.saving
    return sv
  | .error e => throw <| IO.userError s!"log refused: {e}"

/-- The log's entries. -/
def entriesOf (log : System.FilePath) : IO (Array LogEntry) := do
  match ← readAllEntries log with
  | .ok (entries, _, none) => return entries.toArray
  | _ => throw <| IO.userError "log does not read back whole"

/-- The answers to the submissions that made these entries: their numbers. -/
def accepted (entries : Array LogEntry) : List (UInt8 × String) :=
  entries.toList.map fun e => (0, s!"{e.position + 1}")

/-- Submit `n` transfers to a fresh log and end the session. -/
def writeLog (log : System.FilePath) (n : Nat) : IO Unit := do
  let (code, _, replies) ← talk (← serverOn log) ((transfers n).map (request 0 ∘ bytesOf))
  assertEq (0 : UInt32) code "exit code"
  assertEq (accepted (← entriesOf log)) replies "every transfer accepted"

/-- The root entry `i` records, in hex. -/
def rootAt (entries : Array LogEntry) (i : Nat) : String :=
  ((entries[i]?.map (·.postStateHash)).map HexFormat.bytesHex).getD "none"

/-- The answer of the one-question subcommands: a replay from genesis
    that keeps nothing. -/
def coldAnswer (entries : Array LogEntry) (position : Nat) : String :=
  match (LogQuery.stateRoot position).answer cfg { genesis := es0, interval := 0, entries } with
  | .ok (text, _) => text
  | .error e => s!"{repr e}"

/-- Every request kind reads back; every other shape is refused. -/
def requestsDecode : TestCase := {
  name := "requests decode by kind and body length"
  body := do
    let ok (frame : ByteArray) (r : Request) (what : String) :=
      assertThat (Request.decode frame = some r) what
    ok (request 0 "abc".toUTF8) (.submit "abc".toUTF8) "submit"
    ok (question 1 [7]) (.query (.stateRoot 7)) "state root"
    let slot : Stream := List.replicate 124 5
    ok (turnFrame 2 [(3, .inl [slot, slot]), (9, .inr (7, .revokeLocalPolicy))])
      (.follow 2 3272 0 noFees [] [(6547, .posted least [slot, slot]), (6548, .posted least [slot]),
        (6553, .queued 7 .revokeLocalPolicy)]) "a turn"
    ok (turnFrame 2 [] 8 60) (.follow 2 8 60 noFees [] []) "an empty start of a turn"
    ok (request 3 (beU64 2 ++ beU32 8 ++ beU32 5)) (.posting 2 8 5) "a posting"
    ok (question 4 [7]) (.settle 7) "a settled turn"
    ok (question 5 [7]) (.events (.start 7)) "the events from a position on"
    ok (question 5 [7] ++ zeroHash) (.events (.behind 7 zeroHash)) "the events behind an entry"
    let relay : PostingFees := ⟨9, 110000, 7, 3, some (2 ^ 70)⟩
    let batch := relayBytes 1 relay [slot]
    ok (turnHead 2 3272 0 ++ batch) (.follow 2 3272 0 noFees [] [(6545, .posted (relay.rates 1) [slot])])
      "a relayed batch keeps its own price"
    ok (turnFrame 2 [(8, .inl [slot])] (list := batch))
      (.follow 2 3272 0 noFees [] [(6545, .posted (relay.rates 1) [slot]), (6552, .posted least [slot])])
      "and the holder's slots have theirs"
    -- An element that no slot has makes its slot nothing, as in the contract.
    let raw := ByteArray.mk #[0] ++ beU64 3 ++ beU32 1 ++ ByteArray.mk (Array.replicate 128 1)
    ok (turnHead 2 3272 0 ++ raw) (.follow 2 3272 0 noFees [] [(6547, .posted least [[]])]) "a slot with other bytes"
    ok (question 11 [7]) (.roots 7) "a turn's roots"
    ok (question 13 [7]) (.confirmed 7) "settled claims"
    ok (question 14 [7]) (.withdrawal 7) "a withdrawal's proof"
    ok (question 15 [7]) (.made 7) "final withdrawals"
    let owner := ByteArray.mk (Array.replicate 19 0 ++ #[9])
    let nine : Bridge.EthAddress := ⟨9, by decide⟩
    ok (question 16 [7, 3] ++ owner) (.owed 7 3 nine []) "all that is owed"
    ok (request 17 owner) (.outlook owner) "would it run"
    let credit : Action := .deposit 1 7 300 2
    let short := encodeShortAction credit
    let deposit := beU64 5 ++ beU64 3 ++ beU32 short.length ++ ByteArray.mk short.toArray
    ok (question 16 [7, 0] ++ owner ++ deposit) (.owed 7 0 nine [(5, 3, credit)]) "with a deposit"
    ok (request 12 ((turnFrame 2 [(9, .inl [slot])] (lease := 5)).extract 1 (57 + 13 + 128)))
      (.steps 2 5 [(6553, .posted least [slot])]) "a segment's steps"
    let entry := encodeShortAction .revokeLocalPolicy
    -- Anybody can queue any bytes, and they must not stop the list.
    let after := entryBytes 12 7 entry
    for junk in [entry ++ [0], entry.dropLast, [], [255, 1, 2]] do
      ok (turnHead 2 16 60 ++ entryBytes 9 7 junk ++ after)
        (.follow 2 16 60 noFees [] [(6556, .queued 7 .revokeLocalPolicy)]) s!"{junk}: no action"
    -- A ballot stays if it names what L1 drew, from the draw's period on and
    -- while L1 still has it.
    let ballot : Action := .deal (.ballot (7, 0) 1 false 0 0 9 5 .payer 0 20)
    let listed (position : Nat) (e : ReadEntry) := [(position, e), (position + 1, .queued 7 .revokeLocalPolicy)]
    let parts := [(9, .inr (7, ballot)), (10, .inr (7, .revokeLocalPolicy))]
    for (turn, draws, stays) in ([(540, [(8, 6), (9, 5)], true), (3419, [(9, 5)], true),
        (540, [(9, 6)], false), (540, [(8, 5)], false), (539, [(9, 5)], false), (3420, [(9, 5)], false)] :
          List (Nat × List (Nat × UInt64) × Bool)) do
      let e : ReadEntry := if stays then .queued 7 ballot else .posted {} []
      ok (turnFrame turn parts (draws := draws)) (.follow turn 3272 0 noFees draws (listed (3272 * turn + 9) e))
        s!"a ballot in turn {turn} by {draws}"
      ok (request 12 ((turnFrame turn parts (draws := draws)).extract 1 (10 ^ 6)))
        (.steps turn 0 (listed (3272 * turn + 9) e)) s!"its steps in turn {turn} by {draws}"
    let draws (n : Nat) : List (Nat × UInt64) := (List.range n).map fun i => (i, 7)
    ok (turnFrame 2 [] (draws := draws 48)) (.follow 2 3272 0 noFees (draws 48) []) "as many draws as L1 has"
    for (frame, what) in [(turnFrame 2 [] (draws := draws 49), "one draw more"),
        ((turnFrame 2 [] (draws := draws 1)).extract 0 64, "a draw cut short"), (.empty, "empty"), (question 1 [], "no position"),
        (question 1 [1, 2], "two"), (question 3 [1], "no first slot"),
        (question 4 [], "no settled turn"), (question 6 [1], "unknown kind"), (question 11 [], "no turn's roots"),
        (question 13 [], "no period"), (question 14 [], "no withdrawal"),
        (question 15 [], "no first withdrawal"), (question 16 [7], "no owner"),
        (question 16 [7, 0] ++ ByteArray.mk (Array.replicate 21 0), "a cut deposit"),
        (question 12 [2], "no list"), (question 5 [1, 2], "a short hash"), (question 2 [], "no turn"), (turnHead 2 1 0 ++ batch, "a relayed batch past the last slot"),
        ((turnHead 2 9 0 ++ batch).extract 0 (49 + 53), "a relayed batch cut short"),
        (turnFrame 2 [(9, .inl [slot]), (9, .inl [slot])], "a slot twice"),
        (turnFrame 2 [(3271, .inl [slot, slot])], "slots past the turn"),
        (turnFrame 2 [(3272, .inr (7, .revokeLocalPolicy))], "an entry past the turn"),
        (turnFrame 2 [(8, .inr (7, .revokeLocalPolicy))] 8, "an entry past the end given"),
        (turnFrame 2 [] 3273, "an end past the turn"),
        ((turnFrame 2 [(9, .inl [slot])]).extract 0 100, "a cut slot"),
        ((turnHead 2 16 0 ++ entryBytes 9 7 entry).extract 0 38, "a cut entry")] do
      assertThat (Request.decode frame).isNone what
}

/-- A session: submissions are logged, refusals name their reason and
    leave the log alone, and every question gets the answer a replay from
    genesis gives. -/
def sessionMatchesColdReplay : TestCase := {
  name := "a session's answers are those of a replay from genesis"
  body := withLog fun log => do
    let sts := transfers 10
    let positions := (List.range 25).map (· + 3)
    let refused := (sts.take 1).map (request 0 ∘ bytesOf) ++ [request 0 "junk".toUTF8, request 9 .empty]
    let overBudget := (transfers 11).drop 10 |>.map (request 0 ∘ bytesOf)
    let (code, held, replies) ← talk (← serverOn log)
      (sts.map (request 0 ∘ bytesOf) ++ refused ++ overBudget ++ positions.map (question 1 [·]))
    assertEq (0 : UInt32) code "exit code"
    assertEq 0 held "a new log holds nothing"
    let rest := replies.drop 10
    assertEq (some ((1 : UInt8), "NonceSpent")) rest[0]? "a replayed action"
    assertEq (some (2 : UInt8)) (rest[1]?.map (·.1)) "bytes that are no action"
    assertEq (some ((2 : UInt8), "unknown request")) rest[2]? "an unknown kind"
    assertEq (some ((1 : UInt8), "InsufficientBudget")) rest[3]? "past the budget"
    let entries ← entriesOf log
    assertEq 10 entries.size "only the accepted actions are logged"
    assertEq (accepted entries) (replies.take 10) "accepted"
    assertEq (positions.map fun p => ((0 : UInt8), coldAnswer entries p)) (rest.drop 4) "answers"
    assertEq (rootAt entries 9) (coldAnswer entries 1000) "after the log, its last state"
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
      assertThat (h.stateAt refusing 8 matches .ok _) "a kept state needs no replay"
      assertThat (h.stateAt refusing 9 matches .error (.notAdmissible _)) "replay starts at 8"
      assertThat (h.stateAt refusing 3 matches .error (.notAdmissible 0)) "replay starts at 0"
      -- What is forgotten is reached from the start again.
      assertEq [1, 2] (h.forget 7).kept.keys "4 is before 7"
      let late := h.forget 8
      assertEq [2] late.kept.keys "4 is not needed from 8 on"
      assertThat (late.stateAt refusing 8 matches .ok _) "8 is still kept"
      assertThat (late.stateAt refusing 7 matches .error (.notAdmissible 0)) "7 is not"
}

/-- A restart replays from the snapshot a session left, to the same
    state, and goes on. -/
def restartFromSnapshot : TestCase := {
  name := "a restart starts from the saved snapshot and continues"
  body := withLog fun log => do
    writeLog log 6
    assertThat (← (snapshotPath log).pathExists) "the session saved a snapshot"
    let entries ← entriesOf log
    match ← loadSnapshot (snapshotPath log) with
    | .error e => throw <| IO.userError s!"{repr e}"
    | .ok snap =>
      assertEq 4 snap.logIndex "at the interval"
      assertThat (usableSnapshot entries interval snap matches .ok (1, _)) "usable"
      assertThat (usableSnapshot (entries.extract 0 4) interval snap matches .error _)
        "with no entry after it, nothing would check the deployment id"
      assertThat (usableSnapshot entries 3 snap matches .error _) "not at a multiple of 3"
      let other := entries.modify 3 ({ · with postStateHash := zeroHash })
      assertThat (usableSnapshot other interval snap matches .error _) "another log's"
      assertThat (usableSnapshot entries interval
        { snap with encodedState := Encodable.encodeBytes (T := ExtendedState) es0 }
          matches .error _) "a state without the recorded root"
    let sv ← serverOn log
    assertEq 6 sv.history.entries.size "entries"
    let next := (transfers 7).drop 6 |>.map (request 0 ∘ bytesOf)
    let (_, held, replies) ← talk sv (next ++ [question 1 [7]])
    assertEq 6 held "ready with the log's entries"
    let entries ← entriesOf log
    assertEq (accepted (entries.extract 6 7) ++ [(0, rootAt entries 6)]) replies
      "the next action is accepted on top"
}

/-- A snapshot does not let a server run a log under another deployment
    id, and an unusable one is only slower. -/
def snapshotIsChecked : TestCase := {
  name := "a snapshot cannot change what a log means"
  body := withLog fun log => do
    writeLog log 6
    let foreign := { cfg with deploymentId := ByteArray.mk #[1] }
    assertThat ((← openLog foreign es0 log interval) matches .error _) "another deployment"
    IO.FS.writeBinFile (snapshotPath log) "junk".toUTF8
    let sv ← serverOn log
    assertEq [1] sv.history.kept.keys "replayed from genesis"
}

/-- One writer at a time. -/
def oneWriter : TestCase := {
  name := "a second writer on a log is refused"
  body := withLog fun log => do
    let first ← serverOn log
    assertThat ((← openLog cfg es0 log interval) matches .error _) "while the first runs"
    let _ ← talk first []
}

/-- A posted action's slots, signed for the nonce it will have. -/
def posted (action : Action) (signer : ActorId) (nonce : Nat) : List Stream :=
  toSlots (PostedAction.encode
    { action, signer, sig := sign (signingInput action signer nonce {} testDeploymentId), limits := {} })

/-- Turns that say other things than the log.  After each the log ends the
    turn in the state L1's list leads to, keeps its own later actions as far
    as they still run, and reads back the same. -/
def followsL1 : TestCase := {
  name := "a log follows the turns L1 has closed"
  body := do
    let pay (k : Nat) := posted (.transfer 1 10 20 1) 10 k
    let other := posted (.transfer 1 20 10 7) 20 0
    let width := (pay 0).length
    let queued : Action := .transfer 1 20 10 2
    let deposit : Action := .deposit 1 20 9 0
    -- What L1 has of turn 0, how many of the log's five entries that keeps,
    -- and how many entries there are after the turn.
    for (what, parts, stays, inTurn) in
        [ ("what the log has", [(0, .inl ((List.range 5).map pay).flatten)], 5, 5)
        , ("a part of it", [(0, .inl ((List.range 3).map pay).flatten)], 3, 3)
        , ("nothing", [], 0, 0)
        , ("another action between", [(0, .inl (pay 0 ++ other ++ pay 1))], 1, 3)
        , ("the same behind two entries of the inbox",
            [(0, .inr (20, queued)), (8, .inr (0, deposit)), (16, .inl (pay 0 ++ pay 1))], 0, 4)
        , ("padding and an action that is refused",
            [(0, .inl (pay 0 ++ [emptySlot] ++ pay 3 ++ pay 1))], 1, 2) ] do
      withLog fun log => do
        writeLog log 5
        let before ← entriesOf log
        assertEq (some (4 * width)) (before[4]?.map (·.position)) s!"{what}: the fifth position"
        let frame := turnFrame 0 parts
        let some (.follow _ _ _ _ _ list) := Request.decode frame
          | throw <| IO.userError s!"{what}: the request does not decode"
        let (code, _, replies) ← talk (← serverOn log) [frame, frame, question 1 [3272]]
        let entries ← entriesOf log
        assertEq (0 : UInt32) code s!"{what}: exit code"
        let root := HexFormat.bytesHex (CommittedState.of (runRead cfg es0 list)).root
        assertEq [((0 : UInt8), s!"1 0 {inTurn}"), (0, s!"1 0 {inTurn}"), (0, root)] replies
          s!"{what}: replies, the second time as the first"
        assertEq inTurn entries.size s!"{what}: entries"
        assertEq (before.toList.take stays |>.map LogEntry.hash |>.map (·.toList))
          (entries.toList.take stays |>.map LogEntry.hash |>.map (·.toList)) s!"{what}: what stays"
        assertEq root (coldAnswer entries 3272) s!"{what}: replayed from genesis"
        assertEq entries.size (← serverOn log).history.entries.size s!"{what}: after a restart"
}

/-- A turn runs at the price its posting had on L1: an action is charged for
    its slots, the poster is paid for them, and the log keeps both. -/
def followsPrices : TestCase := {
  name := "a posted turn is charged at the fees of its posting"
  body := withLog fun log => do
    writeLog log 1
    let slots := posted (.transfer 1 10 20 1) 10 0
    let n := slots.length
    -- 1.2 units a slot: 1.1 times that lies between one and two.
    let fees : PostingFees := ⟨20, 80000, 15000 * n, 0, none⟩
    assertEq (2, 1) ((fees.rates n).price, (fees.rates n).pay) "rates"
    let sv ← serverOn log
    assertEq 9 (sv.rs.state.budgets.balance 10) "submitted at the least price"
    let frame := turnFrame 0 [(0, .inl slots)] (fees := fees)
    let (_, _, replies) ← talk sv [frame, frame]
    assertEq [((0 : UInt8), "1 0 1"), (0, "1 0 1")] replies "followed, twice"
    let sv ← serverOn log
    assertEq (10 - 2 * n) (sv.rs.state.budgets.balance 10) "the signer"
    assertEq (es0.budgets.balance 20 + n) (sv.rs.state.budgets.balance 20) "the poster"
    assertEq [some (fees.rates n |>.terms n)]
      ((← entriesOf log).toList.map (some ·.action.terms)) "in the log"
}

/-- A ballot that names no draw of L1's would be an empty slot there. -/
def refusesFalseDraws : TestCase := {
  name := "a ballot that names a false draw is refused by name"
  body := withLog fun log => do
    let ballot (random : UInt64) : SignedAction :=
      let action : Action := .deal (.ballot (7, 0) 1 false 0 0 0 random .payer 0 20)
      ⟨action, 10, 0, sign (signingInput action 10 0 {} testDeploymentId), {}⟩
    let submit (random : UInt64) := request 0 (bytesOf (ballot random))
    let sv ← serverOn log
    let (_, _, replies) ← talk sv
      [submit 5, turnFrame 0 [] (stop := 0) (lease := 60) (draws := [(0, 5)]), submit 6, submit 5]
    assertEq [((1 : UInt8), "FalseDraw"), (0, "1 0 0"), (1, "FalseDraw"), (1, "NotAdmissible")] replies
      "with no draw, another one and the true one, for a deal that is not there"
}

/-- An action that costs more than its signer agreed to is refused by name,
    and runs once signed again. -/
def refusesPastLimits : TestCase := {
  name := "an action past its signer's limits is refused by name"
  body := withLog fun log => do
    let slots := (posted (.transfer 1 10 20 1) 10 0).length
    let submit (maxCharge : Nat) :=
      (transfers 1 { maxCharge := UInt64.ofNat maxCharge }).map (request 0 ∘ bytesOf)
    let (_, _, replies) ← talk (← serverOn log) (submit (slots - 1) ++ submit slots)
    assertEq [((1 : UInt8), "PastLimits"), (0, "1")] replies "replies"
}

/-- A relayer learns which actions pay for a batch together, and a "relay only"
    action waits for one. -/
def choosesForRelayers : TestCase := {
  name := "a relayer's batch holds the actions that run at its price"
  body := withLog fun log => do
    let relayOnly := transfers 1 { relayOnly := true }
    let ask (fees : PostingFees) (wanted : List SignedAction) : ByteArray :=
      wanted.foldl (init := question 9
          [1, 0, fees.poster.toNat, fees.gas, fees.baseFee, fees.blobBaseFee])
        fun frame st => frame ++ beU32 (bytesOf st).size ++ bytesOf st
    let answer (sts : List (Nat × SignedAction)) : UInt8 × String :=
      let slots := relaySlots sts
      (0, " ".intercalate (sts.map (toString ·.1) ++
        [HexFormat.bytesHex ⟨(slots.flatMap slotToElements).flatten.toArray⟩]))
    let [first, second, third] := (transfers 3).zipIdx.map (·.swap) | throw <| IO.userError "three"
    let some one := relayOnly[0]? | throw <| IO.userError "one"
    -- A slot costs a unit or more, and an action has two.
    let dear : PostingFees := ⟨20, 110000, 10 ^ 5, 0, none⟩
    let all := [first.2, second.2, third.2]
    let limited (n : Nat) := transfers 1 { maxCharge := UInt64.ofNat n }
    let replies ← talk (← serverOn log)
      -- The third action's nonce is not the ledger's before the second has run.
      [ask noFees all, ask noFees [first.2, third.2, second.2], ask noFees relayOnly,
        ask dear (limited 1), ask noFees [], request 0 (bytesOf one),
        question 9 [1, 61, 0, 0, 0, 0], ask noFees all ++ ByteArray.mk #[0]]
    assertEq [answer [first, second, third], answer [first, (2, second.2)], answer [(0, one)],
        answer [], answer [], ((3 : UInt8), "RelayOnly"), (2, "unknown request"),
        (2, "unknown request")]
      replies.2.2 "replies"
}

/-- A watcher gets the roots of a true claim, and for each segment the cells
    of every action in it: also of those that the ledger refuses, which the
    log does not have. -/
def answersWatchers : TestCase := {
  name := "a watcher gets a turn's roots and what refutes a segment"
  body := withLog fun log => do
    let pay (k : Nat) := posted (.transfer 1 10 20 1) 10 k
    -- One is signed for another nonce, and one sets a key of one byte, which is never asked for.
    let slots := pay 0 ++ pay 5 ++ posted (.replaceKey 10 ⟨#[1]⟩) 10 1 ++
      (List.range' 1 7).flatMap pay
    let parts := [(0, .inr (20, .transfer 1 20 10 2)), (8, .inl slots)]
    let list : List (Nat × ListEntry) := (0, .queued 20 (.transfer 1 20 10 2)) ::
      postedFrom least 8 0 slots
    let state (stop : Nat) : ExtendedState := runList cfg [] es0 (list.filter (·.1 < stop))
    let root (es : ExtendedState) : String := HexFormat.bytesHex (l1Root (commitExtendedState es))
    let roots (n : Nat) := (List.range 819).map fun k => root (if k < n then state (segmentSlots * k) else state 3272)
    let steps (segment : Nat) : String :=
      let entries := list.filter fun e => segmentSlots * segment ≤ e.1 ∧ e.1 < segmentSlots * segment + segmentSlots
      let shown := (entries.zip (segmentBundles hashBytes cfg [] (state (segmentSlots * segment)) entries)).filter
        fun ((_, e), _) => (e.action? [] (state 0)).isSome
      "\n".intercalate (HexFormat.bytesHex (Encoding.PolicyTable.encodeAsBytes Bridge.binaryTable) ::
        shown.map fun ((slot, _), b) => s!"{slot} {HexFormat.bytesHex (stepAbi b).encode}")
    let ask (turn segment : Nat) := request 12 ((turnFrame turn parts (lease := segment)).extract 1 (10 ^ 6))
    let (_, _, replies) ← talk (← serverOn log)
      [turnFrame 0 parts, question 11 [0], ask 0 0, ask 0 2, ask 0 4, ask 0 300, opened 1, question 11 [1],
        question 11 [2], ask 2 0]
    let unknown := ((1 : UInt8), "the log has not followed that turn")
    assertEq [((0 : UInt8), "1 0 9"), (0, " ".intercalate (roots 6)), (0, steps 0), (0, steps 2),
        (0, steps 4), (0, steps 300), (0, "2 0 9"),
        (0, " ".intercalate (List.replicate 819 (root (state 3272)))), unknown, unknown]
      replies "answers"
    assertEq [2, 4, 3, 1] ([0, 2, 4, 300].map fun n => ((steps n).splitOn "\n").length) "actions asked for"
}

/-- What a node ran in later turns runs again behind a corrected one, and
    a new action goes after the closed turn. -/
def laterTurnsRunAgain : TestCase := {
  name := "a corrected turn runs the later ones again"
  body := withLog fun log => do
    let sts := transfers 5
    let submitted (l : List SignedAction) := l.map (request 0 ∘ bytesOf)
    let pay (k : Nat) := posted (.transfer 1 10 20 1) 10 k
    let list (n : Nat) : List (Nat × (List Stream ⊕ Nat × Action)) :=
      [(0, .inl ((List.range n).map pay).flatten)]
    -- Two actions in turn 0, two in turn 1, one in turn 2.
    let (_, _, replies) ← talk (← serverOn log)
      (submitted (sts.take 2) ++ [turnFrame 0 (list 2), opened 1] ++ submitted ((sts.drop 2).take 2) ++
        [turnFrame 1 (list 4 |>.map fun (s, _) => (s, .inl (pay 2 ++ pay 3))), opened 2] ++
        submitted (sts.drop 4))
    assertThat (replies.all (·.1 == 0)) s!"accepted: {replies}"
    let before ← entriesOf log
    assertEq [0, 0, 1, 1, 2] (before.toList.map (·.position / 3272)) "turns"
    -- L1 has one action more in turn 0, account 20's: the others still run.
    let more := pay 0 ++ pay 1 ++ posted (.transfer 1 20 10 7) 20 0
    let (_, _, replies) ← talk (← serverOn log) [turnFrame 0 [(0, .inl more)]]
    assertEq [((0 : UInt8), "3 0 6")] replies "one entry more"
    let entries ← entriesOf log
    assertEq [0, 0, 0, 1, 1, 2] (entries.toList.map (·.position / 3272)) "turns after it"
    assertEq (before.toList.drop 2 |>.map (·.position)) (entries.toList.drop 3 |>.map (·.position))
      "at the same positions"
    -- L1 has only the first action: the later ones have other nonces.
    let (_, _, replies) ← talk (← serverOn log) [turnFrame 0 (list 1)]
    assertEq [((0 : UInt8), "3 0 1")] replies "they do not run"
}

/-- A settled turn keeps its entries whatever is said of it later, after a
    restart as well, and a file of another log settles nothing. -/
def settledTurnsStay : TestCase := {
  name := "a settled turn is never cut"
  body := withLog fun log => do
    writeLog log 5
    let nothing := turnFrame 0 []
    let answers (requests : List ByteArray) : IO (List (UInt8 × String)) := do
      return (← talk (← serverOn log) requests).2.2
    -- Only turns the log has followed can be settled.
    assertEq [((0 : UInt8), "1 1 5"), (0, "1 1 5")] (← answers [question 4 [9], nothing]) "settled"
    assertEq [((0 : UInt8), "2 1 5"), (0, "2 1 5")] (← answers [nothing, question 4 [0]])
      "after a restart"
    let old ← IO.FS.readFile (settledPath log)
    IO.FS.writeFile (settledPath log) (old.replace " " " 0")
    assertEq [((0 : UInt8), "1 0 0")] (← answers [nothing]) "a file of another log"
}

/-- Once the claims of a period are settled, whoever made a withdrawal in it
    gets what L1 pays it for, after a restart as well. -/
def provesWithdrawals : TestCase := {
  name := "a withdrawal is proved in the state of the last settled period"
  body := withLog fun log => do
    let sign (action : Action) (nonce : Nat) : ByteArray := request 0 <| bytesOf
      ⟨action, 10, nonce, sign (signingInput action 10 nonce {} testDeploymentId), {}⟩
    let withdraw (amount nonce : Nat) := sign (.withdraw 1 10 amount ⟨0xb0b, by decide⟩ 2) nonce
    let refused := ((1 : UInt8), "not in a settled period")
    let (_, _, replies) ← talk (← serverOn log) <|
      (transfers 4).map (request 0 ∘ bytesOf) ++ [withdraw 7 4, question 13 [1], question 14 [0]] ++
      (List.range' 1 60).map opened ++ [withdraw 8 5, question 14 [0], question 13 [0], question 13 [1],
        question 14 [0], question 14 [1]]
    let entries ← entriesOf log
    assertEq 6 entries.size "entries"
    let es ← match replayPrefix cfg es0 entries 5 with
      | .ok cs => pure cs.state
      | .error e => throw <| IO.userError s!"{repr e}"
    let some wd := es.bridge.pending[0]? | throw <| IO.userError "no withdrawal"
    assertEq (1, 0xb0b, 7) (wd.resource.toNat, wd.recipient.val, wd.amount) "the record"
    let proof := proveStateCells hashBytes es [.bridgePending 0]
    assertThat (withdrawalOpens hashBytes (commitExtendedState es) wd proof) "it opens"
    let claim := ((0 : UInt8), HexFormat.bytesHex (withdrawalCall 0 wd proof))
    assertEq [(0, "1 0 5"), refused] (replies.drop 5 |>.take 2) "the period has not ended"
    assertEq [refused, (0, "61 0 6"), (0, "61 0 6"), claim, refused] (replies.drop 68) "it has"
    -- The state after four entries is kept for the next start.
    IO.FS.removeFile (snapshotPath log)
    let sv ← serverOn log
    assertEq [1] sv.history.kept.keys "kept"
    let (_, _, replies) ← talk sv [question 14 [0], question 13 [1], question 14 [0]]
    assertEq [refused, (0, "61 0 6"), claim] replies "after a restart"
    -- Whoever buys withdrawals hears of those that are final.
    let (_, _, replies) ← talk (← serverOn log)
      [question 15 [0], question 4 [1], question 15 [0], question 4 [61], question 15 [0], question 15 [1],
        question 15 [2]]
    let some next := (← serverOn log).rs.state.bridge.pending[1]? | throw <| IO.userError "one withdrawal"
    let shown (wd : Bridge.PendingWithdrawal) := HexFormat.bytesHex (withdrawalAbi wd).encode
    assertEq [((0 : UInt8), ""), (0, "61 1 6"), (0, shown wd), (0, "61 61 6"), (0, shown wd ++ shown next)
        , (0, shown next), (0, "")] replies "the final ones"
    assertEq 384 (shown wd).length "six words"
}

/-- An app hears before it asks for a signature whether an action would run, why
    not, and what would change that.  What is answered is what then happens. -/
def tellsWhatWouldRun : TestCase := {
  name := "an unsigned action is told what the ledger asks of it"
  body := withLog fun log => do
    let ask (st : SignedAction) := request 17 (bytesOf { st with sig := ⟨Array.replicate wireSignatureSize 0⟩ })
    let some first := (transfers 1)[0]? | throw <| IO.userError "one transfer"
    let much := { first with action := .transfer 1 10 20 (10 ^ 30) }
    let sv ← serverOn log
    let (_, count, replies) ← talk sv [ask first, ask much, request 0 (bytesOf first), ask first, request 17 ⟨#[9]⟩]
    assertEq 0 count "nothing is logged by a question"
    let says (n : Nat) (part : String) : IO Unit := do
      let some (_, text) := replies[n]? | throw <| IO.userError s!"no reply {n}"
      assertThat ((text.splitOn part).length = 2) s!"reply {n} says {part}: {text}"
    assertEq [(0 : UInt8), 0, 0, 0, 2] (replies.map Prod.fst) "statuses"
    says 0 "{\"runs\":true,\"turn\":\"0\",\"charge\":\"1\",\"conditions\":[{\"name\":\"notARoomsMoney\""
    says 1 "\"runs\":false"
    says 1 "\"name\":\"enoughMoney\""
    says 1 "\"change\":[{\"label\":\"what it has\",\"value\":\"1000000000000000000000000000000\"}]"
    says 3 "\"runs\":false"
    -- Of an action the policy refuses it says only that, whatever its law would read.
    let foreign := { first with action := .transfer 1 20 10 5 }
    let (_, _, replies) ← talk { sv with rs := { sv.rs with policy := Bridge.binaryTable.toPolicy } } [ask foreign]
    let some (_, text) := replies[0]? | throw <| IO.userError "no reply"
    assertThat ((text.splitOn "\"name\":").length = 2) s!"one condition: {text}"
    assertThat ((text.splitOn "\"name\":\"takesIt\"").length = 2) s!"that one: {text}"
    says 3 "\"holds\":false,\"values\":[{\"label\":\"the action's number\",\"value\":\"0\"},{\"label\":\"your next number\",\"value\":\"1\"}],\"change\":[{\"label\":\"the action's number\",\"value\":\"1\"}]"
}

/-- What a closed chain pays an account is worked out in the last settled state,
    and before one is settled in the first. -/
def tellsWhatIsOwed : TestCase := {
  name := "whoever is owed something gets the calls for the last settled state"
  body := withLog fun log => do
    let accountFrom (skipped : Nat) :=
      question 16 [10, skipped] ++ ByteArray.mk (Array.replicate 19 0 ++ #[0xb0])
    let account := accountFrom 0
    let short := encodeShortAction (.deposit 0 10 55 3)
    let deposit := beU64 90 ++ beU64 2 ++ beU32 short.length ++ ByteArray.mk short.toArray
    let (_, _, replies) ← talk (← serverOn log) <|
      (transfers 4).map (request 0 ∘ bytesOf) ++ [account] ++
        (List.range' 1 60).map opened ++
        [question 13 [1], account, account ++ deposit, accountFrom 1, accountFrom 9]
    let entries ← entriesOf log
    let shown (count : Nat) (reply : UInt8 × String) : IO (List String) := do
      let es ← match replayPrefix cfg es0 entries count with
        | .ok cs => pure cs.state
        | .error e => throw <| IO.userError s!"{repr e}"
      let root :: lines := reply.2.splitOn "\n" | throw <| IO.userError "no root"
      assertEq (0, HexFormat.bytesHex (commitExtendedState es)) (reply.1, root) "the root"
      let held := getBalance es.base 1 10
      let lines := lines.map fun line => " ".intercalate ((line.splitOn " ").take 3)
      assertEq [s!"balance 1 {held}"] (lines.take 1) "what it holds"
      pure (lines.drop 1)
    let some first := replies[4]? | throw <| IO.userError "no answer"
    let [last, more, second, none'] := replies.drop 66 | throw <| IO.userError "no answers"
    let budget (lines : List String) := lines.filter (!·.startsWith "budget")
    assertEq [] (budget (← shown 0 first)) "at the start"
    assertEq [] (budget (← shown 4 last)) "after a period"
    assertEq ["deposit 0 55"] (budget (← shown 4 more)) "with a deposit"
    let root :: _ :: rest := last.2.splitOn "\n" | throw <| IO.userError "no payments"
    assertEq [(0, "\n".intercalate (root :: rest)), (0, root)] [second, none'] "behind some"
}

/-- What a reader gets of `entries` from the first `count` on, worked out from
    genesis. -/
def eventsFrom (entries : Array LogEntry) (count final : Nat) : String :=
  let history : History := { genesis := es0, interval := 0, entries }
  let stateBehind (k : Nat) : ExtendedState :=
    match history.stateAt cfg k with
    | .ok (cs, _) => cs.state
    | .error _ => ExtendedState.empty
  let line (k : Nat) (e : LogEntry) : String :=
    let (before, after) := (stateBehind k, stateBehind (k + 1))
    let events := Events.extractEvents before after e.action
    let texts := events.map fun e => HexFormat.bytesHex ⟨(Encodable.encode e).toArray⟩
    let cells := (FaultProof.changedCells before after e.action).map fun (tag, value) =>
      s!"{HexFormat.bytesHex (FaultProof.cellKeyPreimage tag)}={HexFormat.bytesHex value}"
    s!"\n{e.position} {HexFormat.bytesHex e.hash} {",".intercalate texts} {",".intercalate cells}"
  let rest := (entries.extract count (count + eventEntries)).toList
  let lines := (List.range rest.length).zipWith (fun i e => line (count + i) e) rest
  s!"{count} {final} {HexFormat.bytesHex (history.prevHashAt count)}" ++ String.join lines

/-- A reader gets every entry's events, deposits' too, and what it has read
    is not worked out again for it. -/
def readersGetEvents : TestCase := {
  name := "a reader gets the events of every entry, in order"
  body := withLog fun log => do
    let entries := [(0, .inr (0, .deposit 1 20 9 0)), (8, .inr (20, .transfer 1 20 10 2))]
    let .ok sv ← openLog cfg es0 log interval | throw <| IO.userError "log refused"
    let requests := turnFrame 0 entries 16 60 :: (transfers 9).map (request 0 ∘ bytesOf)
    let sv ← requests.foldlM (fun sv r => return (← handle sv r).1) sv
    let all := sv.history.entries
    let behind (k : Nat) := question 5 [k] ++ sv.history.prevHashAt k
    let (_, _, replies) ← talk sv [question 5 [0], behind all.size, behind 3, question 5 [9]]
    assertEq [((0 : UInt8), eventsFrom all 0 0), (0, eventsFrom all all.size 0),
      (0, eventsFrom all 3 0), (0, eventsFrom all 0 0)] replies "replies"
    -- A reader that goes on steps from the state kept for it, not from genesis.
    let (sv, _) ← handle sv (question 5 [0])
    let kept := sv.readers.map fun r => (r.count, r.hash.toList)
    assertEq [(all.size, (sv.history.prevHashAt all.size).toList)] kept "the state behind the last"
}

/-- When the log parts from what a reader has read, the reader goes back to
    what is final, and it starts nowhere past that. -/
def readersGoBack : TestCase := {
  name := "a reader goes back to what is final when the log changes"
  body := withLog fun log => do
    let pay (k : Nat) := posted (.transfer 1 10 20 1) 10 k
    let turn (t : Nat) (ks : List Nat) := turnFrame t [(0, .inl (ks.map pay).flatten)]
    let told := [turn 0 [0, 1], question 4 [1], turn 1 [2, 3]]
    let sv ← told.foldlM (fun sv r => return (← handle sv r).1) (← serverOn log)
    let before := sv.history.entries
    let behindAll := question 5 [4] ++ sv.history.prevHashAt 4
    let (sv, reply) ← handle sv behindAll
    assertEq (eventsFrom before 4 3272) (String.fromUTF8! reply.body) "nothing new"
    let (sv, _) ← handle sv (turn 1 [2])
    let after := sv.history.entries
    assertEq (3, 4) (after.size, before.size) "an entry less"
    let (_, _, replies) ← talk sv [behindAll, question 5 [6000], question 5 [1]]
    assertEq [((0 : UInt8), eventsFrom after 2 3272), (0, eventsFrom after 2 3272),
      (0, eventsFrom after (after.toList.filter (·.position < 1)).length 3272)] replies "back"
}

/-- A state that is far from any kept one is reached in several requests. -/
def farReadersWait : TestCase := {
  name := "events far from a kept state come after several requests"
  body := withLog fun log => do
    writeLog log 10
    let entries ← entriesOf log
    let sv ← serverOn log
    let sv := { sv with history := { sv.history with kept := {} } }
    let ask := question 5 [entries[9]?.elim 0 (·.position)]
    let sv := { sv with settled := 1, turn := 1 }
    let (_, _, replies) ← talk sv [ask, ask, ask]
    assertEq [((3 : UInt8), "replaying"), (3, "replaying"), (0, eventsFrom entries 9 3272)] replies
      "replies"
}

/-- An action is taken while a turn is open and has room for it, and goes
    behind the entries of L1's inbox. -/
def submissionsNeedAnOpenTurn : TestCase := {
  name := "an action goes into the open turn, behind its entries, or nowhere"
  body := withLog fun log => do
    let submitted (l : List SignedAction) := l.map (request 0 ∘ bytesOf)
    let asked (l : List SignedAction) := l.map (request 17 ∘ bytesOf)
    let sts := transfers 4
    let .ok closed ← openLog cfg es0 log interval | throw <| IO.userError "log refused"
    let entries := [(0, .inr (20, .transfer 1 20 10 2)), (1, .inr (20, .transfer 1 20 10 99999999))]
    let (_, _, replies) ← talk closed
      (asked (sts.take 1) ++ submitted (sts.take 1) ++ [turnFrame 1 [] 8 60] ++ submitted (sts.take 1) ++
        [turnFrame 0 entries 8 60, turnFrame 0 entries 8 60] ++ submitted (sts.take 1) ++
        [turnFrame 1 entries 8 0] ++ submitted ((sts.drop 1).take 1) ++
        [turnFrame 1 entries 8 60, turnFrame 0 entries 8 60] ++ submitted ((sts.drop 1).take 1))
    let ok (text : String) : UInt8 × String := (0, text)
    assertEq
      [ (3, "NoTurnOpen"), (3, "NoTurnOpen"), ok "0 0 0", (3, "NoTurnOpen")  -- turn 0 has to come first
      , ok "1 0 1", ok "1 0 1", ok "9"
      , ok "2 0 3", (3, "NoTurnOpen")                       -- a lease of nothing
      , ok "2 0 3", ok "2 0 3", ok "3281" ] replies "replies"
    assertEq [0, 8, 3272, 3280] ((← entriesOf log).toList.map (·.position)) "places"
    -- After a restart the last turn has to be told again; that writes nothing,
    -- though the entry that was refused is refused again.
    let before ← IO.FS.readBinFile log
    let .ok sv ← openLog cfg es0 log interval | throw <| IO.userError "log refused"
    let (_, _, replies) ← talk sv
      (submitted ((sts.drop 2).take 1) ++ [turnFrame 2 [] 0 60, turnFrame 1 entries 8 60])
    assertEq [(3, "NoTurnOpen"), ok "1 0 4", ok "2 0 4"] replies "after a restart"
    assertThat ((← IO.FS.readBinFile log) == before) "the log is as it was"
    -- An action of two slots does not start in a turn's last one.
    let long : Action :=
      .declareLocalPolicy { clauses := [.requireRecipientIn 1 ((List.range 20).map (2 ^ 63 + ·.toUInt64))] }
    let wide : SignedAction := ⟨long, 10, 2, sign (signingInput long 10 2 {} testDeploymentId), {}⟩
    assertThat (1 < (wide : LedgerAction).slots) "it is that long"
    let sv ← serverOn log
    let (_, _, replies) ← talk { sv with rs := { sv.rs with next := 2 * 3272 - 1 } }
      (asked [wide] ++ submitted [wide] ++ [opened 2] ++ submitted [wide])
    assertEq [(3, "TurnFull"), (3, "TurnFull"), ok "3 0 4", ok "6545"] replies "a full turn"
    assertEq (some 6544) ((← entriesOf log).back?.map (·.position)) "in the next turn"
}

/-- The slots a server has for the holder of `turn`, whose first slot is
    `first`, from the slot `used` of its posting on. -/
def postedBy (sv : Server) (turn first used : Nat) : IO (List Stream) := do
  let (_, reply) ← handle sv (request 3 (beU64 turn ++ beU32 first ++ beU32 used))
  assertEq (0 : UInt8) reply.status.byte "a posting"
  let some elements := HexFormat.decodeHex (String.fromUTF8! reply.body)
    | throw <| IO.userError "not hex"
  return (List.range (elements.size / 128)).map fun i => slotOfElements <|
    (List.range 4).map fun k =>
      (elements.extract (32 * (4 * i + k)) (32 * (4 * i + k + 1))).toList

/-- What a server gives its poster is what L1 will have: followed, it changes
    nothing, and neither does a part of it while the turn is open.  An action
    that would run on into the next blob starts there. -/
def postsWhatItRan : TestCase := {
  name := "a posting read from L1 is the turn as the poster ran it"
  body := withLog fun log => do
    let long : Action :=
      .declareLocalPolicy { clauses := [.requireRecipientIn 2 ((List.range 20).map (2 ^ 63 + ·.toUInt64))] }
    let wide : SignedAction := ⟨long, 10, 1, sign (signingInput long 10 1 {} testDeploymentId), {}⟩
    let [first, _, last] := transfers 3 | throw <| IO.userError "three transfers"
    let step (sv : Server) (r : ByteArray) : IO Server := do
      let (sv, reply) ← handle sv r
      assertEq (0 : UInt8) reply.status.byte (String.fromUTF8! reply.body)
      return sv
    let entries := [(0, .inr (20, .transfer 1 20 10 2))]
    let .ok sv ← openLog cfg es0 log interval | throw <| IO.userError "log refused"
    let sv ← step sv (turnFrame 0 entries 8 60)
    let sv ← step sv (request 0 (bytesOf first))
    let promised := (← postedBy sv 0 8 0).take 1
    let sv ← step sv (turnFrame 0 (entries ++ [(8, .inl promised)]) 9 60)
    assertEq [0, 8] (sv.history.entries.toList.map (·.position)) "a promised action stays"
    -- One slot is left in the first blob, and the action takes two.
    let sv ← step { sv with rs := { sv.rs with next := 8 + 1023 } } (request 0 (bytesOf wide))
    let sv ← step sv (request 0 (bytesOf last))
    let places := sv.history.entries.toList.map (·.position)
    assertEq [0, 8, 8 + 1024, 8 + 1024 + (wide : LedgerAction).slots] places "places"
    let slots ← postedBy sv 0 8 0
    assertEq (1024 + (wide : LedgerAction).slots + (last : LedgerAction).slots) slots.length
      "up to the last action"
    for used in [1, 1024, 1024 + (wide : LedgerAction).slots] do
      assertEq (slots.drop used) (← postedBy sv 0 8 used) s!"from slot {used} on"
    let before ← IO.FS.readBinFile log
    let sv ← step sv (turnFrame 0 (entries ++ [(8, .inl slots)]))
    assertEq places (sv.history.entries.toList.map (·.position)) "nothing moved"
    assertThat ((← IO.FS.readBinFile log) == before) "the log is as it was"
    -- An empty turn needs no blob, and an entry of the inbox is not posted.
    assertEq [] (← postedBy sv 1 0 0) "nothing to post"
    let (_, reply) ← handle sv (request 3 (beU64 0 ++ beU32 0 ++ beU32 0))
    assertEq (1 : UInt8) reply.status.byte "the queue's entry"
}

/-- A frame longer than any request ends the process, and so does an end
    of input inside one. -/
def badFrames : TestCase := {
  name := "an oversized or cut request frame ends the server"
  body := withLog fun log => do
    let session (input : ByteArray) : IO UInt32 := do
      loop (.ofBuffer (← IO.mkRef { data := input })) (.ofBuffer (← IO.mkRef {})) (← serverOn log)
    assertEq (1 : UInt32) (← session (beU32 (maxRequestBytes + 1))) "oversized"
    for cut in [beU32 5, beU32 5 ++ "abc".toUTF8, ByteArray.mk #[0, 0]] do
      let ended ← try let _ ← session cut; pure false catch _ => pure true
      assertThat ended "cut"
}

/-- The statements the server rests on. -/
def apiStable : TestCase := {
  name := "history API signatures are stable"
  body := do
    let _ : ∀ (cfg : RuntimeConfig) (h h' : History) (idx : Nat) (cs : CommittedState),
        h.Sound cfg → idx ≤ h.entries.size → h.stateAt cfg idx = .ok (cs, h') →
        replayPrefix cfg h.genesis h.entries idx = .ok cs ∧ h'.Sound cfg ∧
          h'.entries = h.entries ∧ h'.genesis = h.genesis := @History.stateAt_eq_replayWith
    let _ : ∀ (cfg : RuntimeConfig) (genesis : ExtendedState) (interval : Nat)
        (entries : Array LogEntry), History.Sound cfg { genesis, interval, entries } :=
      @History.sound_ofEntries
    let _ : ∀ {cfg : RuntimeConfig} {h : History} {cs : CommittedState}, h.Live cfg cs →
        ∀ {position : Nat} {st : LedgerAction} {es' : ExtendedState},
        h.nextAt h.entries.size ≤ position → runtimeStep cfg cs.state position st = .ok es' →
        let next := cs.advance es' st
        (h.push (acceptedEntry (h.prevHashAt h.entries.size) position st next) next).Live cfg
          next := @History.Live.push
    let _ : ∀ (cfg : RuntimeConfig) (record : List L1Deposit) (es : ExtendedState)
        (list : List (Nat × ListEntry)) (first : Nat), (∀ e ∈ list, first ≤ e.1) →
        list.Pairwise (·.1 < ·.1) →
        ∃ log, (runtimeFold cfg ⟨first, es⟩ log).state = runList cfg record es list :=
      @runList_is_run
    let _ : ∀ {cfg : RuntimeConfig} {h h' : History}
        {first stop stays : Nat} {list : List (Nat × ReadEntry)} {before cs' : CommittedState},
        h.Sound cfg →
        replayPrefix cfg h.genesis h.entries (h.countBefore first) = .ok before →
        list.Pairwise (·.1 < ·.1) → (∀ e ∈ list, first ≤ e.1) →
        h.followTurn cfg first stop list = .ok (stays, h', cs') →
        h'.Live cfg cs' ∧ cs'.state = runRead cfg before.state list :=
      @History.followTurn_runs_list
    let _ : ∀ (cfg : RuntimeConfig) (record : List L1Deposit) (es : ExtendedState)
        (list : List (Nat × ListEntry)),
        runRead cfg es (readEntries record list) = runList cfg record es list := @runRead_readEntries
    let _ : ∀ (cfg : RuntimeConfig) (record : List L1Deposit) (rates : SlotRates) (first used : Nat)
        (log : List LogEntry) (slots : List Stream) (next : Nat) (prevHash : ContentHash)
        (cs mid : CommittedState), postedSlots first used log = some slots →
        (∀ e ∈ log, e.action.terms = rates.terms e.action.slots) →
        replayLoopWith cfg.verify cfg.deploymentId cfg.policy next prevHash cs log = .ok mid →
        runList cfg record cs.state (postedFrom rates first used slots) = mid.state := @postedSlots_run
    let _ : ∀ (es : ExtendedState) (wd : Bridge.PendingWithdrawal),
        StateCellsWellFormed es → wd.wdId < 256 ^ 8 →
        Bridge.CollisionFreeOn ((withdrawalCells es wd).map cellKeyPreimage) hashBytes →
        es.bridge.pending[wd.wdId]? = some wd →
        ∃ proof, (CommittedState.of es).withdrawal wd.wdId = some (wd, proof) ∧
          withdrawalOpens hashBytes (CommittedState.of es).root wd proof = true :=
      @CommittedState.withdrawal_opens
}

/-- All tests. -/
def tests : List TestCase :=
  [requestsDecode, sessionMatchesColdReplay, keptStates, restartFromSnapshot, snapshotIsChecked,
   oneWriter, followsL1, followsPrices, refusesPastLimits, refusesFalseDraws, choosesForRelayers, answersWatchers, laterTurnsRunAgain, settledTurnsStay,
   provesWithdrawals, tellsWhatWouldRun, tellsWhatIsOwed, readersGetEvents, readersGoBack, farReadersWait,
   submissionsNeedAnOpenTurn, postsWhatItRan, badFrames, apiStable]

end Serve
end LegalKernel.Test.Runtime
