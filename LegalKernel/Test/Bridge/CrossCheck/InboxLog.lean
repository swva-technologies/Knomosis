-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.InboxLog: from a call to the L1 inbox to
the request that runs it.

`inbox_log.json` holds random calls to the queue and the deposits, the logs
L1 writes for them, and for each turn the request that makes the ledger
follow it (`Runtime.Serve`, kind 2), all as Lean has them.
`KnomosisInbox` is held to the logs (`InboxLog.t.sol`), and
`knomosis-l1`, which reads those logs on a node, to the requests
(`runtime/knomosis-l1/tests/inbox_log.rs`).
-/

import LegalKernel.Runtime.ActionList
import LegalKernel.Runtime.Serve
import LegalKernel.Test.Bridge.CrossCheck.InboxQueue

namespace LegalKernel.Test.Bridge.CrossCheck
namespace InboxLog

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Gen (Gen below range weighted)

/-- The bridge, which alone records deposits. -/
def bridge : EthAddress := InboxQueue.address 9

/-- Nothing is posted here. -/
def rules : InboxRules := ⟨bridge, fun _ _ _ => 0, fun _ => true⟩

/-- A call after the one in `block`. -/
def genCall (block : Nat) : Gen L1Call := do
  let block := block + (← weighted (pure 0) [(8, pure 0), (3, below 20), (1, below 120)])
  let who := InboxQueue.address ((← below 8) + 1)
  if (← below 3) = 0 then
    let resource ← below 2
    let pool ← if resource = 0 then weighted (pure 0) [(1, pure 0), (2, below (10 ^ 20))] else pure 0
    pure ⟨bridge, block, 1, 0, 0, .deposit who resource.toUInt64 (← below (10 ^ 24)) pool (pool / 3)⟩
  else
    let size ← weighted (pure 0) [(3, below 3), (1, below 109)]
    pure ⟨who, block, 1, 0, 0, .queue (InboxQueue.sized size) 10000⟩

/-- `n` calls, each after the one before it. -/
def genCalls (block : Nat) : Nat → Gen (List L1Call)
  | 0     => pure []
  | n + 1 => do
    let c ← genCall block
    pure (c :: (← genCalls c.block n))

/-- The calls. -/
def calls : List L1Call := Gen.run' (genCalls 0 120) 11

/-- The inbox after them. -/
def inbox : L1Inbox := L1Inbox.ofCalls rules calls

/-! ## What L1 logs -/

/-- A number in 32 bytes. -/
def word (n : Nat) : Stream :=
  (List.range 32).map fun i => (n / 256 ^ (31 - i)).toUInt8

/-- An event's first topic. -/
def signature (event : String) : Stream := (hashBytes event.toUTF8).toList

/-- The members of the record both events carry. -/
def entryType : String := "(uint256,uint256,uint256,uint64,bytes32)"

/-- A log's three topics and its data: the record of an entry and the
    action's bytes. -/
def entryLog (event : String) (topic account : Nat) (place : Placement) (action : Action) :
    Stream × Stream :=
  let short := encodeShortAction action
  let content := (hashBytes ⟨short.toArray⟩).toList
  (signature event ++ word place.turn ++ word topic,
    word place.turn ++ word place.first ++ word place.slots ++ word account ++ content ++
      word (6 * 32) ++ word short.length ++ short ++
      List.replicate ((32 - short.length % 32) % 32) 0)

/-- The log of the newest entry of the queue or of the deposits. -/
def newestLog (s : L1Inbox) (isDeposit : Bool) : Option (Stream × Stream) :=
  if isDeposit then s.deposits.head?.map fun d =>
    let id := s.deposits.length - 1
    entryLog s!"Deposited(uint256,uint64,{entryType},bytes)" id bridgeActor.toNat d.place
      (d.deposit.action id)
  else s.queue.queue.head?.map fun e =>
    entryLog s!"Queued(uint256,uint64,{entryType},bytes)" e.action.signer.toNat
      e.action.signer.toNat e.place e.action.action

/-- A call in seven numbers: the block, whom it is for, whether it is a
    deposit, and that one's resource and amounts. -/
def callWords (c : L1Call) : Stream :=
  let (who, rest) : EthAddress × List Nat := match c.msg with
    | .deposit owner r user pool seed => (owner, [1, r.toNat, user, pool, seed])
    | _ => (c.caller, [0, 0, 0, 0, 0])
  ([c.block, who.val] ++ rest).flatMap word

/-- Every call with its action's bytes and its log. -/
def rows : List (L1Call × Stream × Stream × Stream) :=
  (List.range calls.length).filterMap fun i => do
    let c ← calls[i]?
    let (short, isDeposit) := match c.msg with
      | .queue action _ => (encodeShortAction action, false)
      | _ => ([], true)
    let (topics, data) ← newestLog (L1Inbox.ofCalls rules (calls.take (i + 1))) isDeposit
    pure (c, short, topics, data)

/-! ## What the ledger is told -/

/-- The entries of a turn at their slots, with their accounts and actions. -/
def entriesOf (turn : Nat) : List (Nat × ActorId × Action) :=
  (inbox.turnList turn).filterMap fun (position, e) => match e with
    | .queued account action => some (position % Governance.slotsPerTurn, account, action)
    | .deposit id => inbox.record[id]?.map fun d =>
        (position % Governance.slotsPerTurn, bridgeActor, d.action id)
    | .posted _ _ => none

/-- How long a request here opens its turn, in seconds. -/
def lease : Nat := 60

/-- The fees every request here names, with 7 slots posted. -/
def fees : PostingFees := ⟨5, 3 * 10 ^ 9, 2⟩

/-- The request to follow a turn. -/
def request (turn : Nat) : Stream :=
  let parts := (entriesOf turn).flatMap fun (slot, account, action) =>
    let short := encodeShortAction action
    [1] ++ (beU64 slot).toList ++ (beU64 account.toNat).toList ++ (beU32 short.length).toList ++ short
  [2] ++ (beU64 turn).toList ++ (beU32 (inbox.entriesEnd turn)).toList ++ (beU32 lease).toList ++
    (beU32 7).toList ++ (beU64 fees.poster.toNat).toList ++ (beU64 fees.baseFee).toList ++
    (beU64 fees.blobBaseFee).toList ++ parts

/-- The turns that have entries, and those around them. -/
def turns : List Nat := List.range (max (lastTurn inbox.queue.places) (lastTurn inbox.depositPlaces) + 2)

/-- The fixture. -/
def buildFixture : Json :=
  let hex (bytes : Stream) : Json := .str (hexFromBytes ⟨bytes.toArray⟩)
  .obj
    [ ("identifier", .str "knomosis-inbox/log/v1")
    , ("calls", .arr (rows.map fun (c, _) => hex (callWords c)))
    , ("actions", .arr (rows.map fun (_, short, _) => hex short))
    , ("topics", .arr (rows.map fun (_, _, topics, _) => hex topics))
    , ("data", .arr (rows.map fun (_, _, _, data) => hex data))
    , ("requests", .arr (turns.map (hex ∘ request))) ]

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "every call is taken, and turns have both kinds of entries"
    , body := do
        assertEq calls.length rows.length "rows"
        assertEq calls.length (inbox.queue.queue.length + inbox.deposits.length) "taken"
        let mixed := turns.filter fun t =>
          inbox.queueEnd t > 8 ∧ usedIn t inbox.depositPlaces > 1
        assert (mixed.length ≥ 3) s!"turns with several of each: {mixed}"
        assert (turns.any (inbox.entriesEnd · = 0)) "a turn without entries" }
  , { name := "a request reads back as its turn"
    , body := for turn in turns do
        let list := (entriesOf turn).map fun (slot, account, action) =>
          (turn * Governance.slotsPerTurn + slot, ListEntry.queued account action)
        assert (Serve.Request.decode ⟨(request turn).toArray⟩ =
          some (.follow turn (inbox.entriesEnd turn) lease fees list)) s!"turn {turn}" }
  , { name := "write inbox_log.json fixture file"
    , body := CrossCheck.writeHashDependentFixture "inbox_log.json" buildFixture.encodeIndented } ]

end InboxLog
end LegalKernel.Test.Bridge.CrossCheck
