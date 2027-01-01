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

`inbox_log.json` holds random calls that queue, deposit or relay, the logs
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

/-- Nothing is posted here.  A block's randomness has more bits than L1
    keeps for a draw. -/
def rules : InboxRules :=
  ⟨bridge, fun _ _ => 0, fun block => (block + 1) * (2 ^ 250 / 10 ^ 7 + 1), fun _ => false⟩

/-- A call after the one in `block`. -/
def genCall (block : Nat) : Gen L1Call := do
  let block := block + (← weighted (pure 0) [(8, pure 0), (3, below 20), (1, below 600)])
  let who := InboxQueue.address ((← below 8) + 1)
  let kind ← below 4
  if kind = 0 then
    let slots ← (List.range ((← below 20) + 1)).mapM fun _ => do
      pure (List.replicate (slotContentBytes + 1) (← below 256).toUInt8)
    -- L1's price of blobs passes through every value up to some millions.
    pure ⟨who, block, ← below (10 ^ 6), ← below (10 ^ 12), ← range 1 4000000, .relay slots 10000⟩
  else if kind = 1 then
    let resource ← below 2
    let pool ← if resource = 0 then weighted (pure 0) [(1, pure 0), (2, below (10 ^ 20))] else pure 0
    pure ⟨bridge, block, 0, 0, 0, .deposit who resource.toUInt64 (← below (10 ^ 24)) pool (pool / 3)⟩
  else
    let size ← weighted (pure 0) [(3, below 3), (1, below 109)]
    pure ⟨who, block, 0, 0, 0, .queue (InboxQueue.sized size) 10000⟩

/-- `n` calls, each after the one before it. -/
def genCalls (block : Nat) : Nat → Gen (List L1Call)
  | 0     => pure []
  | n + 1 => do
    let c ← genCall block
    pure (c :: (← genCalls c.block n))

/-- The calls, and one before each that could be the first to draw in its
    period, which does. -/
def withDraws (drawn : Nat) : List L1Call → List L1Call
  | [] => []
  | c :: cs =>
    let period := periodAt c.block
    if drawn ≤ period ∧ L1Inbox.drawBlock period < c.block then
      ⟨c.caller, c.block, 0, 0, 0, .draw⟩ :: c :: withDraws (period + 1) cs
    else c :: withDraws drawn cs

/-- The calls. -/
def calls : List L1Call := withDraws 0 (Gen.run' (genCalls 0 200) 11)

/-- The inbox after them. -/
def inbox : L1Inbox := L1Inbox.ofCalls rules calls

/-! ## What L1 logs -/

/-- A number in 32 bytes. -/
def word (n : Nat) : Stream :=
  (List.range 32).map fun i => (n / 256 ^ (31 - i)).toUInt8

/-- A relayed batch: its place, what it costs and what it holds. -/
structure Batch where
  /-- Its turn, its first slot in its range and its whole segments. -/
  place : Placement
  /-- What L1 says of its cost. -/
  fees : PostingFees
  /-- Its slots. -/
  slots : List Stream

/-- The field elements a batch has in its blob.  Their hash stands in for the
    blob's here. -/
def Batch.elements (b : Batch) : Stream := (b.slots.flatMap slotToElements).flatten

/-- The batch that the last of these calls relays. -/
def relayedBy (calls : List L1Call) : Option Batch := do
  let c ← calls.getLast?
  let .relay slots latest := c.msg | none
  let before := L1Inbox.ofCalls rules calls.dropLast
  pure ⟨(before.relayOf c slots latest).place, before.relayFees c slots latest, slots⟩

/-- The batches of all calls. -/
def batches : List Batch :=
  (List.range calls.length).filterMap fun i => relayedBy (calls.take (i + 1))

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

/-- The log of a relayed batch. -/
def batchLog (b : Batch) : Stream × Stream :=
  (signature "Relayed(uint256,(uint256,uint256,uint256,uint64,bytes32,uint256,uint256,uint256,uint256))" ++
      word b.place.turn,
    word b.place.turn ++ word b.place.first ++ word b.slots.length ++ word b.fees.poster.toNat ++
      (hashBytes ⟨b.elements.toArray⟩).toList ++ word b.fees.gas ++ word b.fees.baseFee ++
      word b.fees.blobBaseFee ++ word (b.fees.relay?.getD 0))

/-- What the last of these calls sent along, and its log. -/
def lastLog (calls : List L1Call) : Option (Stream × Stream × Stream) := do
  let s := L1Inbox.ofCalls rules calls
  match (← calls.getLast?).msg with
  | .queue action _ =>
    let e ← s.queue.queue.head?
    let account := e.action.signer.toNat
    pure (encodeShortAction action,
      entryLog s!"Queued(uint256,uint64,{entryType},bytes)" account account e.place action)
  | .deposit .. =>
    let d ← s.deposits.head?
    let id := s.deposits.length - 1
    pure ([], entryLog s!"Deposited(uint256,uint64,{entryType},bytes)" id bridgeActor.toNat d.place
      (d.deposit.action id))
  | .relay .. => (relayedBy calls).map fun b => (b.elements, batchLog b)
  | .draw => do
    let (period, random) ← s.draws.head?
    pure ([], signature "Drawn(uint256,uint256)" ++ word period, word (random % 2 ^ 168))
  | _ => none

/-- A call in eight numbers: the block, whom it is for, whether it queues
    (0), deposits (1), relays (2) or draws (3), a deposit's resource and
    amounts, for a batch how many slots it has, the block's two base fees and its gas,
    and for a draw what the block it shows has. -/
def callWords (c : L1Call) : Stream :=
  let (who, rest) : EthAddress × List Nat := match c.msg with
    | .deposit owner r user pool seed => (owner, [1, r.toNat, user, pool, seed, 0])
    | .relay slots _ => (c.caller, [2, 0, slots.length, c.baseFee, c.blobBaseFee, c.gas])
    | .draw => (c.caller, [3, 0, rules.random (L1Inbox.drawBlock (periodAt c.block)), 0, 0, 0])
    | _ => (c.caller, [0, 0, 0, 0, 0, 0])
  ([c.block, who.val] ++ rest).flatMap word

/-- Every call with what it sends along and its log. -/
def rows : List (L1Call × Stream × Stream × Stream) :=
  (List.range calls.length).filterMap fun i => do
    pure (← calls[i]?, ← lastLog (calls.take (i + 1)))

/-! ## What the ledger is told -/

/-- What the slots of a turn do that are not empty. -/
def entriesOf (turn : Nat) : List (Nat × ReadEntry) :=
  (readEntries inbox.record (inbox.turnList turn)).filter (!·.2 matches .posted _ [])

/-- The draws that an entry of a turn can name: those of its period and the ones
    before it that L1 still has. -/
def drawsOf (turn : Nat) : List (Nat × UInt64) :=
  inbox.draws.reverse.filterMap fun (period, random) =>
    let now := turn / periodTurns
    if period ≤ now ∧ now < period + drawPeriods then some (period, .ofNat random) else none

/-- How long a request here opens its turn, in seconds. -/
def lease : Nat := 60

/-- The fees every request here names, with 7 slots posted. -/
def fees : PostingFees := ⟨5, 80000, 3 * 10 ^ 9, 2, none⟩

/-- The request to follow a turn. -/
def request (turn : Nat) : Stream :=
  let entry (position : Nat) (account : ActorId) (action : Action) : Stream :=
    let short := encodeShortAction action
    [1] ++ (beU64 (position % Governance.slotsPerTurn)).toList ++ (beU64 account.toNat).toList ++
      (beU32 short.length).toList ++ short
  let entries := (entriesOf turn).flatMap fun (position, e) => match e with
    | .queued account action => entry position account action
    | .deposit action => entry position bridgeActor action
    | .posted .. => []
  let relayed := (batches.filter (·.place.turn = turn)).flatMap fun b =>
    [2] ++ (beU64 (inbox.depositsEnd turn + b.place.first)).toList ++
      (beU32 b.slots.length).toList ++ (beU64 b.fees.poster.toNat).toList ++
      (beU64 b.fees.gas).toList ++ (beU64 b.fees.baseFee).toList ++ (beU64 b.fees.blobBaseFee).toList ++
      (word (b.fees.relay?.getD 0)).drop 16 ++ b.elements
  [2] ++ (beU64 turn).toList ++ (beU32 (inbox.entriesEnd turn)).toList ++ (beU32 lease).toList ++
    (beU32 7).toList ++ (beU64 fees.poster.toNat).toList ++ (beU64 fees.gas).toList ++
    (beU64 fees.baseFee).toList ++ (beU64 fees.blobBaseFee).toList ++ (beU32 (drawsOf turn).length).toList ++
    ((drawsOf turn).flatMap fun (period, random) =>
      (beU64 period).toList ++ (beU64 random.toNat).toList) ++ entries ++ relayed

/-- The turns that have entries, and those around them. -/
def turns : List Nat := List.range (max (max (lastTurn inbox.queue.places)
  (lastTurn inbox.depositPlaces)) (lastTurn inbox.relayPlaces) + 2)

/-- The fixture. -/
def buildFixture : Json :=
  let hex (bytes : Stream) : Json := .str (hexFromBytes ⟨bytes.toArray⟩)
  .obj
    [ ("identifier", .str "knomosis-inbox/log/v4")
    , ("calls", .arr (rows.map fun (c, _) => hex (callWords c)))
    , ("actions", .arr (rows.map fun (_, short, _) => hex short))
    , ("topics", .arr (rows.map fun (_, _, topics, _) => hex topics))
    , ("data", .arr (rows.map fun (_, _, _, data) => hex data))
    , ("requests", .arr (turns.map (hex ∘ request))) ]

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "every call is taken, and turns have entries of every kind"
    , body := do
        assertEq calls.length rows.length "rows"
        assertEq calls.length (inbox.queue.queue.length + inbox.deposits.length + inbox.relays.length +
          inbox.draws.length) "taken"
        let mixed := turns.filter fun t =>
          inbox.queueEnd t > 8 ∧ usedIn t inbox.depositPlaces > 1 ∧
            (batches.filter (·.place.turn = t)).length > 1
        assertThat (mixed.length ≥ 3) s!"turns with several of each: {mixed}"
        assertThat (turns.any (inbox.entriesEnd · = 0)) "a turn without entries"
        assertThat (turns.any fun turn => (drawsOf turn).length > 1) "a turn that can name several draws" }
  , { name := "a request reads back as its turn"
    , body := for turn in turns do
        assertThat (Serve.Request.decode ⟨(request turn).toArray⟩ =
          some (.follow turn (inbox.entriesEnd turn) lease fees (drawsOf turn) (entriesOf turn))) s!"turn {turn}" }
  , { name := "write inbox_log.json fixture file"
    , body := CrossCheck.writeHashDependentFixture "inbox_log.json" buildFixture.encodeIndented } ]

end InboxLog
end LegalKernel.Test.Bridge.CrossCheck
