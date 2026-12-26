-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.InboxQueue: calls to the L1 inbox and
the places they get.

`inbox_queue.json` holds random calls of eight addresses, with a flood in
the middle that fills the queue to its horizon, and for each call what
`Bridge.Inbox.record` makes of it.
`solidity/src/contracts/KnomosisInbox.sol` is held to that
(`InboxQueue.t.sol`).  No digest is in it, so it is the same under either
hash.
-/

import LegalKernel.Test.Framework
import LegalKernel.Test.Gen.Rng
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Bridge.Inbox
import LegalKernel.FaultProof.StepVMCoherence

namespace LegalKernel.Test.Bridge.CrossCheck
namespace InboxQueue

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Test
open LegalKernel.FaultProof.StepVMCoherence (uint64BE)
open LegalKernel.Test.Gen (Gen below range weighted)

/-- Address `n`. -/
def address (n : Nat) : EthAddress := ⟨n % ethAddressBound, Nat.mod_lt _ (Nat.two_pow_pos 160)⟩

/-- An action whose short form is longer the larger `size` is. -/
def sized (size : Nat) : Action :=
  if size = 0 then .revokeLocalPolicy
  else .declareLocalPolicy
    { clauses := [.requireRecipientIn 1 ((List.range size).map fun n => UInt64.ofNat (2 ^ 63 + n))] }

/-- A call after the one in `block`.  In a flood hardly anybody waits and
    every action is large. -/
def genCall (flood : Bool) (block : Nat) : Gen InboxCall := do
  let gap ← if flood then below 2
    else weighted (pure 0) [(3, pure 0), (3, below 40), (1, below 300)]
  let size ← if flood then range 80 109 else weighted (pure 0) [(1, pure 0), (2, below 110)]
  let block := block + gap
  let latest ← weighted (pure 0) [(9, pure 10000), (1, do pure (block / turnBlocks + (← below 8)))]
  pure ⟨address ((← below 8) + 1), sized size, block, latest⟩

/-- `n` calls, each after the one before it. -/
def genCalls (flood : Bool) (block : Nat) : Nat → Gen (List InboxCall)
  | 0     => pure []
  | n + 1 => do
    let c ← genCall flood block
    pure (c :: (← genCalls flood c.block n))

/-- The calls: some, a flood, and some after it. -/
def calls : List InboxCall :=
  Gen.run' (seed := 5) do
    let before ← genCalls false 0 200
    let flood ← genCalls true (before.getLast?.elim 0 (·.block)) 1200
    let after ← genCalls false (flood.getLast?.elim 0 (·.block)) 200
    pure (before ++ flood ++ after)

/-- What each call gets, in order; `none` if it is refused. -/
def outcomes : List InboxCall → Inbox → List (Option QueuedEntry)
  | [], _ => []
  | c :: cs, inbox =>
    let after := inbox.record queueLane c
    (if after.queue.length = inbox.queue.length then none else after.queue.head?) ::
      outcomes cs after

/-- Every call with what it gets. -/
def rows : List (InboxCall × Option QueuedEntry) :=
  calls.zip (outcomes calls ⟨AddressBook.empty, []⟩)

/-- `n` in `width` bytes, the highest first. -/
def beBytes (width n : Nat) : Stream := ((uint64BE n).data.toList).drop (8 - width)

/-- A row in 20 bytes: the caller, the block, the action's length and the
    last turn accepted, then the turn, the first slot, the slots and the
    account.  Turn 0 is a refusal. -/
def row : InboxCall × Option QueuedEntry → Stream
  | (c, got) =>
    beBytes 1 c.caller.val ++ beBytes 4 c.block ++ beBytes 2 (encodeShortAction c.action).length ++
      beBytes 4 c.latest ++ match got with
        | none   => List.replicate 9 0
        | some e => beBytes 4 e.place.turn ++ beBytes 1 e.place.first ++ beBytes 1 e.place.slots ++
            beBytes 3 e.action.signer.toNat

/-- The fixture. -/
def buildFixture : Json :=
  .obj
    [ ("identifier", .str "knomosis-inbox/queue/v1")
    , ("rowsHex", .str (hexFromBytes ⟨(rows.flatMap row).toArray⟩)) ]

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "the calls reach every rule of the queue"
    , body := do
        let count (p : InboxCall → Option QueuedEntry → Bool) : Nat := (rows.filter fun r => p r.1 r.2).length
        for (what, n) in
          [ ("straight into its turn", count fun c e => e.any (·.place.turn == c.entry.due))
          , ("behind a backlog", count fun c e => e.any (·.place.turn > c.entry.due + 20))
          , ("refused by its sender", count fun c e => e.isNone && c.latest < 10000)
          , ("refused by the horizon", count fun c e => e.isNone && c.latest == 10000)
          , ("one slot", count fun c e => e.isSome && c.entry.slots == 1)
          , ("eight slots", count fun c e => e.isSome && c.entry.slots == 8) ] do
          assertThat (n ≥ 10) s!"{what}: {n}" }
  , { name := "write inbox_queue.json fixture file"
    , body := CrossCheck.writeFixture "inbox_queue.json" buildFixture.encodeIndented } ]

end InboxQueue
end LegalKernel.Test.Bridge.CrossCheck
