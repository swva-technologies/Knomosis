-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.ClaimChainRefuter
import LegalKernel.Runtime.ActionList
import LegalKernel.Test.Bridge.CrossCheck.InboxQueue
import LegalKernel.Test.Gen.ClaimRuns
import LegalKernel.Test.Gen.Segments

/-!
LegalKernel.Test.Gen.L1Runs: random runs of the inbox, the claim chain and
the refuter together (Genesis Plan §12.4; remediation plan DG.3).

Users queue, deposit and relay, two sequencers post, and everybody claims,
refutes and settles as in `ClaimRuns`.  The ledger is the real one: it runs
what `L1Inbox` lists, a claim's roots are the roots of its states, and L1
judges a segment as `ClaimChain.Setting.refuter` does, from the bundles of an
honest watcher.  `ClaimRuns` counts roots as numbers, and so does this
module: the number of a root is the word L1 has for it.

`Tests l1-runs` writes the runs for `solidity/test/L1Runs.t.sol`.  Lean
cannot sign, so a call lists the signatures its slots need.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Test.Gen.L1Runs

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Governance (segmentSlots)
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.FaultProof.ClaimChain
open LegalKernel.FaultProof.StepVMCoherence
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Gen.ClaimRuns
open LegalKernel.Test.Gen.Segments
open LegalKernel.Test.FaultProof.SlotVerifier (table)
open LegalKernel.Test.Bridge.CrossCheck.InboxQueue (address)

/-! ## The world -/

/-- The bridge, which alone records deposits. -/
def bridge : EthAddress := address 99

/-- The two sequencers, seated from the start. -/
def sequencers : List EthAddress := [address 201, address 202]

/-- A root as L1 has it, as a number. -/
def rootNumber (es : ExtendedState) : Nat :=
  (l1Root (commitExtendedState es)).data.foldl (fun n b => 256 * n + b.toNat) 0

/-- What the ledger did in a segment. -/
structure Ran where
  /-- The segment. -/
  segment : SegmentId
  /-- The state before it. -/
  state : ExtendedState
  /-- That state's root. -/
  before : Nat
  /-- The root after it. -/
  after : Nat

/-- L1, and what the ledger makes of it. -/
structure World where
  /-- The state at genesis. -/
  genesis : ExtendedState
  /-- The claim chain. -/
  chain : Chain
  /-- The inbox. -/
  inbox : L1Inbox
  /-- How many periods are closed and run. -/
  periods : Nat
  /-- The state after them. -/
  state : ExtendedState
  /-- Its root. -/
  root : Nat
  /-- Their segments in which something is listed. -/
  ran : List Ran

/-- The world before the first block. -/
def World.start (genesis : ExtendedState) : World :=
  let root := rootNumber genesis
  { genesis, chain := init root, periods := 0, state := genesis, root, ran := []
    inbox := { seats := ⟨sequencers.map fun owner => ⟨owner, none, false⟩, fun _ => [0, 1]⟩ } }

namespace World

variable (w : World)

/-- The two seats take turns, from the one that the draw says. -/
def rules : InboxRules :=
  ⟨bridge, fun random turn => random + turn, fun block => block * 7919 % 1009 + 1, w.chain.paused⟩

/-- What the slots of a segment do. -/
def entries (s : SegmentId) : List (Nat × ListEntry) :=
  let turn := s.period * periodTurns + s.turn
  (List.range' (segmentSlots * s.segment) segmentSlots).map fun slot =>
    (turn * Governance.slotsPerTurn + slot,
      (w.inbox.entryAt turn slot).drawn w.inbox.drawOf turn)

/-- The segment, if the ledger has run it and something is in it. -/
def ran? (s : SegmentId) : Option Ran := w.ran.find? (·.segment = s)

/-- The ledger over numbers.  From a root that is not its own it does
    nothing, as `Setting.ledger` has it. -/
def ledger : Ledger Nat :=
  ⟨fun s r => ((w.ran? s).filter (·.before = r)).elim r (·.after)⟩

/-- What L1 has to judge by. -/
def setting : Setting where
  cfg := config
  table := table
  record := w.inbox.record
  genesis := w.genesis
  entries := w.entries

/-- The bundles an honest watcher shows for a segment. -/
def bundles (s : SegmentId) : List MultiBundle :=
  segmentBundles hashBytes config w.inbox.record ((w.ran? s).elim w.genesis (·.state)) (w.entries s)

/-- **The refuter**: the model's own, over numbers. -/
def judge : Refuter Nat :=
  ⟨fun s start post => (w.setting.refuter hashBytes fun s => [w.bundles s]).refuted s
    (start.map uint256BE) (post.map uint256BE)⟩

/-- Run the turns of a period. -/
def runPeriod (w : World) : World := Id.run do
  let mut w := w
  for s in w.chain.segmentsOf w.periods do
    if w.chain.slots (s.period * periodTurns + s.turn) ≠ 0 then
      let state := runList config w.inbox.record w.state (w.entries s)
      let root := rootNumber state
      w := { w with state, root, ran := ⟨s, w.state, w.root, root⟩ :: w.ran }
  return { w with periods := w.periods + 1 }

/-- Run the periods that are closed at a block. -/
def advance (w : World) (block : Nat) : World := Id.run do
  let mut w := w
  while periodCloses w.periods ≤ block do w := w.runPeriod
  return w

/-- The state once everything listed so far has run: what somebody aims an
    action at. -/
def ahead : ExtendedState :=
  (List.range (2 * periodTurns)).foldl (init := w.state) fun es t =>
    runList config w.inbox.record es (w.inbox.runsIn (w.periods * periodTurns + t))

end World

/-! ## Moves -/

/-- What somebody sends to L1. -/
inductive Move where
  /-- A call to the inbox. -/
  | call (c : L1Call)
  /-- A transaction for the claim chain, or a period's blobs again. -/
  | chain (t : Transaction Nat)

/-- The turn of the last thing recorded, and whether it is a posting. -/
def lastRecorded (old new : L1Inbox) : Option (Nat × Bool) :=
  if old.queue.queue.length < new.queue.queue.length then
    new.queue.queue.head?.map (·.place.turn, false)
  else if old.deposits.length < new.deposits.length then
    new.deposits.head?.map (·.place.turn, false)
  else if old.relays.length < new.relays.length then new.relays.head?.map (·.place.turn, false)
  else if old.postings.length < new.postings.length then new.postings.head?.map (·.turn, true)
  else none

/-- A call to the inbox, which tells the claim chain what it records; `none`
    if either refuses.  The inbox draws while the ring of periods has a place
    for it. -/
def World.call (w : World) (now : Moment) (c : L1Call) : Option World := do
  let inbox := w.inbox.step w.rules c
  let chain ← match lastRecorded w.inbox inbox with
    | some (turn, posted) =>
      match inbox.slotsOf turn - w.inbox.slotsOf turn with
      -- It has a place in a segment that was begun.
      | 0 => do
        guard (w.chain.closed = none ∧ w.chain.now ≤ now)
        pure { w.chain with now }
      | more => w.chain.step w.judge now (.record turn more posted)
    | none => do
      guard (w.inbox.draws.length < inbox.draws.length ∧ w.chain.now ≤ now ∧
        periodAt c.block + 1 < w.chain.marker + openPeriods)
      pure { w.chain with now }
  pure { w with inbox, chain }

/-- A move at a moment; `none` if L1 refuses it. -/
def World.move (w : World) (now : Moment) : Move → Option World
  | .call c => w.call now c
  | .chain t => (w.chain.step w.judge now t).map ({ w with chain := · })

/-- The address with an account number, or the next to get one. -/
def addressOf (w : World) (account : ActorId) : Gen EthAddress := do
  let users := (List.range 8).map fun i => address (101 + i)
  let fresh := users.find? fun a => (w.inbox.queue.book.lookup a).isNone
  match users.find? fun a => w.inbox.queue.book.lookup a = some account with
  | some a => pure a
  | none => pick (fresh.getD (address 101)) users

/-- A call to the inbox. -/
def genCall (w : World) (block : Nat) : Gen L1Call := do
  let at_ (caller : EthAddress) (msg : L1Msg) (gas baseFee blobBaseFee : Nat := 1) : L1Call :=
    ⟨caller, block, gas, baseFee, blobBaseFee, msg⟩
  let es := w.ahead
  let now := block / turnBlocks
  let turn := now + (← weighted (pure 1) [(9, pure 1), (1, pick 1 [0, 2])]) - 1
  let holder := w.inbox.holderOf w.rules turn
  let latest ← weighted (pure (now + 90)) [(8, pure (now + 90)), (1, range now (now + 4))]
  -- Fees at which a slot costs a few units, and the slots of a batch.  The
  -- blob base fee passes through every value up to some millions.
  let genBatch (caller : EthAddress) (turn : Nat) (fees : L1Call → PostingFees)
      (msg : List Stream → L1Msg) : Gen L1Call := do
    let wanted ← range 1 12
    let c := at_ caller (msg (List.replicate wanted [])) (← range 50000 150000)
      (← range 1 (40000 * wanted)) (← range 1 4000000)
    let rates := (fees c).rates wanted
    let position := turn * Governance.slotsPerTurn + w.inbox.entriesEnd turn
    pure { c with msg := msg (← genPostedSlots es w.inbox.record w.inbox.drawOf rates turn position wanted) }
  -- Whoever comes first once a period's draw is due mostly makes it.
  let undrawn := (w.inbox.drawn w.rules (at_ bridge .draw)).draws.length > w.inbox.draws.length
  weighted (pure (at_ (address 101) .draw))
    [ (if undrawn then 40 else 1, pure (at_ (address 101) .draw)),
      (4, do
        let (signer, action) ← genAimedAction es w.inbox.drawOf now
        -- No call has an action that does not read back.
        let action := if readShortAction (encodeShortAction action) = some (action, []) then action
          else .revokeLocalPolicy
        pure (at_ (← addressOf w signer) (.queue action latest))),
      (3, do
        let d ← genDeposit
        let caller ← weighted (pure bridge) [(12, pure bridge), (1, pure (address 101))]
        pure (at_ caller
          (.deposit (← addressOf w d.recipient) d.resource d.userAmount d.poolAmount d.seedAmount))),
      (3, do
        let caller ← addressOf w (← genActor)
        genBatch caller (now + 3)
          (fun c => match c.msg with
            | .relay slots latest => w.inbox.relayFees c slots latest
            | _ => w.inbox.feesOf c) (.relay · latest)),
      (if holder.isSome then 8 else 1, do
        let caller ← weighted (pure (holder.getD bridge))
          [(7, pure (holder.getD bridge)), (1, pick bridge sequencers)]
        genBatch caller turn w.inbox.feesOf (.post turn)) ]

/-! ## Runs -/

/-- A move as L1 saw it. -/
structure Seen where
  /-- When. -/
  now : Moment
  /-- What it is. -/
  move : Move
  /-- Does L1 take it? -/
  taken : Bool
  /-- The chain after it. -/
  chain : Chain

/-- A run: whether somebody watches, the state it starts from, the moves and
    the world at the end. -/
structure GenRun where
  /-- Does somebody watch? -/
  watched : Bool
  /-- The world after the last move. -/
  final : World
  /-- The moves. -/
  moves : List Seen

/-- One more move.  Only if L1 takes it has the time come. -/
def extend (w : World) (seen : Array Seen) (now : Moment) (m : Move) : World × Array Seen :=
  let next := (w.advance now.block).move now m
  let w := next.getD w
  (w, seen.push ⟨now, m, next.isSome, w.chain⟩)

/-- A run of about `n` moves.  Most draw for the second period as soon as
    they can, and then go there. -/
def genRun (n : Nat) : Gen GenRun := do
  let watched ← chance 2 3
  let mut w := World.start (← genOurState)
  let mut seen := #[]
  for _ in [0:2] do (w, seen) := extend w seen ⟨0, 0⟩ (.chain .bond)
  let sent (block : Nat) : Moment := ⟨block, 12 * block⟩
  if ← chance 3 4 then
    let block := L1Inbox.drawBlock 0 + 1
    let c ← genCall w block
    (w, seen) := extend w seen (sent block) (.call { c with msg := .draw })
    for _ in [0:← below 4] do (w, seen) := extend w seen (sent block) (.call (← genCall w block))
    let block := periodOpens 1 + (← below 20)
    (w, seen) := extend w seen (sent block) (.call (← genCall w block))
  for _ in [0:n] do
    let now ← genMoment w.chain
    if watched then
      for k in w.chain.claims do
        if k.period = w.chain.marker ∧ k.since.any (· + standBlocks ≤ now) then
          if let some s := falseAt w.ledger w.chain k then
            (w, seen) := extend w seen w.chain.now (.chain (.refute k.bond s))
    -- Where a transaction for the chain would make no sense, and one time in
    -- four besides, somebody calls the inbox.
    let later := w.advance now.block
    let c := { w.chain with now }
    let nothing : Transaction Nat := .record 0 0 false
    let t ← genTransaction later.ledger watched c (pure nothing)
    let m ← if t = nothing || (← chance 1 4) then pure (.call (← genCall later now.block)) else pure (.chain t)
    (w, seen) := extend w seen now m
  pure ⟨watched, w, seen.toList⟩

/-- The first `n` runs of the stream `seed` names. -/
def genRuns (seed n : Nat) : List GenRun := (replicateGen n (genRun 60)).run' seed

/-! ## For the contracts -/

/-- The signatures that count among the slots `first` to `first + count - 1`
    of a turn: the slot, counted from `first`, the secret key and the nonce. -/
def signatures (w : World) (turn first count : Nat) : List Abi :=
  let inTurn := w.ran.filter fun r => r.segment.period * periodTurns + r.segment.turn = turn
  inTurn.flatMap fun r =>
    (states w.inbox.record r.state (w.entries r.segment)).filterMap fun ((position, e), es) => do
      let slot := position % Governance.slotsPerTurn
      guard (first ≤ slot ∧ slot < first + count)
      let .posted .. := e | none
      let st ← e.action? w.inbox.record es
      let .signed nonce sig .. := st.origin | none
      guard (sig = mark)
      let key ← es.registry[st.signer]?
      let secret ← ourKeys.findIdx? (· = key)
      pure (.struct [.nat (slot - first), .nat (secret + 1), .nat nonce])

/-- A call as the consumer's `InboxCall`: its kind, the caller, what a draw
    in its period shows, its gas, its block's fees, its numbers, its bytes and the
    signatures in them, if the inbox takes it. -/
def callAbi (w : World) (c : L1Call) : ByteArray :=
  let slotBytes (slots : List Stream) : ByteArray := ⟨(slots.flatMap slotToElements).flatten.toArray⟩
  let (kind, numbers, data, signed) : Nat × List Nat × ByteArray × List Abi := match c.msg with
    | .queue action latest => (0, [latest], ⟨(encodeShortAction action).toArray⟩, [])
    | .deposit owner r user pool seed => (1, [owner.val, r.toNat, user, pool, seed], .empty, [])
    | .relay slots latest =>
      let entry := w.inbox.relays.find? fun r => r.slots = slots
      (2, [slots.length, latest], slotBytes slots, entry.elim [] fun r =>
        signatures w r.place.turn (w.inbox.depositsEnd r.place.turn + r.place.first) slots.length)
    | .post turn slots =>
      (3, [turn, slots.length], slotBytes slots,
        if (w.inbox.postedIn turn).slots = slots then
          signatures w turn (w.inbox.entriesEnd turn) slots.length
        else [])
    | .draw => (4, [], .empty, [])
    | .seat _ => (5, [], .empty, [])
  uint256BE 32 ++ (Abi.struct
    [ .nat kind, .nat c.caller.val
    , .nat (w.rules.random (L1Inbox.drawBlock (periodAt c.block))), .nat c.gas, .nat c.baseFee
    , .nat c.blobBaseFee, nats numbers, .bytes data, .array signed ]).encode

/-- The steps that a watcher shows for a segment, as the consumer's
    `Step[]`. -/
def stepsAbi (w : World) (s : SegmentId) : ByteArray :=
  let steps := (w.ran? s).elim [] fun r => askedSteps w.inbox.record r.state (w.entries s)
  uint256BE 32 ++ (Abi.array (steps.map (stepAbi ·.2))).encode

/-- A run as one line for the consumer.  The deployment is the policy table,
    the deployment's name and the first root. -/
def runLine (r : GenRun) : String :=
  -- What is not closed yet is run too, for the signatures.
  let w := r.final.advance (periodCloses (r.final.periods + 1))
  let deployed := uint256BE 32 ++ (Abi.struct
    [ .bytes (Encoding.PolicyTable.encodeAsBytes table), .word genDeploymentId,
      .nat w.chain.genesis ]).encode
  runAbi deployed <| r.moves.map fun m => match m.move with
    | .call c => moveAbi m.now (.record 0 0 false) m.taken m.chain (callAbi w c)
    | .chain t => moveAbi m.now t m.taken m.chain <| match t with
      | .refute _ s => stepsAbi w s
      | _ => .empty

/-- Write the first `n` runs of the stream `seed` names to `path`, one per
    line.  Refused on a fallback-hash build, whose roots the EVM cannot
    reach. -/
def write (seed n : Nat) (path : System.FilePath) : IO UInt32 := do
  unless isKeccak256Linked do
    IO.eprintln "l1-runs: this build hashes with the fallback, not keccak256"
    return 1
  IO.FS.withFile path .write fun h => do
    let mut rng := Rng.ofSeed seed
    for _ in [0:n] do
      let (r, rng') := (genRun 60).run rng
      rng := rng'
      h.putStrLn (runLine r)
  return 0

/-! ## Tests -/

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "runs reach everything the three contracts do, and a watcher keeps them true"
    , body := do
        let runs := genRuns 73 24
        let moves := runs.flatMap (·.moves)
        let call (p : L1Msg → Bool) (taken : Bool) : Nat :=
          moves.countP fun m => m.taken = taken && match m.move with | .call c => p c.msg | _ => false
        let busy (r : GenRun) (s : SegmentId) : Bool := (r.final.ran? s).any fun x => x.before ≠ x.after
        let judged (taken : Bool) : Nat :=
          (runs.map fun r => r.moves.countP fun m => m.taken = taken && match m.move with
            | .chain (.refute _ s) => busy r s
            | _ => false).sum
        for (what, n) in
          [ ("queued", call (· matches .queue ..) true), ("deposited", call (· matches .deposit ..) true)
          , ("relayed", call (· matches .relay ..) true), ("posted", call (· matches .post ..) true)
          , ("not queued", call (· matches .queue ..) false)
          , ("not deposited", call (· matches .deposit ..) false)
          , ("not relayed", call (· matches .relay ..) false)
          , ("not posted", call (· matches .post ..) false)
          , ("refuted where the ledger moved", judged true)
          , ("not refuted where the ledger moved", judged false)
          , ("settled", (runs.map fun r => r.final.chain.settled.countP (·.elements ≠ [])).sum) ] do
          assertThat (n ≠ 0) s!"never {what}"
        for r in runs do
          if r.watched then
            let c := r.final.chain
            for (x, p) in c.settled.zipIdx do
              assertEq (trueRoot r.final.ledger c (p + 1)) x.root s!"the root of period {p}"
            assertThat (0 ∈ c.bonds ∨ r.moves.any fun m => m.move matches .chain (.release 0))
              "an honest bond burned"
    }
  ]

end LegalKernel.Test.Gen.L1Runs
