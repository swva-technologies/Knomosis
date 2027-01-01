-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Test.Gen.Segments

/-!
LegalKernel.Test.Gen.DearSegments — the segments that cost L1 the most to
run again (remediation plan DG.7, Genesis Plan §15D.9).

A segment for every kind of action, some that mix kinds, and the shapes
that hold no action, all with what makes a refutation long: every signer
has the longest policy an account may declare, the deployment has the
longest table, and the state is one that somebody has ground.

**Ground states.**  The siblings an opening has to show are as many as the
levels at which the opened cell's path has a neighbour.  Among 2^d cells
that is about d levels.  Whoever tries 2^64 keys finds, for each cell it
aims at, neighbours at all of the first 64.  `neighbours` puts one leaf at
each of these levels, and none of them is a cell of the ledger's: the
ledger never reads them, so its steps and their proofs stay what they are.

`Tests dear-segments` writes the segments, and
`solidity/test/DearRefutations.t.sol` refutes a claim with each.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Test.Gen.DearSegments

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Governance (segmentSlots)
open LegalKernel.FaultProof.StepVMCoherence
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Gen
open LegalKernel.Test.Gen.Segments
open LegalKernel.Test.Bridge.CrossCheck (Json hexFromBytes writeHashDependentFixture)

/-! ## The neighbours of a cell -/

/-- One leaf beside a path at each of the first `levels` levels: it agrees
    with `key` above the level and parts from it there. -/
def neighbours (levels : Nat) (key : ByteArray) : SmtEntries :=
  (List.range levels).map fun level =>
    let salt := hashBytes (key ++ uint256BE level)
    let bit := 255 - level
    let parted := (List.range bit).foldl (init := flip key bit) fun k b =>
      if keyBit salt b then flip k b else k
    (parted, salt)
where
  /-- The key with bit `b` changed, bits as `keyBit` counts them. -/
  flip (k : ByteArray) (b : Nat) : ByteArray :=
    k.set! (b / 8) (k.get! (b / 8) ^^^ UInt8.ofNat (1 <<< (7 - b % 8)))

/-! ## The deployment -/

/-- The longest table that lets every action through: a transfer's receiver
    has to be on a list, and the list is as long as the table has room for. -/
def policies : PolicyTable :=
  { rows := []
    default := { otherKinds := true, grants := [
      { kind := 0, counterparties := some ((List.range' 200 217).map UInt64.ofNat) }] } }

/-- The deployment's runtime. -/
def config : RuntimeConfig := { Segments.config with policy := policies.toPolicy }

/-- The turn from which the state's rooms and swaps count.  Before it there is
    time for a juror's four weeks and for a draw. -/
def epoch : Nat := 7080

/-- The turn of every segment. -/
def turn : Nat := epoch + 9

/-- The period of the epoch, and what L1 drew for it. -/
def draw : Nat × UInt64 := (epoch / periodTurns, 0xD1D2D3D4D5D6D7D8)

/-- The `n`-th round of swaps from the epoch on.  The running one is number 4. -/
def roundNumber (n : Nat) : Swaps.RoundId := UInt64.ofNat (epoch / 2 + n)

/-! ## The state

Four of everything, one for each action of a segment. -/

/-- The `i`-th signer. -/
def user (i : Nat) : ActorId := UInt64.ofNat (8 + i)

/-- The `i`-th account that somebody else's action is about. -/
def other (i : Nat) : ActorId := UInt64.ofNat (200 + i)

/-- The account of whoever posts. -/
def poster : ActorId := 100

/-- The `i`-th room. -/
def room (i : Nat) : Governance.RoomId := UInt64.ofNat (50 + i)

/-- A rule under which the proposals below pass. -/
def rule : Governance.VoteRule :=
  { quorumBps := 1, thresholdBps := 1, minApprovals := 1, window := 3, delay := 1, grace := 9 }

/-- 32 bytes without a zero. -/
def digest (i : Nat) : ByteArray := ⟨Array.replicate 32 (UInt8.ofNat (0xA0 + i))⟩

/-- An address without a zero byte. -/
def address (i : Nat) : EthAddress :=
  let n := natFromBytesBE (List.replicate 20 (UInt8.ofNat (0xB0 + i)))
  ⟨n % ethAddressBound, Nat.mod_lt _ (by unfold ethAddressBound; exact Nat.two_pow_pos 160)⟩
where
  /-- The number that the bytes write. -/
  natFromBytesBE (bytes : List UInt8) : Nat := bytes.foldl (fun n b => 256 * n + b.toNat) 0

/-- A policy within a few bytes of the longest.  It lets its owner do
    everything here and the `i`-th signer buy budget for it. -/
def policy (i : Nat) : LocalPolicy :=
  ⟨[.allowTopUpFrom [user i], .denyTags (List.replicate 107 1)]⟩

/-- More than any action here moves. -/
def rich : Amount := 2 ^ 100

/-- A round of swaps as every round here is. -/
def round : Swaps.Round := ⟨rich, rich, 10 ^ 20, 10 ^ 20⟩

/-- An effect of the kind that takes the most bytes. -/
def charter : Governance.Effect := .charter (digest 1) (address 1) rule rule

/-- An effect that pays the `i`-th other account. -/
def payout (i : Nat) : Governance.Effect := .payout 0 (other i) (10 ^ 18)

/-- What two sides agreed on. -/
def terms (i : Nat) (payer agent payee : ActorId) : Deals.DealTerms :=
  { text := digest i, resource := 0, payer, agent, payee, pool := UInt64.ofNat i
    amount := 9 * 10 ^ 18, fallback := 10 ^ 18, last := UInt64.ofNat (3 * epoch), minPay := 10 ^ 16 }

/-- A deal of the `i`-th room's, which its member acts in. -/
def roomDeal (i : Nat) : Governance.Effect :=
  .deal (terms i (Governance.treasuryOf (room i)) (user i) (other i))

/-- A room without a vote, whose payment to all members is over. -/
def annex (i : Nat) : Governance.RoomId := UInt64.ofNat (70 + i)

/-- What an agent may trade. -/
def trades : Agents.TradeLimits := ⟨10 ^ 19, 10 ^ 19, 10 ^ 18, 10 ^ 18, 3⟩

/-- What a budget allows. -/
def allowance (i : Nat) : Agents.AllowanceTerms :=
  { resource := 0, recipient := other i, perPayment := 10 ^ 18, perPeriod := 10 ^ 19, period := 2
    last := UInt64.ofNat (3 * epoch) }

/-- The newer laws' records of the `i`-th room: everything that the signer's
    next step asks for. -/
def laws (i : Nat) : List ((k : LawKey) × k.Value) :=
  let shares (last : Nat) : Agents.Shares := ⟨9, 0, 10 ^ 18, UInt64.ofNat epoch, 900, UInt64.ofNat last⟩
  [ ⟨.agent (room i), (⟨user i, false, trades, 5⟩ : Agents.Agent)⟩
  , ⟨.allowance (room i) 1, (⟨allowance i, UInt64.ofNat epoch, 4, 10 ^ 18⟩ : Agents.Allowance)⟩
  , ⟨.shares (room i), shares (2 * epoch)⟩, ⟨.shares (annex i), shares (turn - 1)⟩
  , ⟨.lastShare (room i) (user i), (8 : Governance.ProposalId)⟩ ]

/-- What the `i`-th room has its agent, its steward or anyone do. -/
def agentAction (n i : Nat) : Action :=
  .agent <| match n with
    | 0 => .spend (room i) 1 0 (other i) (10 ^ 18)
    | 1 => .trade (room i) (Swaps.roundOf (UInt64.ofNat turn)) (UInt64.ofNat (i % 2)) (10 ^ 18) (10 ^ 17)
    | 2 => .pauseAgent (room i) true
    | 3 => .payShare (room i) (user i) 0 (10 ^ 18)
    | _ => .returnShares (annex i) 0 (900 * 10 ^ 18)

/-- A payment to all members, voted in a room that has none open. -/
def allMembers : Governance.Effect := .shares 0 (10 ^ 18) 1000 300

/-- The jury's round of every case: one vote is missing. -/
def juryRound (votes : UInt64) : Deals.JuryRound :=
  ⟨UInt64.ofNat (epoch - 2 * periodTurns), votes, votes, none⟩

/-- A ruling of the first jury against `loser`, one turn ago. -/
def ruling (loser : Deals.Side) : Deals.JuryRound :=
  { juryRound 1 with
    forPayer := if loser = .payer then 1 else 2, forPayee := if loser = .payer then 2 else 1
    decided := some (UInt64.ofNat (turn - 1), loser.other) }

/-- A deal whose sides have made their offers. -/
def contested (t : Deals.DealTerms) : Deals.Deal :=
  { terms := t, opened := UInt64.ofNat (epoch - 2 * periodTurns), places := 1, accepted := true, byPayer := some (2 * 10 ^ 18), byPayee := some (8 * 10 ^ 18)
    offered := UInt64.ofNat (epoch - 2 * periodTurns), first := none, appeal := none }

/-- The deals of the `i`-th pair, each before the action that is its number's:
    0 is to be accepted, 1 to be answered, 2 voted on, 3 appealed, 4 closed. -/
def deals (i : Nat) : List (Deals.DealId × Deals.Deal) :=
  let theirs := terms i (other i) (other i) (user i)
  let appealed (votes : UInt64) : Deals.Deal :=
    { contested { theirs with payee := poster } with
      first := some (ruling .payer), appeal := some (juryRound votes, other i) }
  let voted := (juryRound 7).vote true (UInt64.ofNat turn) .payer
  [ ((other i, 0), { contested theirs with accepted := false, byPayer := none, byPayee := none })
  , ((other i, 1), { contested theirs with byPayee := none })
  , ((other i, 2), appealed 7)
  , ((user i, 3), { contested (terms i (user i) (user i) (other i)) with first := some (ruling .payer) })
  , ((other i, 4), { appealed 7 with appeal := some (voted, other i) }) ]

/-- What the `i`-th signer does with the deal of that number. -/
def dealAction (n i : Nat) : Action := Id.run do
  let some (id, d) := (deals i)[n]? | return .revokeLocalPolicy
  let t := d.terms
  return .deal <| match n with
    | 0 => .accept id
    | 1 => .offer id (8 * 10 ^ 18) t.text t.resource t.deposit
    | 2 => .ballot id t.pool true 0 0 (UInt64.ofNat draw.1) draw.2 .payer t.resource (d.jurorPay true)
    | 3 => .appeal id t.resource d.bond
    | _ =>
      let (toPayer, toPayee, rest) := d.split (d.rule .payer)
      .close id t.resource t.payee d.appellant toPayer toPayee rest

/-- An open proposal: enough members approved it. -/
def proposal (afterEpoch : Nat) (effect : Governance.Effect) : Governance.Proposal :=
  { effect, rule, opened := UInt64.ofNat (epoch + afterEpoch), electorate := 1000, approve := 9, reject := 1, abstain := 1
    outcome := .pending }

/-- What the segments start from. -/
def before : ExtendedState := Id.run do
  let mut es : ExtendedState :=
    { base := genesisState, nonces := .empty, registry := ∅, localPolicies := ∅, budgets := ∅
      bridge := { nextDeposit := 0, pending := ∅, nextWdId := 1000 }
      governance := .empty, swaps := .empty, deals := .empty }
  let mut base := es.base
  for r in ([0, 1] : List ResourceId) do
    for i in List.range segmentSlots do
      for a in [user i, other i, Governance.treasuryOf (room i), Governance.treasuryOf (annex i),
          Governance.treasuryOf (UInt64.ofNat (60 + i)),
          Governance.setAsideOf (room i), Governance.setAsideOf (annex i)] do
        base := setBalance base r a rich
    base := setBalance base r ammReserveActor rich
    base := setBalance base r gasPoolActor rich
    base := setBalance base r courtActor rich
  for i in List.range segmentSlots do
    for a in [user i, other i] do
      es := { es with
        registry := es.registry.insert a (ourKey a)
        nonces := ⟨es.nonces.next.insert a 1000⟩
        budgets := es.budgets.insert a (2 ^ 40)
        localPolicies := es.localPolicies.insert a (policy i) }
    let number := UInt64.ofNat i
    let pool := number
    es := { es with
      governance :=
        { es.governance with
          rooms := es.governance.rooms.insertMany ([room i, UInt64.ofNat (60 + i)].map fun k => (k,
            { registrar := user i, steward := user i, charterHash := digest i
              exitAddress := address i, members := 1000, charterRule := rule, payoutRule := rule }))
          roles := es.governance.roles.insert (room i, user i) 1
          proposals := es.governance.proposals.insertMany
            [ ((room i, 1), proposal 8 charter), ((room i, 2), proposal 3 (payout i)),
              ((room i, 3), proposal 3 charter), ((room i, 4), proposal 3 (roomDeal i)),
              ((room i, 5), proposal 3 (.agent (other i) trades)),
              ((room i, 6), proposal 3 (.allowance 1 (allowance i))),
              ((UInt64.ofNat (60 + i), 5), proposal 3 allMembers) ] }
      swaps :=
        { es.swaps with
          rounds := es.swaps.rounds.insert number ⟨round, 100⟩
          orders := es.swaps.orders.insert ((number, 0), other i) ⟨10 ^ 18⟩ }
      deals :=
        { pools := es.deals.pools.insert pool ⟨user i, 1, 0, rich⟩
          places := es.deals.places.insert (pool, 0) ⟨user i, 1, none, none⟩
          counts := es.deals.counts.insert (user i) 9
          deals := es.deals.deals.insertMany (deals i)
          ballots := es.deals.ballots }
      laws := es.laws.insertMany (laws i) }
  return { es with
    base
    budgets := es.budgets.insert poster (2 ^ 40)
    swaps := { es.swaps with pool := some ⟨roundNumber 3, round, 10 ^ 25, 10 ^ 25⟩ } }

/-! ## The segments -/

/-- What a slot, or a few, are to hold. -/
inductive Row where
  /-- This action of the `i`-th signer, signed. -/
  | signed (action : Nat → Action)
  /-- This action of the `i`-th signer, from the queue. -/
  | queued (action : Nat → Action)
  /-- Deposit `i`, which adds so much to the pool and to the swap pool.
      Deposits come first in a segment. -/
  | deposit (pool seed : Amount)
  /-- These bytes, whatever they are. -/
  | bytes (slots : List Stream)

/-- Deposit `i` of a segment. -/
def depositAt (i : Nat) (pool seed : Amount) : L1Deposit := ⟨other i, 0, 10 ^ 18, pool, seed⟩

/-- The deposits that L1 recorded for a segment. -/
def recordOf (rows : List Row) : List L1Deposit :=
  rows.zipIdx.filterMap fun
    | (.deposit pool seed, i) => some (depositAt i pool seed)
    | _ => none

/-- What the signers here agree to. -/
def limits : Limits := { maxCharge := 10 ^ 9, lastTurn := UInt64.ofNat (2 * epoch), relayOnly := false }

/-- The slots of a signed action. -/
def slotsOf (i : Nat) (action : Action) (sig : Signature := mark) : List Stream :=
  toSlots (PostedAction.encode { action, signer := user i, sig, limits })

/-- An order of the running round, on either side of it in turn. -/
def order (i : Nat) : Action :=
  .swap (.order (Swaps.roundOf (UInt64.ofNat turn)) (UInt64.ofNat (i % 2)) (10 ^ 18) (10 ^ 17))

/-- The payment of an order of round `i`. -/
def settle (i : Nat) : Action :=
  .swap (.settle (UInt64.ofNat i) 0 (other i) (round.out 0 (10 ^ 18)))

/-- A transfer. -/
def transfer (i : Nat) : Action := .transfer 0 (user i) (other i) (10 ^ 18)

/-- A purchase of budget for an account that agreed to it. -/
def topUp (i : Nat) : Action := .topUpActionBudget (other i) 5

/-- Every segment and its name: one for each kind,
    then mixed ones, then the shapes that hold no action. -/
def segments : List (String × List Row) :=
  let all (row : Row) := List.replicate segmentSlots row
  let signed (action : Nat → Action) := all (.signed action)
  let sliced (slots : List Stream) := all (.bytes (slots.take 1))
  let longest := slotsOf 0 (.declareLocalPolicy (policy 1))
  [ ("transfer", signed transfer),
    ("replaceKey", signed fun i => .replaceKey (user i) (ourKey 5)),
    ("deposit", all (.deposit 0 0)),
    ("withdraw", signed fun i => .withdraw 0 (user i) (10 ^ 18) (address i) (10 ^ 15)),
    ("declareLocalPolicy", signed fun i => .declareLocalPolicy (policy (i + 1))),
    ("revokeLocalPolicy", signed fun _ => .revokeLocalPolicy),
    ("depositWithFee", all (.deposit (10 ^ 18) (10 ^ 17))),
    ("topUpActionBudget", signed topUp),
    ("openRoom", signed fun i => .room (.openRoom (UInt64.ofNat (90 + i)) (user i) (other i)
      (digest i) (address i) rule rule)),
    ("setRole", signed fun i => .room (.setRole (room i) (other i) true)),
    ("propose a payout", signed fun i => .room (.propose (room i) 7 (payout i))),
    ("propose a charter", signed fun i => .room (.propose (room i) 7 charter)),
    ("castVote", signed fun i => .room (.castVote (room i) 1 .approve)),
    ("cancelProposal", signed fun i => .room (.cancelProposal (room i) 1)),
    ("propose a deal", signed fun i => .room (.propose (room i) 7 (roomDeal i))),
    ("enact a deal", signed fun i => .room (.enact (room i) 4 (roomDeal i))),
    ("enact a payout", signed fun i => .room (.enact (room i) 2 (payout i))),
    ("enact a charter", signed fun i => .room (.enact (room i) 3 charter)),
    ("sellBudget", signed fun _ => .sellBudget 7),
    ("order", signed order),
    ("settle", signed settle),
    ("openPool", signed fun i => .deal (.openPool (UInt64.ofNat (90 + i)) 1 rich)),
    ("setPlace", signed fun i => .deal (.setPlace (UInt64.ofNat i) 1 (other i))),
    ("openDeal", signed fun i => .deal (.openDeal 9 (terms i (user i) (user i) (other i)))),
    ("accept", signed (dealAction 0)),
    ("offer", signed (dealAction 1)),
    ("ballot", signed (dealAction 2)),
    ("appeal", signed (dealAction 3)),
    ("close", signed (dealAction 4)),
    ("enact an agent", signed fun i => .room (.enact (room i) 5 (.agent (other i) trades))),
    ("enact a budget", signed fun i => .room (.enact (room i) 6 (.allowance 1 (allowance i)))),
    ("enact a payment to all", signed fun i => .room (.enact (UInt64.ofNat (60 + i)) 5 allMembers)),
    ("spend", signed (agentAction 0)),
    ("trade", signed (agentAction 1)),
    ("pauseAgent", signed (agentAction 2)),
    ("payShare", signed (agentAction 3)),
    ("returnShares", signed (agentAction 4)),
    ("queued ballots", all (.queued (dealAction 2))),
    ("queued orders", all (.queued order)),
    ("queued policies", all (.queued fun i => .declareLocalPolicy (policy (i + 1)))),
    ("swaps, budget and a transfer",
      [.signed order, .signed settle, .signed topUp, .signed transfer]),
    ("a deposit, the queue and swaps",
      [.deposit (10 ^ 18) (10 ^ 17), .queued order, .signed order, .signed settle]),
    ("empty slots", all (.bytes [List.replicate 124 0])),
    ("a longest action with a spoiled end",
      [.bytes (longest.modify (longest.length - 1) (·.set 123 1))]),
    ("a longest action after others", [.signed order, .signed order, .signed order,
      .signed fun i => .declareLocalPolicy (policy (i + 1))]),
    ("actions cut short", sliced longest),
    ("signatures that do not count",
      all (.bytes (slotsOf 0 (order 0) ⟨Array.replicate 65 0x11⟩))) ]

/-- The batches that hold a segment's rows, from its first slot on.  Entries
    of the queue and deposits have one each; what is posted is one batch and
    goes on after the segment. -/
def batches (first : Nat) (rows : List Row) : List Batch := Id.run do
  let mut slot := first
  let mut before : List Batch := []
  let mut slots : List Stream := []
  for (row, i) in rows.zipIdx do
    let entry (e : ListEntry) (account : ActorId) (action : Action) : Batch :=
      ⟨slot, slot + 1, .listed e account (encodeShortAction action)⟩
    match row with
    | .signed action => slots := slots ++ slotsOf i (action i)
    | .bytes held => slots := slots ++ held
    | .queued action =>
      before := before ++ [entry (.queued (user i) (action i)) (user i) (action i)]
      slot := slot + 1
    | .deposit pool seed =>
      before := before ++ [entry (.deposit i) bridgeActor ((depositAt i pool seed).action i)]
      slot := slot + 1
  if slots.isEmpty then return before
  -- As many slots as an action that begins in the last one may take.
  let held := max slots.length (first + segmentSlots + 9 - slot)
  slots := slots ++ List.replicate (held - slots.length) (List.replicate 124 0)
  let fees : PostingFees := { poster, gas := 80000, baseFee := 10 ^ 9, blobBaseFee := 10 ^ 9 }
  return before ++ [⟨slot, slot + held, .posted 1024 fees slots⟩]

/-- A segment as the consumer's `SegmentCase`, in a state where each cell it
    opens has a neighbour at every one of the first `levels` levels. -/
def segmentLine (name : String) (rows : List Row) (levels : Nat) (steps : Nat := segmentSlots) :
    String := Id.run do
  let number := 3
  let batches := batches (segmentSlots * number) rows
  let seg := (List.range' (segmentSlots * number) segmentSlots).map fun slot =>
    (turn * Governance.slotsPerTurn + slot, (entryAt batches slot).drawn ([draw].lookup ·) turn)
  let reached := (seg.foldl (init := (before, [])) fun (es, acc) (idx, e) =>
    (e.run config (recordOf rows) es idx, acc ++ [((idx, e), es)]))
  let asked := (reached.2.take steps).filterMap fun ((idx, e), es) =>
    (e.action? (recordOf rows) es).map fun st => (idx, es, multiFrontierOf hashBytes st es.bridge.nextWdId)
  let opened := (asked.flatMap (·.2.2)).eraseDups.map (smtCellKey hashBytes)
  let ground := opened.flatMap (neighbours levels)
  let entries (es : ExtendedState) := stateCellEntries hashBytes es ++ ground
  let root (es : ExtendedState) := smtRoot hashBytes smtDepth (entries es)
  let bundles := asked.map fun (_, es, tags) =>
    ({ cells := tags.map fun t => (t, getCellValue es t)
       proof := proveCells hashBytes (entries es) (openedOf hashBytes es tags) } : MultiBundle)
  let marks := reached.2.map fun ((idx, _), es) => (asked.countP (·.1 < idx), root es)
  let after := match reached.2[steps]? with
    | some (_, es) => es
    | none => reached.1
  let case := caseAbi policies turn [draw] number (l1Root (root before)) (l1Root (root after)) batches
    bundles marks
  return s!"{name}|{hexFromBytes (uint256BE 32 ++ case.encode)}"

/-- The dearest slot alone, in a state where nothing more can be ground. -/
def deepestLine : String :=
  segmentLine "one order at the deepest path" [.signed order] smtDepth 1

/-- Write the segments to `path`, one per line after its name, and last the
    dearest slot alone. -/
def write (path : System.FilePath) : IO UInt32 := do
  unless isKeccak256Linked do
    IO.eprintln "dear-segments: this build hashes with the fallback, not keccak256"
    return 1
  IO.FS.withFile path .write fun h => do
    for (name, rows) in segments do h.putStrLn (segmentLine name rows 64)
    h.putStrLn deepestLine
  return 0

/-! ## Tests -/

/-- The kinds of the actions in a segment's rows. -/
def kindsOf (rows : List Row) : List Nat :=
  rows.zipIdx.filterMap fun (row, i) => match row with
    | .signed action | .queued action => some (action i).tag
    | .deposit pool seed => some ((depositAt i pool seed).action i).tag
    | .bytes _ => none

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "there is a segment for every kind"
    , body := do
        let held := segments.flatMap fun (_, rows) => (kindsOf rows)
        for g in genSegments 41 120 do
          for (_, e) in g.seg do
            if let some st := e.action? g.record g.es then
              assertThat (held.contains st.action.tag) s!"kind {st.action.tag}"
    }
  , { name := "and the laws take every action in them"
    , body := do
        let mut taken := 0
        for (name, rows) in segments do
          for (row, i) in rows.zipIdx do
            let .signed action := row | continue
            let law := (action i).toTransition (user i)
            assertThat (@decide _ (law.decPre before.base) &&
              before.records.accepts (UInt64.ofNat turn) (action i) (user i) before.base) s!"{name} {i}"
            taken := taken + 1
        assertEq 150 taken "signed actions"
    }
  , { name := "dear_segments.json has the dearest segment and the dearest slot"
    , body := do
        let hex (line : String) : Json := .str (line.splitOn "|")[1]!
        writeHashDependentFixture "dear_segments.json" <|
          (Json.obj [ ("dearest", hex (segmentLine "order" (List.replicate segmentSlots (.signed order)) 64)),
            ("deepestOrder", hex deepestLine) ]).encode ++ "\n"
    }
  ]

end LegalKernel.Test.Gen.DearSegments
