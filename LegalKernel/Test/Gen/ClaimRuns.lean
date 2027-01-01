-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.FaultProof.ClaimWatch
import LegalKernel.Test.Framework
import LegalKernel.Test.Gen.Rng
import LegalKernel.Test.Gen.StepCorpus

/-!
LegalKernel.Test.Gen.ClaimRuns: random runs of the claim chain (Genesis
Plan §12.4; remediation plan RF.1, RF.3).

The ledger is one over numbers: a segment of a turn with a batch adds one,
any other does nothing.  Bond 0 is honest.  Everybody else sends whatever
is most likely to get something past L1: false roots, false starts, rivals,
refutations of true claims, transactions in the wrong block.  In a run that
is watched, somebody refutes a false claim of the period at the marker
before it can settle.

`Tests claim-runs` writes the runs for the contract's tests (DG.3): each
transaction, whether the machine takes it, and all that can be seen of the
chain after it.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Test.Gen.ClaimRuns

open LegalKernel.Test.Bridge.CrossCheck (hexFromBytes)
open LegalKernel.FaultProof.StepVMCoherence (uint256BE)
open LegalKernel.FaultProof
open LegalKernel.FaultProof.ClaimChain
open LegalKernel.Test

/-- A chain whose roots are numbers. -/
abbrev Chain := ClaimChain Nat

/-- A segment of a turn with a batch adds one. -/
def ledger (c : Chain) : Ledger Nat :=
  ⟨fun s r => if c.slots (s.period * periodTurns + s.turn) = 0 then r else r + 1⟩

/-- It refutes what the ledger does not do, but says nothing of a segment
    with no root before it.  A turn takes nothing after it
    closes and only a closed one is claimed, so the last chain of a run
    judges as every chain before it. -/
def refuter (L : Ledger Nat) : Refuter Nat :=
  ⟨fun s start post => post.all fun r => start.any fun r' => r != L.after s r'⟩

/-- What a blob holds where nobody wrote a root: a number too, but no state's. -/
def blank : Nat := 2 ^ 248

/-- What a true claim of a period has in its blobs when it starts at
    `start`, up to its last root. -/
def elementsFrom (L : Ledger Nat) (c : Chain) (period start : Nat) : List Nat := Id.run do
  let mut root := start
  let mut out : Array Nat := #[]
  for s in c.segmentsOf period do
    root := L.after s root
    if out.size ≤ s.place then out := out ++ Array.replicate (s.place + 1 - out.size) blank
    out := out.set! s.place root
  return out.toList

/-- Whole blobs that begin with these elements, one at least. -/
def inBlobs (elements : List Nat) : List (Option Nat) :=
  let blobs := max 1 ((elements.length + 4095) / 4096)
  (elements ++ List.replicate (4096 * blobs - elements.length) blank).map some

/-- The true root before a period. -/
def trueRoot (L : Ledger Nat) (c : Chain) (period : Nat) : Nat := L.rootAt c period

/-- A segment L1 can be shown to refute the claim at. -/
def falseAt (L : Ledger Nat) (c : Chain) (k : Claim Nat) : Option SegmentId :=
  (c.segmentsOf k.period).find? fun s =>
    (refuter L).refuted s (c.before k s) (k.element s.place)

/-- A segment two claims have different roots after. -/
def differAt (c : Chain) (k k' : Claim Nat) : Option SegmentId :=
  (c.segmentsOf k.period).find? fun s => k.element s.place ≠ k'.element s.place

/-- The segments of a period in which the ledger may have moved. -/
def busy (c : Chain) (period : Nat) : List SegmentId :=
  (c.segmentsOf period).filter fun s => c.slots (period * periodTurns + s.turn) ≠ 0

/-- A segment of a period, half the time a busy one, or one just past it. -/
def genSegment (c : Chain) (period : Nat) : Gen SegmentId := do
  let turn ← range 0 periodTurns
  let any : SegmentId := ⟨period, turn, ← range 0 (c.segments period turn)⟩
  if ← chance 1 2 then pick any (busy c period) else pure any

/-- A claim of the chain, if it has one that `p` holds of. -/
def pickClaim (c : Chain) (p : Claim Nat → Bool := fun _ => true) : Gen (Option (Claim Nat)) := do
  let ks := c.claims.filter p
  if ks.isEmpty then pure none else pure (ks[← below ks.length]?)

/-- A claim of a period: true under bond 0, and under another as often
    false. -/
def genClaim (L : Ledger Nat) (c : Chain) (bond period : Nat) : Gen (Transaction Nat) := do
  let start := trueRoot L c period
  let full := elementsFrom L c period start
  -- What is missing of a claim that waits for blobs.
  if let some k := c.claimOf bond period then
    if k.since.isNone then
      return .claim bond period k.start (inBlobs (full.drop k.elements.length)) true
  if bond = 0 || (← chance 1 3) then
    -- One blob, and another transaction for the rest.
    if ← chance 1 4 then
      return .claim bond period start (inBlobs (full.take 4096)) false
    return .claim bond period start (inBlobs full) true
  let shiftedStart := .claim bond period (start + 1) (inBlobs (elementsFrom L c period (start + 1))) true
  let place := do
    let any ← below full.length
    if ← chance 1 2 then pick any ((busy c period).map (·.place)) else pure any
  weighted (pure shiftedStart)
    [ (4, do pure (.claim bond period start (inBlobs (full.set (← place) 1000)) true)),
      -- From some place on, as if one more thing had happened.
      (4, do
        let from_ ← place
        let shifted := full.mapIdx fun i e => if i < from_ then e else e + 1
        pure (.claim bond period start (inBlobs shifted) true)),
      (2, do pure (.claim bond period start (inBlobs (full.take (← below full.length))) true)),
      (1, pure shiftedStart) ]

/-- A batch, mostly in a turn that takes it. -/
def genRecord (c : Chain) : Gen (Transaction Nat) := do
  let turn := c.now.block / turnBlocks + (← pick 1 [0, 1, 1, 1, 2]) - 1
  let slots ← weighted (range 1 20) [(400, range 1 20), (20, pure 0), (1, pure turnSlots)]
  pure (.record turn slots (← chance 1 2))

/-- What somebody asks of the chain of a ledger; `other` stands in for what
    would not make sense.  Nobody finds the false root of a claim in a run that
    is not `watched`, except by luck. -/
def genTransaction (L : Ledger Nat) (watched : Bool) (c : Chain)
    (other : Gen (Transaction Nat)) : Gen (Transaction Nat) := do
  let anyBond ← range 0 c.nextBond
  let aBond ← if ← chance 1 8 then pure anyBond else pick anyBond c.bonds
  let anyPeriod ← range (c.marker - 1) (c.marker + 2)
  let open_ := (List.range' c.marker 3).filter fun p => c.claimable c.now.block aBond p
  let period ← if ← chance 1 8 then pure anyPeriod else pick anyPeriod open_
  let ofClaim (p : Claim Nat → Bool) (f : Claim Nat → Gen (Transaction Nat)) := do
    match ← pickClaim c p with
    | some k => f k
    | none => other
  weighted (pure .bond)
    [ (10, other),
      (1, pure (.postAgain period)),
      (1, pure .bond),
      (if open_.isEmpty then 2 else 14, do genClaim L c (← if ← chance 1 3 then pure 0 else pure aBond) period),
      (2, ofClaim (fun _ => true) fun k => pure (.join (max 1 aBond) k.period k.start k.bond)),
      (4, ofClaim (fun _ => true) fun k => do
        let s ← genSegment c k.period
        let found := if watched ∧ (← chance 3 4) then falseAt L c k else none
        pure (.refute k.bond (found.getD s))),
      (8, ofClaim (fun k => k.period ≥ c.marker) fun k =>
        ofClaim (fun k' => k'.period = k.period ∧ k'.bond ≠ k.bond) fun k' =>
        match differAt c k k' with
        | some s => pure (.showRival k.bond k'.bond s)
        | none => do pure (.showRival k.bond k'.bond (← genSegment c k.period))),
      (2, do
        let wrong := (← pickClaim c fun k => (c.rootBefore k.period).any (· ≠ k.start))
        match wrong <|> (← pickClaim c) with
        | some k => pure (.burnStart k.bond k.period)
        | none => other),
      (3, ofClaim (fun k => k.period < c.marker) fun k => do
        let settled := c.settled[k.period]?
        let differs := (c.segmentsOf k.period).find? fun s =>
          some (k.element s.place) ≠ settled.map (·.elements[s.place]?.join)
        pure (.burnSettled k.bond (differs.getD (← genSegment c k.period)))),
      (8, do
        match ← pickClaim c c.canSettle with
        | some k => pure (.settle (some k.bond))
        | none => if ← chance 1 2 then pure (.settle none) else
            pure (.settle (some aBond))),
      (1, pure (.release aBond)),
      (if exitOpens c.marker ≤ c.now.block then 6 else 1, pure .giveNotice),
      (if c.notice.isSome then 6 else 1, pure .close) ]

/-- The moment of the next transaction: this one, a little later, or when
    something becomes possible.  Of a window's two ends either may come
    first. -/
def genMoment (c : Chain) : Gen Moment := do
  let soon ← range 0 40
  let slip ← range 0 2
  let slipTime ← weighted (pure 0) [(1, pure 0), (4, pure 1), (1, pure 2), (2, pure 100000)]
  let blocks := [periodCloses c.marker, periodCloses (c.marker + 1)] ++
    c.claims.map (·.oldest + dataBlocks) ++ [c.dataEnds c.marker]
  let after (blocks : Nat) (m : Moment) : Moment := m + blocks
  let windows := c.claims.filterMap (·.since.map (after standBlocks)) ++
    c.claims.filterMap (·.since.map (after rivalBlocks)) ++
    (c.settled.getLast?.map (after releaseBlocks ·.moment)).toList ++
    (c.notice.map (after noticeBlocks ·.2)).toList ++ (c.closed.map (after releaseBlocks)).toList
  let inBlock (block : Nat) : Moment := ⟨block, c.now.time + 12 * (block - c.now.block)⟩
  let later := (blocks.map (· + slip - 1)).filter (c.now.block ≤ ·) |>.map inBlock
  let over := (windows.map fun m => (⟨m.block + slip - 1, m.time + slipTime - 1⟩ : Moment)).filter
    fun m => c.now.block ≤ m.block ∨ c.now.time ≤ m.time
  let soon := inBlock (c.now.block + soon)
  let next ← weighted (pure soon)
    [ (40, pure soon), (4, pick soon later), (6, pick soon over),
      (1, pure (inBlock (exitOpens c.marker + slip - 1))) ]
  pure ⟨max c.now.block next.block, max c.now.time next.time⟩

/-- A run: its transactions with their moments, and the chain at the end. -/
structure GenRun where
  /-- Does somebody watch? -/
  watched : Bool
  /-- The transactions. -/
  ts : List (Moment × Transaction Nat)
  /-- The chain they lead to. -/
  final : Chain

/-- One more transaction. -/
def extend (c : Chain) (ts : Array (Moment × Transaction Nat)) (t : Moment × Transaction Nat) :
    Chain × Array (Moment × Transaction Nat) :=
  ((c.step (refuter (ledger c)) t.1 t.2).getD c, ts.push t)

/-- A run of about `n` transactions.  One in eight first settles empty
    periods until the rings have gone round. -/
def genRun (n : Nat) : Gen GenRun := do
  let watched ← chance 2 3
  let sent (block : Nat) : Moment := ⟨block, 12 * block⟩
  let mut st := extend (init 0) #[] (sent 0, .bond)
  st := extend st.1 st.2 (sent 0, .bond)
  if ← chance 1 8 then
    st := extend st.1 st.2 (sent 1, .record 0 9 false)
    let block := periodCloses 0
    let elements := elementsFrom (ledger st.1) st.1 0 0
    st := extend st.1 st.2 (sent block, .claim 0 0 0 (inBlobs elements) true)
    let start ← range 0 1
    let first ← pick 1 [1, 2, blank]
    st := extend st.1 st.2 (sent block, .claim 1 0 start (inBlobs (elements.set 0 first)) true)
    st := extend st.1 st.2 (sent block + standBlocks, .settle (some 0))
    for p in List.range' 1 (ringPeriods - 1 + (← range 0 1)) do
      st := extend st.1 st.2 (sent (max st.1.now.block (periodCloses p)), .settle none)
    st := extend st.1 st.2 (st.1.now, .burnStart 1 0)
    st := extend st.1 st.2 (st.1.now, .burnSettled 1 ⟨0, 0, 0⟩)
    st := extend st.1 st.2 (st.1.now, .release 1)
  for _ in [0:n] do
    let c := st.1
    let now ← genMoment c
    if watched then
      for k in c.claims do
        if k.period = c.marker ∧ k.since.any (· + standBlocks ≤ now) then
          if let some s := falseAt (ledger c) c k then
            st := extend st.1 st.2 (c.now, .refute k.bond s)
    -- Now and then somebody is behind the chain.
    let now : Moment := ← weighted (pure now)
      [(78, pure now), (1, pure ⟨now.block - 1, now.time⟩), (1, pure ⟨now.block, now.time - 1⟩)]
    let c := { st.1 with now := ⟨max c.now.block now.block, max c.now.time now.time⟩ }
    st := extend st.1 st.2 (now, ← genTransaction (ledger c) watched c (genRecord c))
  pure ⟨watched, st.2.toList, st.1⟩

/-- The first `n` runs of the stream `seed` names. -/
def genRuns (seed n : Nat) : List GenRun := (replicateGen n (genRun 60)).run' seed

/-! ## For the contract -/

/-- A list of numbers. -/
def nats (xs : List Nat) : Abi := .array (xs.map .nat)

/-- What may be missing: 0 if it is, and one more than its number if not. -/
def optional (n : Option Nat) : Nat := (n.map (· + 1)).getD 0

/-- The elements of blobs, but for the blank ones at the end of the last. -/
def blobAbi (elements : List (Option Nat)) : Abi :=
  let elements := elements.filterMap id
  let used := (elements.reverse.dropWhile (· = blank)).length
  nats ((elements.take (max used (elements.length - 4095))).map fun e =>
    optional (if e = blank then none else some e))

/-- What may be missing of a moment: twice 0 if it is. -/
def momentAbi (m : Option Moment) : Abi :=
  .struct [.nat (optional (m.map (·.block))), .nat ((m.map (·.time)).getD 0)]

/-- A transaction: its kind, its numbers and its elements. -/
def transactionAbi : Transaction Nat → List Abi
  | .record turn slots blob => [.nat 0, nats [turn, slots, blob.toNat], nats []]
  | .postAgain period => [.nat 1, nats [period], nats []]
  | .bond => [.nat 2, nats [], nats []]
  | .claim bond period start elements last =>
    [.nat 3, nats [bond, period, start, last.toNat], blobAbi elements]
  | .join bond period start other => [.nat 4, nats [bond, period, start, other], nats []]
  | .refute bond s => [.nat 5, nats [bond, s.period, s.turn, s.segment], nats []]
  | .showRival bond rival s => [.nat 6, nats [bond, rival, s.period, s.turn, s.segment], nats []]
  | .burnStart bond period => [.nat 7, nats [bond, period], nats []]
  | .burnSettled bond s => [.nat 8, nats [bond, s.period, s.turn, s.segment], nats []]
  | .settle bond => [.nat 9, nats bond.toList, nats []]
  | .release bond => [.nat 10, nats [bond], nats []]
  | .giveNotice => [.nat 11, nats [], nats []]
  | .close => [.nat 12, nats [], nats []]

/-- What can be seen of a chain: the marker, the last settled period, the
    bonds, the claims with the number of their elements, the last
    notice, whether it is closed, and the slots and the last re-posting around the marker. -/
def chainAbi (c : Chain) : Abi :=
  let last := c.settled.getLast?
  .struct
    [ .nat c.marker, .nat ((last.map (·.root)).getD c.genesis), .nat ((last.map (·.moment.block)).getD 0),
      .nat c.nextBond, nats c.bonds,
      .array (c.claims.map fun k => .struct
        [ .nat k.bond, .nat k.period, .nat k.start, .nat k.elements.length, .nat k.oldest,
          momentAbi k.since, nats k.rivals ]),
      .nat (optional (c.notice.map (·.1))), momentAbi (c.notice.map (·.2)), momentAbi c.closed,
      .nat (c.slots (c.now.block / turnBlocks)), .nat (c.reposted c.marker) ]

/-- A transaction as the consumer's `ClaimStep`: its moment, itself, whether it
    is taken, the chain after it, and what else the consumer needs for it. -/
def moveAbi (now : Moment) (t : Transaction Nat) (taken : Bool) (c : Chain)
    (more : ByteArray := .empty) : Abi :=
  .struct ([.nat now.block, .nat now.time] ++ transactionAbi t ++ [.nat taken.toNat, chainAbi c, .bytes more])

/-- A run as the consumer's `Run`, in hex: what it is deployed with, and its
    transactions. -/
def runAbi (deployed : ByteArray) (moves : List Abi) : String :=
  hexFromBytes (uint256BE 32 ++ (Abi.struct [.bytes deployed, .array moves]).encode)

/-- A run of this module, whose contracts need nothing. -/
def runLine (r : GenRun) : String := Id.run do
  let mut c := init 0
  let mut steps : Array Abi := #[]
  for (now, t) in r.ts do
    let next := c.step (refuter (ledger r.final)) now t
    c := next.getD c
    steps := steps.push (moveAbi now t next.isSome c)
  return runAbi .empty steps.toList

/-- Write the first `n` runs of the stream `seed` names to `path`, one per
    line. -/
def write (seed n : Nat) (path : System.FilePath) : IO UInt32 := do
  IO.FS.withFile path .write fun h => do
    let mut rng := Rng.ofSeed seed
    for _ in [0:n] do
      let (r, rng') := (genRun 60).run rng
      rng := rng'
      h.putStrLn (runLine r)
  return 0

/-! ## Tests -/

/-- The names of the transactions, in the order of their kinds. -/
def kinds : List String :=
  ["record", "postAgain", "bond", "claim", "join", "refute", "showRival", "burnStart",
   "burnSettled", "settle", "release", "giveNotice", "close"]

/-- A transaction's place in it. -/
def kindOf : Transaction Nat → Nat
  | .record .. => 0 | .postAgain _ => 1 | .bond => 2 | .claim .. => 3 | .join .. => 4
  | .refute .. => 5 | .showRival .. => 6 | .burnStart .. => 7 | .burnSettled .. => 8
  | .settle _ => 9 | .release _ => 10 | .giveNotice => 11 | .close => 12

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "every transaction is taken and refused somewhere"
    , body := do
        let mut taken := Array.replicate kinds.length 0
        let mut refused := Array.replicate kinds.length 0
        for r in genRuns 31 150 do
          let mut c := init 0
          for (now, t) in r.ts do
            match c.step (refuter (ledger r.final)) now t with
            | some c' => c := c'; taken := taken.modify (kindOf t) (· + 1)
            | none => refused := refused.modify (kindOf t) (· + 1)
        for (kind, i) in kinds.zipIdx do
          assertThat (taken[i]! ≥ 3) s!"{kind} is taken {taken[i]!} times"
          assertThat (refused[i]! ≥ 3) s!"{kind} is refused {refused[i]!} times"
    }
  , { name := "whoever is watched settles nothing false, and an honest bond survives"
    , body := do
        let mut settled := 0
        let mut cheated := 0
        for r in genRuns 32 150 do
          let c := (init 0).run (refuter (ledger r.final)) r.ts
          assertThat (c.marker = r.final.marker ∧ c.bonds = r.final.bonds) "the last chain judges alike"
          let wrong := c.settled.zipIdx.any fun (x, p) => x.root ≠ trueRoot (ledger r.final) r.final (p + 1) ||
            (x.elements ≠ [] && (c.segmentsOf p).any fun s => x.elements[s.place]?.join ≠
              (elementsFrom (ledger r.final) r.final p (trueRoot (ledger r.final) r.final p))[s.place]?)
          if r.watched then
            assertThat (!wrong) "a false root settled"
            assertThat (0 ∈ c.bonds ∨ r.ts.any (·.2 = .release 0)) "an honest bond burned"
            settled := settled + (c.settled.filter (·.elements ≠ [])).length
          else if wrong then cheated := cheated + 1
        assertThat (settled ≥ 50) s!"{settled} claims settled"
        assertThat (cheated ≥ 5) s!"{cheated} runs without a watcher settled a false root"
    }
  , { name := "a run's first word is where its steps start"
    , body := do
        for r in genRuns 33 5 do
          let line := runLine r
          assertThat (line.length % 64 = 2) "whole words"
          assertEq (actual := (line.take (2 + 64 * 5)).toString) "the head and the number of steps"
            (expected := hexFromBytes <|
              [32, 64, 96, 0, r.ts.length].foldl (fun bytes n => bytes ++ uint256BE n) .empty)
    }
  ]

end LegalKernel.Test.Gen.ClaimRuns
