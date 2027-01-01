-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.Refutation
import LegalKernel.Runtime.Disputed
import LegalKernel.Test.Gen.StepCorpus
import LegalKernel.Test.FaultProof.SlotVerifier

/-!
LegalKernel.Test.Gen.Segments — generated segments of a claim, and the
corpus that holds `KnomosisRefuter` to them (remediation plan DG.1b,
Genesis Plan §15D.9).

A segment is drawn as L1 sees it: batches that hold its slots, each
with its own place, some of them begun before the segment or going on
after it.  A posting is a row of slots, so an action can run past the
segment or past its batch.  The entries of the segment follow from the
batches.

One segment is one line: the ABI encoding of the consumer's `SegmentCase`
(`solidity/test/RefutedSegments.t.sol`), in hex.  Lean cannot sign, so a
signature that counts is written as a mark, and the consumer signs with the
secret keys 1 to 8, whose public keys are `ourKeys`.  `Tests segments`
writes the corpus.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Test.Gen.Segments

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Governance (segmentSlots)
open LegalKernel.FaultProof.StepVMCoherence
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Bridge.CrossCheck (hexFromBytes)
open LegalKernel.Test.FaultProof.SlotVerifier (table)
open LegalKernel.Test.MockCrypto

/-! ## The deployment -/

/-- The public keys of the secret keys 1 to 8, compressed. -/
def ourKeys : List PublicKey :=
  [ (0x02, 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798),
    (0x02, 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5),
    (0x02, 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9),
    (0x02, 0xe493dbf1c10d80f3581e4904930b1404cc6c13900ee0758474fa94abe8c4cd13),
    (0x02, 0x2f8bde4d1a07209355b4a7250a5c5128e88b84bddc619ab7cba8d569b240efe4),
    (0x03, 0xfff97bd5755eeea420453a14355235d382f6472f8568a18b2f057a1460297556),
    (0x02, 0x5cbdf0646e5db4eaa398f365f2ea7a0e3d419b7e0330e39ce92bddedcac4f9bc),
    (0x02, 0x2f01e5e15cca351daff3843fb70f3c2f0a1bdd05e5af888a67784ef3e10a2a01)
  ].map fun (parity, x) => ByteArray.mk #[parity] ++ uint256BE x

/-- An account's key, one of ours. -/
def ourKey (a : ActorId) : PublicKey := ourKeys.getD (a.toNat % 8) .empty

/-- What stands for a signature by the account's key. -/
def mark : Signature := mockSign .empty .empty

/-- The mark counts where the key is one of ours. -/
def verify (key : PublicKey) (_ : ByteArray) (sig : Signature) : Bool :=
  ourKeys.contains key && sig == mark

/-- The deployment's runtime. -/
def config : RuntimeConfig :=
  { verify, policy := table.toPolicy, deploymentId := genDeploymentId }

/-! ## What L1 recorded -/

/-- What a batch holds. -/
inductive Content where
  /-- Nothing: slots nobody used. -/
  | nothing
  /-- A blob's slots.  They are of a batch of `count`, at those fees. -/
  | posted (count : Nat) (fees : PostingFees) (slots : List Stream)
  /-- An action from the queue or a deposit: the entry, whom it acts for and
      its short form. -/
  | listed (entry : ListEntry) (account : ActorId) (short : Stream)

/-- A batch and its slots of the turn. -/
structure Batch where
  /-- The first. -/
  first : Nat
  /-- The one after the last. -/
  stop : Nat
  /-- What they hold. -/
  content : Content

/-- What slot `slot` of the turn does. -/
def entryAt (batches : List Batch) (slot : Nat) : ListEntry :=
  match batches.find? fun b => b.first ≤ slot ∧ slot < b.stop with
  | some ⟨first, _, .posted count fees slots⟩ =>
      .posted (fees.rates count) (slots.drop (slot - first))
  | some ⟨first, _, .listed e _ _⟩ => if slot = first then e else .posted {} []
  | _ => .posted {} []

/-- The slots of a segment and the state before them. -/
structure GenSegment where
  /-- The state before. -/
  es : ExtendedState
  /-- The deposits L1 recorded. -/
  record : List L1Deposit
  /-- The turn. -/
  turn : Nat
  /-- What L1 drew for the periods it still has. -/
  draws : List (Nat × UInt64)
  /-- The segment's number in it. -/
  segment : Nat
  /-- The batches that hold its slots, in order. -/
  batches : List Batch

namespace GenSegment

/-- The segment's entries, each with its place in the action list. -/
def seg (g : GenSegment) : List (Nat × ListEntry) :=
  (List.range' (segmentSlots * g.segment) segmentSlots).map fun slot =>
    (g.turn * Governance.slotsPerTurn + slot,
      (entryAt g.batches slot).drawn (g.draws.lookup ·) g.turn)

/-- The bundles an honest party shows. -/
def bundles (g : GenSegment) : List MultiBundle :=
  segmentBundles hashBytes config g.record g.es g.seg

/-- The root before, as L1 holds it. -/
def before (g : GenSegment) : ByteArray := l1Root (commitExtendedState g.es)

/-- The true root after. -/
def after (g : GenSegment) : ByteArray :=
  l1Root (commitExtendedState (runList config g.record g.es g.seg))

/-- What L1 says of a claimed root. -/
def verdict (g : GenSegment) (post : ByteArray) (bundles : List MultiBundle := g.bundles) :
    Verdict :=
  refuteSegment hashBytes verify table genDeploymentId g.record g.seg g.before post bundles

end GenSegment

/-! ## Drawing one -/

/-- A deposit, plain or with a part that buys budget. -/
def genDeposit : Gen L1Deposit := do
  let recipient ← genActor
  if ← chance 1 2 then
    pure ⟨recipient, ← genResource, ← range 1 40, 0, 0⟩
  else
    let pool := weiPerBudgetUnit * (← range 1 5)
    pure ⟨recipient, 0, ← range 1 40, pool, ← range 0 pool⟩

/-- An action aimed at `es` and its signer.  A key it registers is mostly
    one of ours, and a draw it names mostly L1's. -/
def genAimedAction (es : ExtendedState) (draws : Nat → Option UInt64) (turn : Nat) :
    Gen (ActorId × Action) := do
  -- Once there are deals, usually one of their kinds.
  let any := pick 0 liveActionTags
  let kind ← if dealEpoch ≤ turn then weighted any [(1, any), (3, range 35 42)] else any
  if kind ∈ [26, 27, 28, 29, 30, 31] then genRoomStep es (UInt64.ofNat turn) kind
  else if kind ∈ [33, 34] then genSwapStep es (UInt64.ofNat turn) kind
  else if 43 ≤ kind then genAgentStep es (UInt64.ofNat turn) kind
  else if 35 ≤ kind then
    let other ← word
    let step ← genDealStep es (UInt64.ofNat turn) (fun period => (draws period).getD other) kind
    match step with
    | (signer, .deal (.ballot deal pool onAppeal seat place _ _ choice r pay)) =>
        if ← chance 2 3 then return step
        -- A draw of around the oldest that counts, of the next period, or one
        -- that L1 never made.
        let now := turn / periodTurns
        let period ← pick 0 ((List.range' (now - min (drawPeriods + 2) now)
          (drawPeriods + 4)).filter fun period =>
          period + (drawPeriods + 2) < now + 5 || now < period || (draws period).isNone)
        let random := (draws period).getD 0
        pure (signer, .deal (.ballot deal pool onAppeal seat place (UInt64.ofNat period) random choice r pay))
    | _ => pure step
  else
    let signer ← preferredSigner kind
    let key (key : PublicKey) : Gen PublicKey := do
      if key.size = 33 && (← chance 4 5) then pure (ourKey (← genActor)) else pure key
    let action ← match ← genActionOfKind es signer kind with
      | .replaceKey a k => pure (.replaceKey a (← key k))
      | action => pure action
    pure (signer, action)

/-- A state whose keys are ours, for the most part. -/
def genOurState : Gen ExtendedState := do
  let es ← genState
  let mut registry := es.registry.insert 4 (ourKey 4)
  for (a, _) in es.registry.toList do
    if ← chance 9 10 then registry := registry.insert a (ourKey a)
  pure { es with registry }

/-- The slots of one action posted at `rates`, or of something that is none. -/
def genPosted (es : ExtendedState) (draws : Nat → Option UInt64) (rates : SlotRates) (turn : Nat) :
    Gen (List Stream) := do
  let (signer, action) ← genAimedAction es draws turn
  let sig ← weighted (pure mark) [(9, pure mark), (1, wireBytes wireSignatureSize)]
  let slotsUnder (limits : Limits) :=
    toSlots (PostedAction.encode { action, signer, sig, limits })
  let slots := slotsUnder (← genLimits (rates.terms (slotsUnder {}).length).charge turn)
  match ← below 12 with
  | 0 => pure [List.replicate 124 0]
  -- A slot too few or too many, and a byte that is not the writer's.
  | 1 => pure (slots.modifyHead (·.set 0 (UInt8.ofNat (← below 13))))
  | 2 => pure (slots.modifyHead fun s => s.set 123 1)
  | _ => pure slots

/-- `wanted` slots or a few more, posted at `rates` from `position` on, each
    action aimed at the state the ones before it leave.  Sometimes they end
    inside an action. -/
def genPostedSlots (es : ExtendedState) (record : List L1Deposit) (draws : Nat → Option UInt64)
    (rates : SlotRates) (turn position wanted : Nat) : Gen (List Stream) := do
  let mut now := es
  let mut slots := []
  while slots.length < wanted do
    let more ← genPosted now draws rates turn
    now := ((ListEntry.posted rates more).drawn draws turn).run config record now (position + slots.length)
    slots := slots ++ more
  if ← chance 1 4 then pure (slots.take wanted) else pure slots

/-- A batch from slot `first` on, and the state after it.  It holds
    `room` slots or fewer, or it is a posting and goes on. -/
def genBatch (es : ExtendedState) (record : List L1Deposit) (draws : Nat → Option UInt64)
    (turn first room : Nat) : Gen Batch := do
  let listed (e : ListEntry) (account : ActorId) (action : Action) : Batch :=
    let short := encodeShortAction action
    -- The inbox records no action it cannot read back.
    if readShortAction short = some (action, []) then
      ⟨first, first + slotCount short, .listed e account short⟩
    else ⟨first, first + 1, .nothing⟩
  weighted (pure ⟨first, first + 1, .nothing⟩)
    [ (4, do
        let (signer, action) ← genAimedAction es draws turn
        -- No caller has the bridge's account.
        let caller ← if signer = bridgeActor then pick 4 users else pure signer
        pure (listed (.queued caller action) caller action)),
      (3, do
        -- Nearly always the next one.
        let id ← weighted (below record.length)
          [(7, pure es.bridge.nextDeposit), (1, below record.length)]
        pure (match record[id]? with
          | some d => listed (.deposit id) bridgeActor (d.action id)
          | none => ⟨first, first + 1, .nothing⟩)),
      (1, do pure ⟨first, first + (← range 1 room), .nothing⟩),
      (3, do
        let wanted ← weighted (pure room) [(3, pure room), (1, range 1 room)]
        -- Fees at which a slot costs a few units.
        let count ← range 1 Governance.slotsPerTurn
        let isRelay ← chance 1 3
        let placeFee ← range 0 (10 ^ 9 * count)
        let fees : PostingFees :=
          { poster := ← genActor, gas := ← range 50000 150000
            baseFee := ← range 0 (40000 * count), blobBaseFee := ← range 0 15000000
            relay? := if isRelay then some placeFee else none }
        let slots ← genPostedSlots es record draws (fees.rates count) turn
          (turn * Governance.slotsPerTurn + first) wanted
        pure ⟨first, first + slots.length, .posted count fees slots⟩) ]

/-- A segment, each action aimed at the state the ones before it leave. -/
def genSegment : Gen GenSegment := do
  let es ← genOurState
  let record ← replicateGen 8 genDeposit
  let turn ← weighted (range 0 9) [(2, range 0 9), (1, genDealTurn es.deals)]
  -- L1 draws for a period in the one before, and keeps the last ones.
  let now := turn / periodTurns
  let kept := min (drawPeriods + 2) (now + 2)
  let draws ← (List.range' (now + 2 - kept) kept).flatMapM fun period => do
    if ← chance 9 10 then pure [(period, ← word)] else pure []
  let drawOf (period : Nat) := draws.lookup period
  let segment ← range 0 30
  let start := segmentSlots * segment
  let stop := start + segmentSlots
  let mut now := es
  let mut batches := []
  let mut slot := start
  while slot < stop do
    let b ← genBatch now record drawOf turn slot (stop - slot)
    for s in List.range' slot (min b.stop stop - slot) do
      now := ((entryAt [b] s).drawn drawOf turn).run config record now (turn * Governance.slotsPerTurn + s)
    -- The first may have begun before the segment.
    let early ← if slot = start && 0 < segment && (← chance 1 2) then range 1 3 else pure 0
    batches := batches ++ [match b.content with
      | .posted count fees slots => { b with
          first := b.first - early
          content := .posted count fees (List.replicate early (List.replicate 124 0) ++ slots) }
      | _ => b]
    slot := b.stop
  pure { es, record, turn, draws, segment, batches }

/-- The first `n` segments of the stream `seed` names. -/
def genSegments (seed n : Nat) : List GenSegment := (replicateGen n genSegment).run' seed

/-! ## The corpus -/

/-- A batch as the consumer's `Piece`.  Its account is whom the entry acts for,
    or whom the posting pays. -/
def batchAbi (b : Batch) : Abi :=
  let (kind, account, count, fees, data) : Nat × Nat × Nat × PostingFees × Stream :=
    match b.content with
    | .nothing => (0, 0, 0, ⟨0, 0, 0, 0, none⟩, [])
    | .posted count fees slots =>
        (if fees.relay?.isSome then 3 else 1, fees.poster.toNat, count, fees, (slots.flatMap slotToElements).flatten)
    | .listed _ account short => (2, account.toNat, 0, ⟨0, 0, 0, 0, none⟩, short)
  .struct [.nat kind, .nat account, .nat b.first, .nat b.stop,
    .nat count, .nat fees.gas, .nat fees.baseFee, .nat fees.blobBaseFee, .nat (fees.relay?.getD 0),
    .bytes ⟨data.toArray⟩]

/-- Entries from the state `es` on, each with the state before it. -/
def states (record : List L1Deposit) (es : ExtendedState) (seg : List (Nat × ListEntry)) :
    List ((Nat × ListEntry) × ExtendedState) :=
  (seg.foldl (init := (es, [])) fun (es, acc) (idx, e) =>
    (e.run config record es idx, acc ++ [((idx, e), es)])).2

/-- The bundles of the actions whose cells the refuter asks for, each with
    its position. -/
def askedSteps (record : List L1Deposit) (es : ExtendedState) (seg : List (Nat × ListEntry)) :
    List (Nat × MultiBundle) :=
  ((states record es seg).zip (segmentBundles hashBytes config record es seg)).filterMap
    fun (((idx, e), es), b) =>
      if (e.action? record es).isSome then some (idx, b) else none

/-- A segment as the consumer's `SegmentCase`.  A mark says how many steps come
    before a slot and what the root is there. -/
def caseAbi (policies : PolicyTable) (turn : Nat) (draws : List (Nat × UInt64)) (segment : Nat)
    (before after : ByteArray) (batches : List Batch) (steps : List MultiBundle) (marks : List (Nat × StateCommit)) : Abi :=
  .struct
    [ .bytes (Encoding.PolicyTable.encodeAsBytes policies)
    , .word genDeploymentId
    , .nat turn
    , .array (draws.map fun (period, random) => .struct [.nat period, .nat random.toNat])
    , .nat segment
    , .word before
    , .word after
    , .array (batches.map batchAbi)
    , .array (steps.map stepAbi)
    , .array (marks.map fun (steps, root) => .struct [.nat steps, .word root]) ]

/-- The segment's case, in hex. -/
def segmentLine (g : GenSegment) : String :=
  let steps := askedSteps g.record g.es g.seg
  let marks := (states g.record g.es g.seg).map fun ((idx, _), es) =>
    (steps.countP (·.1 < idx), commitExtendedState es)
  hexFromBytes <| uint256BE 32 ++
    (caseAbi table g.turn g.draws g.segment g.before g.after g.batches (steps.map (·.2)) marks).encode

/-- Write the first `n` segments of the stream `seed` names to `path`, one
    per line.  Refused on a fallback-hash build, whose roots the EVM cannot
    reach. -/
def write (seed n : Nat) (path : System.FilePath) : IO UInt32 := do
  unless isKeccak256Linked do
    IO.eprintln "segments: this build hashes with the fallback, not keccak256"
    return 1
  IO.FS.withFile path .write fun h => do
    let mut rng := Rng.ofSeed seed
    for _ in [0:n] do
      let (g, rng') := genSegment.run rng
      rng := rng'
      h.putStrLn (segmentLine g)
  return 0

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "segments hold every kind of batch, and actions of every live kind"
    , body := do
        let mut kinds : List Nat := []
        let mut early := 0
        let mut late := 0
        let mut cut := 0
        for g in genSegments 41 150 do
          for (slot, (_, e)) in (List.range' (segmentSlots * g.segment) segmentSlots).zip g.seg do
            if let some st := e.action? g.record g.es then
              kinds := st.action.tag :: kinds
              if let .posted .. := e then
                let taken := slotCount (PostedAction.encode
                  { action := st.action, signer := st.signer, sig := mark, limits := limitsOf st })
                if slot + taken > segmentSlots * (g.segment + 1) then late := late + 1
            else if let .posted _ ((n :: _) :: rest) := e then
              if n.toNat > rest.length + 1 && n.toNat ≤ 10 then cut := cut + 1
          if (g.batches.head?.map (·.first)).any (· < segmentSlots * g.segment) then early := early + 1
        for k in liveActionTags do
          assertThat (kinds.contains k) s!"kind {k} is never read"
        assertThat (early ≥ 10 && late ≥ 3 && cut ≥ 3)
          s!"{early} begin early, {late} actions run on, {cut} are cut off"
    }
  , { name := "the kernel process shows the bundles that the corpus has"
    , body := do
        for g in genSegments 43 60 do
          let shown := bundlesFrom config (.of g.es) (readEntries g.record g.seg)
          let asked := (askedSteps g.record g.es g.seg).map fun (position, b) => (position, (stepAbi b).encode)
          assertThat (shown.map (fun (position, b) => (position, (stepAbi b).encode)) == asked)
            s!"segment {g.segment} of turn {g.turn}"
        let _ : ∀ (es : ExtendedState) (st : LedgerAction), KeyInjectiveOn hashBytes (stateCellTags es) →
            (CommittedState.of es).bundle st = stepMultiBundle es st := @CommittedState.bundle_of
    }
  ]

end LegalKernel.Test.Gen.Segments
