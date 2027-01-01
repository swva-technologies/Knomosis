-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Bridge.InboxSchedule
import LegalKernel.Governance.Action

/-!
LegalKernel.FaultProof.ClaimChain: the claims about the ledger's roots and
how L1 settles them (remediation plan RF.1; Genesis Plan §12.4;
`docs/planning/refutation_protocol_design.md`).

A period is six hours of the action list.  Whoever has a bond may claim
the root after every segment of a period.  One false root burns the bond
and deletes every claim made under it.  Periods settle strictly in order:
the next one when it is empty, or when a claim that starts at the settled
root has stood `standBlocks` with no living rival.

The machine is executable and is what the contract is tested against
(DG.3).  It leaves two things open:

* what a root is (`Root`), and
* when L1 refutes one (`Refuter`), which `FaultProof/Refutation.lean`
  answers.

It counts the slots of a turn and does not look at them.  A blob is the
list of its elements, `none` standing for one that is not a root.

This module is **not** part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof
namespace ClaimChain

export Bridge (turnBlocks periodTurns closingBlocks turnOpens turnCloses)

/-! ## The clock -/

/-- **A moment on L1**: a block, counted from the chain's first, and the time
    L1 gave it, in seconds.

    The schedule of the action list, and how long L1 keeps blobs, are in
    blocks.  A window that protects somebody is over when its blocks and its
    time have both passed: blocks alone would end it early on an L1 with
    quicker ones, and time alone while L1 stands still. -/
structure Moment where
  /-- The block. -/
  block : Nat
  /-- Its time. -/
  time : Nat
  deriving Repr, DecidableEq

namespace Moment

/-- The seconds a window counts for each of its blocks. -/
def blockSeconds : Nat := 12

/-- Earlier is earlier by both clocks. -/
instance : LE Moment := ⟨fun m n => m.block ≤ n.block ∧ m.time ≤ n.time⟩

/-- Which of two is earlier can be checked. -/
instance (m n : Moment) : Decidable (m ≤ n) := inferInstanceAs (Decidable (_ ∧ _))

/-- The end of a window of so many blocks. -/
instance : HAdd Moment Nat Moment :=
  ⟨fun m blocks => ⟨m.block + blocks, m.time + blockSeconds * blocks⟩⟩

/-- A moment is not later than itself. -/
theorem le_refl (m : Moment) : m ≤ m := ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- One after the other. -/
theorem le_trans {m n o : Moment} (h : m ≤ n) (h' : n ≤ o) : m ≤ o :=
  ⟨Nat.le_trans h.1 h'.1, Nat.le_trans h.2 h'.2⟩

/-- A shorter window from an earlier moment ends earlier. -/
theorem add_le {m m' n : Moment} {a b : Nat} (h : m' + a ≤ n) (h_m : m ≤ m') (h_b : b ≤ a) :
    m + b ≤ n :=
  ⟨Nat.le_trans (Nat.add_le_add h_m.1 h_b) h.1,
   Nat.le_trans (Nat.add_le_add h_m.2 (Nat.mul_le_mul_left _ h_b)) h.2⟩

end Moment

/-- Blocks in a period: six hours. -/
def periodBlocks : Nat := periodTurns * turnBlocks

/-- How long a claim stands before it can settle: seven days. -/
def standBlocks : Nat := 50400

/-- How long rivals can be shown against a claim: six days, so that the last
    one can be refuted in the seventh. -/
def rivalBlocks : Nat := 43200

/-- Blobs are used only while they are younger than this: ten days. -/
def dataBlocks : Nat := 72000

/-- A turn takes no blob if it opens later than this after the start of
    the oldest unsettled period, and nothing has settled lately: nine days. -/
def pauseBlocks : Nat := 64800

/-- What "lately" means there: two days. -/
def quietBlocks : Nat := 14400

/-- A period can be claimed until this long after its end: twenty-three days.
    From then on anybody may give notice that the chain is stuck. -/
def exitBlocks : Nat := 165600

/-- The chain can be closed this long after the notice: the time of the last
    claim that could be made, and a day for settling it. -/
def noticeBlocks : Nat := standBlocks + 7200

/-- A bond is free this long after the last period it was used for has
    settled: a day. -/
def releaseBlocks : Nat := 7200

/-- How far past the last settled period the inbox takes slots. -/
def openPeriods : Nat := 128

/-- Periods L1 keeps records for.  Slots of a period can name what L1 drew up
    to `drawPeriods` before it, so there is room for those too. -/
def ringPeriods : Nat := openPeriods + Bridge.drawPeriods

/-- Slots in a turn, at most. -/
def turnSlots : Nat := 3272

/-- Elements a claim may have: those of twelve blobs. -/
def claimElements : Nat := 12 * 4096

/-- The first block of a period. -/
def periodOpens (period : Nat) : Nat := turnOpens (period * periodTurns)

/-- The block from which every turn of a period is closed. -/
def periodCloses (period : Nat) : Nat := periodOpens (period + 1) + closingBlocks

/-- The block from which a period takes no claim, and notice may be given if it
    has not settled. -/
def exitOpens (period : Nat) : Nat := periodOpens (period + 1) + exitBlocks

/-! ## The state -/

/-- A segment: its turn, counted from the period's first, and its number in
    that turn. -/
structure SegmentId where
  /-- The period. -/
  period : Nat
  /-- The turn in it. -/
  turn : Nat
  /-- The segment in that. -/
  segment : Nat
  deriving Repr, DecidableEq

/-- What L1 can be made to say of a segment: that the root claimed after it
    does not follow from the one claimed before it. -/
structure Refuter (Root : Type) where
  /-- The segment, the element before and the element after. -/
  refuted : SegmentId → Option Root → Option Root → Bool

/-- A claim of one period's roots. -/
structure Claim (Root : Type) where
  /-- The bond it stands under. -/
  bond : Nat
  /-- The period. -/
  period : Nat
  /-- The root it starts from. -/
  start : Root
  /-- The elements of its blobs. -/
  elements : List (Option Root)
  /-- The block of its oldest blob. -/
  oldest : Nat
  /-- When its last blob came, from which its time runs; nothing while blobs
      may still be added. -/
  since : Option Moment
  /-- The bonds of the rivals shown against it. -/
  rivals : List Nat
  deriving Repr, DecidableEq

/-- A period that has settled. -/
structure Settled (Root : Type) where
  /-- The root after it. -/
  root : Root
  /-- When it settled. -/
  moment : Moment
  /-- The elements of the claim it settled by; none for an empty period. -/
  elements : List (Option Root)
  deriving Repr, DecidableEq

end ClaimChain

open ClaimChain in
/-- **The claim chain.** -/
structure ClaimChain (Root : Type) where
  /-- The root the ledger starts from. -/
  genesis : Root
  /-- When the last transaction came. -/
  now : Moment
  /-- The slots used in each turn, counted from the first of all. -/
  slots : Nat → Nat
  /-- The block of the last re-posting of a period's blobs. -/
  reposted : Nat → Nat
  /-- The settled periods, from period 0. -/
  settled : List (Settled Root)
  /-- The live bonds. -/
  bonds : List Nat
  /-- The number of the next bond.  No number is used twice, so a burned
      bond stays dead. -/
  nextBond : Nat
  /-- The claims. -/
  claims : List (Claim Root)
  /-- The last notice that the chain is stuck: at which period, and when it was
      given. -/
  notice : Option (Nat × Moment)
  /-- When the chain was closed. -/
  closed : Option Moment

namespace ClaimChain

variable {Root : Type}

/-- A chain nobody has touched. -/
def init (genesis : Root) : ClaimChain Root :=
  { genesis, now := ⟨0, 0⟩, slots := fun _ => 0, reposted := fun _ => 0, settled := [], bonds := [],
    nextBond := 0, claims := [], notice := none, closed := none }

/-- **The marker**: the first period that is not settled. -/
def marker (c : ClaimChain Root) : Nat := c.settled.length

/-- The root before a period, once the ones before it have settled. -/
def rootBefore (c : ClaimChain Root) : Nat → Option Root
  | 0 => some c.genesis
  | p + 1 => c.settled[p]?.map (·.root)

/-- The settled period in the place a period has in a ring of `ringPeriods`:
    itself, or the last one written over it. -/
def inRing (c : ClaimChain Root) (period : Nat) : Option (Settled Root) :=
  if period < c.marker then c.settled[c.marker - 1 - (c.marker - 1 - period) % ringPeriods]?
  else none

/-- The segments of a turn.  An empty turn has one, which changes
    nothing. -/
def segments (c : ClaimChain Root) (period turn : Nat) : Nat :=
  max 1 ((c.slots (period * periodTurns + turn) + (Governance.segmentSlots - 1)) / Governance.segmentSlots)

/-- Is there a batch in the period? -/
def hasBatch (c : ClaimChain Root) (period : Nat) : Bool :=
  (List.range periodTurns).any fun turn => c.slots (period * periodTurns + turn) != 0

/-- Is the segment one of the period's? -/
def isSegment (c : ClaimChain Root) (s : SegmentId) : Bool :=
  decide (s.turn < periodTurns ∧ s.segment < c.segments s.period s.turn)

/-- The place of the root after a segment. -/
def SegmentId.place (s : SegmentId) : Nat := s.turn + periodTurns * s.segment

/-- The element of a claim at a place. -/
def Claim.element (k : Claim Root) (place : Nat) : Option Root := k.elements[place]?.join

/-- The root a claim gives after the last segment of a turn. -/
def turnEnd (c : ClaimChain Root) (k : Claim Root) (turn : Nat) : Option Root :=
  k.element (SegmentId.place ⟨k.period, turn, c.segments k.period turn - 1⟩)

/-- The root a claim gives before a segment. -/
def before (c : ClaimChain Root) (k : Claim Root) (s : SegmentId) : Option Root :=
  match s.segment, s.turn with
  | j + 1, _ => k.element (SegmentId.place { s with segment := j })
  | 0, t + 1 => c.turnEnd k t
  | 0, 0 => some k.start

/-- The root a claim gives after its period. -/
def endRoot (c : ClaimChain Root) (k : Claim Root) : Option Root := c.turnEnd k (periodTurns - 1)

/-- The claim a bond has for a period. -/
def claimOf (c : ClaimChain Root) (bond period : Nat) : Option (Claim Root) :=
  c.claims.find? fun k => k.bond = bond ∧ k.period = period

/-- The chain once a bond has burned: it is gone, and every claim under
    it. -/
def burn (c : ClaimChain Root) (bond : Nat) : ClaimChain Root :=
  { c with bonds := c.bonds.filter (· ≠ bond), claims := c.claims.filter (·.bond ≠ bond) }

/-- The first block at which blobs of a period may no longer be used. -/
def dataEnds (c : ClaimChain Root) (period : Nat) : Nat :=
  max (periodOpens period) (c.reposted period) + dataBlocks

/-- The block of the last settlement, or the first of all. -/
def lastSettled (c : ClaimChain Root) : Nat := (c.settled.getLast?.map (·.moment.block)).getD 0

/-- Does the turn take no blobs, because the oldest unsettled period was old
    when it opened and nothing had settled for long?  What settles later can
    only open it again. -/
def paused (c : ClaimChain Root) (turn : Nat) : Bool :=
  decide (periodOpens c.marker + pauseBlocks < turnOpens turn ∧
    c.lastSettled + quietBlocks ≤ turnOpens turn)

/-- May a claim for the period be made at `block`?  Its data must be young,
    and nobody may yet give notice at it. -/
def claimable (c : ClaimChain Root) (block bond period : Nat) : Bool :=
  decide (bond ∈ c.bonds ∧ c.marker ≤ period ∧ c.hasBatch period ∧ periodCloses period ≤ block ∧
    block < c.dataEnds period ∧ block < exitOpens period)

/-- The claims once `k` has its place.  It takes the place of the one a ring
    of `ringPeriods` has there, whose period settled long ago. -/
def putClaim (c : ClaimChain Root) (k : Claim Root) : ClaimChain Root :=
  { c with claims := k :: c.claims.filter fun k' =>
      ¬ (k'.bond = k.bond ∧ k'.period % ringPeriods = k.period % ringPeriods) }

/-- Is a bond free?  The last period it was used for settled a day ago, and
    with it all before; and once the chain is closed every bond that is left
    is free a day later. -/
def isFree (c : ClaimChain Root) (bond : Nat) : Bool :=
  match c.closed with
  | some m => m + releaseBlocks ≤ c.now
  | none => ((c.claims.filter (·.bond = bond)).map (·.period)).max?.all fun period =>
      (c.inRing period).any (·.moment + releaseBlocks ≤ c.now)

/-- Can the period at the marker settle by this claim now? -/
def canSettle [DecidableEq Root] (c : ClaimChain Root) (k : Claim Root) : Bool :=
  decide (k.period = c.marker ∧ some k.start = c.rootBefore c.marker) &&
    k.since.any (· + standBlocks ≤ c.now) && k.rivals.all (· ∉ c.bonds) && (c.endRoot k).isSome

/-! ## Transactions -/

/-- What anybody may ask of the chain. -/
inductive Transaction (Root : Type) where
  /-- Record a batch of `slots` slots in a turn, from a blob or from the
      queue.  The ring keeps a place for the period after the turn's as well,
      because whoever records may draw for it. -/
  | record (turn slots : Nat) (blob : Bool)
  /-- Post the blobs of a period again. -/
  | postAgain (period : Nat)
  /-- Lock a bond. -/
  | bond
  /-- Claim a period, or add blobs to a claim that waits for them.  The
      claim's time runs from the last. -/
  | claim (bond period : Nat) (start : Root) (elements : List (Option Root)) (last : Bool)
  /-- Claim a period with the blobs of another's claim. -/
  | join (bond period : Nat) (start : Root) (other : Nat)
  /-- Refute a claim at a segment. -/
  | refute (bond : Nat) (segment : SegmentId)
  /-- Show against a claim that another one, with the same start, has
      another root after a segment. -/
  | showRival (bond rival : Nat) (segment : SegmentId)
  /-- Point at a claim that starts from a root other than the settled
      one. -/
  | burnStart (bond period : Nat)
  /-- Point at a claim of a settled period that has another root than the one
      it settled by. -/
  | burnSettled (bond : Nat) (segment : SegmentId)
  /-- Settle the period at the marker: by the claim of a bond, or because
      nothing is in it. -/
  | settle (bond : Option Nat)
  /-- Take a bond back. -/
  | release (bond : Nat)
  /-- Give notice that the chain is stuck: a period with a batch is unsettled
      although it takes no claim any more. -/
  | giveNotice
  /-- Close the chain for good: the period is still unsettled although whatever
      could settle it had a day since its last claim's time was over. -/
  | close
  deriving Repr, DecidableEq

/-- What a transaction does, once the chain has reached its moment; `none`
    if it is refused.

    Once the chain is closed nothing settles any more, but a false claim can
    still be burned until the bonds are free.  L1 keeps its records in rings
    of `ringPeriods`, so what a transaction reads of a settled period must
    not have been written over.  The root before period 0 is in none. -/
def act [DecidableEq Root] (R : Refuter Root) (c : ClaimChain Root) :
    Transaction Root → Option (ClaimChain Root)
  | .record turn slots blob => do
    guard (c.closed = none ∧ 0 < slots ∧ c.slots turn + slots ≤ turnSlots ∧
      c.now.block < turnCloses turn ∧ turn / periodTurns < c.marker + openPeriods ∧
      (blob → turnOpens turn < c.now.block ∧ ¬ c.paused turn))
    pure { c with slots := fun t => if t = turn then c.slots t + slots else c.slots t }
  | .postAgain period => do
    guard (c.marker ≤ period ∧ periodCloses period ≤ c.now.block)
    pure { c with reposted := fun p => if p = period then c.now.block else c.reposted p }
  | .bond => do
    guard (c.closed = none)
    pure { c with bonds := c.nextBond :: c.bonds, nextBond := c.nextBond + 1 }
  | .claim bond period start elements last => do
    guard (c.closed = none ∧ c.claimable c.now.block bond period)
    let since := if last then some c.now else none
    let k ← match c.claimOf bond period with
      | none => pure ⟨bond, period, start, elements, c.now.block, since, []⟩
      | some k => do
        guard (k.since = none ∧ k.start = start ∧ c.now.block < k.oldest + dataBlocks)
        pure ⟨bond, period, start, k.elements ++ elements, k.oldest, since, []⟩
    guard (k.elements.length ≤ claimElements)
    pure (c.putClaim k)
  | .join bond period start other => do
    guard (c.closed = none ∧ c.claimable c.now.block bond period ∧ c.claimOf bond period = none)
    let k ← c.claimOf other period
    guard (k.since.isSome ∧ c.now.block < k.oldest + dataBlocks)
    pure (c.putClaim ⟨bond, period, start, k.elements, k.oldest, some c.now, []⟩)
  | .refute bond s => do
    let k ← c.claimOf bond s.period
    guard (k.since.isSome ∧ c.marker ≤ s.period ∧ c.isSegment s ∧
      R.refuted s (c.before k s) (k.element s.place))
    pure (c.burn bond)
  | .showRival bond rival s => do
    let k ← c.claimOf bond s.period
    let k' ← c.claimOf rival s.period
    guard (c.closed = none ∧ c.marker ≤ s.period ∧ c.isSegment s ∧ k'.since.isSome ∧
      k.start = k'.start ∧ k.element s.place ≠ k'.element s.place ∧ rival ∉ k.rivals ∧
      k.since.any (fun m => ¬ m + rivalBlocks ≤ c.now))
    pure { c with claims := c.claims.map fun x =>
      if x.bond = bond ∧ x.period = s.period then { x with rivals := rival :: x.rivals } else x }
  | .burnStart bond period => do
    let k ← c.claimOf bond period
    let root ← c.rootBefore period
    guard ((period = 0 ∨ c.marker < period + ringPeriods) ∧ k.start ≠ root)
    pure (c.burn bond)
  | .burnSettled bond s => do
    let k ← c.claimOf bond s.period
    let p ← c.settled[s.period]?
    guard (c.marker ≤ s.period + ringPeriods ∧ k.since.isSome ∧ c.isSegment s ∧
      c.slots ((s.period + ringPeriods) * periodTurns + s.turn) = 0 ∧
      k.element s.place ≠ p.elements[s.place]?.join)
    pure (c.burn bond)
  | .settle (some bond) => do
    guard (c.closed = none)
    let k ← c.claimOf bond c.marker
    guard (c.canSettle k)
    let root ← c.endRoot k
    pure { c with settled := c.settled ++ [⟨root, c.now, k.elements⟩] }
  | .settle none => do
    guard (c.closed = none ∧ periodCloses c.marker ≤ c.now.block ∧ ¬ c.hasBatch c.marker)
    let root ← c.rootBefore c.marker
    pure { c with settled := c.settled ++ [⟨root, c.now, []⟩] }
  | .release bond => do
    guard (bond ∈ c.bonds ∧ c.isFree bond)
    pure (c.burn bond)
  | .giveNotice => do
    guard (c.closed = none ∧ c.hasBatch c.marker ∧ exitOpens c.marker ≤ c.now.block ∧
      c.notice.all (·.1 ≠ c.marker))
    pure { c with notice := some (c.marker, c.now) }
  | .close => do
    guard (c.closed = none ∧
      c.notice.any (fun n => n.1 = c.marker ∧ n.2 + noticeBlocks ≤ c.now))
    pure { c with closed := some c.now }

/-- **One transaction**, no earlier than the last one. -/
def step [DecidableEq Root] (R : Refuter Root) (c : ClaimChain Root) (now : Moment)
    (t : Transaction Root) : Option (ClaimChain Root) :=
  if c.now ≤ now then { c with now }.act R t else none

/-- A run: transactions with their moments.  One that is refused changes
    nothing. -/
def run [DecidableEq Root] (R : Refuter Root) (c : ClaimChain Root)
    (ts : List (Moment × Transaction Root)) : ClaimChain Root :=
  ts.foldl (fun c t => (c.step R t.1 t.2).getD c) c

end ClaimChain
end FaultProof
end LegalKernel
