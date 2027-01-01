<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# One-transaction refutation (remediation plan RF.0)

How state roots become final on L1.  Anyone may claim roots, anyone may
delete a false claim with one transaction, and no party has a special
role.  The rules were fixed in reviews 3 to 5 (`remediation_plan.md`
§2.3 and §10.2); this note puts them in one place, with the numbers and
the cases behind them, so that RF.1 can model them and DG can build them.

**Status: approved by the owner on 2026-12-23, the points of section 10
included.**

| Section | Question |
|---|---|
| 1 | What are the parts, and how large? |
| 2 | What does a claim say? |
| 3 | How is a false claim deleted? |
| 4 | When does a period settle? |
| 5 | What if settlement is late, or never comes? |
| 6 | What does each side pay? |
| 7 | How does the refuter fit L1's limits? |
| 8 | What is proved, and about which functions? |
| 9 | What was not chosen, and what came before? |
| 10 | Which points need a decision? |
| 11 | What changes in the plan? |

## 1. Parts and sizes

| Name | Meaning | Size |
|---|---|---|
| Slot | 124 bytes of a blob, with exactly one result (`blob_da_design.md` §3) | |
| Segment | 4 slots; one claimed root follows each | |
| Turn | A window of L1 blocks with its own list of slots | 30 blocks, about 6 minutes; at most 3,272 slots, 818 segments |
| Period | What one claim covers | 60 turns, 1,800 blocks, 6 hours |
| T | How long a claim stands before it can settle | 50,400 blocks and 7 days; 28 periods |
| Cut-off | A rival shown later than this after the claim does not count | 43,200 blocks and 6 days |
| Data age | A period is claimed only while its data is younger | 72,000 blocks, 10 days |
| Pause | A turn takes no blob data if it opens later than this after the start of the oldest unsettled period, and nothing has settled for 2 days (14,400 blocks) | 64,800 blocks, 9 days |
| Exit | A period takes no claim from this long after its end, and anybody may give notice that the chain is stuck | 165,600 blocks, 23 days |
| Notice | The time of the last claim and a day to settle it: then anybody may close the chain | 57,600 blocks and 8 days |
| Ring | Periods for which L1 keeps records | 128, or 32 days |

Lengths are in L1 blocks of 12 seconds, counted from one deployment block.
Where a length protects somebody it is given in time as well, and is over
only when both have passed: neither shorter slots nor an L1 that stands
still can cut it (`contract_changes_design.md` §3).  All of them are
constants of the contracts.

**Why the ring has 128 places.**  A period needs its record until it is
settled, and the chain can be closed 31 days, or 124 periods, after its
end.  128 is the next power of two.  Nothing may be recorded for a period 128 or
more past the marker of section 4.  So a place is reused only for a
period whose predecessor in that place is settled, and an old record can
never be read as a new one.

**Why T is 7 days.**  A refutation has to get into a block while somebody
is trying to keep it out.  Seven days is what other optimistic rollups
use for that, and it fits inside the 18.2 days for which Ethereum serves
blobs:

| Step | Longest |
|---|---|
| Age of the data when the period is claimed | 10 days |
| The claim's own time | 7 days |
| Left over | 1.2 days |

## 2. A claim

A claim is one record per claimant and period:

- the period;
- the root it starts from;
- the blob hashes that hold its roots;
- the blocks in which its first and its last blob were added.  The age of
  its data counts from the first, and T from the last.

L1 stores the hash of the record, one storage slot, in the ring under
claimant and period.  Its last byte is replaced by the period's lap round
the ring, so that L1 can tell a claim it has for the period from an older
one in the same place.  The record itself is in an event and in the
calldata of whoever uses it.

**When.**  Once the last turn of the period has closed, which is 25
blocks after it ends (§10.8 of the plan), and while the period is not
settled.  From 23 days after its end a period takes no claim.

**The named block.**  Whoever claims or joins names an L1 block after the
period closed, by number and hash.  If an L1 reorganisation changes the data of the
period, it also removes the named block, and with it the claim's
transaction, whose check against `blockhash` fails.  The claim is then
gone, not false, and its bond is safe.  The check is made once and nothing
of it is kept.

**Where a root sits.**  The root after segment `j` of turn `t`, both from
0, is element `t + 60·j`.  The largest place is 59 + 60·817 = 49,079, and
twelve blobs have 49,152 elements.  There is no table and no count in the
claim that could be wrong.  A quiet period, with up to 68 segments in its
fullest turn, needs one blob.

**How many segments a turn has.**  L1 knows it from the inbox: the slots
used in the turn, over 4, rounded up, and at least 1.  The one segment of
an empty turn changes nothing.  Elements that belong to no segment have
no meaning and nobody looks at them.

**A root** is the first 31 bytes of a state root, below a zero top byte.
The claimed roots, the start root and the settled root all have this
form.  Collisions of the 31-byte hash are what the proofs already speak
of (`cutHash`).

The byte left out says what is at the top of the state tree: nothing, a
single cell or a node.  L1 takes it to be a node.  That is always true of
a ledger that starts with a price for an action and one account with a
key, because neither ever goes away, so a deployment starts with both
(`Anchored`, `wholeRoot_commit`).

**The end root** is the root after the last segment of turn 59.  A claim
does not state it separately, because a separate field could disagree
with the list.

**Joining.**  Whoever finds a true claim posted may claim the same period
with the same blob hashes and pay for no blob.  The joined claim has its
own clock.  It is accepted while the blobs are less than 10 days old, so
they too outlive the claim.

**More blobs than one transaction takes.**  A claim may add its blobs in
several transactions.  Until the last one it cannot settle.

## 3. A refutation

Take a claim and one of its segments, by turn `t` and number `j`.  Write
`pre` for the claimed root before it and `post` for the one after it:

- `pre` is element `t + 60·(j−1)`;
- for `j = 0` it is the last root of turn `t − 1`;
- for the first segment of the period it is the claim's start root.

The refuter shows, in one transaction,

1. the claim's record, against the stored hash;
2. `pre` and `post`, by opening one element each (one of the two where
   `pre` is the start root);
3. the records of the batches that hold the segment's slots, and the
   slots, by cell proofs, or by calldata for queue entries and deposits;
4. for each slot that holds an action, its cells with one multiproof.

L1 then runs the 4 slots from `pre` and compares.  There are three
answers.

| Answer | When | Effect |
|---|---|---|
| `refuted` | The result is not `post`, or `post` is not a root | The claimant's bond burns and all its claims go |
| `upheld` | The result is `post` | None |
| `badWitness` | Something shown does not open | None; it may be sent again |

`post` is not a root if its element has a non-zero top byte, or if the
claim has no blob for its place.  Then steps 3 and 4 are not needed.

**A true claim is never refuted.**  All its roots are true, so its `pre`
is, and the run gives `post`.

**A false claim always can be.**  Suppose the start root is true.  Then
there is a first false root, the one before it is true, and a node that
replayed the data knows the state behind it, so it can open the cells.  A
claim with a false start root needs no refutation: section 4.

**In several transactions.**  If a segment does not fit one transaction,
`advance` runs its first `k` slots and stores the root reached.  The key
is the turn, the segment, `pre` and `k`.  What is stored is a fact about
the data of a closed turn and not about any claim, so a later
transaction, by anyone and against any claim with the same `pre`, may go
on from it.  At the segment size chosen this is a reserve for the day L1
raises its prices.

**The bond covers every claim of its owner.**  One false root anywhere
burns the bond and deletes all the owner's claims.  So each bond pays for
the one refutation it can cause, and a claimant that wants to be safe
claims only what it has replayed.

**Rivals.**  Two claims for one period with the same start root are
rivals once somebody opens both at one place and shows different roots.
At most one of them is true.  Blob hashes are not compared, since one
list of roots can be packed with different unused elements.  L1 keeps, for
each claim, which rivals were shown and how many are left; whoever settles
the claim names those whose bond is gone, and they are struck off.

Showing a rival blocks a claim while the rival lives.  It blocks only the
claim it is shown against, and only when shown before that claim's
cut-off.  The rival's own age does not matter.  Rivals exist for one
case: the refuter itself no longer runs, because L1 changed.  Then an
honest claim, however old or young, still keeps a false one from
settling.

## 4. Settling

L1 keeps one marker, the number of the first period that is not settled,
and the root before it.  Genesis is the root before period 0.

Period `p` at the marker settles in one of two ways.

- **No batch was recorded in it, and it has closed.**  The root stays as
  it is.
- **A claim for it has stood T, starts at the settled root and has no
  living rival.**  Its end root, opened from its blob, is the new settled
  root.

Anybody may send the transaction, and one transaction may settle several
periods.

**A false start root.**  When the marker reaches a period, every claim
for it that starts elsewhere is false.  Whoever points at one burns its
bond.

**After settling.**  A claim for a settled period that has another root
at any place is false too, and showing the place burns its bond.  A bond
is free again a day after the last period its owner claimed has settled.
Bonds have numbers that are used once, so a burned one never comes back.
That day is for showing such a difference.

**Why strictly in order.**  A claim says "if the period before ended at
this root".  Settling out of order would pay against that condition
before anybody had checked it.

**How long it takes.**  With one honest claimant and one honest watcher a
period settles at most T, the cut-off and the time of the refutations
after it closed.  A withdrawal waits up to 7.25 days: up to 6 hours for
its period to end, and T.

## 5. Late, or never

| Days after the start of the oldest unsettled period | What happens |
|---|---|
| 9 | Turns that open from now on take no blob data. Queue entries go on, their data does not expire |
| 10 | The period can no longer be claimed, unless somebody posts its blobs again |
| 23, after the end of a period | The period takes no claim any more, and anyone may give notice |
| 31, 8 days after the notice | If the period has still not settled, anyone may close the chain for good, and the bridge pays out from the last settled root (BF.8a) |

**The pause is decided at the turn's opening block**, not when the data is
posted.  A sequencer that saw its turn open for data can always post, and
keeps its promises.

**Posting again.**  Anyone may post the blobs of a period again.  Their
hashes are compared with the records, and the period has 10 new days.

**Closing** leaves whatever can settle a day.  The notice comes after the
last claim, and 8 days pass from it to the closing: 7 in which that claim's
time ends, and one in which anyone who wants the period settled can send a
transaction.  L1 cannot itself see whether some claim could
settle, since it keeps a word for each and no list, and a count of them would
have to follow every bond that burns.  After the closing nothing is accepted: no batch, no claim, no deposit.  False claims can still be
burned for a day, and then every bond that is left is free.

**Cases.**

| Case | Outcome |
|---|---|
| Nobody claims for 12 days | Posting paused on day 9. Somebody posts the blobs again and claims; the period settles 7 days later |
| A false claim stands beside a true one | It is refuted, or, if the refuter is broken, blocked by the true one |
| Only a false claim, and no watcher for 7 days | It settles. This is the one assumption: somebody honest watches |
| Many false claims under many bonds | Each needs one refutation, in any order. A true claim is delayed only by a rival shown before its cut-off, and that rival costs its owner a bond |
| L1 changes and the refuter always fails | No period with two rivals settles. The chain closes after 31 days and everyone is paid |
| The data of a period is lost everywhere | It cannot be claimed or refuted safely. The chain closes after 31 days |
| 128 periods pass without settling | The ring is full and nothing is recorded. The chain could be closed a day earlier |

## 6. Money

**The bond** is at least 2^24 gas, the most a transaction may use, at the
highest gas price the design allows for.  At 1,000 gwei that is about 17
ETH.  A claimant locks it once.

**A refuted bond burns whole.**  The refuter gets back the gas of its
transaction and no more (`solidity/src/lib/Refund.sol`).  The price is the
block's base fee plus a small fixed tip.  Transaction data is counted by
formula: 16 gas a byte beside the work, or 64 gas a byte in all if that is
more (EIP-7976).  It is counted up to 128 KB, because a contract can make
the data of its own call as long as it likes for almost nothing.

- A reward taken from the bond would go to the cheat, who can refute
  itself first from another address.
- A refund at the price actually paid would do the same through a huge
  tip.

Watchers are paid from fees instead (DG.8).

An `advance` is not refunded (section 10).

**What a cheat gets by refuting itself.**  At most the refund of 128 KB
that it did not pay for, 8.4 million gas.  That is half the bond at a base
fee of 1,000 gwei, and a two-hundredth at 10 gwei.  The rest is lost.

**Losing the race.**  Two watchers may send the same refutation.  The
second one's transaction fails early, but still pays for its data.  A
watcher therefore sends to block builders in private first, and in public
after a few blocks.

**What an attacker can buy.**  With N bonds it forces N refutations, in N
transactions that nobody has to answer in order.  Its loss is N bonds;
the watchers' is the tips above the fixed one.
`scripts/economic_simulation.py` (condition IC-7) works it out for
refutations as dear as L1 allows, one in each block, and 60M gas in a
block:

| Attack | Takes |
|---|---|
| Leave one false claim unrefuted for its seven days, with a day to notice | 43,200 bonds, 734,400 ETH |
| Delay a true claim by rivals shown just before the cut-off | 7,200 bonds for nothing, then 17 ETH a block |
| Hold a period up until the chain closes | 180,000 bonds, 3.1M ETH |
| Keep refutations out by filling blocks | All the ETH there is within about half an hour, since full blocks raise the base fee by an eighth each |

**Parameters.**  A bond of 17 ETH; a fixed tip of 2 gwei; T,
cut-off and release as in section 1.  The refund is whole up to 1,013
gwei, tip included.

## 7. Fitting L1

**Segment size: 4 slots.**  Eight were planned, on the trial's figures of
2026-12-22.  They do not fit: with the finished contracts, eight swap
orders at ground addresses take up to 205 KB of transaction data, and
nodes relay 128 KB.  With four, every case fits.  The dearest ones, for
whole transactions, their data and the KZG precompile's gas included:

| Four slots of | Gas | Data |
|---|---|---|
| Deals that close | 8.30M | 103.1 KB |
| Swap orders | 8.25M | 109.8 KB |
| Orders whose signatures do not count | 8.25M | 109.6 KB |
| Jurors' ballots | 8.20M | 102.3 KB |
| Swap settlements | 7.77M | 100.9 KB |
| A deposit, a queued action and swaps | 7.70M | 103.7 KB |
| Budget bought for somebody else | 7.62M | 96.2 KB |
| Appeals to a larger jury | 7.58M | 94.0 KB |
| A 2 KB action after three others | 7.50M | 96.7 KB |
| Votes | 6.98M | 84.7 KB |
| Transfers | 6.20M | 75.0 KB |
| Nothing | 1.06M | 8.3 KB |
| One order at the deepest path the tree allows | 5.77M | 100.5 KB |
| DG.7's bound | 15M | 120 KB |
| L1's limit | 16.8M (EIP-7825) | 128 KB (relay limit of nodes) |

The attacker has ground each cell's key at 2^64 hashes, against a state of
4 billion cells.  `Tests dear-segments` builds the 45 cases,
`solidity/test/DearRefutations.t.sol` refutes each and checks both limits,
and the gas baseline holds the first and the last but two.  An honest watcher
that defends the chain against the dearest one pays 0.83 ETH at 100 gwei
and gets it back from the bond.

Under the Glamsterdam rules transaction data has a floor of 64 gas a byte,
7.0M for the dearest case, below what it uses, so the fork moves these
figures only by the few storage writes of a deletion.

**Claims in two transactions.**  Four slots double the roots, and L1 takes
six blobs in a transaction.  A period with a turn of more than 1,636 slots
needs more than six, so its claimant sends `claim` with the first six and
`addBlobs` with the rest.  The seven days start with the last one.

**Contracts.**  The step verifier is 22,879 bytes today and a contract may
have 24,576.  So the refuter is several contracts with fixed addresses.
None of them has an owner or a proxy.

| Contract | Does | Holds state |
|---|---|---|
| `KnomosisClaimChain` | Bonds, claims, rivals, the marker, settled roots; opens the claimed roots | Yes |
| `KnomosisInbox` (DG.2) | Batch records and turn counts | Yes |
| `KnomosisRefuter` | Opens slots, folds the segment, stores `advance` | Yes |
| `KnomosisAdmission` (AD.6) | Is this action admissible on these cells? | No |
| `KnomosisStepVMRoot`, `KnomosisStepLaws`, `KnomosisLawGate` | The root after an admitted action | No |

A refutation goes to the claim chain, which opens the two roots and asks
the refuter whether the second follows from the first.  So the refuter knows
nothing of claims, and the claim chain takes one word from it.  An element is
opened with EIP-4844's own precompile for 50,000 gas.

The refuter gets a root or a refusal back from the last two.  A call that
runs out of gas or reverts makes the whole refutation revert: it is never
read as `refuted` or as `upheld`.

**Storage.**  One slot per claim and one per `advance`.  Claims overwrite
the slot of a settled period, so in steady state no new slot is written.

## 8. Lean

The protocol is a state machine over blocks, and the refutation is a
function.  The two meet in one hypothesis.

**The function (RF.2a).**

```lean
inductive Verdict | refuted | upheld | badWitness

/-- What the first entries of a segment do to a root. -/
def advance (H) (verify) (T : PolicyTable) (d : ByteArray) (record : List L1Deposit) :
    StateCommit → List (Nat × ListEntry) → List MultiBundle → Option StateCommit

/-- What L1 says of the claim that `post` follows `pre`. -/
def refuteSegment (H) (verify) (T : PolicyTable) (d : ByteArray) (record : List L1Deposit)
    (seg : List (Nat × ListEntry)) (pre post : ByteArray) (bundles : List MultiBundle) : Verdict
```

- A segment is a stretch of the action list of AD.3: slots of a posting,
  actions from the queue and deposits, each with its log position.  The
  ledger's side is therefore `runList`, and nothing new is defined for
  it.  A posted slot comes with the slots after it, up to ten in all and
  none past the end of its batch.
- `advance` folds the check of one entry, `slotPostRoot` for a slot and
  `actionPostRoot` for the other two, so `refute_sound` follows from
  `osp_adjudicates_runtimeStep` and `refute_complete` from
  `slot_step_total`, entry by entry (`FaultProof/Refutation.lean`).
- An action that runs past its segment is read from the slots after it.
  The later segment finds continuation slots there, which do nothing.
- That the slots are the ones L1 recorded is `slotsAt_sound`, under
  the binding of the blob commitment, and the inbox model (DA.6a).
- A root on L1 is 31 bytes and `slotPostRoot` takes the whole root.
  Between two slots the whole root is at hand, and `advance` stores the
  whole root.  At the start of a segment the last byte is a node's (§2).

**The machine (RF.1).**  Its state is the marker, the settled roots, the
claims, the bonds, the rivals shown, the age of each period's data and
the block number.  A transaction is one of `record`, `postAgain`, `bond`,
`claim`, `join`, `refute`, `showRival`, `burnStart`, `burnSettled`,
`settle`, `release` and `close`.  Refutation enters as a function:

```lean
structure Refuter (Root : Type) where
  /-- The segment, the element before and the element after. -/
  refuted : SegmentId → Option Root → Option Root → Bool
```

RF.3 assumes one thing of it (`Refuter.Decides`): after a true root it
refutes exactly what is not the true root after the segment.
`refuter_decides` proves that of `refuteSegment` with whatever bundles
somebody shows, from `refute_sound` and `refute_complete`.

The machine is `FaultProof/ClaimChain.lean`.  Six of its rules make the
sections above exact:

- A claim is refuted only for a period that is not settled.  One that has
  settled is judged against the settled roots.
- A period without a batch takes no claim.  It settles by itself.
- A claim that still waits for blobs has no clock.  It cannot be refuted,
  shown as a rival or settled.
- What a transaction reads of an old period must not have been written
  over in its ring, or it is refused.
- A rival is shown against a claim once.
- A bond is free a day after the last period it was used for has settled.
  Periods settle in order, so the ones before it settled earlier.

**What RF.3 proves.**

| Theorem | Says |
|---|---|
| `settled_root_true` | With one watcher that gets a refutation in before T, every settled root is the true one |
| `honest_bond_safe` | A claimant with only true claims never loses its bond or a claim |
| `true_claim_settles` | Once the period before it is settled and T is over, one transaction settles a true claim, or one refutes a rival that was shown against it. Rivals cannot be shown after the cut-off and a burned one never returns, so the claim settles when the last is gone |

All three hold for every sequence of transactions by any number of
parties (`FaultProof/ClaimChainProofs.lean`).

**Why the rules are as they are.**
`LegalKernel/Test/FaultProof/ClaimChainControls.lean` takes one thing away
at a time and shows a run that goes wrong.

| Without | What happens |
|---|---|
| A watcher | A false root settles, and an honest claimant then loses its bond |
| A refuter that decides | A false root settles while everybody watches |
| Rivals judged by their roots, and not by their blobs | Two true claims block each other, and nobody can delete either |
| One refutation removing every claim of the bond | A false claim is left whose refutation no bond pays for |
| A clock of its own for each joined claim | A false root settles in the block its claim is made in |
| The age limit for data | A false claim is made when nobody can read its blobs any more, and settles |
| The pause judged at the turn's opening | A sequencer whose turn opened for data is refused when it posts |

The attacks on the clock and on the age limit use a claim with a false
start root that is right from there on.  Nothing refutes it, and its start
can be judged only when the marker comes; somebody else then joins it with
the true start.

**Runs for the contract.**  `Tests claim-runs SEED COUNT PATH` writes
random runs: each transaction with its block, whether the machine takes
it, and what can be seen of the chain after it (`Test/Gen/ClaimRuns.lean`).
`solidity/test/ClaimRuns.t.sol` replays them on `KnomosisClaimChain`, with an
inbox and a refuter that stand in for the real ones.

**Segments for the contract.**  `Tests segments SEED COUNT PATH` writes
random segments: a state, the batches that hold four slots, the cells of
each action and Lean's root after them (`Test/Gen/Segments.lean`).  Batches
begin before the segment, go on after it and end inside an action, and hold
queued actions, deposits and bytes that are no action.
`solidity/test/RefutedSegments.t.sol` replays them on `KnomosisRefuter`: the
true root is never refuted and a false one always is, in one call and in
two.

**Runs for all three contracts.**  `Tests l1-runs SEED COUNT PATH` writes
random runs of the inbox, the claims and the refuter together
(`Test/Gen/L1Runs.lean`).  Users queue, deposit and relay, two sequencers
post, and everybody claims, refutes and settles.  The roots are those of the
ledger that runs the inbox's list, and the verdicts are
`Setting.refuter`'s.  `solidity/test/L1Runs.t.sol` replays them on the
contracts as they are deployed.  The first runs found three corners where
the machine and the contracts differed.  None of them endangers a root, and
the machine now follows the contracts:

- With no root after a segment, a claim is refuted, whatever the root in
  front of it is.  With no root in front, nothing can be shown.
- The inbox keeps the ring's place for the next period free, because it
  writes that period's draw there.  So it stops one period earlier.
- A batch can be posted again after the chain has closed, since periods
  still settle then.

## 9. What was not chosen, and what came before

**Not chosen.**

| Design | Why not |
|---|---|
| A two-party game for each root (today's contract) | One cheat can occupy the only game, and an honest party plays each cheat in turn |
| BoLD (Arbitrum) | All against all, and safe against many identities. It needs edges, clocks and a delay argument, all of which would have to be proved. Our step is small enough that there is nothing to bisect |
| Dave (Cartesi) | A tournament: cheap for the honest side, but settlement grows with the number of cheats, and it needs a game as well |
| A validity proof as the refutation (Kailua, OP Succinct Lite) | Also one transaction and no game. The proof system and its verifier contract would join what is trusted, and the watcher needs a prover. Review 5 of the design kept such proofs out of the bridge. They remain possible behind the same interface |

**What came before.**  A search on 2026-12-23 found that the idea is old:

- Al-Bassam, Sonnino and Buterin (arXiv 1809.09044, 2018) put a state
  root after each short run of transactions, and a fraud proof is that
  run with witnesses for the state it touches.  A segment is their
  period.  The verifier there is a light client.
- Optimism's first version re-executed one transaction on L1 from the
  root before it.  It rewrote the contract's state access for that, met
  the contract size and gas limits, and was replaced by a bisection
  game.  Two of our choices answer this: the ledger's steps are ours and
  small, and actions have a size limit.
- Naysayer proofs (Seres, Glaeser and Bonneau, ePrint 2023/1472) treat a
  wrong *proof* in the same way: accept, and let anyone show the error in
  one message.  Their two requirements, correctness and soundness, are
  what `refute_complete` and `refute_sound` say here.
- A 2025 review on ethresear.ch of non-interactive validity-proof
  disputes names two costs of any design with one message: honest
  watchers race for one refund, and a cheat may refute itself to get its
  bond back.  Section 6 answers the second, and accepts the first.

No machine-checked proof of a single-round protocol was found, nor one of
any rollup's step verifier against its state commitment.  So the claim to
make later is about the proof and not about the protocol.

## 10. Points for the reviewer

Everything above restates decisions already taken, except these.

1. **Joining has the 10-day limit too.**  The plan did not say how old the
   blobs of a claim may be when somebody joins it.
2. **An `advance` is not refunded.**  The plan refunds the transactions that
   produced the deletion.  The dearest refutation fits in one with room to
   spare (DG.7), so `advance` is there only for a day when L1's gas costs
   have doubled, and paying for it would have the refuter keep books.  Decided
   by the owner on 2026-12-25.
3. **The two-party game keeps its present proofs until it is deleted**
   (section 11).

## 11. What changes in the plan

| Unit | Change |
|---|---|
| DA.2 | Smaller. It was to restate the two-party game's theorems over blob slots and to retire the per-batch action tree. DG.1c deletes that game, DG.2 the contract that stores the tree's root, so restating them first is work thrown away. What stays is the Solidity interface and a calldata source for tests, built with DA.3 |
| RF.2a | Enters after RF.0 and AD.4. Its slots are an argument, so it needs no action source |
| DA.6a | Enters after SP3; it models the inbox and used nothing of DA.2 |
| DG.1c, DG.2 | Take over the deletion of the action tree, `ActionsRoot.lean` and `ActionsRoot.sol` with it |

## 12. Sources

arXiv 1809.09044, 2404.10491 and 2411.05463; ePrint 2023/1472;
"Fraud proofs and virtual machines" (C. Buckland, medium.com) on
Optimism's first version; "Best of both worlds? A measured review of
non-interactive ZK fraud proofs" (ethresear.ch 23132); the Kailua design
pages; the gas trial of 2026-12-22 (`remediation_plan.md` §2.3); the slot
and cell figures of `blob_da_design.md`.
