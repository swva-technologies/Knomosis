<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->
# Open sequencing: design (SQ.0)

Remediation-plan unit SQ.0 (`docs/planning/remediation_plan.md` §10.8).
It fixes who may post a turn, how that is drawn, when a turn closes, what
a slot costs, what a poster earns and what a sequencer's promise is
worth.

**Status: approved by the owner on 2026-12-23, the points of section 10
included.  Section 9 was written with DA.6d, on 2026-12-24.**

## 1. In one paragraph

Anyone locks a bond and has a seat.  Each turn of 6 minutes is drawn for
one seat, from L1's own randomness, and only that seat may post in it.
If it stays silent the turn still holds the queue, the deposits and the
relayed batches.  A poster is paid the cost of its posting plus a tenth,
by a formula, out of what the actions of that posting paid.  A sequencer
that breaks a signed promise loses its bond.  Nobody can take another
person's money by holding seats, however many: sequencers order actions
and never claim roots.

## 2. Seats

| Quantity | Value | Why |
|---|---|---|
| Bond of a seat | 4 ETH | See below |
| Activation delay | Up to the end of the period after the next | Seats are fixed before the randomness that draws from them exists |
| Exit delay | 50,400 blocks, 7 days | Longer than every turn already drawn (12 hours), closing (25 blocks) and the evidence window (1 day) |
| Seats per address | Any number | L1 cannot tell who is behind an address, so a limit would only be a nuisance |

**The size of the bond.**  A larger bond makes a broken promise dearer
and a takeover dearer, and keeps small operators out.  The earnings are
small (section 5), so a bond must not need them to pay interest.  With 10
honest seats, an attacker needs 90 seats for 90% of the turns:

| Bond | An honest operator locks | 90% of the turns ties up |
|---|---|---|
| 1 ETH | 1 ETH | 90 ETH |
| **4 ETH** | 4 ETH | 360 ETH |
| 32 ETH | 32 ETH | 2,880 ETH |

The attacker gets its bonds back, so none of these numbers prevents it.
What protects users is the queue, which does not depend on seats.  The
bond is a constant of the contract.

**The list.**  Seats stand in a numbered list.  A new seat takes the
first vacant place, or a new one at the end.  Entering, leaving and
slashing change who is drawn, and each takes effect only in a period
whose draw has not been fixed yet.

## 3. The draw

Three periods are involved:

| Period | What happens |
|---|---|
| P − 2 | At its end the list of seats for P is fixed, with its length `n` |
| P − 1 | The `prevrandao` of its block 300 becomes the randomness `R` of P, once somebody shows the inbox that block |
| P | Turn `t` belongs to seat `H(R, t, i) mod n`, for the first `i` below 32 whose place is active |

- `draw` records it, from the block's header, which the inbox checks against
  the hash that L1 keeps (EIP-2935).  It does not matter who calls it or when,
  because the block is fixed.  A sequencer that wants its turns will send it.
- If nobody did, P has no holders.  It carries the queue, the deposits
  and the relayed batches.
- With half of the places vacant, a turn finds no seat in 1 case of 4
  billion.  With 90% vacant, in 3 of 100.
- A turn drawn for a seat that has been slashed since has no holder.
- An operator knows its turns between 0 and 6 hours before P starts.

**What an L1 proposer can do.**  Whoever proposes the last blocks before the
one that draws can leave one of them out and gets another draw, for the price
of a block's rewards.  One draw covers 60 turns, so there
is little to choose.  With a third of the seats and the best of three
draws, an operator holds 23 turns in place of 20.

## 4. A turn

| L1 block, from the opening | What happens |
|---|---|
| 0 | The turn opens. Queue entries, deposits and relayed batches in it are fixed. The holder may give promises |
| 1 to 54 | The holder posts, once |
| 30 | The next turn opens |
| 55 | The turn closes. Nothing enters it any more |

**The deadline.**  25 blocks remain after the turn's end.  Builders of
90% of all blocks, acting together, keep a posting out for 25 blocks in 7
cases of 100.

**Ranges.**  Those of `blob_da_design.md` §5: 104 slots for the queue, 96
for deposits, 1,024 for relayed batches, and the rest, at least 2,048,
for the holder.  The first three are fixed when the turn opens, so the
holder knows its first slot.

**Building on a turn that is not posted yet.**  Turn `t` may be posted 25
blocks into turn `t + 1`.  Until then the holder of `t + 1` can promise a
place, and nothing about the result.  When `t` is on L1 or closed, its
result follows from L1 and the holder can say it.  A holder replays; it
never asks the previous holder.

**Reorganisations.**  A turn, a draw and a batch are functions of L1
blocks, so a node that follows L1 rolls back with it.  After two epochs,
about 13 minutes, L1 has finalised them.

## 5. What a slot costs and who is paid

The plan first priced a slot at a fixed amount of gas.  There is no good
number for that.  A posting costs L1 the same with 1 slot or 1,000, so a
price that pays for a quiet turn overcharges a busy one:

| Fixed price | Covers a turn from | A transfer at 1 gwei | Taken above cost in a turn of 360 |
|---|---|---|---|
| 12,000 gas | 4 slots | 0.000012 ETH | 90 times the cost |
| 1,600 gas | 30 slots | 0.0000016 ETH | 11 times |
| 200 gas | 240 slots | 0.0000002 ETH | 0.5 times |

**Instead, the batch shares its cost.**

    cost  = 80,000 gas · base fee + blobs · 131,072 · blob base fee
    price = ⌈cost · 1.1 / slots⌉,  at least 1 budget unit

`slots` is the number of slots the batch recorded.  80,000 gas is the
posting and one sixtieth of the claims of a period, rounded up, at the
prices of the Glamsterdam fork: 76,900 for the dearest posting, the first
of its period, and 3,200.  Today they take 54,485 and 2,700 (measured, DG.7), so
until the fork a poster gets back about a third more than it pays.  At
today's prices the number would be 57,000, and after the fork every quiet
turn would cost its poster money.  Since the draw is a transaction of its own
(JL.6a) a posting takes 61,400 after the fork, and the rest helps to pay for
that transaction; SQ.10 measures these figures instead of fixing them.  Of the 1.1, 1 pays the poster's cost
and 0.1 is its margin.  Watchers are paid from other fees
(`watcher_pay_design.md` §4).

| Slots in the batch | Gas per slot | At 1 gwei |
|---|---|---|
| 1 | 88,000 | 0.000088 ETH |
| 4 (about 1,000 actions a day) | 22,000 | 0.000022 ETH |
| 36 | 2,444 | 0.0000024 ETH |
| 360 | 244 | 0.00000024 ETH |
| 3,272 | 27 | 0.00000003 ETH |

Blob gas comes on top.  At the lowest blob price it adds 8,192 gas per
blob.

- **It is still a function of L1 data alone.**  Every input is in the
  batch's record, so `slotPrice_from_l1` keeps its form, and no cell
  holds a price.
- **A signed action names the most it pays per slot.**  The poster knows
  how many slots it posts, so it leaves out what would refuse the price.
  When few actions wait, it posts later in its turn, or not at all.
- **A poster cannot earn by posting badly.**  The charges of a full batch
  are 1.1 times the cost, however many slots it has.  A slot that holds
  nothing, or an action that is refused, pays nothing, and the poster
  bears its share.  Leaving actions out raises the price of the others,
  and not what it earns.
- **It is paid what was charged, up to 1.1 times the cost.**  The poster
  is the sender in the batch's record.  A relayed batch pays its relayer
  in the same way (section 9).
- **Waiting for a dear block** raises the cost and the margin in the same
  proportion, by a tenth of the cost at most, and users with a lower
  limit drop out.

**What it earns.**  With 1,000 actions a day at 1 gwei, all sequencers
together get back 0.0137 ETH of costs a day and 0.00137 ETH of margin.
Nobody runs a seat for that.  Early on, sequencers are people who want
the chain to run.

**No subsidy.**  If the actions do not cover a posting, the poster loses
the difference or waits.  The queue works in any case.

## 6. Promises

A promise is a signed statement of the holder:

    (turn, hash of the turn's opening block, slot, hash of the slots' content)

It says that this action will stand at this slot.  Wallets show it as
"pending".

**Broken** means that the turn has closed and

- the posting recorded the same opening block and holds something else at
  the slot, or ends before it; or
- there is no posting, and L1 still confirms the named block as the
  turn's opening block.  L1 serves the hashes of the last 8,191 blocks,
  about 27 hours (EIP-2935).

Anybody shows it.  The whole bond of the seat burns, and the gas of the
transaction is refunded, at the base fee and a small tip, as for a
refutation.  There is no reward, because a sequencer could accuse itself.

**Not broken** is a promise that names a block an L1 reorganisation
removed.  Nothing else excuses it: not a full queue, not a price, not the
posting pause, which is decided at the same opening block.

**What it is not.**  It does not promise a result, and the bond does not
insure anybody.  One bond stands behind every promise of a turn, and only
the holder knows how many it gave.

## 7. What a holder can still do

| It can | What bounds it |
|---|---|
| Leave an action out | Another holder's turn, or the queue: 13 to 19 minutes |
| Choose the order inside its turn | Swaps clear in rounds (SR), votes do not depend on order |
| Stay silent | The turn runs with the queue, the deposits and the relayed batches |
| Break a promise | It loses the bond |
| Hold most seats | The table below, and the queue |

| Seats in one hand | Mean wait for another holder | 1 user in 20 waits longer than |
|---|---|---|
| 33% | 6 min | 17 min |
| 51% | 9 min | 27 min |
| 90% | 57 min | 2.8 h |
| 99% | 10 h | 30 h |

The figures come from 200,000 simulated arrivals.

**The bounds.**  Whatever sequencers do:

- An action sent to the queue runs within 19 minutes, plus one turn for
  every 104 slots queued before it.
- A signed action that an honest node relays (section 9) runs within 19
  minutes of the moment that the node knows it was missed.  That is when the
  next turn opens, or, if the holder promised it, when the turn closes
  without a posting, five minutes later.  Counted in turns, it runs four
  turns after the one it was handed in, or five after a broken promise.  A
  full lane adds a turn for every blob in it.

`runtime/knomosis-l1/tests/live_sequencers.rs` holds the real contracts and
the real ledger to them, with one sequencer that is silent, one that leaves
some people out and one that promises and never posts.  The last loses its
bond.  Then all three stop, and the chain goes on with relayed batches and
the queue.

## 8. Lean

| Name | Statement |
|---|---|
| `holder` | A function of the randomness, the fixed list and the turn |
| `slotPrice` | A function of the batch's record |
| `order_from_l1` | The list of actions is determined by L1 data for every behaviour of every sequencer |
| `slotPrice_from_l1` | Two runs over the same L1 data charge the same price |
| `poster_pay_le_charges` | A poster gets at most what its slots paid |
| `poster_pay_le_cost_plus_margin` | and at most 1.1 times the formula's cost |
| `relayed_included` | Every relayed batch runs in its turn, whoever has it |
| `relayChoice_runs` | The actions a relayer picks all run at the price they have together |
| `pool_covers_unspent_budget` | The pool always holds what unspent budget was bought for |

The bonds, the draw's recording and the promises are Solidity.  SQ.2 is
tested against runs of the Lean model.

## 9. Relayed batches

The queue takes one action at a time, from its owner's address on L1.  A
user who has only a key on L2 needs another way past sequencers that leave
its action out.  Anybody can be that way: `KnomosisInbox.relay` takes one
blob of users' signed actions, from any address and without a bond.

**Its place.**  A batch gets the first turn that opens 64 blocks later and
has room for it behind the batches before it, in the range between the
deposits and the holder's posting.  It takes whole segments.  No holder can
refuse it, and an action in it that has already run does nothing.  A batch
for a turn in which postings are paused is refused, because its blob would
not outlive a claim.

**What it costs.**  The caller pays 2,000 gas a slot at the block's base
fee, times 9/8 for every turn the batch has to wait.  A full blob costs as
much as a full queue, 2 million gas, so nobody fills the range for less.
Without that fee, whoever keeps batches of worthless slots coming would shut
everybody else out for the price of a blob a turn.

The fee is locked in the inbox.  It is also part of the batch's cost, so the
actions that run share it like the rest:

    cost  = 110,000 gas · base fee + 131,072 · blob base fee + fee for the place
    price = ⌈cost · 1.1 / slots⌉,  and the relayer gets ⌊cost · 1.1 / slots⌋

A relayer gets no more for slots that do nothing, so it pays for its own
padding.

| Transfers in the batch | Fee for the place, gas | Each pays at 1 gwei |
|---|---|---|
| 1 | 16,000 | 0.000139 ETH |
| 8 | 16,000 | 0.0000173 ETH |
| 100 | 208,000 | 0.0000035 ETH |
| 1,024 | 2,048,000 | 0.0000023 ETH |

So a busy relayed batch is dearer than a holder's posting, and users have a
reason to go through the holder first.  A transfer in the queue pays 20,000
gas for its slot and 64,000 for its transaction.

**Relay only.**  A signer can say that an action may run in a relayed batch
and nowhere else.  A holder that copies it into its own posting then gets
nothing for it, and the relayer keeps its pay.  Other actions a holder may
run first, and the relayer carries that risk.

**Who does it.**  `knomosis-l1 --relay`, on any node, with a key that has
some ether and an account and needs no seat:

1. The node's host keeps every action that its own ledger did not run: those
   it sent to a turn's holder, those that came when nobody held the turn,
   and those marked "relay only".
2. When the next turn opens, what is left goes to the ledger, which knows
   what has run since.  It picks the actions that all run, one behind the
   other, at the price they have together (`relayChoice_runs`).  What the
   holder ran and never posts comes back when its turn closes.
3. The relayer sends them in one blob.  If it does not land in three blocks,
   it goes out again at twice the fees, twice at most.

A user of an honest node so waits for one missed turn, and then for the
batch's place: 6 minutes and 13 to 19 more.  A node offers an action for
eight turns, and its signer's last turn ends it sooner.

**The relayer's risk.**  Its ether is out until the batch runs.  An action
that its signer has spent or can no longer pay by then pays nothing.  A
relayer that wants to be safe takes few actions of the same signer, or
charges for the service elsewhere.  The inbox takes a batch from anybody, so
users do not depend on any one of them.

## 10. Points for the reviewer

1. **The shared price of section 5** replaces a fixed gas per slot.
2. **A bond of 4 ETH.**
3. **A tenth of the cost as margin.**
4. **32 tries** to find an active seat, so that vacant places need no
   clean-up.
