<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->
# Who pays the watchers: design (DG.8)

Remediation-plan unit DG.8.  A state root is safe if one honest party
replays the ledger and refutes every false claim within seven days.  This
note says how that work is paid for.

**Status: approved by the owner on 2026-12-25, and built.**

## 1. In one paragraph

A watcher is somebody with a claimant's bond who claims every period within
two hours of its closing, mostly by joining the first claim.  Whoever
claims puts 17 ETH on having replayed the period.  Half of the floor
price that L1 users pay for a place in the queue or for a deposit goes into
a pot in the inbox contract.  Each period that settles pays out a 128th of
the pot: first what the first claim cost, then equal shares to all claims
made in time.  Bonds never pay anybody.

## 2. Why a refutation earns nothing

Let a refuter get the share `s` of a burned bond `B`.  A cheat refutes its
own false claim from a second address as soon as somebody else is about to,
and gets `s · B` back.

- A false claim then costs `(1 − s) · B`, and every other watcher finds
  that its work was for nothing.
- The reward goes to whoever knows first that the claim is false.  That is
  always the cheat.

So the whole bond burns, and a refuter gets its gas back and no more (DG.6).
Pay for watching must not depend on a false claim, and must come from
somewhere else.  Arbitrum's BoLD keeps losing stakes from challengers for
the same reason.

## 3. What shows that somebody watches

A contract cannot see whether a machine replayed anything.  Whatever a
watcher could send, it can copy from another one.  A contract can see who
stands to lose if the roots are false:

- A claim with a false root burns its owner's bond and all its claims.
- Whoever joins a claim without checking it can be led into a false one, at
  the price of one bond for the other side.
- If a false claim settles, every true claim for that period differs from
  it, and anybody may burn its bond for that.  So a watcher that claims
  has a reason of its own to refute the others.

**The proof of readiness is therefore a claim, made early.**  It has to be
complete within 600 blocks, two hours, after the period closed.  By then L1
has been final for more than an hour.  Later claims stay as good as ever for
settling, and get no pay.  Without the limit somebody could join on the
seventh day, when nobody has objected, and risk nothing.

**Pay is per bond.**  Two bonds of one owner get twice as much and risk
twice as much, so nobody has to know who is who.

**What this does not show.**  Somebody may join because others that it
trusts have joined.  And money cannot buy an honest watcher: a cheat may be
a paid watcher too.  It takes a share, and stops nobody else from
refuting.

## 4. Where the money comes from

| Paid by | Today | With DG.8 |
|---|---|---|
| A slot of the queue, or a deposit | At least 20,000 gas at the base fee, more with a backlog; locked for good | 10,000 gas of it go to the pot, the rest stays locked |
| A slot of a relayed batch | At least 2,000 gas, more with a backlog; locked for good | The same |
| An action in a posting | 1.2 times its share of the cost; the poster gets 1.1 and the pool keeps 0.1 | 1.1 times, all for the poster |

**Not the whole floor.**  A watcher that floods the queue gets some of its
fee back.  With half the floor, a flood that makes everyone wait an hour
costs a watcher that is alone at most 16% less than anybody else, and a
longer one less than 5%.

**Not the relayed batches.**  The relayer's fee is part of what users pay
back on the ledger.  If it went to watchers, a sequencer that is one could
leave actions out of its turn, relay them, and earn the difference.

**Not the actions.**  The tenth that the pool keeps for the watchers today
is on the ledger, and nothing can bring it to L1:

- Nobody knows how much it is.  A cell with the sum would be one more write
  in every step, and a refutation would have to prove it.
- To collect it on L1 instead, each posting would have to bring ether, keep
  a sum and get its change back.  That is some 19,000 gas on top of a
  posting's 80,000, to collect 8,000 (at the prices of 2026).

So the tenth goes, and an action costs a twelfth less.  If the pot turns
out too small, section 7 has the next step.

**No gas for keeping the sum.**  An entry writes the word with the inbox's
counters anyway.  With 32 bits for each turn and 48 for each count there is
room for the pot, in gwei.

## 5. Who gets what

When a period settles by a claim, `KnomosisClaimChain` sets aside a 128th of
the pot for it.

1. **The first complete claim** gets its cost: the gas of a claim and of
   settling, as the contract measures it, and its blobs, at the prices of the
   block it was made in.  At most half of what is set aside.
2. **The rest** is shared equally by all claims that were made in time, the
   first included.

A claim is paid a day after its period settled, if its bond is still there.
That is the day in which anybody can show that it differs from the settled
one.  Its owner collects for many periods at once.  A closed chain pays nothing
more.

| Rule | Because |
|---|---|
| A 128th for each period, whatever came in during it | A quiet month still pays, and one flood is no jackpot. Records of 128 periods are kept, so what can still be collected is about the pot at most, and the inbox never pays more than the pot holds |
| No prize for being first, only the cost | Whoever holds most turns knows the roots first and would win every time |
| At most half for the first | Somebody could claim with needless blobs at the pot's expense, period after period |
| Every claim in time is paid, not only those with the settled claim's blobs | Whoever settles could otherwise pick a claim that nobody has joined and take all |
| What a burned bond would have got stays in the pot | Nobody gains by a burned bond |

**What it adds to the contracts.**  One word for each period in the claim
chain: how many claims came in time, what the first one cost, and the share.
A claim or a join writes it, about 5,000 gas, and settling once more.  The
inbox gets one function that pays out of the pot, for the claim chain alone.
No party gets a power that it did not have.

## 6. What it comes to

Gas at today's prices.  Both sides move with the base fee, so the first
three rows hold at any.

| | Gas a day | Entries a day that pay for it |
|---|---|---|
| The first claim of each period, and settling it | 700,000 | 70 |
| Another watcher that joins each period and collects monthly | 272,000 | 27 |
| **Three watchers** | 1.5 million | **152** |
| The use of 17 ETH at 3% a year, at a base fee of 1 gwei | 1.4 million for each | 140 for each |

An entry is a deposit, or a slot of an action in the queue.

- Under some 70 entries a day the pot does not cover the claims.  Whoever
  wants the chain to run pays for them, as with the first sequencers.
- At 150 a day three watchers have their gas.  At 570 a day they have the
  cost of their capital too.
- A machine and an L1 node come on top.  A watcher that runs them for
  itself, because it has money on the ledger or a seat, needs no pay for
  them.

**Against RF.4's figures.**  The pay is never at stake in a dispute, so the
attacks of `refutation_protocol_design.md` §6 cost what they did.  A new one
is to thin out the pay by claims that will burn: each takes one share of
one period, and costs a bond.

**What a cheat has to pay now.**  To have a false claim settle it must
either keep every refutation out of L1 for a week, or win over everybody
who watches.  Each paid watcher gives up its later pay and may lose 17 ETH.

## 7. What was not chosen

| Idea | Why not |
|---|---|
| A share of the burned bond | Section 2 |
| False claims planted on purpose, with a prize | Somebody has to plant them and know which they are, and that is a role with a secret. OP.6 plants them on the testnet, without a prize |
| Committing to the roots before the first claim shows them | Shows only that somebody replayed. One operator can sell the answer to all |
| Showing a cell of the state that is drawn at random | The same, and it costs some 100,000 gas each time |
| A fixed list of paid watchers | Somebody would have to choose them |
| Paying on the ledger, in the step of an action | One more write in each step; or one slot in twelve that pays a watcher and not the poster, which the poster would then leave out |
| A fee for each slot of a posting, in ether | Not now, for the 19,000 gas above. With more than about 200 actions in a turn 100 gas for each would pay for itself, so it is the first thing to add if there are too few watchers |

## 8. Points for the owner

1. **A watcher is a bonded claimant** and nothing else (section 3).
2. **Only entries of the queue and deposits pay for it**, and actions get a
   twelfth cheaper.  The plan wanted the tenth from the actions too
   (section 4).
3. **The sizes:** 10,000 gas for each slot of an entry, a 128th for each period, two
   hours to claim, at most half for the first.

## 9. What is tested

Forge tests, with the contracts' own runs of DG.3:

- With no false claim open, three watchers are paid their shares, and the
  first its cost.
- A burned bond pays nothing and collects nothing, and the ether of the
  claim chain falls by released bonds and refunds alone.
- Nobody is ever paid more than the pot holds.
- A late claim settles a period and is paid nothing.
- One claim cannot collect twice.

`poster_pay_le_charges` and `poster_pay_le_cost_plus_margin` stay as they
are; the price in front of them becomes 11/10 of the cost, rounded up.  The
cap audit covers the four sizes.
