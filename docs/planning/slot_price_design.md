<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->
# What an action costs and who gets it: design (SQ.6 to SQ.8b)

Remediation-plan units SQ.6, SQ.7a, SQ.7b, SQ.8a and SQ.8b.  Section 5 of
`open_sequencing_design.md`, which the owner approved, fixes the price and
the poster's share.  This note says how the ledger charges and pays them.

**Status: approved by the owner, 2026-12-24.**

## 1. In one paragraph

A posting has one price per slot, and L1's record of the posting fixes it.
An action from the posting pays that price for each of its slots, out of
its signer's budget.  In the same step most of that budget goes to the
poster.  Budget is prepaid ETH that the gas pool holds, one unit to the
gwei, and whoever has some can turn it back into ETH.  Nobody claims
anything and no key guards the pool.  A user signs the most an action may
cost them and the last turn it may run in.

## 2. The rule

L1 records of every posting its slots `n`, its blobs, the base fee and the
blob base fee of its block, the gas that recording it took
(`contract_changes_design.md` §2), and the account of whoever posted.

    cost  = gas · base fee + blobs · 131,072 · blob base fee      (gwei)
    price = ⌈11 · cost / (10 · n)⌉ budget units, at least 1
    pay   = ⌊11 · cost / (10 · n)⌋ budget units

An action that runs and fills `k` slots

1. takes `k · price` units from its signer, after whatever budget the
   action itself buys has been credited, and
2. gives `k · pay` of them to the poster.

An action that does not run pays nothing.  So a posting pays at most
`n · pay`, which is at most 1.1 times its cost, and at most what its actions
were charged.  Rounding aside the poster gets all of it.  The watchers are
paid from the queue's and the deposits' fees (`watcher_pay_design.md` §4).

Queued actions and deposits are not in a posting.  Their caller has paid on
L1, so they are charged nothing and pay nobody.

A relayed batch is priced in the same way, from its own record and for its
own relayer.  Its cost has the fee for its place on top
(`open_sequencing_design.md` §9).

**From budget to ETH.**  A new action, `sellBudget units`, takes the units
from its signer's budget and moves as many gwei from the gas pool to its
signer.  It is the reverse of `topUpActionBudget`.  The pool can always pay,
because it holds one gwei for every unit there is: buying a unit puts one in,
selling takes one out, and a charge never makes units.

Until now budget was never paid back.  That rule comes from the time when
budget could be bought with BOLD and came with a free allowance, so selling
it could drain the pool.  Neither exists any more.  Users gain from this too:
budget they do not use is not lost.

**Why not ETH at once.**  Paying ETH in each step writes two more balances,
the pool's and the poster's, for each action, and a refutation has to prove
every one of them.  The poster's budget is one cell, and it takes the place
of the fixed action cost, which every step reads today.

## 3. Running before the price is known

The price depends on how many slots the posting has and on the fees of the
block it lands in.  Nobody knows either while the turn is open.  Until the
posting is on L1, every node charges each action **as if the posting ended
with it, at the fees of the block that opened the turn**.  All nodes know
both numbers, so they still show the same balances.

When the posting is there, the ledger runs the turn again with the real
price.  In a quiet turn that is lower, because more slots share the cost.
So a user's budget is a little higher after the posting than the app
showed while the action was marked "confirming".

| Turn at 1 gwei | First action, before | Each action, after |
|---|---|---|
| 1 action | 0.000096 ETH | 0.000096 ETH |
| 36 actions | 0.000096 ETH | 0.0000027 ETH |

The kernel process runs an action at these terms and keeps them in its log.
When the posting is on L1 the turn's entries no longer match L1's record,
so the process runs the turn again, as it does after an L1 reorganisation.

Two alternatives were rejected:

- **A price fixed when the turn opens** would need a guess of the number of
  actions.  Whoever posts a quiet turn would lose most of its cost, or
  users would pay several times the cost in a busy one.
- **Charging the estimate and paying back the rest** needs a second write
  for each action, which a refutation would have to prove too.

## 4. What a user signs

Every signed action gets three more fields:

| Field | Meaning |
|---|---|
| highest cost | the most units it may cost, all its slots together |
| last turn | after this turn it does nothing |
| relay only | it does nothing in a posting, only in a relayed batch (DA.6d) |

Above that cost or after that turn the action does nothing and costs
nothing, and its nonce stays free.  The limit is on the whole cost because
that is what leaves the user's budget: a wallet can show it as an amount of
ETH, and nobody has to know how many slots an action fills.

The gateway suggests both numbers (`GET /v1/limits`): twice what an action
costs alone in its posting at the current fees, with ten units on top, and
the turn ten after the open one, an hour away.  Wallets show both.

A user who hits a limit signs again.  The node says `PastLimits`, not
`InsufficientBudget`, so an app knows that a new signature is all it takes.

## 5. What goes

| Deleted | Why |
|---|---|
| The fixed action cost: its cell in the state, `--action-cost`, its file beside the log | The price replaces it |
| The rule that budget is never paid back | `sellBudget`, above |
| Account 2, the one sequencer that the pool could pay | Posters are paid by the rule |
| The gas pool's key, its policy, its caps and the claims it signs | Nothing is claimed |
| The setting that turned the swap reserve's guard on (`--amm-reserve`) | Every deployment runs one policy table, in which neither account signs anything |

A step proves as many cells as before.  Two events are new, `posterPaid` and
`budgetSold`, and `gasPoolClaim` goes.

## 6. On L1

`KnomosisInbox.post` takes the number of slots that the actions fill, not
only the number of segments, and records it with the two fees and the
poster's account number.  The refuter computes `price` and `pay` from that
record as Lean does, and treats every slot past the recorded number as
empty.  So a holder that records too few slots loses the actions behind
them, and one that records too many lowers its own pay.

A poster needs an account, which any earlier queue call gave it.  A caller
without one is paid into account 0, the bridge's, which spends nothing.
`knomosis-l1` refuses to post from an address without an account.

A state root starts with its last byte on L1, so that the marker bit of a
claim costs none of its 256 bits.

## 7. Statements

| Name | Says |
|---|---|
| `posted_by_holder` | A posting's price and its poster's account come from the call that posted it, and from nothing else |
| `poster_pay_le_charges` | A turn pays its poster at most what it charges, entry by entry |
| `poster_pay_le_cost_plus_margin` | and all together at most 1.1 times what the posting cost on L1 |
| `pool_covers_unspent_budget` | In every reached state the pool holds one gwei for each unit of budget, so every sale can be paid |
| `charge_le_signed_max` | Nobody pays more for an action than they signed (second pull request) |
| `past_limits_is_noop` | Dearer than that or after its last turn, an action changes nothing (second pull request) |

The exact Lean text is in `statements/sp4.md` and goes to the owner before
the code merges.

## 8. Order of work

| Pull request | Units | What |
|---|---|---|
| 1 | SQ.6, SQ.7a, SQ.7b | The price, the pay and `sellBudget`, on all three stacks |
| 2 | SQ.8a, SQ.8b | The three signed fields, on all three stacks and in Licio |
