<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Laws for a room's agent, and one interface for all laws: design (GL.9a)

Remediation-plan unit GL.9a (`docs/planning/remediation_plan.md` §9.6),
written with Licio's TM.0.  It extends `governance_laws_design.md`.

**Status: proposed.  No Lean is written before the owner approves it.**

## 1. In one paragraph

The members of a room vote to name an agent, to give it budgets and to let
it trade.  The agent then pays and trades alone, and the ledger refuses
whatever goes past those limits.  The steward can pause it with one action.
Only a vote changes a limit.  A room can also vote a payment to all its
members: the money is set aside at once, and each member counted when the
vote opened gets one equal share, once.

## 2. Who can do what

| Action | Who | Who can stop it |
|---|---|---|
| Name the agent, set or end a budget, set the trade limits | The members, by a proposal under the room's payout rule | The steward cancels the proposal during the vote or the waiting time |
| Pay within a budget | The agent | The steward pauses it; the members end the budget |
| Trade within the limits | The agent | The same |
| Pause the agent, and let it go on | The steward | The members replace the steward, a proposal nobody can cancel |
| Vote a payment to all members | The members, by a proposal | The steward cancels it before it is enacted |

- **The agent is an account.**  Its key signs like any other.  Licio's
  server holds the key, and the model never sees it.  Each room should have
  an account of its own, so that a stolen key reaches one room's budgets
  and no other's.
- **The agent's account pays for its own actions**, from its action budget,
  not from the treasury.
- **Licio itself cannot stop a vote's payout on the ledger**, as before.  It
  can stop submitting for the agent.
- A pause works from the moment the ledger takes it, usually a second after
  it is sent.  What the agent did before stays done.

## 3. State

A new part of the state, `agents`, with four kinds of cells.  A room that
has no agent has no cell, so no existing root changes.

```lean
/-- Who acts for a room. -/
structure Agent where
  account : ActorId
  paused  : Bool
  trades  : Option TradeLimits
  traded  : Turn                -- when it last traded; 0 before

structure TradeLimits where
  mostEth  mostBold : Amount    -- the most one trade sells; 0 sells none
  keepEth  keepBold : Amount    -- what a trade must leave in the treasury
  interval : UInt64             -- turns from one trade to the next, at least 1

/-- A budget. -/
structure Allowance where
  resource   : ResourceId
  recipient  : ActorId          -- the only one it pays; 0 for anyone
  perPayment : Amount
  perPeriod  : Amount
  period     : UInt64           -- turns, at least 1
  last       : Turn             -- the last turn it pays in
  since      : Turn             -- when the vote was enacted
  number     : UInt64           -- the period `spent` is about
  spent      : Amount

/-- A payment to all members. -/
structure Shares where
  resource : ResourceId
  each     : Amount
  opened   : Turn               -- the proposal's
  left     : UInt64             -- shares not paid yet
  until    : Turn
```

| Cell | Kind | Key |
|---|---|---|
| `agent room` | 27 | `(room, 0)` |
| `allowance room n` | 28 | `(room · 2^64 + n, 0)` |
| `shares room n` | 29 | `(room · 2^64 + n, 0)` |
| `shareTaken room n member` | 30 | `(room · 2^64 + n, member)` |

Money that is set aside for members lies in a second account of the room,
`2^63 + 2^62 + room`.  Nobody has its key, as with the treasury.  Room
numbers are below `2^62` from now on.

## 4. Laws

A vote gains three effects.  All three are voted under the payout rule, and
the steward can cancel them.

| Effect | What enacting it does |
|---|---|
| `agent account limits` | Names the agent and its trade limits, or that it may not trade. A pause stays |
| `allowance n terms` | Writes budget `n`, replacing one with that number; without terms, deletes it |
| `shares resource each count window` | Moves `each · count` out of the treasury and writes the shares. `count` has to be the number of members when the proposal opens |

And there are five actions.

| Action | Kind | Signer | Applies only if | Effect |
|---|---|---|---|---|
| `spend room n resource recipient amount` | 43 | the agent | not paused; the budget has not ended; same resource; the recipient is allowed; the amount is within the limit for one payment; with it, the period's payments are within the limit for a period | The treasury pays; the budget counts it |
| `trade room round fromResource amount minOut` | 44 | the agent | not paused; it may trade; the amount is within the limit; the interval has passed; the treasury keeps the least amount; the swap round takes the order (§8.12) | An order of the treasury in the round |
| `pauseAgent room paused` | 45 | the steward | it changes something | The agent stops, or may go on |
| `payShare room n member resource amount` | 46 | anyone | the member's role was written before the proposal opened, and it still has it; no share taken yet; `now ≤ until`; the amount is `each` | The member gets its share |
| `returnShares room n resource amount` | 47 | anyone | `now > until`; the amount is `each · left` | What nobody took goes back to the treasury |

An order of a treasury is paid like any other, by `settle`, which anyone may
sign and which pays only the account that ordered: the treasury.

**Categories.**  A category is a budget of its own: hosting, moderation,
bounties.  The ledger counts each on its own.  It cannot judge whether a
payment is what its category says; a budget that names its one recipient is
the strict form.

**Periods.**  A budget's periods follow one another from the turn it was
enacted.  Nothing is carried over.  Two payments around the end of a period
can therefore come to twice its limit within a short time.

## 5. The limits of a trade are amounts, not shares

The plan spoke of allocation bands.  I propose amounts: a trade must leave
at least so much ETH, or so much BOLD, in the treasury.  A band in per cent
("between 40% and 60% in ETH") has three weaknesses:

- It needs a price, and the only one the ledger has is that of the swap
  pool.  Whoever moves the pool's price moves the band.
- Money that is in a round and not paid out yet counts nowhere.  Several
  trades in a row could leave the band without any one of them seeing it.
- It has to open one more cell.  Four trades in one segment would then take
  about 130 KB to refute in one transaction, and L1 nodes relay 128 KB.

What amounts do not do is grow with the treasury.  The members vote new ones
when it has grown.

**What a bad agent can cost.**  It gets the pool's price less 0.3%, and at
most 2% worse for the round's movement.  But the pool's price can be wrong,
and somebody can make it so.  So the members should take the largest trade,
once per interval, as what they can lose, down to the amounts kept.

## 6. A payment to all members

- **Equal shares, set aside at once.**  A vote names the share, and the
  number of members it is for.  Without setting the money aside, the last
  members to ask could find the treasury empty.
- **Who gets one.**  Whoever could vote on the proposal and is still a
  member.  Joining after a proposal opened gives nothing.
- **Nobody has to ask.**  Anyone may submit the payment, so Licio can pay
  all members out.  Each takes one slot.
- **It creates no money** and each step writes a fixed number of cells.
- **If the chain ever closes**, what is still set aside goes to the room's
  L1 address from its charter, with the treasury.
- **Counsel reads this with TM.0**: it pays members for being members, not
  for posting, and it must not be promised as a return.

## 7. Cells of a step

Besides the nonce, two action budgets, the key and the policy:

| Action | Writes | Reads |
|---|---|---|
| `spend` | two balances, allowance | agent |
| `trade` | two balances, swap pool, round, order, agent | the reserve's other balance |
| `pauseAgent` | agent | room |
| `payShare` | two balances, shares, share taken | the member's role |
| `returnShares` | two balances, shares | |
| `enact` of an agent or a budget | proposal, agent or allowance | |
| `enact` of shares | two balances, proposal, shares | |

A trade touches one cell more than an order.  Four of them in one segment
should take about 120 KB, by the figures of DG.7, whose test cases gain them;
if they do not fit, the refuter's way in several transactions stays.  The
step contracts are at 22.6 and 21.4 KB, and 24 is the limit.  GL.9g frees
part of that; the agent's laws may still need a contract of their own.

## 8. What is proved

In words here.  The exact Lean text goes to the owner on a card before any
proof, as with every packet.

| Theorem | Says |
|---|---|
| `agent_spends_within_budget` (new) | Along any run, and in every period of a budget, what the agent paid from it is no more than the members voted |
| `agent_trades_within_limits` (new) | Every trade was signed by the agent the members named, was within the size they voted, left the amounts they voted, and came no sooner than the interval after the one before |
| `agent_limits_only_by_vote` (new) | The agent's account, its budgets and its limits change only by an enacted proposal |
| `paused_agent_moves_nothing` (new) | Between a pause and its end, no payment and no trade of the room's agent is accepted |
| `share_paid_once` (new) | Of one payment to all members, no member gets two shares |
| `share_always_paid` (new) | Every member who is owed a share can be paid it until the last turn |
| `treasury_outflow_requires_enactment` (changed) | A treasury falls by no more than the enacted payouts, deals and shares, and the agent's payments and trades |
| `exit_claim_sound`, `exit_claim_complete`, `exit_covered` (unchanged text) | The money set aside for members is paid with the treasury |

`verifierPostRootMulti_sound`, `verifierPostRootMulti_complete` and
`verifierAdmissible_iff` keep their text over the longer list of actions.
Three older headlines that spell out the state name the new field.

## 9. One interface for all laws

**Today.**  Rooms, swaps and deals each have a state, actions, a gate, cells
and encodings of their own, and each proof about the whole ledger has a case
for each family.  Deals took about 4,800 lines of Lean without tests.  About
1,600 of them were such cases, spread over nearly 60 files that have nothing to do
with deals.

**Proposed.**  A family of laws becomes a value of one structure:

| Part | Content |
|---|---|
| Records | The type of each cell's content, its key and kind, its encoding, and how to read and write one |
| Laws | For each action: kind, encoding and signed form; the cells it writes and reads; the payment it makes; the rule itself, an ordinary Lean function; the named checks; its events |

The ledger holds the list of families.  Admission, the step verifier, the
cells of a state, the encodings and the proofs about them are written once,
over the list.

**A law sees only what it declares.**  The rule of a new law runs on a state
that holds the declared cells and nothing else, and only the declared
writes are kept.  Two facts that every family proves by hand today follow
for all laws at once: a step leaves undeclared cells alone, and a verifier
that opened the declared cells decides as the ledger does.  I have tried
this part in Lean: both are proved, in 90 lines, and the payment of section
4 is written on top of them.

| A new family adds | Today | With the interface |
|---|---|---|
| Its state, rules and theorems | yes | yes |
| The proofs that it keeps to its cells | about 150 to 270 lines | none |
| Cases in files about the whole ledger | nearly 60 files | its line in the list, and one field of the state |
| Solidity and Rust | yes | yes: the interface is Lean only |

**Existing laws.**  Rooms, swaps and deals keep their rules and their
theorems and move behind the interface with the proofs they have.  No
approved statement changes, no encoding and no root.  This is not the trial
of 2026-12-28, which wrote laws as tables for an interpreter and was
rejected: a rule stays a Lean function.

What is not certain yet is how much of the 1,600 lines goes.  The first unit
moves deals alone and counts.  If less than half goes, the owner hears
before the others move.

## 10. Order of work

| Unit | Content |
|---|---|
| GL.9g | Delete the six action kinds nobody can use, first, so nothing is moved that goes anyway |
| GL.9h (new) | The interface; rooms, swaps and deals behind it |
| GL.9b | The agent, its budgets, its pause |
| GL.9c | Trades |
| GL.9i (new) | The payment to all members |
| GL.9d | The step verifier and admission over all of it |
| GL.9e, GL.9f | Solidity; Rust encoders, indexer, gateway |

The other contract changes that were to come with GL.9 land in the same
change: SQ.9, SQ.10, DG.10, BF.9, BF.10, RX.11a, RX.11b, LI.9 and, for the
indexer, CK.8.  Then the bytecode proofs, a test of the Sepolia steps, and
the deployment (OP.4).

## 11. For Licio (TM.0)

| Question of TM.0 | Answer here |
|---|---|
| Assets | A budget: any asset the bridge carries. Trades: ETH and BOLD, the two in the pool |
| Waiting period and hold | The `delay` and the steward's cancel of the voting rule, as built. A cancelled proposal is not revived: the members vote again, and can replace the steward |
| Who holds the agent's key | Licio's server, one account for each room, able to do nothing beyond the votes |
| Categories | One budget for each, named in Licio, numbered on the ledger |
| Reports | The gateway shows each budget, what is left of its period, and the last trade |

## 12. Amendment text for `GENESIS_PLAN.md`

Added with GL.9b:

> **A room's agent.**  A vote names an account that acts for a room, its
> budgets and its trade limits.  Five laws (`Action` 43 to 47) act under
> them.  The agent's payments and trades are refused beyond the voted
> limits, while the steward has paused it, and after a budget's last turn.
> A vote can also set aside one equal share for each member counted at its
> opening; each is paid once, and the rest returns to the treasury.
