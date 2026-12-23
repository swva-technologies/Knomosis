<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Governance laws for Licio rooms: design (GL.0)

Remediation-plan unit GL.0 (`docs/planning/remediation_plan.md` §9.6).
It fixes the state, the laws, the tally and the cells before any Lean
is written.  It starts from the action mapping
(`docs/planning/licio_action_mapping.md`) and answers the five questions
that page left open.  The statements are in
`docs/planning/statements/sp2g.md`.

## 1. In one paragraph

A room is a record on the ledger: who keeps its member list, who its
steward is, the hash of its charter, its voting rules and where its money
goes if the chain ever stops.  Members open proposals and vote, one member
one vote.  A proposal names its exact effect when it opens.  Once the
vote has closed and a waiting time has passed, anyone may enact it, and
the ledger checks the count and applies that effect once.  Nothing else
can move a room's treasury, change its charter or replace its steward.

## 2. Decisions

| Question | Decision | Why |
|---|---|---|
| Where the state lives | A new `ExtendedState` component, `governance`, with four cell kinds of its own | An empty component has no cell, so every root before the first room is unchanged |
| Time | Voting windows are counted in turns.  The turn of a step is its log position divided by the fixed number of slots in a turn | The ledger has no clock, and nobody who orders actions may stretch or shorten a vote.  Turns have a fixed length on L1 and every slot of a turn takes a position, used or not (§2.3 of the plan) |
| Vote weight | One member, one vote | It is Licio's default.  A weight would have to be proved at the moment of voting.  A room that picks a weighted model keeps its votes off the ledger, and then has no on-ledger treasury |
| Who may vote | A member whose role was written in a turn before the proposal opened | Nobody can be added to swing a vote that is already open.  The number of members is copied into the proposal, so later joins and departures do not move the quorum |
| Who writes roles | The room's registrar, an account named when the room opens and changed only by a vote | Licio's identity check decides who is eligible, and the ledger sees only the role.  The steward does not hold this power: one key that could both admit voters and stop votes would control the room |
| What the steward can do | Cancel an open or passed proposal before it is enacted, except one that replaces the steward or the registrar | Licio's rule is that the steward validates and never authors.  Without the exception a steward could make the seat permanent |
| Ratifying and executing | One law, `enact`, instead of the four in the plan (`ratify`, `updateCharter`, `rotateSteward`, `executePayout`) | The effect is fixed when the proposal opens, so a separate ratification would only store a verdict that `enact` can read from the counters.  One law means one gate, one verifier arm and one proof |
| N-of-M approval | No law of its own.  The members are the signers and the rule's `minApprovals` is N | A quorum of N is not that rule: abstentions count toward it, so one approval and two abstentions would pay out of a 2 of 3 room (GL.8) |
| Bounties | The room treasury holds them; which bounty a payment funds stays in Licio | An account per bounty would add a law and prove nothing new |
| Expiry | No field here.  SQ.8a gives every signed action a last turn, and a proposal has its own closing turns | One expiry rule for all actions |
| Exit address | A field of the room record, changed by a charter proposal | BF.8a pays a room's treasury there if the chain cannot settle (§3.1 of the plan) |

## 3. State

```lean
structure VoteRule where
  quorumBps    : UInt64  -- of the members counted at opening; at most 10,000
  thresholdBps : UInt64  -- of approve + reject; at most 10,000
  minApprovals : UInt64  -- approvals it takes, however few the members
  window       : UInt64  -- turns the vote stays open; at least 1
  delay        : UInt64  -- turns between closing and the first enactment
  grace        : UInt64  -- turns in which it may be enacted; at least 1

structure Room where
  registrar   : ActorId
  steward     : ActorId
  charterHash : ByteArray      -- 32 bytes
  exitAddress : EthAddress
  members     : UInt64         -- how many roles are held now
  charterRule : VoteRule       -- charter and officer proposals
  payoutRule  : VoteRule       -- payouts

inductive Effect
  | charter  (charterHash : ByteArray) (exitAddress : EthAddress)
             (charterRule payoutRule : VoteRule)
  | officers (registrar steward : ActorId)
  | payout   (resource : ResourceId) (recipient : ActorId) (amount : Amount)

inductive Outcome | pending | enacted | cancelled

structure Proposal where
  effect    : Effect
  rule      : VoteRule         -- copied at opening
  opened    : UInt64           -- turn
  electorate : UInt64          -- `members` at opening
  approve   : UInt64
  reject    : UInt64
  abstain   : UInt64
  outcome   : Outcome
```

| Cell | Kind | Key | Value |
|---|---|---|---|
| `room room` | 15 | `(room, 0)` | the `Room` record |
| `role room actor` | 16 | `(room, actor)` | the turn the role was written |
| `proposal room n` | 17 | `(room · 2^64 + n, 0)` | the `Proposal` record |
| `vote room n voter` | 18 | `(room · 2^64 + n, voter)` | the choice |

Room and proposal numbers are chosen by the signer and have to be unused.
A counter would make a cell's key depend on the state, as a withdrawal's
does, for no benefit.  Room, proposal and vote cells are never deleted.

**The treasury is an account that has no key.**  Room `r`, below `2^63`,
owns account `2^63 + r`.  No law writes a key for an account at or above
`2^63`, so nobody can ever sign for one.  That replaces a policy row per
room, which a table of fixed size could not hold.

**Bounds.**  Every field is a fixed-width number, a 32-byte hash or a
20-byte address, so nothing here can grow with use.  `members` and the
three counters rise by one per step, which bounds them the way
`expectsNonce_le_of_reachableIn` bounds a nonce.  The longest action,
`propose` with a charter effect, is under 250 bytes.

## 4. Laws

One function, `RoomAction.apply` (`LegalKernel/Governance/Action.lean`),
holds all six: the rooms after the action, or `none` where it does not
apply.  They act on the rooms and not on balances, so they are not Lex
laws; a payout's transfer is the existing one.  `now` is the turn of the
step.

| Action | Index | Signer | Applies only if | Effect |
|---|---|---|---|---|
| `openRoom room registrar steward charterHash exitAddress charterRule payoutRule` | 26 | anyone | `room < 2^63` is unused; both rules are in range | writes the room, with no members |
| `setRole room actor member` | 27 | the registrar | the role changes: granted to a non-member or taken from a member | writes or clears the role, and moves `members` by one |
| `propose room n effect` | 28 | a member | `n` is unused; the effect's rules are in range | writes the proposal, with zero counters |
| `castVote room n choice` | 29 | a member | role written before `opened`; pending; `now < opened + window`; no vote yet | writes the vote, adds one to a counter |
| `cancelProposal room n` | 30 | the steward | pending; the effect is not `officers` | outcome becomes `cancelled` |
| `enact room n effect` | 31 | anyone | pending; `effect` is the proposal's; the tally passes; `now` lies in the enactment turns; a payout's treasury holds the amount | applies the effect; outcome becomes `enacted` |

The enactment turns start at `opened + window + delay` and there are
`grace` of them.  After that a proposal can never be enacted, so an old
one cannot surface months later against a treasury that has since grown.

`enact` repeats the effect because a step's write set must follow from
its action: a payout writes two balances, a charter change writes the
room.  The gate compares it with the stored one, so the signer chooses
nothing.

**Tally.**  It passes when all three hold, in exact integers:

- `10000 · (approve + reject + abstain) ≥ quorumBps · electorate`
- `10000 · approve > thresholdBps · (approve + reject)`
- `approve ≥ minApprovals`

The first two are Licio's bars (`packages/governance/src/proposal-tally.ts`): the
quorum counts everybody who voted, the threshold is strict and ignores
abstentions, and nothing is decided before the deadline.  The third is a
number of people, not a share, and is not lowered when members leave: a
room with fewer members than its rule asks for passes nothing until the
registrar admits some.  A vote nobody
took part in fails the second line whatever the rules say.

An action that does not apply is refused by the runtime, and is a no-op
in the fault proof, nonce and budget included, like every other
inadmissible action.

**Events.**  `roomOpened` 25, `roleSet` 26, `proposalOpened` 27,
`voteCast` 28, `proposalCancelled` 29, `proposalEnacted` 30.  A payout
emits the usual balance changes as well.

## 5. Where the check runs

`nextGovernance now action signer rooms`
(`LegalKernel/Authority/GovernanceGate.lean`) is to the rooms what
`nextBudgets` is to the budgets: the state after the action, or `none`
where the ledger refuses it.  `apply_bridge_admissible_with_budget` runs
both.  It also refuses every other action that would take money from a
treasury or write its key, so a treasury's safety rests on no policy.
`enact` with a payout is a transfer out of the treasury, so the balance
check, the supply class and every conservation theorem are the existing
ones.  The laws check the signer themselves, so the policy table needs no
rule for these kinds.  `Action.fieldsBounded` gains their widths.

The dispute verifier needs no second copy of any of this:
`derivedCellValue` runs `nextGovernance` on the opened cells.

| Action | Writes, besides nonce and budget | Reads, besides the action cost, key and policy |
|---|---|---|
| `openRoom` | room | |
| `setRole` | room, role | |
| `propose` | proposal | room, the signer's role |
| `castVote` | proposal, vote | the signer's role |
| `cancelProposal` | proposal | room |
| `enact` payout | proposal, two balances | |
| `enact` charter or officers | proposal, room | |

The widest is eight cells, inside today's limit of 32 and below the
widest existing action, so the size of a dispute does not grow.
`enact` needs no room for a payout because the treasury account follows
from the room number and the proposal holds its own rule.

## 6. What is proved

`docs/planning/statements/sp2g.md` holds the statements:
`vote_counted_once`, `tally_eq_votes_cast`, `enacted_requires_quorum` and
`treasury_outflow_requires_enactment`.  `verifierPostRootMulti_sound` and
`verifierPostRootMulti_complete` keep their approved text over the longer
action list; `verifierAdmissible_iff` gains the log position, which gives
the turn (GL.4b).

## 7. What a room still trusts

- **The registrar decides who votes.**  A dishonest one can admit
  accounts of its own and win a later vote.  It cannot do so for a vote
  that is already open, every role it writes is public, the steward can
  cancel a payout such a vote passes, and the members can replace it.
  `TRUST_MODEL.md` says so too.
- **Votes are public.**  The ledger is data on L1, so how an account
  voted can be read by anyone, for good.  Licio must say so before a
  member signs a vote.  Hiding the choice would need a different tally
  and is not planned.
- **Steward elections stay in Licio.**  The ledger sees their result as
  an `officers` proposal the members confirm.

## 8. Plan changes that follow

- GL.1b builds `openRoom`, `setRole`, `propose` and `castVote`; GL.1c
  builds `cancelProposal` and `enact`.
- GL.2a's `ratified_requires_quorum` becomes `enacted_requires_quorum`;
  GL.2b's `treasury_outflow_requires_ratification` becomes
  `treasury_outflow_requires_enactment`.
- GL.3 loses the treasury's policy row, which the missing key replaces.
- DA.1a must give every slot of a turn a position, empty ones included.
  Until then a turn is counted from the actions logged, which is enough
  for tests.

## 9. Amendment text for `GENESIS_PLAN.md`

Added as §8.11 with GL.1a:

> **Governed rooms.**  `ExtendedState.governance` holds rooms, member
> roles, proposals and votes.  Six laws (`Action` 26 to 31) act on it.  A
> proposal states its effect when it is opened, copies the number of
> members and the voting rule in force, and is enacted at most once, by
> anyone, after its window and delay have passed and its counters meet
> the quorum, the threshold and the least number of approvals.  Tallies are counters, so every law
> writes a number of cells its action fixes and every governance step can
> be disputed.  A room's treasury is an account no key can ever be
> written for, and `enact` is the only law that debits it.  Time is the
> turn of the step's log position.
