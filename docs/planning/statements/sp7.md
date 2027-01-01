<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Statement packet SP7: a room's agent, and a payment to all its members

Remediation plan §4.3 and §9.6, units GL.9b, GL.9c and GL.9i; design note
`docs/planning/agent_laws_design.md` §8.  The proofs are
`LegalKernel/Runtime/AgentReachable.lean` and `SharesReachable.lean`.

## Review record

Approved by the owner on 2027-01-01.

## The words the statements use

- `cfg`, `p`, `log`: the deployment's settings, where a run begins, and the
  slots it is given.  The theorems hold for every one of them, so also for a
  log written by somebody who attacks the room.
- `runtimeFoldPlaced cfg p log`: the actions the run **accepted**, each with its
  position.  `runtimeFoldLogged` is the same without positions, and
  `runtimeFold` is where the run ends: its state, and the next position.
- A **turn** is 3,272 positions: `position / slotsPerTurn`.
- `before ++ (voted, vote) :: after`: cut that list at any one action.  `voted`
  is its position and `after` is everything accepted later.
- `.idx ≤ 2 ^ 64`: the run's positions fit in the ledger's numbers.  At one turn
  in six minutes that lasts for over 60 billion years.
- `p.state.laws = ∅`: the run starts before any room has an agent, a budget or
  a payment to all members.

What the statements read off an action:

| Function | Gives |
|---|---|
| `agentVote room` | the account and the trade limits, if it enacts a new agent for `room` |
| `budgetVote room number` | the terms, if it enacts that budget |
| `budgetPayment room number` | the kind of money, the recipient and the amount, if it pays from that budget |
| `isTrade room` | whether it is a trade for `room` |
| `pauseOf room` | `true` if it stops the agent, `false` if it lets it go on |
| `sharesVote room` | number, kind of money, one share, how many, and for how many turns, if it enacts a payment to all members |
| `sharePaid room` | the member, if it pays a member's share |

## GL.9: six new statements

### `agent_limits_only_by_vote`
status: approved (2027-01-01) · unit: GL.9 · headline: Only a vote sets a room's agent and its limits

The agent's account and its trade limits are at all times those of the last
vote on the agent. Each budget's terms are those of the last vote on that
budget, and there is none if that vote allows 0 a period. And every vote that
was enacted is a proposal of that room with exactly that effect, which passed
(`enacted_requires_quorum` says what that takes).

```lean
theorem agent_limits_only_by_vote (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (h_empty : p.state.laws = ∅) (room : RoomId) :
    let done := runtimeFoldLogged cfg p log
    let es := (runtimeFold cfg p log).state
    (es.laws.get? (.agent room)).map (fun g => (g.account, g.trades)) =
        (done.filterMap (agentVote room)).getLast? ∧
      (∀ number, (es.laws.get? (.allowance room number)).map (·.terms) =
        (done.filterMap (budgetVote room number)).getLast?.filter (·.perPeriod ≠ 0)) ∧
      ∀ st ∈ done, ∀ n effect, st.action = .room (.enact room n effect) →
        ∃ pr, es.governance.proposal? room n = some pr ∧ pr.effect = effect ∧
          pr.outcome = .enacted
```

### `agent_spends_within_budget`
status: approved (2027-01-01) · unit: GL.9 · headline: An agent never pays more than its budget allows

Take any enacted vote on a budget and everything after it until the next vote
on the same budget. Every payment from it is in the kind of money and to the
recipient that were voted, is no larger than one payment may be, and comes no
later than the last turn. And in every period, counted from the turn of the
vote, all payments together are no more than a period allows.

```lean
/-- The turns from one position to another. -/
def turnsSince (from_ to : Nat) : Nat := to / slotsPerTurn - from_ / slotsPerTurn

/-- What was paid from a budget in one of its periods, which follow one another
    from the vote at position `voted`. -/
def paidInPeriod (room : RoomId) (number : UInt64) (voted : Nat) (terms : AllowanceTerms)
    (period : Nat) (after : List (Nat × LedgerAction)) : Nat :=
  (after.map fun e =>
    if turnsSince voted e.1 / terms.period.toNat = period then
      (budgetPayment room number e.2).elim 0 (·.2.2)
    else 0).sum

theorem agent_spends_within_budget (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64)
    {room : RoomId} {number : UInt64} {before after : List (Nat × LedgerAction)} {voted : Nat}
    {vote : LedgerAction} {terms : AllowanceTerms}
    (h_run : runtimeFoldPlaced cfg p log = before ++ (voted, vote) :: after)
    (h_vote : budgetVote room number vote = some terms)
    (h_last : ∀ e ∈ after, budgetVote room number e.2 = none) :
    (∀ e ∈ after, ∀ r to x, budgetPayment room number e.2 = some (r, to, x) →
      r = terms.resource ∧ (terms.recipient = 0 ∨ to = terms.recipient) ∧
        x ≤ terms.perPayment ∧ e.1 / slotsPerTurn ≤ terms.last.toNat) ∧
    ∀ period, paidInPeriod room number voted terms period after ≤ terms.perPeriod
```

### `agent_trades_within_limits`
status: approved (2027-01-01) · unit: GL.9 · headline: Every trade for a room is the agent's, within what was voted

Whenever a trade for a room is accepted, whoever signed it is the agent that
the last vote named; it sells no more than that vote allows at once; it leaves
in the treasury what that vote keeps; and it comes at least the voted number
of turns after every earlier trade of the room.

```lean
theorem agent_trades_within_limits (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (h_empty : p.state.laws = ∅) {room : RoomId}
    {pos : Nat} (h_pos : (runtimeFold cfg p log).idx ≤ pos) (h_fits : pos < 2 ^ 64)
    {st : LedgerAction} {es' : ExtendedState}
    (hok : runtimeStep cfg (runtimeFold cfg p log).state pos st = .ok es')
    {round : Swaps.RoundId} {resource : ResourceId} {amount minOut : Amount}
    (h_trade : st.action = .agent (.trade room round resource amount minOut)) :
    ∃ trades, ((runtimeFoldLogged cfg p log).filterMap (agentVote room)).getLast? =
        some (st.signer, trades) ∧
      amount ≤ (trades.of resource).1 ∧
      (trades.of resource).2 ≤ getBalance es'.base resource (treasuryOf room) ∧
      ∀ e ∈ runtimeFoldPlaced cfg p log, isTrade room e.2 →
        e.1 / slotsPerTurn + trades.interval.toNat ≤ pos / slotsPerTurn
```

### `paused_agent_moves_nothing`
status: approved (2027-01-01) · unit: GL.9 · headline: A stopped agent pays and trades nothing

If the last pause action accepted for a room stopped its agent, the next
accepted action, whatever it is and whoever signed it, is no trade for the
room and no payment from any of its budgets. A vote for a new agent does not
end the pause.

```lean
theorem paused_agent_moves_nothing (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (h_empty : p.state.laws = ∅) {room : RoomId}
    (h_stopped : ((runtimeFoldLogged cfg p log).filterMap (pauseOf room)).getLast? = some true)
    {pos : Nat} {st : LedgerAction} {es' : ExtendedState}
    (hok : runtimeStep cfg (runtimeFold cfg p log).state pos st = .ok es') :
    isTrade room st = false ∧ ∀ number, budgetPayment room number st = none
```

### `share_paid_once`
status: approved (2027-01-01) · unit: GL.9 · headline: No member gets two shares of one payment

Take any enacted payment to all members and everything after it until the
room's next one. The list of members who were paid names nobody twice.

```lean
theorem share_paid_once (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    {room : RoomId} {before after : List (Nat × LedgerAction)} {voted : Nat} {vote : LedgerAction}
    (h_run : runtimeFoldPlaced cfg p log = before ++ (voted, vote) :: after)
    (h_vote : (sharesVote room vote).isSome)
    (h_last : ∀ e ∈ after, sharesVote room e.2 = none) :
    (after.filterMap (sharePaid room ·.2)).Nodup
```

### `share_always_paid`
status: approved (2027-01-01) · unit: GL.9 · headline: Every member who is owed a share can be paid it

Take the same stretch of a run. Whoever was a member before the proposal
opened, still is, and was not paid yet, can be paid in every turn up to the
last one that was voted: the ledger's rule accepts that payment from any
sender, a share is more than 0, and the money for it is set aside. Like any
payment it still needs a valid signature or a place in L1's queue, and a
recipient whose balance does not overflow.

```lean
/-- The account joined the room before that turn and is still a member. -/
def JoinedBefore (g : GovernanceState) (room : RoomId) (opened : Turn) (a : ActorId) : Prop :=
  ∃ joined, g.role? room a = some joined ∧ joined < opened

theorem share_always_paid (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64) (h_laws : p.state.laws = ∅)
    (h_rooms : p.state.governance = .empty)
    {room : RoomId} {before after : List (Nat × LedgerAction)} {voted : Nat} {vote : LedgerAction}
    {n : ProposalId} {resource : ResourceId} {each : Amount} {count window : UInt64}
    (h_run : runtimeFoldPlaced cfg p log = before ++ (voted, vote) :: after)
    (h_vote : sharesVote room vote = some (n, resource, each, count, window))
    (h_last : ∀ e ∈ after, sharesVote room e.2 = none) :
    let es := (runtimeFold cfg p log).state
    ∃ pr, es.governance.proposal? room n = some pr ∧
      ∀ member, JoinedBefore es.governance room pr.opened member →
        member ∉ after.filterMap (sharePaid room ·.2) →
        ∀ now : Turn, (runtimeFold cfg p log).idx / slotsPerTurn ≤ now.toNat →
          now.toNat ≤ voted / slotsPerTurn + window.toNat → ∀ signer,
          (nextLaws now (.agent (.payShare room member resource each)) signer es.base
            es.records).isSome ∧
          0 < each ∧ each ≤ getBalance es.base resource (setAsideOf room)
```

## GL.9: four changed statements

### `treasury_outflow_requires_enactment`
status: approved (2027-01-01) · unit: GL.9 · headline: Only an enacted payout and the room's agent take money from a treasury

An agent can now take money from a treasury too.  The right side gains
`taken.sum`, what the agent paid and traded; how much that can be is what the
statements above say.  `paid` now includes payments to all members.  The rest
is as it was.

```lean
theorem treasury_outflow_requires_enactment (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (h_empty : p.state.governance = .empty)
    (room : RoomId) (h_room : room < firstTreasury) (r : ResourceId) :
    let paid := (runtimeFoldLogged cfg p log).filterMap (payoutFrom room r)
    let taken := (runtimeFoldLogged cfg p log).filterMap (agentTakes room r)
    getBalance p.state.base r (treasuryOf room)
        ≤ getBalance (runtimeFold cfg p log).state.base r (treasuryOf room)
          + ((paid.map Prod.snd).sum + taken.sum) ∧
      (paid.map Prod.fst).Nodup ∧
      ∀ x ∈ paid, ∃ pr, (runtimeFold cfg p log).state.governance.proposal? room x.1 = some pr ∧
        pr.outcome = .enacted
```

### `localPolicy_meta_action_independent`, `queued_ignores_nonce`, `queued_needs_no_budget`
status: approved (2027-01-01) · unit: GL.9 · headlines

These three spell out every field of the ledger's state, and the state has the
new field `laws`, in which the agents, budgets and shares lie.  They name it,
unchanged, like the others.  Nothing else in them differs.
