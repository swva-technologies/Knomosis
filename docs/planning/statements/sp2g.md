<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Statement packet SP2g: governance laws

Remediation plan §4.3, unit GL.0.  The design is
`docs/planning/governance_laws_design.md`.  The definitions and proofs are
in `LegalKernel/Runtime/GovernanceReachable.lean`.

## Review record

`status:` is `proposed` until a statement reviewer signs an entry off.

- **2026-12-23.**  The owner approved the packet's four entries as written.
- **2026-12-23, amendments, approved by the owner.**  The proofs changed two
  entries.  `vote_counted_once` holds from any state, so it loses
  `h_empty`.  `treasury_outflow_requires_enactment` loses `h_keyless`,
  because the laws refuse an action that names a treasury whether or not
  somebody has its key; and it gains `h_room`, without which it is false:
  a number from 2^63 up belongs to no room, and its treasury would be
  another room's.

## What the reviewer is asked

1. All four are about whole runs of the runtime: `runtimeFold` gives the
   state a submission list reaches and `runtimeFoldLogged` the actions it
   accepted, as in `nonce_never_reused`.  All but the first start from a
   state with no room in it.
2. `treasury_outflow_requires_enactment` needs no assumption about the
   policy table, nor about keys: `treasury_keyless` says separately that
   no run writes a treasury's key.
3. Nothing here says the voters were the right people.  Who holds a role
   is the registrar's decision, and the design note says so.

### `vote_counted_once`
status: approved · unit: GL.2a · headline

```lean
theorem vote_counted_once (cfg : RuntimeConfig) (p : ReplayPoint) (log : List SignedAction) :
    ((runtimeFoldLogged cfg p log).filterMap ballotKey).Nodup
```

`ballotKey` is `(room, proposal, signer)` for a `castVote` and `none` for
every other action.

### `tally_eq_votes_cast`
status: approved · unit: GL.2a · headline

```lean
theorem tally_eq_votes_cast (cfg : RuntimeConfig) (p : ReplayPoint) (log : List SignedAction)
    (h_empty : p.state.governance = .empty) {room : RoomId} {n : ProposalId} {pr : Proposal}
    (h_pr : (runtimeFold cfg p log).state.governance.proposal? room n = some pr) (c : Choice) :
    pr.count c = ((runtimeFoldLogged cfg p log).filter (isBallot room n c)).length
```

### `enacted_requires_quorum`
status: approved · unit: GL.2a, GL.8 · headline

```lean
theorem enacted_requires_quorum (cfg : RuntimeConfig) (p : ReplayPoint) (log : List SignedAction)
    (h_empty : p.state.governance = .empty) {room : RoomId} {n : ProposalId} {pr : Proposal}
    (h_pr : (runtimeFold cfg p log).state.governance.proposal? room n = some pr)
    (h_enacted : pr.outcome = .enacted) :
    pr.rule.quorumBps.toNat * pr.electorate.toNat
        ≤ 10000 * (pr.count .approve + pr.count .reject + pr.count .abstain) ∧
      pr.rule.thresholdBps.toNat * (pr.count .approve + pr.count .reject)
        < 10000 * pr.count .approve ∧
      pr.rule.minApprovals.toNat ≤ pr.count .approve
```

GL.8 added the last clause, approved on 2026-12-23.

### `treasury_outflow_requires_enactment`
status: approved · unit: GL.2b · headline

```lean
theorem treasury_outflow_requires_enactment (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List SignedAction) (h_empty : p.state.governance = .empty)
    (room : RoomId) (h_room : room < firstTreasury) (r : ResourceId) :
    let paid := (runtimeFoldLogged cfg p log).filterMap (payoutFrom room r)
    getBalance p.state.base r (treasuryOf room)
        ≤ getBalance (runtimeFold cfg p log).state.base r (treasuryOf room)
          + (paid.map Prod.snd).sum ∧
      (paid.map Prod.fst).Nodup ∧
      ∀ x ∈ paid, ∃ pr, (runtimeFold cfg p log).state.governance.proposal? room x.1 = some pr ∧
        pr.outcome = .enacted
```

`payoutFrom room r` is `(proposal, amount)` for an `enact` of a payout of
`r` from that room.  With `enacted_requires_quorum`, every such proposal
passed its vote.

- **Witness, for all four.**  A run with three voters, one enacted
  payout, a second attempt at it and a late vote
  (`Meta/GovernanceWitnesses.lean`).
- **Consumers.**  GL.3, GL.4b and BF.8a, which pays a room's treasury to
  its exit address.

## Older headlines whose statement changed

Their full text is in `headlines.md`.  The owner approved all three on
2026-12-23.

| Headline | Change |
|---|---|
| `Authority.localPolicy_meta_action_independent` | The state it spells out has one more field, the rooms |
| `FaultProof.apply_bridge_admissible_with_budget_eq` | `budgetGateAdmits es st` becomes `stepGatesAdmit es st idx`, which also asks that the rooms accept the action at its log position |
| `FaultProof.verifierAdmissible_iff` | The verifier takes the log position, which gives the turn; same gate on the right |
