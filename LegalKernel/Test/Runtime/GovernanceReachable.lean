-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Meta.GovernanceWitnesses
import LegalKernel.Meta.HashWitnesses
import LegalKernel.Runtime.GovernanceReachable
import LegalKernel.Test.Framework

/-!
# LegalKernel.Test.Runtime.GovernanceReachable — a room's run

Runs `Meta.roomLog`, the run that witnesses the GL.2 theorems, and reads
off what each theorem says of it: whose votes were logged, what the
tallies are, and what left the treasury.  Pins the statements.
-/

namespace LegalKernel.Test.Runtime.GovernanceReachable

open LegalKernel.Authority
open LegalKernel.Governance
open LegalKernel.Meta
open LegalKernel.Runtime
open LegalKernel.Test

/-- What the run logs and where it ends. -/
def run : TestCase := {
  name := "a room's run logs each vote once and pays once"
  body := do
    let logged := runtimeFoldLogged roomCfg roomStart roomLog
    let final := (runtimeFold roomCfg roomStart roomLog).state
    assertEq (roomLog.length - 3) logged.length "all but the second vote, the late one and the repeat"
    assertEq [(1, 0, 7), (1, 0, 8), (1, 0, 9)] (logged.filterMap ballotKey) "ballots"
    let some pr := final.governance.proposal? 1 0 | throw <| IO.userError "no proposal"
    for (c, votes) in [(Choice.approve, 2), (.reject, 1), (.abstain, 0)] do
      assertEq votes (pr.count c) "tally"
      assertEq votes (logged.filter (isBallot 1 0 c)).length "votes logged"
    assertThat (pr.outcome = .enacted) "enacted"
    assertEq [(0, 40)] (logged.filterMap (payoutFrom 1 0)) "one payout"
    assertEq [] (logged.filterMap (payoutFrom 1 1)) "none of another resource"
    assertEq [] (logged.filterMap (payoutFrom 2 0)) "none from another room"
    assertEq 60 (getBalance final.base 0 (treasuryOf 1)) "the treasury"
    assertEq 40 (getBalance final.base 0 9) "the recipient"
}

/-- Nothing but a payout reaches a treasury, and nobody gets its key. -/
def treasuryClosed : TestCase := {
  name := "no other action takes from a treasury or writes its key"
  body := do
    let t := treasuryOf 1
    for action in [Action.transfer 0 t 7 1, .withdraw 0 t 1 Bridge.EthAddress.zero 2,
        .replaceKey t .empty] do
      let st : SignedAction := ⟨action, 7, 0, default, {}⟩
      assertEq 0 (runtimeFoldLogged roomCfg ⟨0, roomGenesis⟩ [(0, st)]).length s!"kind {action.tag}"
    -- The control: the same transfer into the treasury is accepted.
    let genesis := { roomGenesis with base := setBalance roomGenesis.base 0 7 5 }
    let payment : LedgerAction := ⟨.transfer 0 7 t 1, 7, .signed 0 default⟩
    assertEq 1 (runtimeFoldLogged roomCfg ⟨0, genesis⟩ [(0, payment)]).length "a payment into it"
}

/-- The steps the verifier's witnesses are about take effect: neither is
    one the rooms refuse. -/
def witnessSteps : TestCase := {
  name := "the verifier's witnesses are a counted vote and a paid payout"
  body := do
    let voted := FaultProof.stepFunction (Witnesses.oneRoom 0) Witnesses.oneVote slotsPerTurn
    assertEq (some 1) ((voted.governance.proposal? 1 0).map (·.approve)) "the vote"
    let paid := FaultProof.stepFunction (Witnesses.oneRoom 1) Witnesses.onePayout (2 * slotsPerTurn)
    assertEq 30 (getBalance paid.base 1 8) "the payout"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "GL.2, GL.3: API stability"
  body := do
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)),
        ((runtimeFoldLogged cfg p log).filterMap ballotKey).Nodup := @vote_counted_once
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)),
        p.state.governance = .empty → ∀ {room : RoomId} {n : ProposalId} {pr : Proposal},
        (runtimeFold cfg p log).state.governance.proposal? room n = some pr → ∀ c : Choice,
        pr.count c = ((runtimeFoldLogged cfg p log).filter (isBallot room n c)).length :=
      @tally_eq_votes_cast
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)),
        p.state.governance = .empty → ∀ {room : RoomId} {n : ProposalId} {pr : Proposal},
        (runtimeFold cfg p log).state.governance.proposal? room n = some pr →
        pr.outcome = .enacted →
        pr.rule.quorumBps.toNat * pr.electorate.toNat
            ≤ 10000 * (pr.count .approve + pr.count .reject + pr.count .abstain) ∧
          pr.rule.thresholdBps.toNat * (pr.count .approve + pr.count .reject)
            < 10000 * pr.count .approve ∧
          pr.rule.minApprovals.toNat ≤ pr.count .approve := @enacted_requires_quorum
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)),
        p.state.governance = .empty → ∀ room : RoomId, room < firstTreasury → ∀ r : ResourceId,
        let paid := (runtimeFoldLogged cfg p log).filterMap (payoutFrom room r)
        let taken := (runtimeFoldLogged cfg p log).filterMap (agentTakes room r)
        getBalance p.state.base r (treasuryOf room)
            ≤ getBalance (runtimeFold cfg p log).state.base r (treasuryOf room)
              + ((paid.map Prod.snd).sum + taken.sum) ∧
          (paid.map Prod.fst).Nodup ∧
          ∀ x ∈ paid, ∃ pr,
            (runtimeFold cfg p log).state.governance.proposal? room x.1 = some pr ∧
            pr.outcome = .enacted := @treasury_outflow_requires_enactment
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)) (room : RoomId),
        p.state.registry[treasuryOf room]? = none →
        (runtimeFold cfg p log).state.registry[treasuryOf room]? = none := @treasury_keyless
    pure ()
}

/-- The room-run tests. -/
def tests : List TestCase := [run, treasuryClosed, witnessSteps, apiPins]

end LegalKernel.Test.Runtime.GovernanceReachable
