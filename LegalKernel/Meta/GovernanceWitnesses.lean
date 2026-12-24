-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Meta.Vacuity
import LegalKernel.Runtime.GovernanceReachable

/-!
# LegalKernel.Meta.GovernanceWitnesses — a room pays someone

Remediation plan GL.2, statements in `docs/planning/statements/sp2g.md`:
the witnesses of the four room theorems.

One run serves all four.  Turn 0: room 1 opens and its registrar admits
members 7, 8, 9 and 10.  Turn 1: member 7 proposes to pay account 9 forty
units out of the treasury's hundred; 7 and 8 approve and 9 rejects, and a
second vote by 7 is refused.  Turn 2: the vote of 10 is too late, the payout
is enacted, and a second enactment is refused.
-/

namespace LegalKernel
namespace Meta

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Governance
open LegalKernel.Runtime

/-! ## The run -/

/-- Every signature verifies and nobody is restricted. -/
def roomCfg : RuntimeConfig :=
  { verify := fun _ _ _ => true, policy := .unrestricted, deploymentId := .empty }

/-- The key every account here signs with. -/
def roomKey : PublicKey := ⟨#[1]⟩

/-- Accounts 7 to 10 have keys, and the treasury of room 1 holds
    100 units of resource 0. -/
def roomGenesis : ExtendedState :=
  { ExtendedState.empty with
    registry := (((KeyRegistry.empty.register 7 roomKey).register 8 roomKey).register 9
      roomKey).register 10 roomKey
    actionCost := 0
    base := setBalance ExtendedState.empty.base 0 (treasuryOf 1) 100 }

/-- Three of five must vote and most approve; one turn to vote in, and the
    next to enact in. -/
def roomRule : VoteRule :=
  { quorumBps := 6000, thresholdBps := 5000, minApprovals := 1, window := 1, delay := 0, grace := 1 }

/-- Forty units of resource 0 for account 9. -/
def roomPayout : Effect := .payout 0 9 40

/-- A room action, signed. -/
private def signed (a : RoomAction) (signer : ActorId) (nonce : Nat) : LedgerAction :=
  ⟨.room a, signer, .signed nonce default⟩

/-- The run.  The room opens and its members join at the end of turn 0,
    vote in turn 1, account 7 twice, and enact in turn 2, where the late
    vote and the second enactment are refused. -/
def roomLog : List (Nat × LedgerAction) :=
  [ (3267, signed (.openRoom 1 7 8 ⟨Array.replicate 32 0⟩ ⟨1, by decide⟩ roomRule roomRule) 7 0),
    (3268, signed (.setRole 1 7 true) 7 1),
    (3269, signed (.setRole 1 8 true) 7 2),
    (3270, signed (.setRole 1 9 true) 7 3),
    (3271, signed (.setRole 1 10 true) 7 4),
    (3272, signed (.propose 1 0 roomPayout) 7 5),
    (3273, signed (.castVote 1 0 .approve) 7 6),
    (3274, signed (.castVote 1 0 .approve) 7 7),
    (3275, signed (.castVote 1 0 .approve) 8 0),
    (3276, signed (.castVote 1 0 .reject) 9 0),
    (6544, signed (.castVote 1 0 .approve) 10 0),
    (6545, signed (.enact 1 0 roomPayout) 9 1),
    (6546, signed (.enact 1 0 roomPayout) 9 2) ]

/-- The start of the run. -/
def roomStart : ReplayPoint := ⟨0, roomGenesis⟩

/-- **The run enacts the payout.** -/
theorem roomLog_enacts : ∃ pr,
    (runtimeFold roomCfg roomStart roomLog).state.governance.proposal? 1 0 = some pr ∧
      pr.outcome = .enacted := by
  have : ((runtimeFold roomCfg roomStart roomLog).state.governance.proposal? 1 0).map
      (·.outcome) = some .enacted := by decide +kernel
  simpa using this

/-! ## The witnesses -/

/-- The enacted payout. -/
@[witness_for enacted_requires_quorum]
theorem enacted_requires_quorum_witness : witness_type% enacted_requires_quorum :=
  have ⟨_, h_pr, h_enacted⟩ := roomLog_enacts
  ⟨roomCfg, roomStart, roomLog, rfl, 1, 0, _, h_pr, h_enacted, trivial⟩

/-- The enacted payout and the approvals it had. -/
@[witness_for tally_eq_votes_cast]
theorem tally_eq_votes_cast_witness : witness_type% tally_eq_votes_cast :=
  have ⟨_, h_pr, _⟩ := roomLog_enacts
  ⟨roomCfg, roomStart, roomLog, rfl, 1, 0, _, h_pr, .approve, trivial⟩

/-- The run, whose second vote by account 7 is refused. -/
@[witness_for vote_counted_once]
theorem vote_counted_once_witness : witness_type% vote_counted_once :=
  ⟨roomCfg, roomStart, roomLog, trivial⟩

/-- The run, whose room pays out of its treasury once. -/
@[witness_for treasury_outflow_requires_enactment]
theorem treasury_outflow_requires_enactment_witness :
    witness_type% treasury_outflow_requires_enactment :=
  ⟨roomCfg, roomStart, roomLog, rfl, 1, by decide, 0, trivial⟩

end Meta
end LegalKernel
