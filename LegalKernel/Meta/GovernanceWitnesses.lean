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
is enacted, and a second enactment is refused.  A turn is 3,272 log
entries, so the run is too long to evaluate in the kernel; the entries
that fill turn 1 are taken together by induction (`quiet_fill`).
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

/-- The room opens, the proposal is made, and the members vote. -/
def roomVotes : List LedgerAction :=
  [ signed (.openRoom 1 7 8 ⟨Array.replicate 32 0⟩ ⟨1, by decide⟩ roomRule roomRule) 7 0,
    signed (.setRole 1 7 true) 7 1,
    signed (.setRole 1 8 true) 7 2,
    signed (.setRole 1 9 true) 7 3,
    signed (.setRole 1 10 true) 7 4,
    signed (.propose 1 0 roomPayout) 7 5,
    signed (.castVote 1 0 .approve) 7 6,
    signed (.castVote 1 0 .approve) 7 7,
    signed (.castVote 1 0 .approve) 8 0,
    signed (.castVote 1 0 .reject) 9 0 ]

/-- `count` actions of account 9 that change nothing, from nonce `k`. -/
def filler : Nat → Nat → List LedgerAction
  | _, 0 => []
  | k, count + 1 => ⟨.freezeResource 0, 9, .signed k default⟩ :: filler (k + 1) count

/-- A late vote, the enactment, and the enactment again. -/
def roomEnactment : List LedgerAction :=
  [ signed (.castVote 1 0 .approve) 10 0,
    signed (.enact 1 0 roomPayout) 9 3269,
    signed (.enact 1 0 roomPayout) 9 3270 ]

/-- The start of the run: five entries before turn 1. -/
def roomStart : ReplayPoint := ⟨3267, roomGenesis⟩

/-- The whole run. -/
def roomLog : List LedgerAction := roomVotes ++ filler 1 3268 ++ roomEnactment

/-! ## The run, evaluated -/

/-- What the entries that fill turn 1 leave alone, and the nonce they
    advance. -/
private structure Quiet (b : State) (g : GovernanceState) (k : Nat) (es : ExtendedState) :
    Prop where
  base : es.base = b
  governance : es.governance = g
  key : es.registry[(9 : ActorId)]? = some roomKey
  policy : es.localPolicies[(9 : ActorId)]? = none
  cost : es.actionCost = 0
  nonce : expectsNonce es 9 = k

/-- Account 9 may take a step that changes nothing, or enact the payout
    where the rooms allow it. -/
private theorem quiet_step {b : State} {g g' : GovernanceState} {k idx : Nat} {es : ExtendedState}
    (h : Quiet b g k es) (action : Action)
    (h_action : action = .freezeResource 0 ∨ action = .room (.enact 1 0 roomPayout))
    (h_pre : (action.toTransition 9).pre b)
    (h_gov : nextGovernance (turnOf idx) action 9 g = some g') :
    ∃ es', runtimeStep roomCfg es idx ⟨action, 9, .signed k default⟩ = .ok es' := by
  have hadm : BridgeAdmissibleWith roomCfg.verify roomCfg.policy roomCfg.deploymentId es
      ⟨action, 9, .signed k default⟩ := by
    refine ⟨⟨trivial, ⟨h.nonce.symm, _, h.key, by decide, rfl⟩, h.base ▸ h_pre, .inr ?_⟩, ?_⟩
    · simp [LocalPolicies.lookup, h.policy, LocalPolicy.permits, LocalPolicy.empty]
    · rcases h_action with rfl | rfl <;>
        exact ⟨nofun, nofun, nofun, nofun, nofun, nofun, fun h => by cases h⟩
  obtain ⟨budgets, hbudgets⟩ : ∃ b, nextBudgets es.actionCost action 9 es.budgets = some b := by
    rw [h.cost]; rcases h_action with rfl | rfl <;> exact ⟨_, rfl⟩
  refine ⟨_, (runtimeStep_ok_iff ..).mpr ⟨hadm,
    apply_bridge_admissible_with_budget_eq_some_iff.mpr
      ⟨?_, ?_, budgets, hbudgets, g', h.governance ▸ h_gov, rfl⟩⟩⟩ <;>
    rcases h_action with rfl | rfl <;> rfl

/-- An action the rooms refuse is not logged. -/
private theorem refused {idx : Nat} {es : ExtendedState} {st : LedgerAction}
    (h : nextGovernance (turnOf idx) st.action st.signer es.governance = none)
    (rest : List LedgerAction) :
    runtimeFold roomCfg ⟨idx, es⟩ (st :: rest) = runtimeFold roomCfg ⟨idx, es⟩ rest := by
  rw [runtimeFold]
  cases hok : runtimeStep roomCfg es idx st with
  | error => rfl
  | ok es' =>
    obtain ⟨_, _, _, _, _, _, _, hg⟩ := runtimeStep_fields _ _ _ _ _ hok
    rw [h] at hg; cases hg

/-- The filling entries are all accepted and leave the rooms alone. -/
private theorem quiet_fill {b : State} {g : GovernanceState} (count : Nat) :
    ∀ (k idx : Nat) (es : ExtendedState), Quiet b g k es →
      ∃ es', runtimeFold roomCfg ⟨idx, es⟩ (filler k count) = ⟨idx + count, es'⟩ ∧
        Quiet b g (k + count) es' := by
  induction count with
  | zero => exact fun k idx es h => ⟨es, rfl, h⟩
  | succ count ih =>
    intro k idx es h
    obtain ⟨es₁, hok⟩ := quiet_step (idx := idx) h (.freezeResource 0) (.inl rfl) trivial rfl
    obtain ⟨hbase, _, hnonce, hreg, hpol, _, hcost, hg⟩ := runtimeStep_fields _ _ _ _ _ hok
    have h₁ : Quiet b g (k + 1) es₁ :=
      { base := hbase.trans h.base
        governance := (Option.some.inj hg).symm.trans h.governance
        key := hreg ▸ h.key
        policy := hpol ▸ h.policy
        cost := hcost.trans h.cost
        nonce := by
          rw [expectsNonce, hnonce]
          exact (expectsNonce_strict_mono es 9).trans (congrArg (· + 1) h.nonce) }
    obtain ⟨es₂, hfold, h₂⟩ := ih (k + 1) (idx + 1) es₁ h₁
    refine ⟨es₂, ?_, Nat.add_right_comm k 1 count ▸ h₂⟩
    rw [filler, runtimeFold, hok]
    exact hfold.trans (by rw [Nat.add_right_comm idx 1 count]; rfl)

/-- Where the votes leave the ledger. -/
private abbrev voted : ReplayPoint := runtimeFold roomCfg roomStart roomVotes

/-- Every vote but the repeated one is accepted. -/
private theorem voted_idx : voted.idx = 3276 := by decide +kernel

/-- Account 9 has voted once by then. -/
private theorem voted_quiet : Quiet voted.state.base voted.state.governance 1 voted.state where
  base := rfl
  governance := rfl
  key := by decide +kernel
  policy := by decide +kernel
  cost := by decide +kernel
  nonce := by decide +kernel

/-- The rooms once the payout is enacted. -/
private def enacted : GovernanceState :=
  ((RoomAction.enact 1 0 roomPayout).apply 2 9 voted.state.governance).getD .empty

/-- **The run enacts the payout**: the votes, the entries that fill the
    turn, and of the last three only the first enactment. -/
theorem roomLog_enacts : ∃ pr,
    (runtimeFold roomCfg roomStart roomLog).state.governance.proposal? 1 0 = some pr ∧
      pr.outcome = .enacted := by
  obtain ⟨es, hfill, hq⟩ := quiet_fill 3268 1 3276 voted.state voted_quiet
  have hgov : nextGovernance (turnOf (3276 + 3268)) (.room (.enact 1 0 roomPayout)) 9
      voted.state.governance = some enacted := by
    have : ((RoomAction.enact 1 0 roomPayout).apply 2 9 voted.state.governance).isSome := by
      decide +kernel
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp this
    exact hg.trans (by rw [enacted, hg]; rfl)
  obtain ⟨es', hok⟩ := quiet_step (idx := 3276 + 3268) hq (.room (.enact 1 0 roomPayout))
    (.inr rfl) (by decide +kernel) hgov
  obtain ⟨_, _, _, _, _, _, _, hg⟩ := runtimeStep_fields _ _ _ _ _ hok
  have hg' : es'.governance = enacted := by
    rw [hq.governance] at hg; exact Option.some.inj (hg.symm.trans hgov)
  have hvoted : runtimeFold roomCfg roomStart roomVotes = ⟨3276, voted.state⟩ := by
    rw [← voted_idx]
  have hrun : (runtimeFold roomCfg roomStart roomLog).state = es' := by
    rw [roomLog, runtimeFold_append, runtimeFold_append, hvoted, hfill, roomEnactment,
      refused (by rw [hq.governance]; decide +kernel), runtimeFold]
    simp only [signed]
    rw [hok]
    exact congrArg ReplayPoint.state (refused (by rw [hg']; decide +kernel) [])
  rw [hrun, hg']
  have : (enacted.proposal? 1 0).map (·.outcome) = some .enacted := by decide +kernel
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
