-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.Vacuity
import LegalKernel.Runtime.DealReachable

/-!
# LegalKernel.Meta.DealWitnesses — a deal goes to its jury

Remediation plan JL.2, statements in `docs/planning/statements/sp5.md`: the
witnesses of the ten theorems about deals.

Account 7 opens a deal with account 8 and pays 900 units and a deposit into
the court.  A juror is drawn by a hash that Lean cannot compute, so the ballot
here is cast in a pool of one place, which every number draws.  The test suite
`Test/Runtime/DealReachable.lean` runs a ruling and its appeal in full.
-/

namespace LegalKernel
namespace Meta

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Deals
open LegalKernel.Governance (slotsPerTurn turnOf)
open LegalKernel.Runtime

/-! ## A run that opens a deal -/

/-- Every signature verifies, under the binary's table. -/
def dealCfg : RuntimeConfig :=
  { verify := fun _ _ _ => true, policy := binaryTable.toPolicy, deploymentId := .empty }

/-- Accounts 5, 7, 8 and 9 have keys, and account 7 has 2,000 units. -/
def dealGenesis : ExtendedState :=
  { ExtendedState.empty with
    registry := ((((KeyRegistry.empty.register 7 ⟨#[1]⟩).register 8 ⟨#[1]⟩).register 9 ⟨#[1]⟩).register 5 ⟨#[1]⟩)
    base := setBalance genesisState 0 7 2000 }

/-- 900 units for account 8, and 300 of them if nobody decides. -/
def dealTerms : DealTerms :=
  { text := ⟨Array.replicate 32 0⟩, resource := 0, payer := 7, agent := 7, payee := 8, pool := 1
    amount := 900, fallback := 300, last := 240, minPay := 10 }

/-- The run: account 5 opens a pool and gives account 9 a place, and account 7
    opens the deal, all in turn 0. -/
def dealLog : List (Nat × LedgerAction) :=
  [(0, ⟨.deal (.openPool 1 0 1000), 5, .signed 0 default⟩),
   (1, ⟨.deal (.setPlace 1 0 9), 5, .signed 1 default⟩),
   (2, ⟨.deal (.openDeal 0 dealTerms), 7, .signed 0 default⟩)]

/-- The start of the run. -/
def dealStart : ReplayPoint := ⟨0, dealGenesis⟩

/-- The deal it leaves. -/
def openedDeal : Deal := ⟨dealTerms, 0, 1, false, none, none, 0, none, none⟩

/-- **The run leaves the deal**, with its money in the court. -/
theorem dealLog_opens :
    (runtimeFold dealCfg dealStart dealLog).state.deals.deal? (7, 0) = some openedDeal ∧
      getBalance (runtimeFold dealCfg dealStart dealLog).state.base 0 courtActor = 990 := by
  decide +kernel

/-- Its position fits. -/
theorem dealLog_fits : (runtimeFold dealCfg dealStart dealLog).idx ≤ 2 ^ 64 := by decide +kernel

/-! ## A deal that is ruled on -/

/-- Account 7 offers 300 units and account 8 asks for 900; two jurors of the
    first jury agree with account 7. -/
def ruledDeal : Deal :=
  ⟨dealTerms, 0, 1, true, some 300, some 900, 10, some ⟨20, 2, 0, some (130, .payer)⟩, none⟩

/-! ## The witnesses -/

/-- The run. -/
@[witness_for court_holds_what_it_owes]
theorem court_holds_what_it_owes_witness : witness_type% court_holds_what_it_owes :=
  ⟨dealCfg, binaryTable_courtGuarded, dealStart, dealLog, rfl, dealLog_fits, 0, trivial⟩

/-- The run's deal, 25 days later. -/
@[witness_for deal_always_closes]
theorem deal_always_closes_witness : witness_type% deal_always_closes :=
  ⟨dealCfg, binaryTable_courtGuarded, dealStart, dealLog, rfl, dealLog_fits, (7, 0), openedDeal,
    dealLog_opens.1, 6000, by decide +kernel, by decide, 5, trivial⟩

/-- The run's deal, which account 8 gives up. -/
@[witness_for close_pays_what_is_held]
theorem close_pays_what_is_held_witness : witness_type% close_pays_what_is_held :=
  ⟨dealCfg, binaryTable_courtGuarded, dealStart, dealLog, rfl, dealLog_fits, (7, 0), openedDeal,
    dealLog_opens.1, 1, 8, 0, 8, 8, 990, 0, 0, by decide +kernel, trivial⟩

/-- The deal that is ruled on. -/
@[witness_for Deal.ruling_is_an_offer]
theorem ruling_is_an_offer_witness : witness_type% Deal.ruling_is_an_offer :=
  ⟨ruledDeal, 400, by
    constructor <;> simp [ruledDeal, dealTerms, DealTerms.valid, courtActor, answerTurns, dayTurns]
    constructor <;> simp [JuryRound.cast, jurySize, juryTurns, dayTurns], 400, ⟨300, some .payee⟩,
    .payee, by decide, rfl, trivial⟩

/-- The same deal. -/
@[witness_for Deal.result_final]
theorem result_final_witness : witness_type% Deal.result_final :=
  ⟨ruledDeal, 400, 500, ⟨300, some .payee⟩, by decide, by decide, trivial⟩

/-- The deal before anybody voted, in a pool of one place. -/
def juryDeal : Deal :=
  { ruledDeal with
    terms := { dealTerms with last := 7000 }, opened := 6720, offered := 6720
    first := some (.begin 6720) }

/-- A ledger in which that deal waits for its first juror, account 9, who has
    the pool's one place. -/
def juryGenesis : ExtendedState :=
  { dealGenesis with
    base := setBalance genesisState 0 courtActor 1080
    deals :=
      { DealState.empty with
        pools := DealState.empty.pools.insert 1 ⟨5, 1, 0, 1000⟩
        places := DealState.empty.places.insert (1, 0) ⟨9, 0, none, none⟩
        deals := DealState.empty.deals.insert (7, 0) juryDeal } }

/-- Account 9's ballot.  The pay is a thirtieth of the 600 units between the
    offers. -/
def firstBallot : LedgerAction :=
  ⟨.deal (.ballot (7, 0) 1 false 0 0 114 0 .payer 0 20), 9, .signed 0 default⟩

/-- The ballot is accepted in turn 6,840, whatever the hash draws. -/
theorem firstBallot_accepted : ∃ es', runtimeStep dealCfg juryGenesis (6840 * slotsPerTurn)
    firstBallot = .ok es' := by
  obtain ⟨deals, h_deals⟩ : ∃ s', nextDeals (turnOf (6840 * slotsPerTurn)) firstBallot.action
      firstBallot.signer juryGenesis.deals = some s' := by
    refine Option.isSome_iff_exists.mp ?_
    simp only [firstBallot, nextDeals, DealAction.apply]
    rw [show juryGenesis.deals.deal? (7, 0) = some juryDeal by decide +kernel,
      show juryGenesis.deals.place? 1 0 = some ⟨9, 0, none, none⟩ by decide +kernel]
    simp only [Option.bind_eq_bind, Option.bind_some, juryDeal, Deal.round, Bool.false_eq_true,
      ite_false]
    rw [guard, ite_eq_left ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, Nat.mod_one _, by decide, by decide, by decide,
      by decide, by decide +kernel⟩]
    rfl
  have h : BridgeAdmissibleWith dealCfg.verify dealCfg.policy dealCfg.deploymentId juryGenesis
      firstBallot := by decide +kernel
  exact ⟨_, (runtimeStep_ok_iff _ _ _ _ _).2 ⟨h,
    apply_bridge_admissible_with_budget_eq_some_iff.2 ⟨by decide +kernel, by decide +kernel,
      by decide +kernel, by
        unfold Records.accepts
        exact congrArg (· && _) (congrArg (Bool.and _) (congrArg Option.isSome h_deals)), _, rfl, rfl⟩⟩⟩

/-- Account 9 leaves its place in turn 1. -/
def leavingLog : List (Nat × LedgerAction) :=
  [(slotsPerTurn, ⟨.deal (.setPlace 1 0 0), 9, .signed 0 default⟩)]

/-- The run, and account 9 leaving after it. -/
@[witness_for jury_fixed_at_opening]
theorem jury_fixed_at_opening_witness : witness_type% jury_fixed_at_opening :=
  ⟨dealCfg, binaryTable_courtGuarded, dealStart, dealLog, leavingLog, rfl, _, rfl, by decide +kernel,
    (7, 0), openedDeal, dealLog_opens.1, 0, 0, trivial⟩

/-- The ballot. -/
@[witness_for juror_is_drawn]
theorem juror_is_drawn_witness : witness_type% juror_is_drawn :=
  let ⟨es', h⟩ := firstBallot_accepted
  ⟨dealCfg, juryGenesis, es', _, firstBallot, _, _, _, _, _, _, _, _, _, _, rfl, h, trivial⟩

/-- The run. -/
@[witness_for juror_votes_once]
theorem juror_votes_once_witness : witness_type% juror_votes_once :=
  ⟨dealCfg, dealStart, dealLog, trivial⟩

/-- The run's deal. -/
@[witness_for tally_is_ballots]
theorem tally_is_ballots_witness : witness_type% tally_is_ballots :=
  ⟨dealCfg, binaryTable_courtGuarded, dealStart, dealLog, rfl, rfl, dealLog_fits, (7, 0), openedDeal,
    dealLog_opens.1, trivial⟩

end Meta
end LegalKernel
