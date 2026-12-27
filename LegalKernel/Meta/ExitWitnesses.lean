-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.ClaimWitnesses
import LegalKernel.Meta.Witnesses
import LegalKernel.FaultProof.ClaimChainExit
import LegalKernel.Runtime.ExitCover

/-!
# LegalKernel.Meta.ExitWitnesses — a bridge that is closed and pays out

Remediation plan BF.8a, statements in `docs/planning/statements/sp4.md`: the
witnesses of the five exit theorems.

Three deposits are on L1 and the ledger has credited two of them when the
chain is closed: account 7 has 600 units of ETH and budget, and its BOLD is
still in the bridge.  The exit pays it all three, and refuses the second time.
The chain that stays open is the dispute of `ClaimWitnesses`.
-/

namespace LegalKernel
namespace Meta
namespace Witnesses

open LegalKernel.Authority LegalKernel.Bridge LegalKernel.FaultProof LegalKernel.Runtime

/-! ## The ledger and its book -/

/-- Account 7 has a key, and nobody has money or budget. -/
def exitGenesis : ExtendedState :=
  { ExtendedState.empty with registry := KeyRegistry.empty.register 7 witnessKey }

/-- It is a genesis of the binary's deployment. -/
theorem exitGenesis_deployment : DepositsFromL1 binaryCfg binaryTable bridgedResources exitGenesis :=
  ⟨rfl, binaryTable_bridgeBacked,
    ⟨fun k hk => by simp [exitGenesis, ExtendedState.empty, BridgeState.empty] at hk,
      by intro r _; rfl⟩, rfl⟩

/-- The two deposits that are credited in time. -/
def exitList : List (Nat × ListEntry) := [(1, .deposit 1), (2, .deposit 0)]

/-- The last settled state. -/
def exitState : ExtendedState := runList binaryCfg l1WitnessRecord exitGenesis exitList

/-- An address that has account 7. -/
def holderAddress : EthAddress := ⟨107, by decide⟩

/-- Who has which account: `holderAddress` is the fourth the inbox gave one. -/
def exitBook : AddressBook :=
  [⟨104, by decide⟩, ⟨105, by decide⟩, ⟨106, by decide⟩, holderAddress].foldl
    (fun b a => (b.assign a).1) .empty

/-- Every key of the state fits its word. -/
theorem exitState_wellFormed : StateCellsWellFormed exitState := by
  unfold StateCellsWellFormed CellTag.KeyBounded
  decide +kernel

/-- Every field of the state fits its head. -/
theorem exitState_canonical : ExtendedState.CanonicalBounds exitState where
  base_amt := by decide +kernel
  nonces_val := by decide +kernel
  registry_size := by decide +kernel
  lp_pol := by decide +kernel
  bs_cons_id := by decide +kernel
  bs_cons_rec := by decide +kernel
  bs_pend_id := by decide +kernel
  bs_pend_wd := by decide +kernel
  bs_nxt := by decide +kernel
  budget_val := BudgetState.balance_lt (by decide) (by decide +kernel)
  gov_room := by decide +kernel
  gov_effect := by decide +kernel
  swap_pool := fun p h => by
    have : exitState.swaps.pool = none := by decide +kernel
    rw [this] at h; cases h
  swap_round := by decide +kernel
  swap_order := by decide +kernel
  jury_pool := by decide +kernel
  deal_fits := by decide +kernel

/-! ## The claims -/

/-- What account 7 is owed: its ETH, its budget and the deposit that no root
    credits. -/
def exitClaims : List ExitClaim := [.balance 0 7, .budget 7, .deposit 2]

/-- Nothing the check of an honest claim hashes collides. -/
def Separated (c : ExitClaim) : Prop :=
  CollisionFreeOn (c.preimages checksumHash l1WitnessRecord exitState
    (c.openings checksumHash l1WitnessRecord exitState)) (cutHash checksumHash)

/-- Not for the ETH. -/
theorem exitBalance_separated : Separated (.balance 0 7) := separate

/-- Not for the budget. -/
theorem exitBudget_separated : Separated (.budget 7) := separate

/-- Not for the deposit. -/
theorem exitDeposit_separated : Separated (.deposit 2) := separate

/-- Not for any of them. -/
theorem exitClaims_preimages : ∀ c ∈ exitClaims, Separated c := by
  intro c hc
  simp only [exitClaims, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact exitBalance_separated
  · exact exitBudget_separated
  · exact exitDeposit_separated

/-- What each is shown to be worth is what the state owes. -/
theorem exitClaims_shown (c : ExitClaim) (hc : c ∈ exitClaims) :
    c.shown checksumHash exitBook l1WitnessRecord (commitExtendedStateWith checksumHash exitState)
      240 (c.openings checksumHash l1WitnessRecord exitState) =
      c.payment exitBook l1WitnessRecord exitState 240 :=
  ExitClaim.exit_claim_complete checksumHash_size exitBook l1WitnessRecord exitState 240 c
    exitState_wellFormed exitState_canonical (by decide)
    (collisionFreeOn_of_cutHash (exitClaims_preimages c hc)).append_right

/-- Account 7's ETH, by the openings anybody can build. -/
@[witness_for ExitClaim.exit_claim_complete]
theorem exit_claim_complete_witness : witness_type% ExitClaim.exit_claim_complete :=
  ⟨checksumHash, checksumHash_size, exitBook, l1WitnessRecord, exitState, 240, .balance 0 7,
   exitState_wellFormed, exitState_canonical, by decide,
   (collisionFreeOn_of_cutHash (exitClaims_preimages _ (by decide))).append_right, trivial⟩

/-- The same openings, to the bridge. -/
@[witness_for ExitClaim.exit_claim_sound]
theorem exit_claim_sound_witness : witness_type% ExitClaim.exit_claim_sound :=
  ⟨checksumHash, checksumHash_size, exitBook, l1WitnessRecord, exitState, 240, .balance 0 7,
   ExitClaim.openings checksumHash l1WitnessRecord exitState (.balance 0 7),
   exitState_wellFormed, exitState_canonical, by decide, exitClaims_preimages _ (by decide),
   ⟨holderAddress, 0, 600⟩, (exitClaims_shown _ (by decide)).trans (by decide +kernel), trivial⟩

/-! ## The bridge -/

/-- The chain is closed, and every claim is made twice. -/
def exitCalls : List ExitBook.Call :=
  .close (commitExtendedStateWith checksumHash exitState) 240 ::
    (exitClaims ++ exitClaims).map fun c =>
      .exit c (c.openings checksumHash l1WitnessRecord exitState)

/-- They are true of the ledger. -/
theorem exitCalls_ofLedger : ∀ c ∈ exitCalls, c.OfLedger checksumHash exitBook l1WitnessRecord
    exitState (commitExtendedStateWith checksumHash exitState) 240 := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨rfl, rfl⟩
  · obtain ⟨claim, h_claim, rfl⟩ := List.mem_map.mp hc
    exact fun p h => (exitClaims_shown claim
      ((List.mem_append.mp h_claim).elim id id)).symm.trans h

/-- The three payments. -/
@[witness_for ExitBook.exit_paid_once]
theorem exit_paid_once_witness : witness_type% ExitBook.exit_paid_once :=
  ⟨checksumHash, exitBook, l1WitnessRecord, exitState, _, _, exitCalls, exitCalls_ofLedger, trivial⟩

/-- The same payments, out of what the three deposits brought. -/
@[witness_for exit_covered]
theorem exit_covered_witness : witness_type% exit_covered :=
  ⟨checksumHash, binaryCfg, binaryTable, bridgedResources, exitGenesis, l1WitnessRecord, exitList,
   exitGenesis_deployment, l1WitnessRecord_accepted, binaryTable_poolGuarded,
   binaryTable_reserveGuarded, binaryTable_courtGuarded, by decide +kernel, rfl, rfl, by decide,
   by decide, by decide +kernel, exitBook, _, _, exitCalls, exitCalls_ofLedger, trivial⟩

/-! ## A chain that is not stuck -/

/-- The dispute, after which somebody tries to close the chain. -/
@[witness_for ClaimChain.exit_only_when_stuck]
theorem exit_only_when_stuck_witness : witness_type% ClaimChain.exit_only_when_stuck :=
  ⟨Nat, inferInstance, countingRefuter, countingLedger, 0,
   falseClaim ++ itsRefutation ++ [(300000, .close)], 0,
   countingRefuter_decides _, counting_idle _ (by decide +kernel), by decide +kernel,
   by decide +kernel, trivial⟩

end Witnesses
end Meta
end LegalKernel
