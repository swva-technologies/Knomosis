-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.Vacuity
import LegalKernel.Conservation
import LegalKernel.Laws.Transfer
import LegalKernel.Encoding.Action
import LegalKernel.Encoding.SignedAction
import LegalKernel.Encoding.StateInjective
import LegalKernel.Encoding.BridgeInjective
import LegalKernel.Authority.SignedAction
import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.Commit
import LegalKernel.FaultProof.Frontier
import LegalKernel.FaultProof.MultiProof
import LegalKernel.FaultProof.SmtInjective
import LegalKernel.FaultProof.Game
import LegalKernel.FaultProof.CellWrites
import LegalKernel.FaultProof.Terminate
import LegalKernel.FaultProof.BoundsReachable
import LegalKernel.Bridge.RuntimeAccounting
import LegalKernel.Bridge.WithdrawalRoot
import LegalKernel.Disputes.Filing
import LegalKernel.Runtime.LogFile

/-!
# Non-vacuity witnesses for the non-trusted headlines

Remediation plan §7.2 (QG.2) and TR.4.  Each `@[witness_for thm]`
below inhabits every hypothesis of the headline `thm` at once, at a
concrete instance, so the headline is not true merely because its
hypotheses are unsatisfiable.  The vacuity gate checks each witness's
type against the one it derives from the headline's statement.

The trusted-core witnesses live beside their tags in
`LegalKernel/Meta/Headlines.lean`.  Headlines whose witness needs a
later unit's machinery (a hash injective on a concrete set, an
admissible signed action under the opaque `Verify`, a multi-step
runtime trace) carry `@[headline_owed … "UNIT"]` instead of
`@[headline]` and have no witness here yet.
-/

namespace LegalKernel.Meta.Witnesses

open LegalKernel LegalKernel.Laws LegalKernel.Authority LegalKernel.Encoding
open LegalKernel.FaultProof LegalKernel.Disputes LegalKernel.Bridge

/-- Discharge the remaining propositional parts of a witness: split
    every `∃`/`∧`, then close each leaf by `rfl`, `decide` or `simp`.
    Data binders are given explicitly before it runs, so it never has
    to invent a value. -/
macro "witness_fill" : tactic =>
  `(tactic| (repeat' (first | exact trivial | refine Exists.intro ?_ ?_ | refine And.intro ?_ ?_)
             all_goals (first | rfl | decide | simp)))

/-- A state in which actor 1 holds 10 units of resource 0. -/
def tenUnits : State := setBalance { balances := ∅ } 0 1 10

/-- Moving 3 units from actor 1 to actor 2 is admissible in `tenUnits`. -/
@[witness_for transfer_conserves]
theorem transfer_conserves_witness : witness_type% transfer_conserves :=
  ⟨0, 1, 2, 3, tenUnits, by decide, trivial⟩

/-- A transfer action every bound admits. -/
def sampleAction : Action := .transfer 0 1 2 3

/-- The sample action round-trips. -/
@[witness_for action_roundtrip]
theorem action_roundtrip_witness : witness_type% action_roundtrip :=
  ⟨sampleAction, [], by decide, trivial⟩

/-- A bounded action compared with itself (the encodings of two
    distinct ones differ, which is the theorem's point). -/
@[witness_for action_encode_injective]
theorem action_encode_injective_witness : witness_type% action_encode_injective :=
  ⟨sampleAction, sampleAction, by decide, by decide, rfl, trivial⟩

/-- A signed transfer with a 65-byte signature. -/
def sampleSigned : SignedAction :=
  { action := sampleAction, signer := 1, nonce := 0, sig := ByteArray.mk (Array.replicate 65 7) }

/-- The sample signed action round-trips. -/
@[witness_for signedAction_roundtrip]
theorem signedAction_roundtrip_witness : witness_type% signedAction_roundtrip :=
  ⟨sampleSigned, [], by decide, trivial⟩

/-- A bounded signed action compared with itself. -/
@[witness_for signedAction_encode_injective]
theorem signedAction_encode_injective_witness : witness_type% signedAction_encode_injective :=
  ⟨sampleSigned, sampleSigned, by decide, by decide, rfl, trivial⟩

/-- Three one-byte keys in path order.  The path reads the HIGHEST
    differing bit index first (`divBelow` recurses downward), so
    `0x00 < 0x01` (bit 7) and `0x01 < 0x03` (bit 6). -/
def keyA : ByteArray := ByteArray.mk #[0x00]
/-- The middle key. -/
def keyB : ByteArray := ByteArray.mk #[0x01]
/-- The last key. -/
def keyC : ByteArray := ByteArray.mk #[0x03]

set_option maxRecDepth 8000 in
/-- `keyA < keyB < keyC` along the path. -/
@[witness_for pathLess_trans]
theorem pathLess_trans_witness : witness_type% pathLess_trans :=
  ⟨keyA, keyB, keyC, by decide, by decide, trivial⟩

set_option maxRecDepth 8000 in
/-- `keyB` and `keyA` diverge, and `keyB` is not first. -/
@[witness_for pathLess_total]
theorem pathLess_total_witness : witness_type% pathLess_total :=
  ⟨keyB, keyA, by decide, by decide, trivial⟩

/-- A one-gap wire with one 32-byte sibling. -/
@[witness_for expandMultiProof_buildMultiProof]
theorem expandMultiProof_buildMultiProof_witness :
    witness_type% expandMultiProof_buildMultiProof :=
  ⟨[3], [ByteArray.mk (Array.replicate 32 1)], rfl, trivial⟩

/-- The same wire passes the shape check's size hypothesis. -/
@[witness_for isWellFormedFor_buildMultiProof]
theorem isWellFormedFor_buildMultiProof_witness :
    witness_type% isWellFormedFor_buildMultiProof :=
  ⟨[3], [ByteArray.mk (Array.replicate 32 1)],
    fun g hg => by
      have : g = 0 := by simpa using hg
      subst this; decide,
    trivial⟩

/-- Two writes to different cells. -/
@[witness_for getCellValue_setCell_ne]
theorem getCellValue_setCell_ne_witness : witness_type% getCellValue_setCell_ne :=
  ⟨{ base := { balances := ∅ }, nonces := ⟨∅⟩, registry := ∅, bridge := Bridge.BridgeState.empty },
    .nonce 1, .nonce 2, ByteArray.empty, by decide, trivial⟩

/-- One transfer law, applied once from `tenUnits`: resource 0's
    supply stays 10 along the trace. -/
@[witness_for total_supply_global]
theorem total_supply_global_witness : witness_type% total_supply_global :=
  ⟨0, 10, tenUnits, by unfold TotalSupplyEquals; decide, [transfer 0 1 2 3],
   fun t ht s hpre => by
     simp only [List.mem_singleton] at ht; subst ht
     exact transfer_conserves 0 1 2 3 s hpre,
   step_impl tenUnits (transfer 0 1 2 3),
   .step _ _ (by simp) .base (by decide), trivial⟩

/-- `revokeLocalPolicy` is a meta-action. -/
@[witness_for localPolicy_meta_action_independent]
theorem localPolicy_meta_action_independent_witness :
    witness_type% localPolicy_meta_action_independent :=
  ⟨ExtendedState.empty, 1, .revokeLocalPolicy, rfl, ∅, ∅, trivial⟩

/-- A precondition-false claim against log index 0, by actor 2. -/
def sampleDispute : Dispute :=
  ⟨2, .preconditionFalse 0, ByteArray.empty, 0, ByteArray.empty⟩

/-- The empty extended state with actor 2 registered. -/
def registeredState : ExtendedState :=
  { ExtendedState.empty with registry := (∅ : KeyRegistry).insert 2 ByteArray.empty }

/-- A log entry recording `sampleDispute`. -/
def disputeEntry : Runtime.LogEntry :=
  { prevHash := ByteArray.empty, postStateHash := ByteArray.empty,
    signedAction :=
      { action := .dispute sampleDispute, signer := 2, nonce := 0, sig := ByteArray.empty } }

/-- Actor 2 is not registered in the empty state. -/
@[witness_for fileDispute_rejects_unknown_challenger]
theorem fileDispute_rejects_unknown_challenger_witness :
    witness_type% fileDispute_rejects_unknown_challenger :=
  ⟨ExtendedState.empty, [], sampleDispute, rfl, trivial⟩

/-- A registered challenger impugning index 0 of an empty log. -/
@[witness_for fileDispute_rejects_indexOutOfRange]
theorem fileDispute_rejects_indexOutOfRange_witness :
    witness_type% fileDispute_rejects_indexOutOfRange :=
  ⟨registeredState, [], sampleDispute, ByteArray.empty, rfl, by decide, trivial⟩

/-- The same dispute filed a second time over a log that holds it. -/
@[witness_for fileDispute_rejects_duplicateDispute]
theorem fileDispute_rejects_duplicateDispute_witness :
    witness_type% fileDispute_rejects_duplicateDispute :=
  ⟨registeredState, [disputeEntry], sampleDispute, ByteArray.empty, 0, rfl, by decide,
   fun _ hs => by simp [sampleDispute, claimSecondaryIdx] at hs, by decide, trivial⟩

/-- The empty balance map is within every bound. -/
@[witness_for BalanceMap.encode_injective]
theorem balanceMap_encode_injective_witness : witness_type% BalanceMap.encode_injective :=
  ⟨∅, ∅, by witness_fill⟩

/-- The empty state is within every bound. -/
@[witness_for State.encode_injective]
theorem state_encode_injective_witness : witness_type% State.encode_injective :=
  ⟨{ balances := ∅ }, { balances := ∅ }, by witness_fill⟩

/-- The empty nonce ledger is within every bound. -/
@[witness_for NonceState.encode_injective]
theorem nonceState_encode_injective_witness : witness_type% NonceState.encode_injective :=
  ⟨⟨∅⟩, ⟨∅⟩, by witness_fill⟩

/-- A five-unit deposit with no pool leg. -/
def sampleDeposit : DepositRecord := ⟨0, 5, 0, 0⟩

/-- The sample deposit record is within every bound. -/
@[witness_for Encoding.Bridge.DepositRecord.encode_injective]
theorem depositRecord_encode_injective_witness :
    witness_type% Encoding.Bridge.DepositRecord.encode_injective :=
  ⟨sampleDeposit, sampleDeposit, by witness_fill⟩

/-- A five-unit pending withdrawal to the zero address. -/
def sampleWithdrawal : PendingWithdrawal := ⟨0, EthAddress.zero, 5, 0, 0⟩

/-- The sample withdrawal is within every bound. -/
@[witness_for Encoding.Bridge.PendingWithdrawal.encode_injective]
theorem pendingWithdrawal_encode_injective_witness :
    witness_type% Encoding.Bridge.PendingWithdrawal.encode_injective :=
  ⟨sampleWithdrawal, sampleWithdrawal, by witness_fill⟩

/-- The genesis bridge state is within every bound. -/
@[witness_for Encoding.Bridge.BridgeState.encode_injective]
theorem bridgeState_encode_injective_witness :
    witness_type% Encoding.Bridge.BridgeState.encode_injective :=
  ⟨BridgeState.empty, BridgeState.empty, by witness_fill⟩

/-- The genesis bridge state has the genesis mirror fields. -/
@[witness_for bridgeState_mirror_genesis_suffix_const]
theorem bridgeState_mirror_genesis_suffix_const_witness :
    witness_type% bridgeState_mirror_genesis_suffix_const :=
  ⟨BridgeState.empty, BridgeState.empty, by witness_fill⟩

/-- Two genesis bridge states agree on the v1.2 fields. -/
@[witness_for bridgeState_commit_extends_v1_2]
theorem bridgeState_commit_extends_v1_2_witness :
    witness_type% bridgeState_commit_extends_v1_2 :=
  ⟨BridgeState.empty, BridgeState.empty, by witness_fill⟩

/-- A one-withdrawal pending map under the identity hash. -/
@[witness_for verifyProof_complete]
theorem verifyProof_complete_witness : witness_type% verifyProof_complete :=
  ⟨id, { BridgeState.empty with
           pending := (∅ : Std.TreeMap _ _ _).insert 0 sampleWithdrawal },
   0, sampleWithdrawal, rfl, trivial⟩

/-- One entry at depth zero opens against its own leaf. -/
@[witness_for canonicalSiblings_walks_to_root]
theorem canonicalSiblings_walks_to_root_witness :
    witness_type% canonicalSiblings_walks_to_root :=
  ⟨0, [(ByteArray.empty, ByteArray.empty)], ByteArray.empty, ByteArray.empty,
   by simp, by simp [BitsDistinctBelow], trivial⟩

/-- The empty entry list is a permutation of itself. -/
@[witness_for smtRootListAux_perm]
theorem smtRootListAux_perm_witness : witness_type% smtRootListAux_perm :=
  ⟨0, [], [], .nil, .nil, trivial⟩

/-- Copying a nonce cell between two genesis states. -/
@[witness_for getCellValue_setCell_getCellValue]
theorem getCellValue_setCell_getCellValue_witness :
    witness_type% getCellValue_setCell_getCellValue :=
  ⟨ExtendedState.empty, ExtendedState.empty, .nonce 1,
   by
     constructor <;> first
       | (intro _ _ _ h; cases h; decide)
       | witness_fill,
   by witness_fill, trivial⟩

set_option maxRecDepth 8000 in
/-- `keyA < keyB < keyC`, the first pair diverging at bit 7. -/
@[witness_for adjacent_divBelow_ne]
theorem adjacent_divBelow_ne_witness : witness_type% adjacent_divBelow_ne :=
  ⟨keyA, keyB, keyC, 7, by decide, by decide, by decide, trivial⟩

/-- Two empty opened-leaf lists share their keys. -/
@[witness_for multiSiblings_key_congr]
theorem multiSiblings_key_congr_witness : witness_type% multiSiblings_key_congr :=
  ⟨0, [], [], [], rfl, trivial⟩

/-- A transfer planned over a reader that sees 10 everywhere. -/
@[witness_for plannedBalances_alias_consistent]
theorem plannedBalances_alias_consistent_witness :
    witness_type% plannedBalances_alias_consistent :=
  ⟨fun _ _ => some 10, .transfer 0 1 2 3, 1, _, rfl, trivial⟩

/-- A claim at log index `i` with an empty commit. -/
def sampleClaim (i : Nat) : Claim := ⟨i, ByteArray.empty⟩

/-- A game over `[0, 4]` with the canonical midpoint 2 pending. -/
def sampleGame : GameState :=
  { sequencer := 1, challenger := 2,
    range := { low := sampleClaim 0, high := sampleClaim 4 },
    pendingMidpoint := some (sampleClaim 2), depth := 0, turn := .challenger,
    sequencerBond := 1, challengerBond := 1, status := .inProgress,
    deploymentId := ByteArray.empty, actionsRoot := ByteArray.empty }

/-- Agreeing with the canonical midpoint of `[0, 4]`. -/
@[witness_for range_halves_on_response_agree]
theorem range_halves_on_response_agree_witness :
    witness_type% range_halves_on_response_agree :=
  ⟨sampleGame, _, sampleClaim 2, rfl, rfl, rfl, rfl, trivial⟩

/-- Disagreeing with the canonical midpoint of `[0, 4]`. -/
@[witness_for range_halves_on_response_disagree]
theorem range_halves_on_response_disagree_witness :
    witness_type% range_halves_on_response_disagree :=
  ⟨sampleGame, _, sampleClaim 2, rfl, rfl, rfl, rfl, trivial⟩

/-- The empty extended state holds no balance, so every balance is
    under the amount ceiling. -/
theorem emptyBalancesBounded : BalancesBounded ExtendedState.empty :=
  balancesBounded_genesis _ rfl

/-- A mint of 5 into genesis: the credit's own conjunct bounds it. -/
@[witness_for balancesBounded_apply_impl]
theorem balancesBounded_apply_impl_witness :
    witness_type% balancesBounded_apply_impl :=
  ⟨.mint 0 1 5, 0, genesisState, emptyBalancesBounded, by decide, 0, 0, trivial⟩

/-- Genesis after a mint of 5 to actor 1 in resource 0. -/
def mintedState : ExtendedState :=
  { ExtendedState.empty with
    base := (Action.toTransition (.mint 0 1 5) 0).apply_impl genesisState }

/-- The minted state is under the ceiling, by the headline itself. -/
theorem mintedBalancesBounded : BalancesBounded mintedState :=
  balancesBounded_apply_impl (.mint 0 1 5) 0 genesisState emptyBalancesBounded (by decide)

/-- The minted state, reached from itself; it holds one balance entry. -/
@[witness_for canonicalBounds_base_amt_of_reachable]
theorem canonicalBounds_base_amt_of_reachable_witness :
    witness_type% canonicalBounds_base_amt_of_reachable :=
  ⟨fun _ _ _ => true, AuthorityPolicy.unrestricted, ByteArray.empty, mintedState,
    mintedState, mintedBalancesBounded, .refl _, _, List.mem_cons_self, _, List.mem_cons_self,
    trivial⟩

/-! ## CA: chain accounting over the runtime -/

/-- A table that grants nothing: bridge-backed for every resource list. -/
def denyAllTable : PolicyTable := { rows := [], default := .deny }

/-- A runtime configuration under `denyAllTable`. -/
def denyAllCfg : Runtime.RuntimeConfig :=
  { verify := fun _ _ _ => true, policy := denyAllTable.toPolicy, deploymentId := ByteArray.empty }

/-- The empty state is a bridge genesis for resource `0`. -/
theorem emptyBridgeGenesisOk : Bridge.BridgeGenesisOk [0] ExtendedState.empty :=
  ⟨fun k hk => by simp [ExtendedState.empty, Bridge.BridgeState.empty] at hk, by intro r _; rfl⟩

/-- A log mixing a deposit, a transfer, a reserve swap and a withdrawal. -/
def chainWitnessLog : List SignedAction :=
  [ { action := .deposit 0 1 5 0, signer := 1, nonce := 0, sig := default },
    { action := .transfer 0 1 2 3, signer := 1, nonce := 1, sig := default },
    { action := .reserveSwap 0 4 1 1 1 3, signer := 1, nonce := 2, sig := default },
    { action := .withdraw 0 1 2 Bridge.EthAddress.zero, signer := 1, nonce := 3, sig := default } ]

/-- The empty state run through `chainWitnessLog`. -/
@[witness_for Bridge.chain_conserves]
theorem chain_conserves_witness : witness_type% Bridge.chain_conserves :=
  ⟨denyAllCfg, [0], denyAllTable, rfl, by decide, ⟨0, ExtendedState.empty⟩, _,
    Runtime.runtime_trace_reachable denyAllCfg ⟨0, ExtendedState.empty⟩ chainWitnessLog,
    emptyBridgeGenesisOk, trivial⟩

/-- Solvency at resource `0` after `chainWitnessLog`. -/
@[witness_for Bridge.chain_solvent]
theorem chain_solvent_witness : witness_type% Bridge.chain_solvent :=
  ⟨denyAllCfg, [0], denyAllTable, rfl, by decide, ExtendedState.empty, emptyBridgeGenesisOk,
    chainWitnessLog, 0, List.mem_cons_self, trivial⟩

/-- The escrow identity at resource `0` after `chainWitnessLog`. -/
@[witness_for Bridge.chain_accounting_equation]
theorem chain_accounting_equation_witness : witness_type% Bridge.chain_accounting_equation :=
  ⟨denyAllCfg, [0], denyAllTable, rfl, by decide, ExtendedState.empty, emptyBridgeGenesisOk,
    chainWitnessLog, 0, List.mem_cons_self, trivial⟩

end LegalKernel.Meta.Witnesses
