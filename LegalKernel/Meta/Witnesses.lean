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
import LegalKernel.FaultProof.SmtProof
import LegalKernel.FaultProof.Game
import LegalKernel.FaultProof.CellWrites
import LegalKernel.FaultProof.Terminate
import LegalKernel.FaultProof.BoundsReachable
import LegalKernel.Bridge.RuntimeAccounting
import LegalKernel.Bridge.WithdrawalRoot
import LegalKernel.Disputes.Filing
import LegalKernel.Runtime.LogFile
import LegalKernel.Runtime.ReplayProtection
import LegalKernel.Bridge.RuntimePoolDrain
import LegalKernel.Runtime.ExtTransition
import LegalKernel.Runtime.CanonicalReachable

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
  ⟨[], [ByteArray.mk (Array.replicate 32 1)], trivial⟩

/-- The same wire passes the shape check's size hypothesis. -/
@[witness_for isWellFormedFor_buildMultiProof]
theorem isWellFormedFor_buildMultiProof_witness :
    witness_type% isWellFormedFor_buildMultiProof :=
  ⟨[], [ByteArray.mk (Array.replicate 32 1)],
    fun g hg => by
      have : g = 0 := by simpa using hg
      subst this; decide,
    by simp, trivial⟩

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

/-- An absent cell opens in the empty tree. -/
@[witness_for SmtMultiProof.root_proveCells]
theorem root_proveCells_witness : witness_type% SmtMultiProof.root_proveCells :=
  ⟨Runtime.hashBytes, Runtime.hashBytes_size, true, [], [(emptyHash, none)], by simp,
   by simp [Opens], List.pairwise_singleton _ _, .nil, by simp [emptyHash_size], by simp, trivial⟩

/-- The empty entry list is a permutation of itself. -/
@[witness_for smtRoot_perm]
theorem smtRoot_perm_witness : witness_type% smtRoot_perm :=
  ⟨Runtime.hashBytes, Runtime.hashBytes_size, 0, [], [], .nil, .nil, trivial⟩

/-- Copying a nonce cell between two genesis states. -/
@[witness_for getCellValue_setCell_getCellValue]
theorem getCellValue_setCell_getCellValue_witness :
    witness_type% getCellValue_setCell_getCellValue :=
  ⟨ExtendedState.empty, ExtendedState.empty, .nonce 1,
   by
     constructor <;> first
       | (intro _ _ _ _ h; cases h; decide)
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
  ⟨id, Unit, Unit, 0, [], [], [], rfl, trivial⟩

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

/-! ## Runtime traces under the binary's table

The witnesses below run real runtime traces: a verifier that accepts
every signature, the binary's table with a gas pool, and a genesis
whose signers are registered and hold a free budget tier, so their
submissions are logged (`Test/Bridge/RuntimePoolDrain.lean` checks the
step counts). -/

/-- A gas pool capped at 100 wei of ETH and 50 of BOLD per transfer. -/
def witnessGasCfg : GasPoolConfig := { maxDrainPerActionEth := 100, maxDrainPerActionBold := 50 }

/-- A runtime configuration under the binary's table with that pool. -/
def binaryPoolCfg : Runtime.RuntimeConfig :=
  { verify := fun _ _ _ => true, policy := (binaryTable (some witnessGasCfg) none).toPolicy,
    deploymentId := ByteArray.empty }

/-- The pool holds 1000 ETH; the pool, the bridge and actor `7` are
    registered; every signer has a free tier of 10 actions. -/
def witnessGenesis : ExtendedState :=
  { base := setBalance genesisState 0 gasPoolActor 1000
  , nonces := NonceState.empty
  , registry := ((KeyRegistry.empty.register gasPoolActor ByteArray.empty).register
      bridgeActor ByteArray.empty).register 7 ByteArray.empty
  , budgetPolicy := .bounded 10 1 1 0 }

/-- Three capped pool transfers to the sequencer, and between them actor
    `7`'s attempt to transfer the pool's balance to itself. -/
def poolWitnessLog : List SignedAction :=
  [ { action := .transfer 0 gasPoolActor sequencerActor 100, signer := gasPoolActor, nonce := 0,
      sig := default },
    { action := .transfer 0 gasPoolActor 7 900, signer := 7, nonce := 0, sig := default },
    { action := .transfer 0 gasPoolActor sequencerActor 50, signer := gasPoolActor, nonce := 1,
      sig := default },
    { action := .transfer 0 gasPoolActor sequencerActor 25, signer := gasPoolActor, nonce := 2,
      sig := default } ]

/-- The binary's table discharges both policy hypotheses, along the
    three logged pool transfers of `poolWitnessLog`. -/
@[witness_for Bridge.pool_drain_bounded_on_runtime_trace]
theorem pool_drain_bounded_on_runtime_trace_witness :
    witness_type% Bridge.pool_drain_bounded_on_runtime_trace :=
  ⟨binaryPoolCfg, 100, 50, 0, binaryTable_pool_authorized witnessGasCfg none,
    binaryTable_poolPriced (some witnessGasCfg) none 0, ⟨0, witnessGenesis⟩, _,
    Runtime.runtime_trace_reachable binaryPoolCfg ⟨0, witnessGenesis⟩ poolWitnessLog,
    trivial⟩

/-- The pool genesis fits every head: three keys, one balance, no
    records. -/
theorem witnessGenesisCanonical : ExtendedState.CanonicalBounds witnessGenesis where
  base_outer_len := by decide
  base_inner_len := by decide
  base_amt := by decide
  base_inner_size := by decide
  nonces_len := by decide
  nonces_val := by decide
  registry_len := by decide
  registry_size := by decide
  lp_len := by decide
  lp_size := by decide
  lp_pol := by decide
  bs_cons_len := by decide
  bs_cons_id := by decide
  bs_cons_size := by decide
  bs_cons_rec := by decide
  bs_pend_len := by decide
  bs_pend_id := by decide
  bs_pend_size := by decide
  bs_pend_wd := by decide
  bs_nxt := by decide
  bs_tvlCap := by decide
  bs_totalLocked := by decide
  eb_len := by decide
  eb_val := by decide
  bp_val := fun _ _ _ _ h => by cases h; decide

/-- The pool genesis has room for a million actions. -/
theorem witnessGenesisHeadRoom : Runtime.HeadRoom ⟨0, witnessGenesis⟩ 1000000 where
  index := by decide
  resources := by decide
  holders := fun r => by
    have h : Runtime.holderCount witnessGenesis.base r ≤ 1 := by
      unfold Runtime.holderCount witnessGenesis setBalance genesisState
      simp only [Std.TreeMap.getElem?_insert]
      split
      · decide
      · simp
    show 9 + 42 * (Runtime.holderCount witnessGenesis.base r + 4 * 1000000) < 256 ^ 8
    omega
  nonces := by decide
  nonce := fun a => by
    show expectsNonce witnessGenesis a + 1000000 < 256 ^ 8
    have h : expectsNonce witnessGenesis a = 0 := by
      simp [expectsNonce, witnessGenesis, NonceState.empty]
    rw [h]; decide
  registry := by decide
  policies := by decide
  consumed := by decide
  pending := by decide
  budgets := by decide
  epoch := fun _ _ _ _ h => by cases h; decide

/-- The pool genesis along `poolWitnessLog`, whose fold logs at most its
    four entries. -/
@[witness_for Runtime.canonicalBounds_of_runtimeReachable]
theorem canonicalBounds_of_runtimeReachable_witness :
    witness_type% Runtime.canonicalBounds_of_runtimeReachable :=
  ⟨binaryPoolCfg, ⟨0, witnessGenesis⟩, _, witnessGenesisCanonical,
    witnessGenesisHeadRoom.mono (by
      have h := Runtime.runtimeFold_idx_le binaryPoolCfg ⟨0, witnessGenesis⟩ poolWitnessLog
      have hlen : poolWitnessLog.length = 4 := rfl
      omega),
    Runtime.runtime_trace_reachable binaryPoolCfg ⟨0, witnessGenesis⟩ poolWitnessLog, trivial⟩

/-- The pool genesis has well-formed cells. -/
theorem witnessGenesisCells : StateCellsWellFormed witnessGenesis := by
  unfold StateCellsWellFormed CellTag.KeyBounded
  decide

/-- The pool genesis along `poolWitnessLog`. -/
@[witness_for Runtime.stateCellsWellFormed_of_runtimeReachable]
theorem stateCellsWellFormed_of_runtimeReachable_witness :
    witness_type% Runtime.stateCellsWellFormed_of_runtimeReachable :=
  ⟨binaryPoolCfg, ⟨0, witnessGenesis⟩, _, witnessGenesisCells,
    Runtime.runtime_trace_reachable binaryPoolCfg ⟨0, witnessGenesis⟩ poolWitnessLog, trivial⟩

/-- A pool transfer submitted twice, then the pool's next two. -/
def replayWitnessLog : List SignedAction :=
  [ { action := .transfer 0 gasPoolActor sequencerActor 100, signer := gasPoolActor, nonce := 0,
      sig := default },
    { action := .transfer 0 gasPoolActor sequencerActor 100, signer := gasPoolActor, nonce := 0,
      sig := default },
    { action := .transfer 0 gasPoolActor sequencerActor 50, signer := gasPoolActor, nonce := 1,
      sig := default },
    { action := .transfer 0 gasPoolActor sequencerActor 25, signer := gasPoolActor, nonce := 2,
      sig := default } ]

/-- One deposit submitted twice, the second time re-signed as a
    `depositWithFee` with the same id, then two fresh deposits. -/
def depositReplayWitnessLog : List SignedAction :=
  [ { action := .deposit 0 7 5 70, signer := bridgeActor, nonce := 0, sig := default },
    { action := .depositWithFee 0 7 gasPoolActor 5 0 0 70 0, signer := bridgeActor, nonce := 1,
      sig := default },
    { action := .deposit 0 7 5 71, signer := bridgeActor, nonce := 1, sig := default },
    { action := .deposit 0 7 5 72, signer := bridgeActor, nonce := 2, sig := default } ]

/-- The repeated transfer, folded from `witnessGenesis`. -/
@[witness_for Runtime.nonce_never_reused]
theorem nonce_never_reused_witness : witness_type% Runtime.nonce_never_reused :=
  ⟨binaryPoolCfg, ⟨0, witnessGenesis⟩, replayWitnessLog, trivial⟩

/-- The re-signed deposit, folded from `witnessGenesis`. -/
@[witness_for Runtime.deposit_never_reapplied]
theorem deposit_never_reapplied_witness : witness_type% Runtime.deposit_never_reapplied :=
  ⟨binaryPoolCfg, ⟨0, witnessGenesis⟩, depositReplayWitnessLog, trivial⟩

/-! ## C-3: the trace-length bound on the nonce head -/

/-- A verifier that accepts every signature. -/
abbrev acceptAll : PublicKey → ByteArray → Signature → Bool := fun _ _ _ => true

/-- The empty state with actor `7` registered and a free tier of 10
    actions. -/
def nonceWitnessGenesis : ExtendedState :=
  { ExtendedState.empty with
    registry := KeyRegistry.empty.register 7 ByteArray.empty
    budgetPolicy := .bounded 10 1 1 0 }

/-- Actor `7` freezing resource `0` at nonce `n`. -/
def freezeAt (n : Nat) : SignedAction :=
  { action := .freezeResource 0, signer := 7, nonce := n, sig := default }

/-- The first step is admissible. -/
theorem nonceWitness_adm0 :
    BridgeAdmissibleWith acceptAll AuthorityPolicy.unrestricted ByteArray.empty
      nonceWitnessGenesis (freezeAt 0) := by decide

/-- The state after the first step. -/
abbrev nonceWitness1 : ExtendedState :=
  apply_bridge_admissible_with acceptAll AuthorityPolicy.unrestricted ByteArray.empty
    nonceWitnessGenesis (freezeAt 0) 0 nonceWitness_adm0

/-- The second step is admissible. -/
theorem nonceWitness_adm1 :
    BridgeAdmissibleWith acceptAll AuthorityPolicy.unrestricted ByteArray.empty
      nonceWitness1 (freezeAt 1) := by decide

/-- The state after the second step. -/
abbrev nonceWitness2 : ExtendedState :=
  apply_bridge_admissible_with acceptAll AuthorityPolicy.unrestricted ByteArray.empty
    nonceWitness1 (freezeAt 1) 1 nonceWitness_adm1

/-- The third step is admissible. -/
theorem nonceWitness_adm2 :
    BridgeAdmissibleWith acceptAll AuthorityPolicy.unrestricted ByteArray.empty
      nonceWitness2 (freezeAt 2) := by decide

/-- A three-step admissible trace of actor `7`, nonces 0 to 2. -/
@[witness_for expectsNonce_le_of_reachableIn]
theorem expectsNonce_le_of_reachableIn_witness :
    witness_type% expectsNonce_le_of_reachableIn :=
  ⟨acceptAll, AuthorityPolicy.unrestricted, ByteArray.empty, 3, nonceWitnessGenesis, _,
    .step (freezeAt 0) 0 nonceWitness_adm0 (.step (freezeAt 1) 1 nonceWitness_adm1
      (.step (freezeAt 2) 2 nonceWitness_adm2 (.refl _))), 7, trivial⟩


/-! ## KR.6: the kernel's theorems over `ExtendedState` -/

/-- A transition whose precondition never holds. -/
def refusedExt : Runtime.ExtTransition := ⟨fun _ => False, fun _ => inferInstance, id⟩

/-- A transition whose precondition always holds. -/
def acceptedExt : Runtime.ExtTransition := ⟨fun _ => True, fun _ => inferInstance, id⟩

/-- `refusedExt` at the empty state. -/
@[witness_for Runtime.ext_impl_noop_if_not_pre]
theorem ext_impl_noop_if_not_pre_witness :
    witness_type% Runtime.ext_impl_noop_if_not_pre :=
  ⟨ExtendedState.empty, refusedExt, fun h => h, trivial⟩

/-- `acceptedExt` at the empty state. -/
@[witness_for Runtime.ext_impl_refines_spec]
theorem ext_impl_refines_spec_witness :
    witness_type% Runtime.ext_impl_refines_spec :=
  ⟨ExtendedState.empty, acceptedExt, trivial, trivial⟩

/-- The configuration of the three-step nonce witness, as a runtime. -/
def acceptAllCfg : Runtime.RuntimeConfig :=
  { verify := acceptAll, policy := AuthorityPolicy.unrestricted, deploymentId := ByteArray.empty }

/-- Actor `7`'s first freeze passes the runtime's precondition. -/
theorem firstFreezeAdmitted :
    (Runtime.runtimeTransition acceptAllCfg 0 (freezeAt 0)).pre nonceWitnessGenesis :=
  ⟨nonceWitness_adm0, by decide⟩

/-- The runtime's own transitions preserve the amount bound from a
    genesis with no balances. -/
@[witness_for Runtime.ext_invariant_preservation]
theorem ext_invariant_preservation_witness :
    witness_type% Runtime.ext_invariant_preservation :=
  ⟨fun t => ∃ idx st, t = Runtime.runtimeTransition acceptAllCfg idx st, BalancesBounded,
    nonceWitnessGenesis, balancesBounded_genesis _ rfl,
    fun es t ⟨idx, st, ht⟩ hb hpre => by
      subst ht; exact Runtime.balancesBounded_runtimeTransition _ _ _ _ hb hpre,
    _, .step _ _ ⟨0, freezeAt 0, rfl⟩ .refl firstFreezeAdmitted, trivial⟩

/-- The budget leg accepts actor `7`'s first freeze. -/
theorem firstFreezeBudgeted :
    (apply_bridge_admissible_with_budget acceptAll AuthorityPolicy.unrestricted ByteArray.empty
      (nonceWitnessGenesis.withAdvancedEpoch 0) (freezeAt 0) 0 nonceWitness_adm0
      {}).isSome = true := by decide

/-- Actor `7`'s first freeze is accepted by the runtime. -/
@[witness_for Runtime.runtimeStep_ext]
theorem runtimeStep_ext_witness : witness_type% Runtime.runtimeStep_ext :=
  ⟨acceptAllCfg, nonceWitnessGenesis, _, 0, freezeAt 0,
    (Runtime.runtimeStep_ok_iff _ _ _ _ _).2 ⟨nonceWitness_adm0,
      (Option.some_get firstFreezeBudgeted).symm⟩, trivial⟩

end LegalKernel.Meta.Witnesses
