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
import LegalKernel.FaultProof.CanonicalBounds
import LegalKernel.FaultProof.Frontier
import LegalKernel.FaultProof.MultiProof
import LegalKernel.FaultProof.SmtProof
import LegalKernel.FaultProof.CellWrites
import LegalKernel.FaultProof.Terminate
import LegalKernel.FaultProof.BoundsReachable
import LegalKernel.Bridge.RuntimeAccounting
import LegalKernel.Runtime.LogFile
import LegalKernel.Runtime.Question
import LegalKernel.Runtime.ReplayProtection
import LegalKernel.Bridge.PolicyTables
import LegalKernel.Bridge.Inbox
import LegalKernel.Runtime.QueuedAction
import LegalKernel.Runtime.KeyOwner
import LegalKernel.Runtime.L1Deposits
import LegalKernel.Runtime.PosterPay
import LegalKernel.Runtime.SignedLimits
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
`LegalKernel/Meta/Headlines.lean`, and those that need a
collision-free hash in `LegalKernel/Meta/HashWitnesses.lean`.  Headlines
whose witness needs a
later unit's machinery (an accepted bundle, an admissible signed
action under the opaque `Verify`) carry `@[headline_owed … "UNIT"]` instead of
`@[headline]` and have no witness here yet.
-/

namespace LegalKernel.Meta.Witnesses

open LegalKernel LegalKernel.Laws LegalKernel.Authority LegalKernel.Encoding
open LegalKernel.FaultProof LegalKernel.Bridge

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

/-- The key every account signs with in the runs below. -/
def witnessKey : PublicKey := ⟨#[1]⟩

/-- A signed transfer with a 65-byte signature. -/
def sampleSigned : SignedAction :=
  { action := sampleAction, signer := 1, nonce := 0, sig := ByteArray.mk (Array.replicate 65 7), limits := {} }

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

/-- A five-wei deposit. -/
def sampleDeposit : DepositRecord := ⟨0, 5⟩

/-- The sample deposit record is within every bound. -/
@[witness_for Encoding.Bridge.DepositRecord.encode_injective]
theorem depositRecord_encode_injective_witness :
    witness_type% Encoding.Bridge.DepositRecord.encode_injective :=
  ⟨sampleDeposit, sampleDeposit, by decide, by decide, rfl, trivial⟩

/-- A five-unit pending withdrawal to the zero address. -/
def sampleWithdrawal : PendingWithdrawal := ⟨0, EthAddress.zero, 5, 0, 0, 0⟩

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

/-- An absent cell opens in the empty tree. -/
@[witness_for SmtMultiProof.root_proveCells]
theorem root_proveCells_witness : witness_type% SmtMultiProof.root_proveCells :=
  ⟨Runtime.hashBytes, Runtime.hashBytes_size, true, [], [(emptyHash, none)], by simp,
   by simp [Opens], List.pairwise_singleton _ _, .nil, by simp [emptyHash_size], by simp, trivial⟩

/-- The empty entry list is a permutation of itself. -/
@[witness_for smtRoot_perm]
theorem smtRoot_perm_witness : witness_type% smtRoot_perm :=
  ⟨Runtime.hashBytes, Runtime.hashBytes_size, 0, [], [], .nil, .nil, trivial⟩

/-- The deployed hash, on two cells. -/
@[witness_for keysSeparated_cellTags]
theorem keysSeparated_cellTags_witness : witness_type% keysSeparated_cellTags :=
  ⟨Runtime.hashBytes, Runtime.hashBytes_size, [.balance 0 1, .balance 0 2], trivial⟩

/-- The deployed hash, on two cells. -/
@[witness_for pathSorted_frontierOf]
theorem pathSorted_frontierOf_witness : witness_type% pathSorted_frontierOf :=
  ⟨Runtime.hashBytes, Runtime.hashBytes_size, [.balance 0 1, .balance 0 2], trivial⟩

/-- The deployed hash, on two cells. -/
@[witness_for frontierOf_keys_nodup]
theorem frontierOf_keys_nodup_witness : witness_type% frontierOf_keys_nodup :=
  ⟨Runtime.hashBytes, Runtime.hashBytes_size, [.balance 0 1, .balance 0 2], trivial⟩

/-- Copying a nonce cell between two genesis states. -/
@[witness_for getCellValue_setCell_getCellValue]
theorem getCellValue_setCell_getCellValue_witness :
    witness_type% getCellValue_setCell_getCellValue :=
  ⟨ExtendedState.empty, ExtendedState.empty, .nonce 1,
   by
     constructor <;> first
       | exact BudgetState.balance_lt (by decide) (by decide)
       | decide
       | exact fun _ h => nomatch h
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

/-- The empty extended state holds no balance, so every balance is
    under the amount ceiling. -/
theorem emptyBalancesBounded : BalancesBounded ExtendedState.empty :=
  balancesBounded_genesis _ rfl

/-- A deposit of 5 into genesis: the credit's own conjunct bounds it. -/
@[witness_for balancesBounded_apply_impl]
theorem balancesBounded_apply_impl_witness :
    witness_type% balancesBounded_apply_impl :=
  ⟨.deposit 0 1 5 0, 0, genesisState, emptyBalancesBounded, by decide, 0, 0, trivial⟩

/-- Genesis after a deposit of 5 to actor 1 in resource 0. -/
def creditedState : ExtendedState :=
  { ExtendedState.empty with
    base := (Action.toTransition (.deposit 0 1 5 0) 0).apply_impl genesisState }

/-- The credited state is under the ceiling, by the headline itself. -/
theorem creditedBalancesBounded : BalancesBounded creditedState :=
  balancesBounded_apply_impl (.deposit 0 1 5 0) 0 genesisState emptyBalancesBounded (by decide)

/-- The credited state, reached from itself; it holds one balance entry. -/
@[witness_for canonicalBounds_base_amt_of_reachable]
theorem canonicalBounds_base_amt_of_reachable_witness :
    witness_type% canonicalBounds_base_amt_of_reachable :=
  ⟨fun _ _ _ => true, AuthorityPolicy.unrestricted, ByteArray.empty, creditedState,
    creditedState, creditedBalancesBounded, .refl _, _, List.mem_cons_self, _, List.mem_cons_self,
    trivial⟩

/-! ## CA: chain accounting over the runtime -/

/-- A table that grants nothing. -/
def denyAllTable : PolicyTable := { rows := [], default := .deny }

/-- A runtime configuration under `denyAllTable`. -/
def denyAllCfg : Runtime.RuntimeConfig :=
  { verify := fun _ _ _ => true, policy := denyAllTable.toPolicy, deploymentId := ByteArray.empty }

/-- The empty state is a bridge genesis for resource `0`. -/
theorem emptyBridgeGenesisOk : Bridge.BridgeGenesisOk [0] ExtendedState.empty :=
  ⟨fun k hk => by simp [ExtendedState.empty, Bridge.BridgeState.empty] at hk, by intro r _; rfl⟩

/-- A log mixing a deposit, two transfers and a withdrawal. -/
def chainWitnessLog : List (Nat × LedgerAction) :=
  [ (0, { action := .deposit 0 1 5 0, signer := 1, origin := .signed 0 default }),
    (1, { action := .transfer 0 1 2 3, signer := 1, origin := .signed 1 default }),
    (2, { action := .transfer 0 2 1 1, signer := 1, origin := .signed 2 default }),
    (3, { action := .withdraw 0 1 2 Bridge.EthAddress.zero 2, signer := 1, origin := .signed 3 default }) ]

/-- The empty state run through `chainWitnessLog`. -/
@[witness_for Bridge.chain_conserves]
theorem chain_conserves_witness : witness_type% Bridge.chain_conserves :=
  ⟨denyAllCfg, [0], ⟨0, ExtendedState.empty⟩, _,
    Runtime.runtime_trace_reachable denyAllCfg ⟨0, ExtendedState.empty⟩ chainWitnessLog,
    emptyBridgeGenesisOk, trivial⟩

/-- Solvency at resource `0` after `chainWitnessLog`. -/
@[witness_for Bridge.chain_solvent]
theorem chain_solvent_witness : witness_type% Bridge.chain_solvent :=
  ⟨denyAllCfg, [0], ExtendedState.empty, emptyBridgeGenesisOk,
    chainWitnessLog, 0, List.mem_cons_self, trivial⟩

/-- The escrow identity at resource `0` after `chainWitnessLog`. -/
@[witness_for Bridge.chain_accounting_equation]
theorem chain_accounting_equation_witness : witness_type% Bridge.chain_accounting_equation :=
  ⟨denyAllCfg, [0], ExtendedState.empty, emptyBridgeGenesisOk,
    chainWitnessLog, 0, List.mem_cons_self, trivial⟩

/-! ## Runtime traces under the binary's table

The witnesses below run real runtime traces: a verifier that accepts
every signature, the binary's table, and a genesis whose signers are
registered and hold a budget, so their submissions are logged
(`Test/Bridge/GasPoolCover.lean` checks what they come to). -/

/-- A runtime configuration under the binary's table. -/
def binaryCfg : Runtime.RuntimeConfig :=
  { verify := fun _ _ _ => true, policy := binaryTable.toPolicy, deploymentId := ByteArray.empty }

/-- Actor `7` holds 1000 wei and 10 budget units, which the pool holds the
    ETH for, and a key. -/
def witnessGenesis : ExtendedState :=
  { base := setBalance (setBalance genesisState 0 7 1000) 0 gasPoolActor (10 * weiPerBudgetUnit)
  , nonces := NonceState.empty
  , registry := KeyRegistry.empty.register 7 witnessKey
  , budgets := BudgetState.empty.credit 7 10 }

/-- What the actions below cost: 2 units, of which actor `8`, who posts
    them, gets 1. -/
def witnessTerms : Terms := { charge := 2, poster := 8, pay := 1 }

/-- Actor `7` sends `amount` wei to actor `8`. -/
def witnessSend (amount : Amount) (nonce : Nonce) : LedgerAction :=
  { action := .transfer 0 7 8 amount, signer := 7, origin := .signed nonce default witnessTerms }

/-- Two transfers, a sale of budget, and between them actor `7`'s attempt to
    take the pool's ETH without selling any. -/
def poolWitnessLog : List (Nat × LedgerAction) :=
  [ (0, witnessSend 100 0),
    (1, { action := .transfer 0 gasPoolActor 7 900, signer := 7
          origin := .signed 1 default witnessTerms }),
    (2, { action := .sellBudget 3, signer := 7, origin := .signed 1 default witnessTerms }),
    (3, witnessSend 25 2) ]

/-- The binary's table guards the pool along `poolWitnessLog`, whose
    postings pay less than they charge. -/
@[witness_for Bridge.pool_covers_unspent_budget]
theorem pool_covers_unspent_budget_witness :
    witness_type% Bridge.pool_covers_unspent_budget :=
  ⟨binaryCfg, binaryTable_poolGuarded, ⟨0, witnessGenesis⟩, poolWitnessLog,
    by
      have h_all : ∀ e ∈ poolWitnessLog, e.2.terms.pay ≤ e.2.terms.charge := by decide
      intro st h
      obtain ⟨e, h_e, rfl⟩ := Runtime.runtimeFoldLogged_mem h
      exact h_all e h_e,
    by decide, trivial⟩

/-- Every field of the pool genesis fits its head. -/
theorem witnessGenesisCanonical : ExtendedState.CanonicalBounds witnessGenesis where
  base_amt := by decide
  nonces_val := by decide
  registry_size := by decide
  lp_pol := by decide
  bs_cons_id := by decide
  bs_cons_rec := by decide
  bs_pend_id := by decide
  bs_pend_wd := by decide
  bs_nxt := by decide
  budget_val := BudgetState.balance_lt (by decide) (by decide)
  records_fit := by decide

/-- The pool genesis has room for a million actions. -/
theorem witnessGenesisHeadRoom : Runtime.HeadRoom ⟨0, witnessGenesis⟩ 1000000 where
  index := by decide
  nonce := fun a => by
    show expectsNonce witnessGenesis a + 1000000 < 256 ^ 8
    have h : expectsNonce witnessGenesis a = 0 := by
      simp [expectsNonce, witnessGenesis, NonceState.empty]
    rw [h]; decide

/-- The pool genesis along `poolWitnessLog`, which ends at
    position 4 or before. -/
@[witness_for Runtime.canonicalBounds_of_runtimeReachable]
theorem canonicalBounds_of_runtimeReachable_witness :
    witness_type% Runtime.canonicalBounds_of_runtimeReachable :=
  ⟨binaryCfg, ⟨0, witnessGenesis⟩, _, witnessGenesisCanonical,
    witnessGenesisHeadRoom.mono (by
      have h := Runtime.runtimeFold_idx_le binaryCfg ⟨0, witnessGenesis⟩ poolWitnessLog 4
        (by decide) (by decide)
      omega),
    Runtime.runtime_trace_reachable binaryCfg ⟨0, witnessGenesis⟩ poolWitnessLog, trivial⟩

/-- The pool genesis has well-formed cells. -/
theorem witnessGenesisCells : StateCellsWellFormed witnessGenesis := by
  unfold StateCellsWellFormed CellTag.KeyBounded
  decide

/-- The pool genesis along `poolWitnessLog`. -/
@[witness_for Runtime.stateCellsWellFormed_of_runtimeReachable]
theorem stateCellsWellFormed_of_runtimeReachable_witness :
    witness_type% Runtime.stateCellsWellFormed_of_runtimeReachable :=
  ⟨binaryCfg, ⟨0, witnessGenesis⟩, _, witnessGenesisCells,
    Runtime.runtime_trace_reachable binaryCfg ⟨0, witnessGenesis⟩ poolWitnessLog, trivial⟩

/-- A transfer submitted twice, then the signer's next two. -/
def replayWitnessLog : List (Nat × LedgerAction) :=
  [(0, witnessSend 100 0), (1, witnessSend 100 0), (2, witnessSend 50 1), (3, witnessSend 25 2)]

/-- One deposit submitted twice, the second time as a `depositWithFee`
    with the same id, then two fresh deposits. -/
def depositReplayWitnessLog : List (Nat × LedgerAction) :=
  [ (0, { action := .deposit 0 7 5 70, signer := bridgeActor, origin := .deposited }),
    (1, { action := .depositWithFee 7 5 0 70 0, signer := bridgeActor, origin := .deposited }),
    (2, { action := .deposit 0 7 5 71, signer := bridgeActor, origin := .deposited }),
    (3, { action := .deposit 0 7 5 72, signer := bridgeActor, origin := .deposited }) ]

/-- The repeated transfer, folded from `witnessGenesis`. -/
@[witness_for Runtime.nonce_never_reused]
theorem nonce_never_reused_witness : witness_type% Runtime.nonce_never_reused :=
  ⟨binaryCfg, ⟨0, witnessGenesis⟩, replayWitnessLog, trivial⟩

/-- The repeated deposit, folded from `witnessGenesis`. -/
@[witness_for Runtime.deposit_never_reapplied]
theorem deposit_never_reapplied_witness : witness_type% Runtime.deposit_never_reapplied :=
  ⟨binaryCfg, ⟨0, witnessGenesis⟩, depositReplayWitnessLog, trivial⟩

/-! ## DA.6a: the L1 inbox -/

/-- Three calls: address 11 twice, with one from address 12 between them. -/
def inboxWitnessCalls : List InboxCall :=
  [⟨⟨11, by decide⟩, .replaceKey 4 .empty, 0, 60⟩,
    ⟨⟨12, by decide⟩, .withdraw 0 5 3 ⟨12, by decide⟩ 2, 1, 60⟩,
    ⟨⟨11, by decide⟩, .transfer 0 4 5 3, 1, 60⟩]

/-- Three entries of one block. -/
@[witness_for Lane.batch_slots_disjoint]
theorem batch_slots_disjoint_witness : witness_type% Lane.batch_slots_disjoint :=
  ⟨queueLane, inboxWitnessCalls.map InboxCall.entry, trivial⟩

/-- A fourth entry, behind the three. -/
@[witness_for Lane.forced_included]
theorem forced_included_witness : witness_type% Lane.forced_included :=
  ⟨queueLane, inboxWitnessCalls.map InboxCall.entry, ⟨2, 10, 60⟩, by decide, by decide, trivial⟩

/-- The three calls. -/
@[witness_for Inbox.queued_acts_only_as_caller]
theorem queued_acts_only_as_caller_witness : witness_type% Inbox.queued_acts_only_as_caller :=
  let ⟨e, he⟩ := List.exists_mem_of_ne_nil (Inbox.ofCalls queueLane inboxWitnessCalls).queue
    (List.ne_nil_of_length_eq_add_one (show _ = 3 from rfl))
  ⟨queueLane, inboxWitnessCalls, by decide, e, he, trivial⟩

/-! ## SQ.1: the action list -/

/-- The bridge is address 1, and every draw gives the first place. -/
def listWitnessRules : Runtime.InboxRules := ⟨⟨1, by decide⟩, fun _ _ => 0, id, fun _ => false⟩

/-- Address 20 takes a seat, somebody draws for period 2, and turn 120 gets
    an action, a deposit, a relayed batch and a posting. -/
def listWitnessCalls : List Runtime.L1Call :=
  [⟨⟨20, by decide⟩, 10, 80000, 10 ^ 9, 1, .seat .enter⟩,
    ⟨⟨9, by decide⟩, 2200, 80000, 10 ^ 9, 1, .draw⟩,
    ⟨⟨11, by decide⟩, 3530, 80000, 10 ^ 9, 1, .queue .revokeLocalPolicy 200⟩,
    ⟨⟨1, by decide⟩, 3531, 80000, 10 ^ 9, 1, .deposit ⟨12, by decide⟩ 0 7 0 0⟩,
    ⟨⟨13, by decide⟩, 3532, 80000, 10 ^ 9, 1, .relay [[0]] 200⟩,
    ⟨⟨20, by decide⟩, 3601, 80000, 10 ^ 9, 1, .post 120 (List.replicate 8 [0])⟩]

/-- A call after turn 120 has closed. -/
@[witness_for Runtime.L1Inbox.order_from_l1]
theorem order_from_l1_witness : witness_type% Runtime.L1Inbox.order_from_l1 :=
  ⟨listWitnessRules, listWitnessCalls,
    [⟨⟨11, by decide⟩, 3655, 80000, 10 ^ 9, 1, .queue .revokeLocalPolicy 200⟩], 120, by decide, trivial⟩

/-- The same history with its three calls of sequencers. -/
@[witness_for Runtime.L1Inbox.entries_ignore_sequencers]
theorem entries_ignore_sequencers_witness :
    witness_type% Runtime.L1Inbox.entries_ignore_sequencers :=
  ⟨listWitnessRules, listWitnessCalls, trivial⟩

/-- The draw for period 2, which block 2100 gives. -/
@[witness_for Runtime.L1Inbox.draw_from_fixed_block]
theorem draw_from_fixed_block_witness : witness_type% Runtime.L1Inbox.draw_from_fixed_block :=
  ⟨listWitnessRules, listWitnessCalls, 2, 2100, .head _, trivial⟩

/-- The queued action. -/
@[witness_for Runtime.L1Inbox.queued_runs]
theorem queued_runs_witness : witness_type% Runtime.L1Inbox.queued_runs :=
  let ⟨e, he⟩ := List.exists_mem_of_ne_nil
    (Runtime.L1Inbox.ofCalls listWitnessRules listWitnessCalls).queue.queue
    (List.ne_nil_of_length_eq_add_one (show _ = 1 from rfl))
  ⟨listWitnessRules, listWitnessCalls, e, he, trivial⟩

/-- The deposit. -/
@[witness_for Runtime.L1Inbox.deposit_runs]
theorem deposit_runs_witness : witness_type% Runtime.L1Inbox.deposit_runs :=
  ⟨listWitnessRules, listWitnessCalls, 0, Nat.lt_of_lt_of_eq Nat.one_pos (Eq.symm rfl), trivial⟩

/-- The relayed batch, which has one slot. -/
@[witness_for Runtime.L1Inbox.relayed_included]
theorem relayed_included_witness : witness_type% Runtime.L1Inbox.relayed_included :=
  ⟨listWitnessRules, listWitnessCalls, _,
    List.mem_of_getElem? (show (Runtime.L1Inbox.ofCalls listWitnessRules
      listWitnessCalls).relays[0]? = some _ from rfl), 0, Nat.one_pos, trivial⟩

/-- The posting. -/
@[witness_for Runtime.L1Inbox.posted_by_holder]
theorem posted_by_holder_witness : witness_type% Runtime.L1Inbox.posted_by_holder :=
  ⟨listWitnessRules, listWitnessCalls, trivial⟩

/-- The turn of the posting, whose slots hold no action. -/
@[witness_for Runtime.L1Inbox.poster_pay_le_charges]
theorem poster_pay_le_charges_witness :
    witness_type% Runtime.L1Inbox.poster_pay_le_charges :=
  let ⟨e, he⟩ := List.exists_mem_of_ne_nil
    ((Runtime.L1Inbox.ofCalls listWitnessRules listWitnessCalls).turnList 120)
    (List.ne_nil_of_length_eq_add_one (show _ = 19 + 1 from rfl))
  ⟨listWitnessRules, listWitnessCalls, 120, e, he, trivial⟩

/-- The posting and the relayed batch. -/
@[witness_for Runtime.L1Inbox.poster_pay_le_cost_plus_margin]
theorem poster_pay_le_cost_plus_margin_witness :
    witness_type% Runtime.L1Inbox.poster_pay_le_cost_plus_margin :=
  ⟨listWitnessRules, listWitnessCalls, trivial⟩

/-- One seat, and then another is taken, the first given up and slashed. -/
@[witness_for holder_fixed]
theorem holder_fixed_witness : witness_type% holder_fixed :=
  ⟨fun _ _ => 0, 5, 120, [(⟨20, by decide⟩, 0, .enter)],
    [(⟨21, by decide⟩, 1, .enter), (⟨20, by decide⟩, 1, .leave 0), (⟨9, by decide⟩, 2, .slash 0)],
    by decide, trivial⟩

/-- Three seats, of which the first has left by the period asked about. -/
@[witness_for draw_has_no_empty_place]
theorem draw_has_no_empty_place_witness : witness_type% draw_has_no_empty_place :=
  ⟨[(⟨20, by decide⟩, 0, .enter), (⟨21, by decide⟩, 0, .enter), (⟨22, by decide⟩, 0, .enter),
    (⟨20, by decide⟩, 1, .leave 0)], 3, trivial⟩

/-- Actor `7` revokes its policy through the inbox, with no budget. -/
theorem queuedWitness_runs : ∃ es', Runtime.runtimeStep binaryCfg
    { witnessGenesis with budgets := BudgetState.empty } 0
    ⟨.revokeLocalPolicy, 7, .queued⟩ = .ok es' := ⟨_, rfl⟩

/-- Actor `7`, whose nonce a thief has moved. -/
@[witness_for Runtime.queued_ignores_nonce]
theorem queued_ignores_nonce_witness : witness_type% Runtime.queued_ignores_nonce :=
  ⟨binaryCfg, witnessGenesis, 0, .revokeLocalPolicy, 7,
    (advanceNonce witnessGenesis 7).nonces, trivial⟩

/-- Actor `7`, who has no budget at all. -/
@[witness_for Runtime.queued_needs_no_budget]
theorem queued_needs_no_budget_witness : witness_type% Runtime.queued_needs_no_budget :=
  let ⟨es', h⟩ := queuedWitness_runs
  ⟨binaryCfg, _, es', 0, .revokeLocalPolicy, 7, h, trivial⟩

/-- Actor `7`, whose key is switched off. -/
@[witness_for Runtime.disabled_key_never_signs]
theorem disabled_key_never_signs_witness : witness_type% Runtime.disabled_key_never_signs :=
  ⟨binaryCfg, { witnessGenesis with registry := KeyRegistry.empty.register 7 .empty }, 0,
    { action := .revokeLocalPolicy, signer := 7, nonce := 0, sig := default, limits := {} }, witnessTerms, .empty,
    by decide, rfl, trivial⟩

/-! ## AD.8: whose key it is -/

/-- Account `7`, which has no key, queues its first. -/
theorem firstKey_runs : ∃ es', Runtime.runtimeStep binaryCfg
    { witnessGenesis with registry := KeyRegistry.empty } 0
    ⟨.replaceKey 7 ⟨Array.replicate 33 2⟩, 7, .queued⟩ = .ok es' ∧
      es'.registry[(7 : ActorId)]? ≠ (KeyRegistry.empty)[(7 : ActorId)]? := by
  refine ⟨_, rfl, ?_⟩
  decide

/-- Account `7`'s first key. -/
@[witness_for Runtime.key_changes_only_by_owner]
theorem key_changes_only_by_owner_witness : witness_type% Runtime.key_changes_only_by_owner :=
  let ⟨es', h, h_key⟩ := firstKey_runs
  ⟨binaryCfg, Runtime.keysOwnerBound_binaryTable, _, es', 0, _, h, 7, h_key, trivial⟩

/-! ## SQ: a signer's limits -/

/-- Actor `7` agrees to pay up to 3 units, up to turn 4. -/
def limitedSend : SignedAction :=
  { action := .transfer 0 7 8 100, signer := 7, nonce := 0, sig := default
  , limits := { maxCharge := 3, lastTurn := 4 } }

/-- It runs at 2 units, in turn 0. -/
theorem limitedSend_runs : ∃ es', Runtime.runtimeStep binaryCfg witnessGenesis 0
    (limitedSend.toLedger witnessTerms) = .ok es' := ⟨_, rfl⟩

/-- An action inside its limits. -/
@[witness_for Runtime.charge_le_signed_max]
theorem charge_le_signed_max_witness : witness_type% Runtime.charge_le_signed_max :=
  let ⟨es', h⟩ := limitedSend_runs
  ⟨binaryCfg, witnessGenesis, es', 0, limitedSend, witnessTerms, h, trivial⟩

/-- The same action at 4 units. -/
@[witness_for Runtime.past_limits_is_noop]
theorem past_limits_is_noop_witness : witness_type% Runtime.past_limits_is_noop :=
  ⟨binaryCfg, witnessGenesis, 0, limitedSend, { charge := 4 }, .inl (by decide), trivial⟩

/-- The same action, asked about before it is signed. -/
@[witness_for Runtime.question_right]
theorem question_right_witness : witness_type% Runtime.question_right :=
  ⟨fun _ _ _ => true,
    { Runtime.CommittedState.of witnessGenesis with
      policy := AuthorityPolicy.unrestricted, prevHash := default, logIndex := 0, next := 0
      logPath := "", deploymentId := .empty },
    fun _ => none, limitedSend, rfl, trivial⟩

/-! ## C-3: the trace-length bound on the nonce head -/

/-- A verifier that accepts every signature. -/
abbrev acceptAll : PublicKey → ByteArray → Signature → Bool := fun _ _ _ => true

/-- The empty state with actor `7` registered and a budget of 10
    actions. -/
def nonceWitnessGenesis : ExtendedState :=
  { ExtendedState.empty with
    registry := KeyRegistry.empty.register 7 witnessKey
    budgets := BudgetState.empty.credit 7 10 }

/-! ## AD: deposits from L1

One deposit of ETH, one that also buys budget, and one of BOLD, credited to
actor `7` out of order behind an action it queued. -/

/-- The resources the bridge carries: ETH (`0`) and BOLD (`1`). -/
def bridgedResources : List ResourceId := [0, 1]

/-- What the bridge recorded. -/
def l1WitnessRecord : List Runtime.L1Deposit :=
  [⟨7, 0, 500, 0, 0⟩, ⟨7, 0, 100, 5000000000, 1000000000⟩, ⟨7, 1, 300, 0, 0⟩]

/-- The bridge could take them. -/
theorem l1WitnessRecord_accepted : Runtime.BridgeAccepts bridgedResources l1WitnessRecord where
  bridged := by decide
  ids := by decide
  fee := by decide
  bounded r := by
    simp only [Runtime.depositedOnL1, l1WitnessRecord, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Runtime.L1Deposit.entry, DepositRecord.amountAt]
    by_cases h_eth : 0 = r
    · subst h_eth; decide
    · by_cases h_bold : 1 = r
      · subst h_bold; decide
      · simp only [h_eth, h_bold, ite_false]; decide

/-- Actor `7` has a key and a budget, and nobody has any money. -/
theorem l1Witness_deployment : Runtime.DepositsFromL1 bridgedResources
    nonceWitnessGenesis :=
  ⟨⟨fun k hk => by simp [nonceWitnessGenesis, ExtendedState.empty, BridgeState.empty] at hk,
    by intro r _; rfl⟩, rfl⟩

/-- The entries. -/
def l1WitnessList : List (Nat × Runtime.ListEntry) :=
  [(0, .queued 7 .revokeLocalPolicy), (1, .deposit 1), (2, .deposit 0), (3, .deposit 2)]

/-- The books after the list hold deposit 1. -/
@[witness_for Runtime.only_recorded_deposits_credited]
theorem only_recorded_deposits_credited_witness :
    witness_type% Runtime.only_recorded_deposits_credited :=
  ⟨binaryCfg, _, _, l1WitnessRecord, l1WitnessList, l1Witness_deployment,
    l1WitnessRecord_accepted, 1, ⟨0, 5000000100⟩, rfl, trivial⟩

/-- The deposit that buys budget, first of the three. -/
@[witness_for Runtime.deposit_always_applies]
theorem deposit_always_applies_witness : witness_type% Runtime.deposit_always_applies :=
  ⟨binaryCfg, _, _, l1WitnessRecord, l1WitnessList, l1Witness_deployment,
    l1WitnessRecord_accepted, by decide,
    l1WitnessList.take 1, l1WitnessList.drop 2, 1, 1, ⟨7, 0, 100, 5000000000, 1000000000⟩,
    rfl, rfl, by decide +kernel, trivial⟩

/-- Actor `7` revoking its policy at nonce `n`. -/
def revokeAt (n : Nat) : LedgerAction :=
  { action := .revokeLocalPolicy, signer := 7, origin := .signed n default }

/-- The first step is admissible. -/
theorem nonceWitness_adm0 :
    BridgeAdmissibleWith acceptAll AuthorityPolicy.unrestricted ByteArray.empty
      nonceWitnessGenesis (revokeAt 0) := by decide

/-- The state after the first step. -/
abbrev nonceWitness1 : ExtendedState :=
  apply_bridge_admissible_with acceptAll AuthorityPolicy.unrestricted ByteArray.empty
    nonceWitnessGenesis (revokeAt 0) 0 nonceWitness_adm0

/-- The second step is admissible. -/
theorem nonceWitness_adm1 :
    BridgeAdmissibleWith acceptAll AuthorityPolicy.unrestricted ByteArray.empty
      nonceWitness1 (revokeAt 1) := by decide

/-- The state after the second step. -/
abbrev nonceWitness2 : ExtendedState :=
  apply_bridge_admissible_with acceptAll AuthorityPolicy.unrestricted ByteArray.empty
    nonceWitness1 (revokeAt 1) 1 nonceWitness_adm1

/-- The third step is admissible. -/
theorem nonceWitness_adm2 :
    BridgeAdmissibleWith acceptAll AuthorityPolicy.unrestricted ByteArray.empty
      nonceWitness2 (revokeAt 2) := by decide

/-- A three-step admissible trace of actor `7`, nonces 0 to 2. -/
@[witness_for expectsNonce_le_of_reachableIn]
theorem expectsNonce_le_of_reachableIn_witness :
    witness_type% expectsNonce_le_of_reachableIn :=
  ⟨acceptAll, AuthorityPolicy.unrestricted, ByteArray.empty, 3, nonceWitnessGenesis, _,
    .step (revokeAt 0) 0 nonceWitness_adm0 (.step (revokeAt 1) 1 nonceWitness_adm1
      (.step (revokeAt 2) 2 nonceWitness_adm2 (.refl _))), 7, trivial⟩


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

/-- Actor `7`'s first action passes the runtime's precondition. -/
theorem firstRevokeAdmitted :
    (Runtime.runtimeTransition acceptAllCfg 0 (revokeAt 0)).pre nonceWitnessGenesis :=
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
    _, .step _ _ ⟨0, revokeAt 0, rfl⟩ .refl firstRevokeAdmitted, trivial⟩

/-- The budget leg accepts actor `7`'s first action. -/
theorem firstRevokeBudgeted :
    (apply_bridge_admissible_with_budget acceptAll AuthorityPolicy.unrestricted ByteArray.empty
      nonceWitnessGenesis (revokeAt 0) 0 nonceWitness_adm0).isSome = true := by decide

/-- Actor `7`'s first action is accepted by the runtime. -/
@[witness_for Runtime.runtimeStep_ext]
theorem runtimeStep_ext_witness : witness_type% Runtime.runtimeStep_ext :=
  ⟨acceptAllCfg, nonceWitnessGenesis, _, 0, revokeAt 0,
    (Runtime.runtimeStep_ok_iff _ _ _ _ _).2 ⟨nonceWitness_adm0,
      (Option.some_get firstRevokeBudgeted).symm⟩, trivial⟩

end LegalKernel.Meta.Witnesses
