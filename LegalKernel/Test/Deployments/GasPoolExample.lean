-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Deployments.GasPoolExample — Workstream GP.7.4
integration tests for the worked unified-gas-pool deployment.

`docs/dev_history/unified_gas_pool_plan.md` WU GP.7.4.

End-to-end coverage of `Deployments.Examples.GasPoolExample`:

  * **The worked sequence runs** through the bridge-aware admission
    gate (`runGasPoolExamplePure` returns `.ok`): a bridge ETH
    `depositWithFee`, a bridge BOLD `depositWithFee`, and the two
    capped sequencer claims (ETH + BOLD legs) are all admitted.
  * **Post-state balances** are exactly the expected user / pool /
    sequencer figures on both legs.
  * **The L2 budget grants landed**: the user's `currentBudget` is the
    free tier plus both deposit grants.
  * **Genesis fidelity**: the genesis state declares `gasPoolPolicy`
    for `gasPoolActor` (the state half of the GP.7.4 wiring).
  * **The discipline that makes the bound hold** (negative cases,
    against a well-funded pool so the cap — not the balance — is the
    limiter): over-cap ETH / BOLD claims, a pool meta-action
    (`revokeLocalPolicy`), a victim-sender claim, and a non-sequencer
    recipient are all REJECTED under the genesis policy.
  * **The intersection narrows ONLY the pool**: a regular user's
    transfer is still admitted.
  * **The IO entry runs end-to-end via the `knomosis` binary's path**:
    `runGasPoolExample` (the `gas-pool-demo` subcommand) processes the
    four steps to a persisted log and replays it, returning exit 0.
  * **Term-level API stability** for the GP.7.4 genesis-hook theorems
    and the example's proof-carrying demonstrations.
-/

import LegalKernel.Test.Framework
import LegalKernel.Bridge.GasPoolPolicy
import Deployments.Examples.GasPoolExample

namespace LegalKernel.Test.Deployments
namespace GasPoolExampleTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.Test
open Deployments.Examples.GasPoolExample

/-! ## Fixtures for the negative (discipline) cases

A genesis state whose pool is funded WELL ABOVE the per-action caps,
so a cap-violating claim is rejected by the cap clause — not merely by
the transfer precondition's balance check.  This isolates the policy's
cap discipline. -/

/-- The genesis state with `gasPoolActor` over-funded (5000 on each of
    the two gas legs, far above `maxDrainPerActionEth = 1000` /
    `maxDrainPerActionBold = 3000`). -/
def fundedState : ExtendedState :=
  { exampleState with
    base := setBalance (setBalance genesisState 0 gasPoolActor 5000) 1 gasPoolActor 5000 }

/-- A genesis state with `userActor` funded, for the "other actor is
    unrestricted" positive case. -/
def userFundedState : ExtendedState :=
  { exampleState with base := setBalance genesisState 0 userActor 1000 }

/-- `true` iff the demo-signed `action` by `signer` is bridge-admissible
    at `es` under the deployment's genesis policy. -/
def admissibleAt (es : ExtendedState) (signer : ActorId) (action : Action) : Bool :=
  let st := mkExampleSignedAction action signer es
  decide (BridgeAdmissibleWith exampleVerify examplePolicy exampleDeploymentId es st)

/-! ## Tests -/

/-- All GP.7.4 integration test cases. -/
def tests : List TestCase :=
  [ -- ## The worked sequence runs end-to-end through the admission gate.
    { name := "GP.7.4: worked ETH+BOLD deposit + dual sequencer claim sequence is admitted"
    , body := do
        match runGasPoolExamplePure with
        | .error e => throw <| IO.userError s!"worked sequence rejected: {e}"
        | .ok _ => pure ()
    }
  , -- ## Post-state balances on both legs.
    { name := "GP.7.4: final balances (user / pool / sequencer, ETH + BOLD legs)"
    , body := do
        match runGasPoolExamplePure with
        | .error e => throw <| IO.userError s!"worked sequence rejected: {e}"
        | .ok fs =>
          assertEq (expected := (9000 : Amount)) (actual := getBalance fs.base 0 userActor)
            "user ETH = userAmount of the ETH deposit"
          assertEq (expected := (27000 : Amount)) (actual := getBalance fs.base 1 userActor)
            "user BOLD = userAmount of the BOLD deposit"
          assertEq (expected := (200 : Amount)) (actual := getBalance fs.base 0 gasPoolActor)
            "pool ETH = fee skim (1000) − ETH claim (800)"
          assertEq (expected := (500 : Amount)) (actual := getBalance fs.base 1 gasPoolActor)
            "pool BOLD = fee skim (3000) − BOLD claim (2500)"
          assertEq (expected := (800 : Amount)) (actual := getBalance fs.base 0 sequencerActor)
            "sequencer ETH = ETH claim amount"
          assertEq (expected := (2500 : Amount)) (actual := getBalance fs.base 1 sequencerActor)
            "sequencer BOLD = BOLD claim amount"
    }
  , -- ## The L2 budget grants landed on the recipient.
    { name := "GP.7.4: deposits granted the user an L2 action budget (free tier + both grants)"
    , body := do
        match runGasPoolExamplePure with
        | .error e => throw <| IO.userError s!"worked sequence rejected: {e}"
        | .ok fs =>
          -- free tier 100 + ETH grant 50 + BOLD grant 150 = 300.
          assertEq (expected := (300 : Nat))
            (actual := EpochBudgetState.currentBudget fs.epochBudgets userActor 1 100)
            "user currentBudget = freeTier + ethGrant + boldGrant"
          -- gasPoolActor signed both claims (action cost 1 each): 100 − 2 = 98.
          assertEq (expected := (98 : Nat))
            (actual := EpochBudgetState.currentBudget fs.epochBudgets gasPoolActor 1 100)
            "gasPoolActor budget debited one unit per claim"
    }
  , -- ## Genesis fidelity (state half of the GP.7.4 wiring).
    { name := "GP.7.4: genesis state declares gasPoolPolicy for gasPoolActor"
    , body := do
        assertEq
          (expected := gasPoolPolicy maxDrainPerActionEth maxDrainPerActionBold)
          (actual := exampleState.localPolicies.lookup gasPoolActor)
          "lookup gasPoolActor = gasPoolPolicy mEth mBold"
    }
  , -- ## Discipline: over-cap claims are rejected (cap, not balance).
    { name := "GP.7.4 discipline: over-cap ETH claim rejected (pool over-funded)"
    , body := do
        if admissibleAt fundedState gasPoolActor (.transfer 0 gasPoolActor sequencerActor 1500) then
          throw <| IO.userError "over-cap ETH claim was admitted"
        else pure ()
    }
  , { name := "GP.7.4 discipline: over-cap BOLD claim rejected (pool over-funded)"
    , body := do
        if admissibleAt fundedState gasPoolActor (.transfer 1 gasPoolActor sequencerActor 3500) then
          throw <| IO.userError "over-cap BOLD claim was admitted"
        else pure ()
    }
  , -- ## Discipline: the GP.7.4 headline — pool meta-action rejected.
    { name := "GP.7.4 discipline: pool revokeLocalPolicy rejected (meta-action hole closed)"
    , body := do
        if admissibleAt fundedState gasPoolActor .revokeLocalPolicy then
          throw <| IO.userError "pool meta-action (revoke) was admitted"
        else pure ()
    }
  , -- ## Discipline: fund-safety — victim-sender claim rejected.
    { name := "GP.7.4 discipline: victim-sender pool claim rejected (fund safety)"
    , body := do
        -- gasPoolActor signs a transfer whose SENDER is the user.
        if admissibleAt fundedState gasPoolActor (.transfer 0 userActor sequencerActor 100) then
          throw <| IO.userError "victim-sender pool claim was admitted"
        else pure ()
    }
  , -- ## Discipline: non-sequencer recipient rejected.
    { name := "GP.7.4 discipline: non-sequencer recipient claim rejected"
    , body := do
        if admissibleAt fundedState gasPoolActor (.transfer 0 gasPoolActor userActor 100) then
          throw <| IO.userError "non-sequencer recipient claim was admitted"
        else pure ()
    }
  , -- ## The intersection narrows ONLY gasPoolActor.
    { name := "GP.7.4: a regular user's transfer is still admitted (intersection narrows only the pool)"
    , body := do
        let st := mkExampleSignedAction (.transfer 0 userActor sequencerActor 50) userActor userFundedState
        if h : BridgeAdmissibleWith exampleVerify examplePolicy exampleDeploymentId userFundedState st then
          match apply_bridge_admissible_with_budget exampleVerify examplePolicy exampleDeploymentId
                  userFundedState st 0 h with
          | some es' =>
            assertEq (expected := (950 : Amount)) (actual := getBalance es'.base 0 userActor)
              "user debited 50 (unrestricted off the pool actor)"
            assertEq (expected := (50 : Amount)) (actual := getBalance es'.base 0 sequencerActor)
              "recipient credited 50"
          | none => throw <| IO.userError "user transfer budget-rejected (unexpected)"
        else
          throw <| IO.userError "intersected policy rejected a regular user transfer"
    }
  , -- ## The IO entry runs end-to-end via the knomosis binary's path.
    { name := "GP.7.4: knomosis gas-pool-demo IO entry runs process → log → replay (exit 0)"
    , body := do
        let code ← runGasPoolExample
        unless code = 0 do
          throw <| IO.userError s!"gas-pool-demo IO entry returned non-zero exit code {code}"
    }
  , -- ## Proof-carrying demonstrations (the example's own theorems).
    { name := "GP.7.4: example proof-carrying demonstrations hold"
    , body := do
        -- These are proven theorems in the example module; reference
        -- them so a signature change breaks this test at elaboration.
        let _t1 : exampleState.localPolicies.lookup gasPoolActor =
            gasPoolPolicy maxDrainPerActionEth maxDrainPerActionBold :=
          example_declares_gas_pool_policy
        let _t2 : examplePolicy.authorized gasPoolActor ethClaimAction :=
          example_eth_claim_authorized
        let _t3 : examplePolicy.authorized gasPoolActor boldClaimAction :=
          example_bold_claim_authorized
        let _t4 : ¬ examplePolicy.authorized gasPoolActor .revokeLocalPolicy :=
          example_rejects_pool_meta
        pure ()
    }
  , -- ## Proof-carrying budget grant (B4): the ETH deposit grants the
    --    recipient EXACTLY `budgetGrant`, by the production theorem.
    { name := "GP.7.4: ETH deposit grants the recipient budget (proof-carrying via the gate theorem)"
    , body := do
        let nonce := expectsNonce exampleState bridgeActor
        let sig := exampleSign (examplePubKey bridgeActor.toNat)
                     (signingInput ethDepositAction bridgeActor nonce exampleDeploymentId)
        let st : SignedAction := ⟨ethDepositAction, bridgeActor, nonce, sig⟩
        if h : BridgeAdmissibleWith exampleVerify examplePolicy exampleDeploymentId exampleState st then
          match hsuc : apply_bridge_admissible_with_budget exampleVerify examplePolicy
                         exampleDeploymentId exampleState st 0 h with
          | some es' =>
            -- Proof-carrying: the gate theorem PROVES the recipient's
            -- budget rose by exactly the deposit's `budgetGrant` (50).
            let _grant : EpochBudgetState.currentBudget es'.epochBudgets userActor 1 100 =
                EpochBudgetState.currentBudget exampleState.epochBudgets userActor 1 100 + 50 :=
              depositWithFee_grants_budget_bridge exampleVerify examplePolicy exampleDeploymentId
                exampleState 0 userActor gasPoolActor 9000 1000 50 1 0 bridgeActor nonce sig 0 h
                100 1 1 0 rfl hsuc
            -- Value side: fresh recipient budget = free tier (100); after the grant, 150.
            assertEq (expected := (100 : Nat))
              (actual := EpochBudgetState.currentBudget exampleState.epochBudgets userActor 1 100)
              "pre-deposit user budget = free tier"
            assertEq (expected := (150 : Nat))
              (actual := EpochBudgetState.currentBudget es'.epochBudgets userActor 1 100)
              "post-deposit user budget = free tier + ethGrant"
          | none => throw <| IO.userError "ETH deposit budget-rejected (unexpected)"
        else
          throw <| IO.userError "ETH deposit not admitted (unexpected)"
    }
  , -- ## Each policy half's contribution (D2): the LocalPolicy caps the
    --    amount but is sender-blind + meta-exempt; the AuthorityPolicy is
    --    the binding enforcer (strictly stronger).
    { name := "GP.7.4: policy halves — LocalPolicy caps the amount; AuthorityPolicy binds sender + bars meta"
    , body := do
        -- (1) The LocalPolicy ALONE enforces the per-leg cap.
        let _capL : ¬ (gasPoolPolicy maxDrainPerActionEth maxDrainPerActionBold).permits
            gasPoolActor (.transfer 0 gasPoolActor sequencerActor 1001) :=
          gasPoolPolicy_caps_per_action_eth maxDrainPerActionEth maxDrainPerActionBold
            gasPoolActor sequencerActor 1001 (by decide)
        -- (2) But the LocalPolicy is sender-BLIND: it PERMITS a
        -- victim-sender transfer (so it cannot be the sole enforcer).
        assert ((gasPoolPolicy maxDrainPerActionEth maxDrainPerActionBold).permits gasPoolActor
                  (.transfer 0 userActor sequencerActor 100))
          "LocalPolicy is sender-blind (permits a victim-sender transfer)"
        -- (3) The AuthorityPolicy IS the binding enforcer: it bars the
        -- victim-sender transfer, the meta-action, AND the over-cap claim
        -- (strictly stronger than the LocalPolicy).
        let _sender : ¬ examplePolicy.authorized gasPoolActor
            (.transfer 0 userActor sequencerActor 100) :=
          fun h => gasPoolGenesisPolicy_rejects_non_pool_sender AuthorityPolicy.unrestricted
            maxDrainPerActionEth maxDrainPerActionBold 0 userActor sequencerActor 100 (by decide)
            ((examplePolicy_iff_genesis _ _).mp h)
        let _capA : ¬ examplePolicy.authorized gasPoolActor
            (.transfer 0 gasPoolActor sequencerActor 1001) :=
          fun h => gasPoolGenesisPolicy_rejects_over_cap_eth AuthorityPolicy.unrestricted
            maxDrainPerActionEth maxDrainPerActionBold gasPoolActor sequencerActor 1001 (by decide)
            ((examplePolicy_iff_genesis _ _).mp h)
        let _bold : ¬ examplePolicy.authorized gasPoolActor
            (.transfer 1 gasPoolActor sequencerActor 3001) :=
          fun h => gasPoolGenesisPolicy_rejects_over_cap_bold AuthorityPolicy.unrestricted
            maxDrainPerActionEth maxDrainPerActionBold gasPoolActor sequencerActor 3001 (by decide)
            ((examplePolicy_iff_genesis _ _).mp h)
        pure ()
    }
  , -- ## Composition with a genuinely-restrictive base policy (B3):
    --    the intersection narrows ONLY the pool; non-pool authority is
    --    EXACTLY the base, and the base must itself authorise the claim.
    { name := "GP.7.4: gas-pool wiring composes with the restrictive bridgePolicy base (narrows only the pool)"
    , body := do
        -- A non-pool signer's authority under the intersected policy
        -- EQUALS the base policy's (the wiring is a no-op off the pool).
        let _eq : (gasPoolGenesisPolicy bridgePolicy maxDrainPerActionEth maxDrainPerActionBold).authorized
            bridgeActor (.deposit 0 userActor 5 1) ↔
            bridgePolicy.authorized bridgeActor (.deposit 0 userActor 5 1) :=
          gasPoolGenesisPolicy_other_actors_unrestricted bridgePolicy
            maxDrainPerActionEth maxDrainPerActionBold bridgeActor (.deposit 0 userActor 5 1)
            (by decide)
        -- bridgePolicy authorises bridgeActor's deposit; so does the intersected policy.
        assert ((gasPoolGenesisPolicy bridgePolicy maxDrainPerActionEth maxDrainPerActionBold).authorized
                  bridgeActor (.deposit 0 userActor 5 1))
          "intersected policy authorises bridgeActor's deposit (base authorises it)"
        -- bridgePolicy DENIES a regular user's transfer; so does the intersected policy.
        if (gasPoolGenesisPolicy bridgePolicy maxDrainPerActionEth maxDrainPerActionBold).authorized
             userActor (.transfer 0 userActor sequencerActor 5) then
          throw <| IO.userError "intersected restrictive policy admitted a user transfer the base denies"
        else pure ()
        -- Under bridgePolicy as base, even the pool claim is DENIED — the
        -- base must itself authorise the pool transfer for the claim to go
        -- through (the intersection only ever narrows).  This is why the
        -- worked example uses `unrestricted` (which authorises it).
        if (gasPoolGenesisPolicy bridgePolicy maxDrainPerActionEth maxDrainPerActionBold).authorized
             gasPoolActor (.transfer 0 gasPoolActor sequencerActor 500) then
          throw <| IO.userError "bridgePolicy base unexpectedly authorised the pool claim"
        else pure ()
    }
  , -- ## Snapshot round-trip (B1): the gas-pool genesis state (with the
    --    declared gasPoolPolicy) encodes + decodes faithfully — the
    --    snapshot-encodability the GP.7.2 `gasPoolPolicy_roundtrip` and
    --    `_fieldsBounded` theorems underwrite for bounded caps.
    { name := "GP.7.4: the gas-pool genesis state round-trips through the snapshot codec"
    , body := do
        let snap := takeSnapshot (.of exampleState) zeroHash 0
        match restoreSnapshot snap with
        | .ok (restored, _, _) =>
          assertEq (expected := gasPoolPolicy maxDrainPerActionEth maxDrainPerActionBold)
            (actual := restored.state.localPolicies.lookup gasPoolActor)
            "gasPoolPolicy survives the snapshot encode/decode round-trip"
          assertEq (hashEncodable exampleState).toList (hashEncodable restored.state).toList
            "restored state hashes identically to the original (full fidelity)"
        | .error e => throw <| IO.userError s!"snapshot restore failed: {repr e}"
    }
  , -- ## Term-level API stability for the GP.7.4 genesis-hook surface.
    { name := "GP.7.4: genesis-hook theorem API stability"
    , body := do
        let _h1 :
            LegalKernel.Authority.ExtendedState →
              LegalKernel.Amount → LegalKernel.Amount → LegalKernel.Authority.ExtendedState :=
          @gasPoolGenesisState
        let _h2 :
            LegalKernel.Authority.AuthorityPolicy →
              LegalKernel.Amount → LegalKernel.Amount → LegalKernel.Authority.AuthorityPolicy :=
          @gasPoolGenesisPolicy
        let _h3 :
            LegalKernel.Authority.ExtendedState →
              LegalKernel.Authority.AuthorityPolicy →
                LegalKernel.Amount → LegalKernel.Amount → LegalKernel.Bridge.GasPoolGenesis :=
          @gasPoolGenesis
        let _t1 :
            ∀ (es : LegalKernel.Authority.ExtendedState) (mEth mBold : LegalKernel.Amount),
              LegalKernel.Authority.LocalPolicies.lookup
                  (LegalKernel.Bridge.gasPoolGenesisState es mEth mBold).localPolicies
                  LegalKernel.Bridge.gasPoolActor =
                LegalKernel.Bridge.gasPoolPolicy mEth mBold :=
          @gasPoolGenesisState_declares_policy
        let _t2 :
            ∀ (es : LegalKernel.Authority.ExtendedState) (mEth mBold : LegalKernel.Amount)
              (a : LegalKernel.ActorId),
              LegalKernel.Bridge.gasPoolActor ≠ a →
                LegalKernel.Authority.LocalPolicies.lookup
                    (LegalKernel.Bridge.gasPoolGenesisState es mEth mBold).localPolicies a =
                  LegalKernel.Authority.LocalPolicies.lookup es.localPolicies a :=
          @gasPoolGenesisState_preserves_other_localPolicies
        let _t3 :
            ∀ (es : LegalKernel.Authority.ExtendedState) (mEth mBold : LegalKernel.Amount),
              (LegalKernel.Bridge.gasPoolGenesisState es mEth mBold).base = es.base ∧
                (LegalKernel.Bridge.gasPoolGenesisState es mEth mBold).registry = es.registry ∧
                  (LegalKernel.Bridge.gasPoolGenesisState es mEth mBold).nonces = es.nonces ∧
                    (LegalKernel.Bridge.gasPoolGenesisState es mEth mBold).bridge = es.bridge ∧
                      (LegalKernel.Bridge.gasPoolGenesisState es mEth mBold).epochBudgets =
                          es.epochBudgets ∧
                        (LegalKernel.Bridge.gasPoolGenesisState es mEth mBold).budgetPolicy =
                          es.budgetPolicy :=
          @gasPoolGenesisState_preserves_kernel_substates
        let _t4 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy) (mEth mBold : LegalKernel.Amount),
              ¬(LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized
                    LegalKernel.Bridge.gasPoolActor
                    LegalKernel.Authority.Action.revokeLocalPolicy ∧
                ∀ (p : LegalKernel.Authority.LocalPolicy),
                  ¬(LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized
                      LegalKernel.Bridge.gasPoolActor
                      (LegalKernel.Authority.Action.declareLocalPolicy p) :=
          @gasPoolGenesisPolicy_rejects_meta
        let _t5 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy) (mEth mBold : LegalKernel.Amount)
              (signer : LegalKernel.ActorId) (action : LegalKernel.Authority.Action),
              signer ≠ LegalKernel.Bridge.gasPoolActor →
                ((LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized signer
                    action ↔
                  P.authorized signer action) :=
          @gasPoolGenesisPolicy_other_actors_unrestricted
        let _t6 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy) (mEth mBold : LegalKernel.Amount)
              (r : LegalKernel.ResourceId) (sender receiver : LegalKernel.ActorId)
              (amount : LegalKernel.Amount),
              sender ≠ LegalKernel.Bridge.gasPoolActor →
                ¬(LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized
                    LegalKernel.Bridge.gasPoolActor
                    (LegalKernel.Authority.Action.transfer r sender receiver amount) :=
          @gasPoolGenesisPolicy_rejects_non_pool_sender
        let _t7 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy) (mEth mBold : LegalKernel.Amount)
              (r : LegalKernel.ResourceId) (sender receiver : LegalKernel.ActorId)
              (amount : LegalKernel.Amount),
              r ≠ 0 →
                r ≠ 1 →
                  ¬(LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized
                      LegalKernel.Bridge.gasPoolActor
                      (LegalKernel.Authority.Action.transfer r sender receiver amount) :=
          @gasPoolGenesisPolicy_rejects_off_gas_legs
        let _t8 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy) (mEth mBold : LegalKernel.Amount)
              (r : LegalKernel.ResourceId) (sender receiver : LegalKernel.ActorId)
              (amount : LegalKernel.Amount),
              receiver ≠ LegalKernel.Bridge.sequencerActor →
                ¬(LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized
                    LegalKernel.Bridge.gasPoolActor
                    (LegalKernel.Authority.Action.transfer r sender receiver amount) :=
          @gasPoolGenesisPolicy_rejects_non_sequencer
        let _t9 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy) (mEth mBold : LegalKernel.Amount)
              (action : LegalKernel.Authority.Action),
              LegalKernel.Authority.Action.tag action ≠ 0 →
                ¬(LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized
                    LegalKernel.Bridge.gasPoolActor action :=
          @gasPoolGenesisPolicy_rejects_non_transfer
        let _t10 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy)
              (mEth mBold amount : LegalKernel.Amount),
              P.authorized LegalKernel.Bridge.gasPoolActor
                  (LegalKernel.Authority.Action.transfer 0 LegalKernel.Bridge.gasPoolActor
                    LegalKernel.Bridge.sequencerActor amount) →
                amount ≤ mEth →
                  (LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized
                    LegalKernel.Bridge.gasPoolActor
                    (LegalKernel.Authority.Action.transfer 0 LegalKernel.Bridge.gasPoolActor
                      LegalKernel.Bridge.sequencerActor amount) :=
          @gasPoolGenesisPolicy_authorizes_sequencer_eth
        let _t11 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy)
              (mEth mBold amount : LegalKernel.Amount),
              P.authorized LegalKernel.Bridge.gasPoolActor
                  (LegalKernel.Authority.Action.transfer 1 LegalKernel.Bridge.gasPoolActor
                    LegalKernel.Bridge.sequencerActor amount) →
                amount ≤ mBold →
                  (LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized
                    LegalKernel.Bridge.gasPoolActor
                    (LegalKernel.Authority.Action.transfer 1 LegalKernel.Bridge.gasPoolActor
                      LegalKernel.Bridge.sequencerActor amount) :=
          @gasPoolGenesisPolicy_authorizes_sequencer_bold
        let _t12 :
            ∀ (base : LegalKernel.Authority.ExtendedState)
              (P : LegalKernel.Authority.AuthorityPolicy) (mEth mBold : LegalKernel.Amount),
              (LegalKernel.Bridge.gasPoolGenesis base P mEth mBold).state =
                  LegalKernel.Bridge.gasPoolGenesisState base mEth mBold ∧
                (LegalKernel.Bridge.gasPoolGenesis base P mEth mBold).policy =
                  LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold :=
          @gasPoolGenesis_wires_both_halves
        -- The production budget-grant theorem the deposits rely on.
        let _t13 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState) (r : LegalKernel.ResourceId)
              (recipient poolActor : LegalKernel.ActorId)
              (userAmount poolAmount : LegalKernel.Amount) (budgetGrant : Nat)
              (depositId : LegalKernel.Bridge.DepositId) (seedAmount : LegalKernel.Amount)
              (signer : LegalKernel.ActorId) (nonce : LegalKernel.Authority.Nonce)
              (sig : LegalKernel.Authority.Signature) (idx : Nat)
              (h :
                LegalKernel.Bridge.BridgeAdmissibleWith verify P d es
                  {
                    action :=
                      LegalKernel.Authority.Action.depositWithFee r recipient poolActor
                        userAmount poolAmount budgetGrant depositId seedAmount,
                    signer := signer, nonce := nonce, sig := sig })
              (freeTier actionCost currentEpoch epochLength : Nat),
              es.budgetPolicy =
                  LegalKernel.Authority.BudgetPolicy.bounded freeTier actionCost currentEpoch epochLength →
                ∀ (es' : LegalKernel.Authority.ExtendedState),
                  LegalKernel.Bridge.apply_bridge_admissible_with_budget verify P d es
                        {
                          action :=
                            LegalKernel.Authority.Action.depositWithFee r recipient poolActor
                              userAmount poolAmount budgetGrant depositId seedAmount,
                          signer := signer, nonce := nonce, sig := sig }
                        idx h =
                      Option.some es' →
                    LegalKernel.Authority.EpochBudgetState.currentBudget es'.epochBudgets
                        recipient currentEpoch freeTier =
                      LegalKernel.Authority.EpochBudgetState.currentBudget es.epochBudgets
                          recipient currentEpoch freeTier +
                        budgetGrant :=
          @depositWithFee_grants_budget_bridge
        -- B2 / B1 / A1 surface: over-cap rejection, structural-genesis
        -- necessity, and the config-driven (opt-in) builders.
        let _t14 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy) (mEth mBold : LegalKernel.Amount)
              (sender receiver : LegalKernel.ActorId) (amount : LegalKernel.Amount),
              ¬amount ≤ mEth →
                ¬(LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized
                    LegalKernel.Bridge.gasPoolActor
                    (LegalKernel.Authority.Action.transfer 0 sender receiver amount) :=
          @gasPoolGenesisPolicy_rejects_over_cap_eth
        let _t15 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy) (mEth mBold : LegalKernel.Amount)
              (sender receiver : LegalKernel.ActorId) (amount : LegalKernel.Amount),
              ¬amount ≤ mBold →
                ¬(LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized
                    LegalKernel.Bridge.gasPoolActor
                    (LegalKernel.Authority.Action.transfer 1 sender receiver amount) :=
          @gasPoolGenesisPolicy_rejects_over_cap_bold
        let _t16 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy) (mEth mBold : LegalKernel.Amount)
              (p : LegalKernel.Authority.LocalPolicy),
              ¬(LegalKernel.Bridge.gasPoolGenesisPolicy P mEth mBold).authorized
                  LegalKernel.Bridge.gasPoolActor
                  (LegalKernel.Authority.Action.declareLocalPolicy p) :=
          @gasPoolGenesisPolicy_bars_self_declaration
        let _t17 :
            LegalKernel.Authority.ExtendedState →
              Option LegalKernel.Bridge.GasPoolConfig → LegalKernel.Authority.ExtendedState :=
          @gasPoolGenesisStateOfConfig
        let _t18 :
            LegalKernel.Authority.AuthorityPolicy →
              Option LegalKernel.Bridge.GasPoolConfig → LegalKernel.Authority.AuthorityPolicy :=
          @gasPoolGenesisPolicyOfConfig
        let _t19 :
            LegalKernel.Authority.ExtendedState →
              LegalKernel.Authority.AuthorityPolicy →
                Option LegalKernel.Bridge.GasPoolConfig → LegalKernel.Bridge.GasPoolGenesis :=
          @gasPoolGenesisOfConfig
        let _t20 :
            ∀ (es : LegalKernel.Authority.ExtendedState)
              (cfg : LegalKernel.Bridge.GasPoolConfig),
              LegalKernel.Authority.LocalPolicies.lookup
                  (LegalKernel.Bridge.gasPoolGenesisStateOfConfig es
                      (Option.some cfg)).localPolicies
                  LegalKernel.Bridge.gasPoolActor =
                LegalKernel.Bridge.gasPoolPolicy cfg.maxDrainPerActionEth
                  cfg.maxDrainPerActionBold :=
          @gasPoolGenesisStateOfConfig_some_declares_policy
        let _t21 :
            ∀ (P : LegalKernel.Authority.AuthorityPolicy)
              (cfg : LegalKernel.Bridge.GasPoolConfig),
              ¬(LegalKernel.Bridge.gasPoolGenesisPolicyOfConfig P (Option.some cfg)).authorized
                    LegalKernel.Bridge.gasPoolActor
                    LegalKernel.Authority.Action.revokeLocalPolicy ∧
                ∀ (p : LegalKernel.Authority.LocalPolicy),
                  ¬(LegalKernel.Bridge.gasPoolGenesisPolicyOfConfig P
                          (Option.some cfg)).authorized
                      LegalKernel.Bridge.gasPoolActor
                      (LegalKernel.Authority.Action.declareLocalPolicy p) :=
          @gasPoolGenesisPolicyOfConfig_some_rejects_meta
        -- The GP.7.2 round-trip prerequisite that underwrites snapshot
        -- encodability of the declared policy.
        let _t22 :
            ∀ (maxDrainPerActionEth maxDrainPerActionBold : LegalKernel.Amount),
              maxDrainPerActionEth < 256 ^ 32 →
                maxDrainPerActionBold < 256 ^ 32 →
                  LegalKernel.Encoding.Encodable.decode
                      (LegalKernel.Encoding.Encodable.encode
                        (LegalKernel.Bridge.gasPoolPolicy maxDrainPerActionEth
                          maxDrainPerActionBold)) =
                    Except.ok
                      (LegalKernel.Bridge.gasPoolPolicy maxDrainPerActionEth
                          maxDrainPerActionBold,
                        []) :=
          @gasPoolPolicy_roundtrip
        pure ()
    }
  ]

end GasPoolExampleTests
end LegalKernel.Test.Deployments
