-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.BudgetRefund — Workstream GP.9.1 test suite.

Exercises the refund-on-exit kernel leg (`LegalKernel/Laws/ClaimBudgetRefund.lean`)
and its accounting layer (`LegalKernel/Bridge/BudgetRefund.lean`).  Coverage:

  * **Refundable-budget functional.**  The free-tier-and-cost
    exclusion (`89 = 100 − (1 + 10)`), the at-free-tier zero, and the
    below-reserves zero (the anti-drain guarantee).
  * **Round-trip non-profitability.**  `refundAmount (poolAmount / rate)
    rate ≤ poolAmount` on a concrete indivisible split (the residue
    stays in the pool).
  * **Kernel leg.**  Pool debit + claimant credit + per-resource
    conservation + the insolvent-pool no-op + other-actor / other-
    resource non-interference.
  * **Budget ledger.**  A concrete refund consume leaving the claimant
    at exactly the free tier; the strict `currentBudget` decrease
    (no-double-refund); refund locality on a second actor.
  * **Law ↔ ledger composite.**  `refund_pays_exact_amount_from_pool`
    at the canonical `gasPoolActor`.
  * **Term-level API stability** for every headline theorem + the law /
    accounting functionals.
-/

import LegalKernel.Bridge.BudgetRefund
import LegalKernel.Authority.SignedAction
import LegalKernel.Bridge.Admissible
import LegalKernel.Bridge.RefundDrainBound
import LegalKernel.Test.Framework
import LegalKernel.Test.MockCrypto

namespace LegalKernel.Test.Bridge
namespace BudgetRefundTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Events
open LegalKernel.Test
open LegalKernel.Test.MockCrypto

/-! ## Fixtures -/

/-- A regular (non-reserved) user actor — the refund claimant. -/
def claimant : ActorId := 5

/-- A second user actor, for the locality checks. -/
def other : ActorId := 6

/-- The ETH-mirror gas resource (resource 0). -/
def gasResource : ResourceId := 0

/-- A representative epoch and free tier / action cost. -/
def now : Nat := 0
/-- A representative per-epoch free-tier allowance. -/
def freeTier : Nat := 10
/-- The per-action budget cost. -/
def actionCost : Nat := 1

/-- A claimant budget ledger: 100 action-budget units at epoch 0. -/
def ledger : EpochBudgetState :=
  EpochBudgetState.empty.topUp claimant now 0 100

/-- A state in which the gas pool holds 5000 ETH and the claimant 100. -/
def fundedPool : State :=
  setBalance (setBalance genesisState gasResource gasPoolActor 5000) gasResource claimant 100

/-- A state in which the gas pool is underfunded (holds only 100). -/
def emptyPool : State :=
  setBalance (setBalance genesisState gasResource gasPoolActor 100) gasResource claimant 50

/-- The deployment's trusted refund rate: `1` wei per budget unit on
    the ETH leg, `0` (refunds disabled) elsewhere. -/
def trustedRate : BudgetPricing := { refundRateEth := 1, refundCapEth := 1000000 }

/-- The genesis budget policy used by the admission-gate fixtures:
    free tier `10`, action cost `1`, epoch `0` — so an actor with
    `currentBudget = 100` has `refundableBudget = 100 − (1 + 10) = 89`. -/
def policy : BudgetPolicy := .bounded freeTier actionCost 0

/-- A funded `ExtendedState`: pool (`gasPoolActor`) holds 5000 ETH,
    claimant holds 100 ETH and 100 budget units, under `policy`. -/
def es : ExtendedState :=
  { base := fundedPool
  , nonces := NonceState.empty
  , registry := KeyRegistry.empty
  , epochBudgets := ledger
  , budgetPolicy := policy }

/-- The test deployment id. -/
def deploymentId : ByteArray := ByteArray.mk #[0x9A, 0x50]

/-- An ACTIVE refund rate: 5 wei per budget unit on the ETH leg
    (resource 0), 0 (disabled) elsewhere. -/
def refundRateActive : BudgetPricing :=
  { refundRateEth := 5, mintPriceEth := 5, refundCapEth := 1000000 }

/-- The end-to-end admission fixture: like `es`, but with the claimant
    REGISTERED (so `AdmissibleWith` holds and a signed refund can be
    admitted through the production-style gate). -/
def esAdmit : ExtendedState :=
  { base := fundedPool
  , nonces := NonceState.empty
  , registry := KeyRegistry.empty.register claimant (mockPubKey claimant.toNat)
  , epochBudgets := ledger
  , budgetPolicy := policy }

/-- Build a mock-signed `SignedAction` for `action` by `signer` at
    `esAdmit`. -/
def mkSigned (action : Action) (signer : ActorId) : SignedAction :=
  let nonce := expectsNonce esAdmit signer
  let msg := signingInput action signer nonce deploymentId
  ⟨action, signer, nonce, mockSign (mockPubKey signer.toNat) msg⟩

/-! ## Tests -/

/-- GP.9.1 test cases. -/
def tests : List TestCase :=
  [ -- ## Refundable-budget functional (free-tier + cost exclusion)
    { name := "refundableBudget excludes the free tier and the action cost"
    , body := do
        -- currentBudget = 100; reserves = actionCost (1) + freeTier (10) = 11.
        assertEq (expected := (100 : Nat))
          (actual := ledger.currentBudget claimant now freeTier) "currentBudget"
        assertEq (expected := (89 : Nat))
          (actual := refundableBudget ledger claimant now freeTier actionCost)
          "refundableBudget = 100 - 11"
    }
  , { name := "refundableBudget is zero at the free tier (anti-drain)"
    , body := do
        -- An actor sitting at exactly the free tier has nothing
        -- purchased to refund: free-tier subsidy never leaks.
        let atFree : EpochBudgetState := EpochBudgetState.empty.topUp claimant now 0 10
        assertEq (expected := (10 : Nat))
          (actual := atFree.currentBudget claimant now freeTier) "at free tier"
        assertEq (expected := (0 : Nat))
          (actual := refundableBudget atFree claimant now freeTier actionCost)
          "refundableBudget = 0 at free tier"
    }
  , { name := "refundableBudget is zero below the reserves"
    , body := do
        let belowReserves : EpochBudgetState := EpochBudgetState.empty.topUp claimant now 0 5
        assertEq (expected := (0 : Nat))
          (actual := refundableBudget belowReserves claimant now freeTier actionCost)
          "refundableBudget = 0 below reserves"
    }
  , -- ## Round-trip non-profitability (floor division)
    { name := "refundAmount of a deposit grant never exceeds the fee"
    , body := do
        -- A deposit of poolAmount = 1_000_000 at rate 7 grants
        -- 1_000_000 / 7 = 142_857 budget units.  Refunding all of them
        -- pays 142_857 * 7 = 999_999 ≤ 1_000_000 — the residue (1) stays
        -- in the pool, so the round trip is strictly lossy.
        let poolAmount : Nat := 1000000
        let rate : Nat := 7
        let grant := poolAmount / rate
        assertEq (expected := (142857 : Nat)) (actual := grant) "floor-division grant"
        assertEq (expected := (999999 : Nat)) (actual := refundAmount grant rate)
          "refundAmount of the grant"
        assert (decide (refundAmount grant rate ≤ poolAmount)) "refund ≤ fee paid"
    }
  , -- ## Kernel leg: balance deltas + conservation
    { name := "refund credits the claimant and debits the pool by refundAmount"
    , body := do
        let s' := step_impl fundedPool (Laws.claimBudgetRefund claimant gasPoolActor gasResource 300)
        assertEq (expected := (400 : Nat)) (actual := getBalance s' gasResource claimant)
          "claimant credited 100 + 300"
        assertEq (expected := (4700 : Nat)) (actual := getBalance s' gasResource gasPoolActor)
          "pool debited 5000 - 300"
    }
  , { name := "refund conserves per-resource total supply"
    , body := do
        let s' := step_impl fundedPool (Laws.claimBudgetRefund claimant gasPoolActor gasResource 300)
        assertEq (expected := TotalSupply fundedPool gasResource)
          (actual := TotalSupply s' gasResource) "supply conserved"
    }
  , { name := "refund against an insolvent pool is a no-op"
    , body := do
        -- Pool holds only 100; a 300-unit refund fails the precondition,
        -- so `step_impl` leaves the state untouched (no silent under-credit).
        let s' := step_impl emptyPool (Laws.claimBudgetRefund claimant gasPoolActor gasResource 300)
        assertEq (expected := getBalance emptyPool gasResource claimant)
          (actual := getBalance s' gasResource claimant) "claimant unchanged"
        assertEq (expected := getBalance emptyPool gasResource gasPoolActor)
          (actual := getBalance s' gasResource gasPoolActor) "pool unchanged"
    }
  , { name := "refund leaves other actors and other resources untouched"
    , body := do
        let s := setBalance fundedPool gasResource other 777
        let s2 := setBalance s 1 claimant 999  -- a BOLD-leg balance
        let s' := step_impl s2 (Laws.claimBudgetRefund claimant gasPoolActor gasResource 300)
        assertEq (expected := (777 : Nat)) (actual := getBalance s' gasResource other)
          "other actor untouched"
        assertEq (expected := (999 : Nat)) (actual := getBalance s' 1 claimant)
          "other resource untouched"
    }
  , -- ## Budget ledger: post-refund state
    { name := "a refund consume leaves the claimant at exactly the free tier"
    , body := do
        -- budgetUnits = 89 = refundableBudget; consume 1 + 89 = 90 from 100
        -- leaves 10 = freeTier.
        match EpochBudgetState.consume ledger claimant now freeTier (actionCost + 89) with
        | some ebs' =>
            assertEq (expected := (10 : Nat))
              (actual := ebs'.currentBudget claimant now freeTier)
              "post-refund budget = free tier"
        | none => assert false "refund consume should succeed"
    }
  , { name := "a refund strictly lowers the claimant budget (no double refund)"
    , body := do
        match EpochBudgetState.consume ledger claimant now freeTier (actionCost + 89) with
        | some ebs' =>
            assert (decide (ebs'.currentBudget claimant now freeTier <
              ledger.currentBudget claimant now freeTier)) "budget strictly decreased"
        | none => assert false "refund consume should succeed"
    }
  , { name := "a refund consume leaves another actor's budget untouched"
    , body := do
        let ledger2 := ledger.topUp other now 0 50
        match EpochBudgetState.consume ledger2 claimant now freeTier (actionCost + 89) with
        | some ebs' =>
            assertEq (expected := ledger2.currentBudget other now freeTier)
              (actual := ebs'.currentBudget other now freeTier) "other budget untouched"
        | none => assert false "refund consume should succeed"
    }
  , -- ## Admission gate (the nine safety conjuncts)
    { name := "refund gate ACCEPTS a valid refund (all nine conjuncts hold)"
    , body := do
        -- claimant 5 (≠ bridge 0, ≠ pool 1), pool = gasPoolActor (1),
        -- rate 1 = trustedRate 0, 1 ≤ 89 ≤ refundableBudget (89),
        -- pool 5000 ≥ 89 × 1.
        assert (claimBudgetRefund_gate (.claimBudgetRefund gasResource 89 1 gasPoolActor)
          claimant es trustedRate) "valid refund admitted by gate"
    }
  , { name := "refund gate REJECTS a non-canonical pool (victim-drain pin)"
    , body := do
        -- poolActor = 2 ≠ gasPoolActor (1).
        assert (! claimBudgetRefund_gate (.claimBudgetRefund gasResource 89 1 2)
          claimant es trustedRate) "non-canonical pool rejected"
    }
  , { name := "refund gate REJECTS a non-canonical gas resource (review-fix pin)"
    , body := do
        -- A refund at resource 2 is refused even with refunds on: the
        -- gas pool operates only at resources 0 / 1, and the price list
        -- has no rate off those legs.
        let blessAll : BudgetPricing :=
          { refundRateEth := 1, refundCapEth := 1000000, refundCapBold := 1000000 }
        assert (! claimBudgetRefund_gate (.claimBudgetRefund 2 89 1 gasPoolActor)
          claimant es blessAll) "non-canonical resource 2 rejected despite a blessing rate"
    }
  , { name := "refund gate REJECTS a rate mismatch (rate pin)"
    , body := do
        -- weiPerBudgetUnit = 2 ≠ trustedRate 0 (= 1).
        assert (! claimBudgetRefund_gate (.claimBudgetRefund gasResource 89 2 gasPoolActor)
          claimant es trustedRate) "inflated rate rejected"
    }
  , { name := "refund gate REJECTS over-refundable budget (free-tier bound)"
    , body := do
        -- 90 > refundableBudget (89): would dip into the free tier.
        assert (! claimBudgetRefund_gate (.claimBudgetRefund gasResource 90 1 gasPoolActor)
          claimant es trustedRate) "over-refundable rejected"
    }
  , { name := "refund gate REJECTS an insolvent pool"
    , body := do
        -- Pool holds only 100; a refund of 89 × 2 = 178 > 100.
        let esThin : ExtendedState :=
          { base := emptyPool
          , nonces := NonceState.empty
          , registry := KeyRegistry.empty
          , epochBudgets := ledger
          , budgetPolicy := BudgetPolicy.bounded freeTier actionCost 0 }
        -- rate must match for the solvency conjunct to be the binding one;
        -- use a 2-wei rate (and a matching refundRate) so 89 × 2 = 178 > 100.
        assert (! claimBudgetRefund_gate (.claimBudgetRefund gasResource 89 2 gasPoolActor)
          claimant esThin ({ refundRateEth := 2, refundCapEth := 1000000 } : BudgetPricing)) "insolvent pool rejected"
    }
  , { name := "refund gate REJECTS a payout over the per-action cap (CB.6, A22-12)"
    , body := do
        -- 89 units at 1 wei = 89 > cap 88: rejected.  The same refund under
        -- cap 89 (every other conjunct unchanged) is admitted, so the cap
        -- conjunct is the one that binds.
        let capped : BudgetPricing := { refundRateEth := 1, refundCapEth := 88 }
        let atCap : BudgetPricing := { refundRateEth := 1, refundCapEth := 89 }
        assert (! claimBudgetRefund_gate (.claimBudgetRefund gasResource 89 1 gasPoolActor)
          claimant es capped) "payout over the cap rejected"
        assert (claimBudgetRefund_gate (.claimBudgetRefund gasResource 89 1 gasPoolActor)
          claimant es atCap) "payout at the cap admitted"
        -- With refunds on but no cap configured (the default 0), nothing
        -- is refundable: enabling refunds takes an explicit cap.
        let noCap : BudgetPricing := { refundRateEth := 1 }
        assert (! claimBudgetRefund_gate (.claimBudgetRefund gasResource 1 1 gasPoolActor)
          claimant es noCap) "no cap configured: no refund"
    }
  , { name := "refund gate REJECTS a zero-unit refund and a bridge / self-pool signer"
    , body := do
        assert (! claimBudgetRefund_gate (.claimBudgetRefund gasResource 0 1 gasPoolActor)
          claimant es trustedRate) "zero-unit refund rejected"
        assert (! claimBudgetRefund_gate (.claimBudgetRefund gasResource 89 1 gasPoolActor)
          Bridge.bridgeActor es trustedRate) "bridge-actor signer rejected"
        assert (! claimBudgetRefund_gate (.claimBudgetRefund gasResource 89 1 gasPoolActor)
          gasPoolActor es trustedRate) "self-pool signer rejected"
    }
  , { name := "refundConsumeExtra is budgetUnits for a refund, 0 otherwise"
    , body := do
        assertEq (expected := (89 : Nat))
          (actual := refundConsumeExtra (.claimBudgetRefund gasResource 89 1 gasPoolActor))
          "refund extra = budgetUnits"
        assertEq (expected := (0 : Nat))
          (actual := refundConsumeExtra (.transfer 0 5 6 10)) "non-refund extra = 0"
    }
  , { name := "refund gate REJECTS a rate-0 (disabled) resource — refunds genuinely off"
    , body := do
        -- Under the default `refundRate = fun _ => 0`, the rate pin
        -- forces weiPerBudgetUnit = 0, but the refund-enabled conjunct
        -- requires ≥ 1 — so the refund is REJECTED, not admitted as a
        -- budget-burning zero-payout no-op.
        assert (! claimBudgetRefund_gate (.claimBudgetRefund gasResource 89 0 gasPoolActor)
          claimant es ({} : BudgetPricing)) "rate-0 refund rejected (not budget-burned)"
        -- A BOLD-leg refund under an ETH-only active rate (BOLD rate 0).
        assert (! claimBudgetRefund_gate (.claimBudgetRefund 1 89 0 gasPoolActor)
          claimant es refundRateActive) "BOLD-leg refund rejected when BOLD rate is 0"
    }
  , -- ## End-to-end admission (the production-style gate, mock-signed)
    { name := "END-TO-END: a signed refund is admitted, pays the claimant, retires the budget"
    , body := do
        let action : Action := .claimBudgetRefund gasResource 89 5 gasPoolActor
        let st := mkSigned action claimant
        match (inferInstance :
            Decidable (AdmissibleWith mockVerify AuthorityPolicy.unrestricted deploymentId
              esAdmit st)) with
        | .isTrue h =>
            match apply_admissible_with_budget mockVerify AuthorityPolicy.unrestricted
                    deploymentId esAdmit st h refundRateActive with
            | some es' =>
                -- payout = budgetUnits × rate = 89 × 5 = 445.
                assertEq (expected := (100 + 445 : Nat))
                  (actual := getBalance es'.base gasResource claimant)
                  "claimant credited 89 × 5"
                assertEq (expected := (5000 - 445 : Nat))
                  (actual := getBalance es'.base gasResource gasPoolActor)
                  "pool debited 89 × 5"
                -- budget = 100 − (actionCost 1 + budgetUnits 89) = 10 = freeTier.
                assertEq (expected := (10 : Nat))
                  (actual := es'.epochBudgets.currentBudget claimant now freeTier)
                  "budget retired down to the free tier (anti-drain preserved)"
            | none => assert false "refund should be admitted under the active rate"
        | .isFalse _ =>
            assert false "AdmissibleWith should hold (claimant registered + signed)"
    }
  , { name := "END-TO-END: the SAME refund is REJECTED under the default (disabled) rate"
    , body := do
        let action : Action := .claimBudgetRefund gasResource 89 5 gasPoolActor
        let st := mkSigned action claimant
        match (inferInstance :
            Decidable (AdmissibleWith mockVerify AuthorityPolicy.unrestricted deploymentId
              esAdmit st)) with
        | .isTrue h =>
            -- Same base-admissible action, but `refundRate = fun _ => 0`
            -- ⇒ rate pin forces weiPerBudgetUnit = 5 ≠ 0 ⇒ gate rejects;
            -- the budget is NOT consumed (admission returns none).
            match apply_admissible_with_budget mockVerify AuthorityPolicy.unrestricted
                    deploymentId esAdmit st h ({} : BudgetPricing) with
            | some _ => assert false "refund must be rejected when refunds are disabled"
            | none => pure ()
        | .isFalse _ => assert false "AdmissibleWith should hold (claimant registered + signed)"
    }
  , { name := "END-TO-END: a refund emits claimant-credit + pool-debit + widened budgetConsumed"
    , body := do
        let action : Action := .claimBudgetRefund gasResource 89 5 gasPoolActor
        let st := mkSigned action claimant
        match (inferInstance :
            Decidable (AdmissibleWith mockVerify AuthorityPolicy.unrestricted deploymentId
              esAdmit st)) with
        | .isTrue h =>
            match apply_admissible_with_budget mockVerify AuthorityPolicy.unrestricted
                    deploymentId esAdmit st h refundRateActive with
            | some es' =>
                let events := extractEvents esAdmit es' st
                assert (decide (Event.balanceChanged gasResource claimant 100 545 ∈ events))
                  "claimant gas-credit event (100 → 545)"
                assert (decide (Event.balanceChanged gasResource gasPoolActor 5000 4555 ∈ events))
                  "pool gas-debit event (5000 → 4555)"
                -- the budgetConsumed amount is the WIDENED actionCost + budgetUnits = 1 + 89.
                assert (decide (Event.budgetConsumed claimant 90 ∈ events))
                  "widened budgetConsumed event (actionCost + budgetUnits)"
            | none => assert false "refund should be admitted under the active rate"
        | .isFalse _ => assert false "AdmissibleWith should hold (claimant registered + signed)"
    }
  , -- ## End-to-end admission on the PRODUCTION (bridge-aware) path.
    -- The runtime (`Runtime/Loop.lean`, `Runtime/Replay.lean`) admits via
    -- `apply_bridge_admissible_with_budget … rs.refundRate`, NOT the
    -- kernel-only gate above.  These two cases value-check the literal
    -- production entry at a NONZERO rate (the only configuration in which
    -- refunds function) and at the disabled default — the empirical
    -- counterpart to `admission_refund_{consumes_budget,preserves_free_tier}_bridge`.
    { name := "END-TO-END (bridge path): a signed refund is admitted, pays the claimant, retires the budget"
    , body := do
        let action : Action := .claimBudgetRefund gasResource 89 5 gasPoolActor
        let st := mkSigned action claimant
        match (inferInstance :
            Decidable (BridgeAdmissibleWith mockVerify AuthorityPolicy.unrestricted deploymentId
              esAdmit st)) with
        | .isTrue hb =>
            match apply_bridge_admissible_with_budget mockVerify AuthorityPolicy.unrestricted
                    deploymentId esAdmit st 0 hb refundRateActive with
            | some es' =>
                assertEq (expected := (100 + 445 : Nat))
                  (actual := getBalance es'.base gasResource claimant)
                  "claimant credited 89 × 5 (production path)"
                assertEq (expected := (5000 - 445 : Nat))
                  (actual := getBalance es'.base gasResource gasPoolActor)
                  "pool debited 89 × 5 (production path)"
                assertEq (expected := (10 : Nat))
                  (actual := es'.epochBudgets.currentBudget claimant now freeTier)
                  "budget retired to the free tier on the production path (anti-drain)"
            | none => assert false "bridge refund should be admitted under the active rate"
        | .isFalse _ =>
            assert false "BridgeAdmissibleWith should hold (refund is not bridge-only; claimant registered)"
    }
  , { name := "END-TO-END (bridge path): the SAME refund is REJECTED under the default (disabled) rate"
    , body := do
        let action : Action := .claimBudgetRefund gasResource 89 5 gasPoolActor
        let st := mkSigned action claimant
        match (inferInstance :
            Decidable (BridgeAdmissibleWith mockVerify AuthorityPolicy.unrestricted deploymentId
              esAdmit st)) with
        | .isTrue hb =>
            match apply_bridge_admissible_with_budget mockVerify AuthorityPolicy.unrestricted
                    deploymentId esAdmit st 0 hb ({} : BudgetPricing) with
            | some _ => assert false "bridge refund must be rejected when refunds are disabled"
            | none => pure ()
        | .isFalse _ =>
            assert false "BridgeAdmissibleWith should hold (refund is not bridge-only; claimant registered)"
    }
  , -- ## Round-trip non-profitability seal (the topUp → refund economic gate)
    { name := "price gate: rejects cheap mint, accepts fair price, floor binds at the default price list"
    , body := do
        let rate : BudgetPricing := { refundRateEth := 30, mintPriceEth := 30, refundCapEth := 1000000 }
        -- Minting 5 budget units for 100 gas: at rate 30 those units would
        -- refund for 5 × 30 = 150 > 100 — a pool-drain.  Rejected.
        assert (! Authority.topUpPriceCheck (.topUpActionBudget 0 100 5 gasPoolActor) rate)
          "cheap mint rejected (5 × 30 = 150 > 100)"
        -- Minting 3 units for 100 gas: 3 × 30 = 90 ≤ 100 — non-profitable.
        assert (Authority.topUpPriceCheck (.topUpActionBudget 0 100 3 gasPoolActor) rate)
          "fair price accepted (3 × 30 = 90 ≤ 100)"
        -- CB.6 (A22-08 / A22-10): at the default price list (refunds off,
        -- price 1) one wei no longer mints the per-action maximum.
        assert (! Authority.topUpPriceCheck
            (.topUpActionBudget 0 1 1000000 gasPoolActor) ({} : BudgetPricing))
          "1 wei cannot mint 10^6 units at the default price list"
        -- Negative control: the round-trip conjunct ALONE (the whole
        -- pre-CB.6 gate) admits that mint, so the floor is what stops it.
        assert (decide (1000000 * ({} : BudgetPricing).refundRate 0 ≤ 1))
          "without the floor the cheap mint passes"
        -- At the default price the mint is one unit per wei.
        assert (Authority.topUpPriceCheck
            (.topUpActionBudget 0 1000000 1000000 gasPoolActor) ({} : BudgetPricing))
          "10^6 wei mints 10^6 units at price 1"
        -- The delegated top-up carries the SAME constraint.
        assert (! Authority.topUpPriceCheck
            (.topUpActionBudgetFor other 0 100 5 gasPoolActor) rate)
          "delegated cheap mint rejected"
        -- Non-top-up actions are vacuously true at any rate.
        assert (Authority.topUpPriceCheck (.transfer 0 claimant other 1) rate)
          "non-top-up action vacuously admitted"
    }
  , { name := "END-TO-END: a top-up minting budget cheaper than the refund rate is REJECTED (round-trip seal)"
    , body := do
        -- Pay 50 gas to mint 100 budget units: at the active rate (5 wei /
        -- unit) those units would refund for 100 × 5 = 500 ≫ 50 — exactly
        -- the deposit → refund pool-drain.  The gate rejects upfront.
        let action : Action := .topUpActionBudget gasResource 50 100 gasPoolActor
        let st := mkSigned action claimant
        match (inferInstance :
            Decidable (AdmissibleWith mockVerify AuthorityPolicy.unrestricted deploymentId
              esAdmit st)) with
        | .isTrue h =>
            match apply_admissible_with_budget mockVerify AuthorityPolicy.unrestricted
                    deploymentId esAdmit st h refundRateActive with
            | some _ => assert false "cheap-mint top-up must be rejected at an active refund rate"
            | none => pure ()
        | .isFalse _ => assert false "AdmissibleWith should hold (claimant registered + signed)"
    }
  , { name := "END-TO-END: the SAME top-up is REJECTED under the default price list (CB.6 floor)"
    , body := do
        let action : Action := .topUpActionBudget gasResource 50 100 gasPoolActor
        let st := mkSigned action claimant
        match (inferInstance :
            Decidable (AdmissibleWith mockVerify AuthorityPolicy.unrestricted deploymentId
              esAdmit st)) with
        | .isTrue h =>
            match apply_admissible_with_budget mockVerify AuthorityPolicy.unrestricted
                    deploymentId esAdmit st h ({} : BudgetPricing) with
            | some _ => assert false "50 gas must not mint 100 units at price 1"
            | none => pure ()
        | .isFalse _ => assert false "AdmissibleWith should hold (claimant registered + signed)"
    }
  , { name := "END-TO-END: a top-up priced at the refund rate is ADMITTED at an active rate"
    , body := do
        -- Pay 50 gas to mint 10 budget units: 10 × 5 = 50 ≤ 50 — break-even,
        -- so the round-trip seal admits it.
        let action : Action := .topUpActionBudget gasResource 50 10 gasPoolActor
        let st := mkSigned action claimant
        match (inferInstance :
            Decidable (AdmissibleWith mockVerify AuthorityPolicy.unrestricted deploymentId
              esAdmit st)) with
        | .isTrue h =>
            match apply_admissible_with_budget mockVerify AuthorityPolicy.unrestricted
                    deploymentId esAdmit st h refundRateActive with
            | some _ => pure ()
            | none => assert false "fairly-priced top-up should be admitted at an active rate"
        | .isFalse _ => assert false "AdmissibleWith should hold (claimant registered + signed)"
    }
  , -- ## CB.6: the gas-pool drain bound covers the refund outflow
    { name := "CB.6: a refund on the production path is a priced-trace step within the cap"
    , body := do
        -- 89 units at 5 wei pay 445 out of the pool; the cap is 445, so the
        -- step is admitted and drains exactly the cap.  A one-step
        -- `PricedPoolTrace` is built from the real step, so the drain
        -- bound's hypotheses are met by an actual refund (non-vacuity).
        let pricing : BudgetPricing :=
          { refundRateEth := 5, mintPriceEth := 5, refundCapEth := 445 }
        let st := mkSigned (.claimBudgetRefund gasResource 89 5 gasPoolActor) claimant
        match (inferInstance :
            Decidable (BridgeAdmissibleWith mockVerify AuthorityPolicy.unrestricted deploymentId
              esAdmit st)) with
        | .isTrue hb =>
            match hsuc : apply_bridge_admissible_with_budget mockVerify
                AuthorityPolicy.unrestricted deploymentId esAdmit st 0 hb pricing with
            | some es' =>
                have hsigner : st.signer ≠ gasPoolActor := by decide
                let _trace : PricedPoolTrace 0 0 gasResource pricing mockVerify
                    AuthorityPolicy.unrestricted deploymentId esAdmit 1 es' :=
                  PricedPoolTrace.step st 0 PricedPoolTrace.refl hb hsuc
                    (fun h => absurd h hsigner) (fun _ => trivial)
                let before := getBalance esAdmit.base gasResource gasPoolActor
                let after := getBalance es'.base gasResource gasPoolActor
                assertEq (expected := (445 : Nat)) (actual := before - after)
                  "the pool paid exactly the capped payout"
                assert (decide (before ≤ after + pricing.refundCap gasResource))
                  "the drain is within the per-action cap"
            | none => assert false "a refund at the cap should be admitted"
            -- The same refund one wei over a 444 cap is refused.
            match apply_bridge_admissible_with_budget mockVerify AuthorityPolicy.unrestricted
                deploymentId esAdmit st 0 hb { pricing with refundCapEth := 444 } with
            | some _ => assert false "a refund over the cap must be refused"
            | none => pure ()
        | .isFalse _ => assert false "BridgeAdmissibleWith should hold"
    }
  , { name := "CB.6: one refund leg — a top-up on the other leg is refused (A22-09)"
    , body := do
        -- The audit's scenario: refunds on BOLD only (3000 per unit).  An
        -- ETH top-up that meets the ETH price would mint budget the BOLD
        -- leg then refunds at 3000; the one-refund-leg rule refuses it.
        let boldRefunds : BudgetPricing :=
          { refundRateBold := 3000, mintPriceBold := 3000, refundCapBold := 3000000 }
        let ethTopUp : Action := .topUpActionBudget 0 1000 1000 gasPoolActor
        assert (! Authority.topUpPriceCheck ethTopUp boldRefunds)
          "ETH top-up refused while BOLD is the refund leg"
        -- Negative control: the price and round-trip conjuncts alone admit it.
        assert (decide (1000 * boldRefunds.mintPrice 0 ≤ 1000 ∧
            1000 * boldRefunds.refundRate 0 ≤ 1000))
          "without the leg rule the cross-leg mint passes"
        -- On the refund leg the same budget, paid at the refund rate, is admitted.
        assert (Authority.topUpPriceCheck (.topUpActionBudget 1 3000000 1000 gasPoolActor)
            boldRefunds) "BOLD top-up at the refund rate admitted"
        -- With refunds off, either leg tops up.
        assert (Authority.topUpPriceCheck ethTopUp {}) "refunds off: ETH top-up admitted"
        -- A price list with refunds on both legs is unrepresentable.
        assert ((BudgetPricing.ofFlags 5 3000 5 3000 10 10) matches .error _)
          "refunds on both legs refused"
    }
  , { name := "CB.6: term-level API stability (pricing and the drain bound)"
    , body := do
        let _p1 :
            ∀ (rLeg : LegalKernel.ResourceId) (pricing : LegalKernel.Authority.BudgetPricing)
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es0 : LegalKernel.Authority.ExtendedState) (n : Nat)
              (es' : LegalKernel.Authority.ExtendedState),
              LegalKernel.Bridge.PricedPoolTrace 0 0 rLeg pricing verify P d es0 n es' →
                LegalKernel.getBalance es0.base rLeg LegalKernel.Bridge.gasPoolActor ≤
                  LegalKernel.getBalance es'.base rLeg LegalKernel.Bridge.gasPoolActor +
                    n * pricing.refundCap rLeg :=
          @refund_drain_bounded_by_action_count
        let _p2 :
            ∀ (mEth mBold : LegalKernel.Amount) (rLeg : LegalKernel.ResourceId)
              (pricing : LegalKernel.Authority.BudgetPricing)
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es0 : LegalKernel.Authority.ExtendedState) (n : Nat)
              (es' : LegalKernel.Authority.ExtendedState),
              LegalKernel.Bridge.PricedPoolTrace mEth mBold rLeg pricing verify P d es0 n es' →
                LegalKernel.getBalance es0.base rLeg LegalKernel.Bridge.gasPoolActor ≤
                  LegalKernel.getBalance es'.base rLeg LegalKernel.Bridge.gasPoolActor +
                    n * LegalKernel.Bridge.pricedDrainCap mEth mBold pricing rLeg :=
          @pool_drain_bounded_with_refunds
        let _p3 :
            ∀ (p : LegalKernel.Authority.BudgetPricing) (r : LegalKernel.ResourceId),
              1 ≤ p.mintPrice r :=
          @BudgetPricing.mintPrice_pos
        pure ()
    }
  , -- ## Term-level API stability
    { name := "GP.9.1: term-level API stability (law + accounting)"
    , body := do
        -- Kernel leg.
        let _l0 :
            LegalKernel.ActorId →
              LegalKernel.ActorId →
                LegalKernel.ResourceId → LegalKernel.Amount → LegalKernel.Transition :=
          @Laws.claimBudgetRefund
        let _l1 :
            ∀ (claimant poolActor : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (refundAmount : LegalKernel.Amount) (s : LegalKernel.State),
              (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                      refundAmount).apply_impl
                  s =
                (LegalKernel.Laws.transfer gasResource poolActor claimant
                      refundAmount).apply_impl
                  s :=
          @Laws.claimBudgetRefund_apply_eq_transfer
        let _l2 :
            ∀ (claimant poolActor : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (refundAmount : LegalKernel.Amount) (s : LegalKernel.State),
              (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                      refundAmount).pre
                  s →
                LegalKernel.TotalSupply
                    (LegalKernel.step_impl s
                      (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                        refundAmount))
                    gasResource =
                  LegalKernel.TotalSupply s gasResource :=
          @Laws.claimBudgetRefund_conserves
        let _l3 :
            ∀ (claimant poolActor : LegalKernel.ActorId)
              (gasResource r' : LegalKernel.ResourceId) (refundAmount : LegalKernel.Amount)
              (s : LegalKernel.State),
              gasResource ≠ r' →
                (LegalKernel.step_impl s
                        (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                          refundAmount)).balances[r']? =
                  s.balances[r']? :=
          @Laws.claimBudgetRefund_other_resource_untouched
        let _l4 :
            ∀ (claimant poolActor : LegalKernel.ActorId)
              (gasResource r' : LegalKernel.ResourceId) (refundAmount : LegalKernel.Amount)
              (a : LegalKernel.ActorId) (s : LegalKernel.State),
              gasResource ≠ r' →
                LegalKernel.getBalance
                    (LegalKernel.step_impl s
                      (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                        refundAmount))
                    r' a =
                  LegalKernel.getBalance s r' a :=
          @Laws.claimBudgetRefund_does_not_touch_other_resources
        let _l5 :
            ∀ (claimant poolActor : LegalKernel.ActorId)
              (gasResource r' : LegalKernel.ResourceId) (refundAmount : LegalKernel.Amount)
              (s : LegalKernel.State),
              gasResource ≠ r' →
                LegalKernel.TotalSupply
                    (LegalKernel.step_impl s
                      (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                        refundAmount))
                    r' =
                  LegalKernel.TotalSupply s r' :=
          @Laws.claimBudgetRefund_conserves_other_resource
        let _l6 :
            ∀ (claimant poolActor : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (refundAmount : LegalKernel.Amount) (s : LegalKernel.State),
              (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                      refundAmount).pre
                  s →
                poolActor ≠ claimant →
                  LegalKernel.getBalance
                      (LegalKernel.step_impl s
                        (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                          refundAmount))
                      gasResource poolActor =
                    LegalKernel.getBalance s gasResource poolActor - refundAmount :=
          @Laws.claimBudgetRefund_pool_debited
        let _l7 :
            ∀ (claimant poolActor : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (refundAmount : LegalKernel.Amount) (s : LegalKernel.State),
              (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                      refundAmount).pre
                  s →
                claimant ≠ poolActor →
                  LegalKernel.getBalance
                      (LegalKernel.step_impl s
                        (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                          refundAmount))
                      gasResource claimant =
                    LegalKernel.getBalance s gasResource claimant + refundAmount :=
          @Laws.claimBudgetRefund_claimant_credited
        let _l8 :
            ∀ (claimant poolActor : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (refundAmount : LegalKernel.Amount) (other : LegalKernel.ActorId)
              (s : LegalKernel.State),
              (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                      refundAmount).pre
                  s →
                other ≠ claimant →
                  other ≠ poolActor →
                    LegalKernel.getBalance
                        (LegalKernel.step_impl s
                          (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                            refundAmount))
                        gasResource other =
                      LegalKernel.getBalance s gasResource other :=
          @Laws.claimBudgetRefund_other_actor_untouched
        let _l9 :
            ∀ (claimant poolActor : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (refundAmount : LegalKernel.Amount),
              LegalKernel.IsConservative
                (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource refundAmount) :=
          @Laws.claimBudgetRefund_isConservative
        let _l10 :
            ∀ (claimant poolActor : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (refundAmount : LegalKernel.Amount),
              LegalKernel.IsMonotonic
                (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource refundAmount) :=
          @Laws.claimBudgetRefund_isMonotonic
        let _l11 :
            ∀ (claimant poolActor : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (refundAmount : LegalKernel.Amount),
              LegalKernel.LocalTo [gasResource]
                (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource refundAmount) :=
          @Laws.claimBudgetRefund_localTo
        let _l12 :
            ∀ (claimant poolActor : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (refundAmount : LegalKernel.Amount) (S : List LegalKernel.ResourceId),
              ¬gasResource ∈ S →
                LegalKernel.FreezePreserving S
                  (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                    refundAmount) :=
          @Laws.claimBudgetRefund_freezePreserving
        -- Accounting layer.
        let _a0 :
            LegalKernel.Authority.EpochBudgetState → LegalKernel.ActorId → Nat → Nat → Nat → Nat :=
          @refundableBudget
        let _a1 :
            Nat → Nat → Nat :=
          @refundAmount
        let _a2 :
            ∀ (ebs : LegalKernel.Authority.EpochBudgetState) (a : LegalKernel.ActorId)
              (now freeTier actionCost : Nat),
              LegalKernel.Bridge.refundableBudget ebs a now freeTier actionCost ≤
                LegalKernel.Authority.EpochBudgetState.currentBudget ebs a now freeTier :=
          @refundableBudget_le_currentBudget
        let _a3 :
            ∀ (ebs : LegalKernel.Authority.EpochBudgetState) (a : LegalKernel.ActorId)
              (now freeTier actionCost : Nat),
              LegalKernel.Authority.EpochBudgetState.currentBudget ebs a now freeTier ≤
                  actionCost + freeTier →
                LegalKernel.Bridge.refundableBudget ebs a now freeTier actionCost = 0 :=
          @refundableBudget_eq_zero_of_le_reserves
        let _a4 :
            ∀ (ebs : LegalKernel.Authority.EpochBudgetState) (a : LegalKernel.ActorId)
              (now freeTier actionCost : Nat),
              LegalKernel.Authority.EpochBudgetState.currentBudget ebs a now freeTier ≤
                  freeTier →
                LegalKernel.Bridge.refundableBudget ebs a now freeTier actionCost = 0 :=
          @refundableBudget_eq_zero_at_free_tier
        let _a5 :
            ∀ (ebs : LegalKernel.Authority.EpochBudgetState) (a : LegalKernel.ActorId)
              (now freeTier actionCost : Nat),
              0 < LegalKernel.Bridge.refundableBudget ebs a now freeTier actionCost →
                actionCost + freeTier ≤
                  LegalKernel.Authority.EpochBudgetState.currentBudget ebs a now freeTier :=
          @sufficient_of_refundableBudget_pos
        let _a6 :
            ∀ (ebs : LegalKernel.Authority.EpochBudgetState) (a : LegalKernel.ActorId)
              (now freeTier actionCost budgetUnits : Nat),
              1 ≤ budgetUnits →
                budgetUnits ≤
                    LegalKernel.Bridge.refundableBudget ebs a now freeTier actionCost →
                  ∃ ebs',
                    LegalKernel.Authority.EpochBudgetState.consume ebs a now freeTier
                        (actionCost + budgetUnits) =
                      Option.some ebs' :=
          @refund_consume_succeeds
        let _a7 :
            ∀ (ebs : LegalKernel.Authority.EpochBudgetState) (a : LegalKernel.ActorId)
              (now freeTier actionCost budgetUnits : Nat)
              (ebs' : LegalKernel.Authority.EpochBudgetState),
              LegalKernel.Authority.EpochBudgetState.consume ebs a now freeTier
                    (actionCost + budgetUnits) =
                  Option.some ebs' →
                LegalKernel.Authority.EpochBudgetState.currentBudget ebs' a now freeTier =
                  LegalKernel.Authority.EpochBudgetState.currentBudget ebs a now freeTier -
                    (actionCost + budgetUnits) :=
          @currentBudget_after_refund_consume
        let _a8 :
            ∀ (ebs : LegalKernel.Authority.EpochBudgetState) (a : LegalKernel.ActorId)
              (now freeTier actionCost budgetUnits : Nat)
              (ebs' : LegalKernel.Authority.EpochBudgetState),
              1 ≤ budgetUnits →
                budgetUnits ≤
                    LegalKernel.Bridge.refundableBudget ebs a now freeTier actionCost →
                  LegalKernel.Authority.EpochBudgetState.consume ebs a now freeTier
                        (actionCost + budgetUnits) =
                      Option.some ebs' →
                    freeTier ≤
                      LegalKernel.Authority.EpochBudgetState.currentBudget ebs' a now freeTier :=
          @currentBudget_after_refund_ge_free_tier
        let _a9 :
            ∀ (ebs : LegalKernel.Authority.EpochBudgetState) (a : LegalKernel.ActorId)
              (now freeTier actionCost budgetUnits : Nat)
              (ebs' : LegalKernel.Authority.EpochBudgetState),
              1 ≤ budgetUnits →
                LegalKernel.Authority.EpochBudgetState.consume ebs a now freeTier
                      (actionCost + budgetUnits) =
                    Option.some ebs' →
                  LegalKernel.Authority.EpochBudgetState.currentBudget ebs' a now freeTier <
                    LegalKernel.Authority.EpochBudgetState.currentBudget ebs a now freeTier :=
          @currentBudget_after_refund_lt
        let _a10 :
            ∀ (ebs : LegalKernel.Authority.EpochBudgetState) (a a' : LegalKernel.ActorId)
              (now freeTier actionCost budgetUnits : Nat)
              (ebs' : LegalKernel.Authority.EpochBudgetState),
              LegalKernel.Authority.EpochBudgetState.consume ebs a now freeTier
                    (actionCost + budgetUnits) =
                  Option.some ebs' →
                a ≠ a' →
                  LegalKernel.Authority.EpochBudgetState.currentBudget ebs' a' now freeTier =
                    LegalKernel.Authority.EpochBudgetState.currentBudget ebs a' now freeTier :=
          @currentBudget_after_refund_other
        let _a11 :
            ∀ (budgetUnits budgetUnits' weiPerBudgetUnit : Nat),
              budgetUnits ≤ budgetUnits' →
                LegalKernel.Bridge.refundAmount budgetUnits weiPerBudgetUnit ≤
                  LegalKernel.Bridge.refundAmount budgetUnits' weiPerBudgetUnit :=
          @refundAmount_le_of_budgetUnits_le
        let _a12 :
            ∀ (poolAmount weiPerBudgetUnit : Nat),
              LegalKernel.Bridge.refundAmount (poolAmount / weiPerBudgetUnit) weiPerBudgetUnit ≤
                poolAmount :=
          @refundAmount_le_deposit_fee
        let _a13 :
            ∀ (ebs : LegalKernel.Authority.EpochBudgetState) (a : LegalKernel.ActorId)
              (now freeTier actionCost budgetUnits weiPerBudgetUnit : Nat),
              budgetUnits ≤ LegalKernel.Bridge.refundableBudget ebs a now freeTier actionCost →
                LegalKernel.Bridge.refundAmount budgetUnits weiPerBudgetUnit ≤
                  LegalKernel.Bridge.refundAmount
                    (LegalKernel.Bridge.refundableBudget ebs a now freeTier actionCost)
                    weiPerBudgetUnit :=
          @refundAmount_le_max
        let _a14 :
            ∀ (claimant poolActor : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (refundAmt : LegalKernel.Amount) (s : LegalKernel.State),
              (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource refundAmt).pre
                  s ↔
                refundAmt ≤ LegalKernel.getBalance s gasResource poolActor ∧
                  LegalKernel.Laws.AmountBounded
                    (LegalKernel.setBalance s gasResource poolActor
                      (LegalKernel.getBalance s gasResource poolActor - refundAmt))
                    gasResource claimant refundAmt :=
          @refund_pre_iff_pool_solvent
        let _a14b :
            ∀ (claimant poolActor : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (refundAmt : LegalKernel.Amount) (s : LegalKernel.State),
              (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource refundAmt).pre
                  s →
                refundAmt ≤ LegalKernel.getBalance s gasResource poolActor :=
          @refund_pre_implies_pool_solvent
        let _a15 :
            ∀ (claimant : LegalKernel.ActorId) (gasResource : LegalKernel.ResourceId)
              (budgetUnits weiPerBudgetUnit : Nat) (s : LegalKernel.State),
              claimant ≠ LegalKernel.Bridge.gasPoolActor →
                (LegalKernel.Laws.claimBudgetRefund claimant LegalKernel.Bridge.gasPoolActor
                        gasResource
                        (LegalKernel.Bridge.refundAmount budgetUnits weiPerBudgetUnit)).pre
                    s →
                  LegalKernel.getBalance
                        (LegalKernel.step_impl s
                          (LegalKernel.Laws.claimBudgetRefund claimant
                            LegalKernel.Bridge.gasPoolActor gasResource
                            (LegalKernel.Bridge.refundAmount budgetUnits weiPerBudgetUnit)))
                        gasResource claimant =
                      LegalKernel.getBalance s gasResource claimant +
                        LegalKernel.Bridge.refundAmount budgetUnits weiPerBudgetUnit ∧
                    LegalKernel.getBalance
                        (LegalKernel.step_impl s
                          (LegalKernel.Laws.claimBudgetRefund claimant
                            LegalKernel.Bridge.gasPoolActor gasResource
                            (LegalKernel.Bridge.refundAmount budgetUnits weiPerBudgetUnit)))
                        gasResource LegalKernel.Bridge.gasPoolActor =
                      LegalKernel.getBalance s gasResource LegalKernel.Bridge.gasPoolActor -
                        LegalKernel.Bridge.refundAmount budgetUnits weiPerBudgetUnit :=
          @refund_pays_exact_amount_from_pool
        let _a16 :
            ∀ (claimant poolActor : LegalKernel.ActorId)
              (gasResource r : LegalKernel.ResourceId) (refundAmt : LegalKernel.Amount)
              (s : LegalKernel.State),
              (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource refundAmt).pre
                  s →
                LegalKernel.TotalSupply
                    (LegalKernel.step_impl s
                      (LegalKernel.Laws.claimBudgetRefund claimant poolActor gasResource
                        refundAmt))
                    r =
                  LegalKernel.TotalSupply s r :=
          @refund_conserves_supply
        -- Ascribed rather than merely named: the locality claim IS the
        -- three hypotheses plus the equation, and a bare `let _ := @thm`
        -- would survive any of them changing.
        let _a17 : ∀ (claimant other : ActorId) (gasResource : ResourceId)
            (refundAmt : Amount) (s : State),
            (Laws.claimBudgetRefund claimant gasPoolActor gasResource refundAmt).pre s →
            other ≠ claimant →
            other ≠ gasPoolActor →
            getBalance
                (step_impl s
                  (Laws.claimBudgetRefund claimant gasPoolActor gasResource refundAmt))
                gasResource other
              = getBalance s gasResource other :=
          refund_other_actor_untouched
        pure ()
    }
  , { name := "GP.9.1: term-level API stability (Action layer + admission gate)"
    , body := do
        -- Signable-action wiring.
        let _t0 :
            ∀ (gasResource : LegalKernel.ResourceId) (budgetUnits weiPerBudgetUnit : Nat)
              (poolActor signer : LegalKernel.ActorId),
              LegalKernel.Authority.Action.toTransition
                  (LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                    weiPerBudgetUnit poolActor)
                  signer =
                LegalKernel.Laws.claimBudgetRefund signer poolActor gasResource
                  (budgetUnits * weiPerBudgetUnit) :=
          @Authority.Action.toTransition_claimBudgetRefund
        let _t1 :
            LegalKernel.Authority.Action →
              LegalKernel.ActorId →
                LegalKernel.Authority.ExtendedState → LegalKernel.Authority.BudgetPricing → Bool :=
          @Authority.claimBudgetRefund_gate
        let _t2 :
            LegalKernel.Authority.Action → Nat :=
          @Authority.refundConsumeExtra
        let _t3 :
            ∀ (action : LegalKernel.Authority.Action),
              (∀ (gr : LegalKernel.ResourceId) (bu w : Nat) (pa : LegalKernel.ActorId),
                  action ≠ LegalKernel.Authority.Action.claimBudgetRefund gr bu w pa) →
                LegalKernel.Authority.refundConsumeExtra action = 0 :=
          @Authority.refundConsumeExtra_eq_zero_of_ne_refund
        let _t4 : ∀ (action : Action) (signer : ActorId) (es : ExtendedState)
            (pricing : BudgetPricing),
            (∀ (gr : ResourceId) (bu w : Nat) (pa : ActorId),
              action ≠ Action.claimBudgetRefund gr bu w pa) →
            Authority.claimBudgetRefund_gate action signer es pricing = true :=
          Authority.claimBudgetRefund_gate_true_of_ne
        -- Admission-gate soundness theorems (kernel).
        let _t5 :
            ∀ (gasResource : LegalKernel.ResourceId) (budgetUnits weiPerBudgetUnit : Nat)
              (poolActor signer : LegalKernel.ActorId)
              (es : LegalKernel.Authority.ExtendedState)
              (pricing : LegalKernel.Authority.BudgetPricing)
              (freeTier actionCost currentEpoch : Nat),
              es.budgetPolicy =
                  LegalKernel.Authority.BudgetPolicy.bounded freeTier actionCost currentEpoch →
                (LegalKernel.Authority.claimBudgetRefund_gate
                      (LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                        weiPerBudgetUnit poolActor)
                      signer es pricing =
                    Bool.true ↔
                  signer ≠ LegalKernel.Bridge.bridgeActor ∧
                    signer ≠ poolActor ∧
                      poolActor = LegalKernel.Bridge.gasPoolActor ∧
                        (gasResource = 0 ∨ gasResource = 1) ∧
                          weiPerBudgetUnit = pricing.refundRate gasResource ∧
                            1 ≤ weiPerBudgetUnit ∧
                              1 ≤ budgetUnits ∧
                                budgetUnits ≤
                                    LegalKernel.Bridge.refundableBudget es.epochBudgets signer
                                      currentEpoch freeTier actionCost ∧
                                  LegalKernel.getBalance es.base gasResource poolActor ≥
                                      budgetUnits * weiPerBudgetUnit ∧
                                    budgetUnits * weiPerBudgetUnit ≤ pricing.refundCap gasResource) :=
          @Authority.claimBudgetRefund_gate_characterization
        let _t6 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState) (gasResource : LegalKernel.ResourceId)
              (budgetUnits weiPerBudgetUnit : Nat) (poolActor signer : LegalKernel.ActorId)
              (nonce : LegalKernel.Authority.Nonce) (sig : LegalKernel.Authority.Signature)
              (h :
                LegalKernel.Authority.AdmissibleWith verify P d es
                  {
                    action :=
                      LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                        weiPerBudgetUnit poolActor,
                    signer := signer, nonce := nonce, sig := sig })
              (pricing : LegalKernel.Authority.BudgetPricing)
              (freeTier actionCost currentEpoch : Nat),
              es.budgetPolicy =
                  LegalKernel.Authority.BudgetPolicy.bounded freeTier actionCost currentEpoch →
                signer ≠ LegalKernel.Bridge.bridgeActor →
                  LegalKernel.Authority.claimBudgetRefund_gate
                        (LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                          weiPerBudgetUnit poolActor)
                        signer es pricing =
                      Bool.true →
                    ∀ (es' : LegalKernel.Authority.ExtendedState),
                      LegalKernel.Authority.apply_admissible_with_budget verify P d es
                            {
                              action :=
                                LegalKernel.Authority.Action.claimBudgetRefund gasResource
                                  budgetUnits weiPerBudgetUnit poolActor,
                              signer := signer, nonce := nonce, sig := sig }
                            h pricing =
                          Option.some es' →
                        LegalKernel.Authority.EpochBudgetState.currentBudget es'.epochBudgets
                            signer currentEpoch freeTier =
                          LegalKernel.Authority.EpochBudgetState.currentBudget es.epochBudgets
                              signer currentEpoch freeTier -
                            (actionCost + budgetUnits) :=
          @Authority.admission_refund_consumes_budget
        let _t7 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState) (gasResource : LegalKernel.ResourceId)
              (budgetUnits weiPerBudgetUnit : Nat) (poolActor signer : LegalKernel.ActorId)
              (nonce : LegalKernel.Authority.Nonce) (sig : LegalKernel.Authority.Signature)
              (h :
                LegalKernel.Authority.AdmissibleWith verify P d es
                  {
                    action :=
                      LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                        weiPerBudgetUnit poolActor,
                    signer := signer, nonce := nonce, sig := sig })
              (pricing : LegalKernel.Authority.BudgetPricing)
              (freeTier actionCost currentEpoch : Nat),
              es.budgetPolicy =
                  LegalKernel.Authority.BudgetPolicy.bounded freeTier actionCost currentEpoch →
                signer ≠ LegalKernel.Bridge.bridgeActor →
                  LegalKernel.Authority.claimBudgetRefund_gate
                        (LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                          weiPerBudgetUnit poolActor)
                        signer es pricing =
                      Bool.true →
                    ∀ (es' : LegalKernel.Authority.ExtendedState),
                      LegalKernel.Authority.apply_admissible_with_budget verify P d es
                            {
                              action :=
                                LegalKernel.Authority.Action.claimBudgetRefund gasResource
                                  budgetUnits weiPerBudgetUnit poolActor,
                              signer := signer, nonce := nonce, sig := sig }
                            h pricing =
                          Option.some es' →
                        freeTier ≤
                          LegalKernel.Authority.EpochBudgetState.currentBudget es'.epochBudgets
                            signer currentEpoch freeTier :=
          @Authority.admission_refund_preserves_free_tier
        let _t8 :
            ∀ (gasResource : LegalKernel.ResourceId) (budgetUnits weiPerBudgetUnit : Nat)
              (poolActor signer : LegalKernel.ActorId)
              (es : LegalKernel.Authority.ExtendedState)
              (pricing : LegalKernel.Authority.BudgetPricing)
              (freeTier actionCost currentEpoch : Nat),
              es.budgetPolicy =
                  LegalKernel.Authority.BudgetPolicy.bounded freeTier actionCost currentEpoch →
                poolActor ≠ LegalKernel.Bridge.gasPoolActor →
                  LegalKernel.Authority.claimBudgetRefund_gate
                      (LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                        weiPerBudgetUnit poolActor)
                      signer es pricing ≠
                    Bool.true :=
          @Authority.refund_rejected_when_pool_not_canonical
        let _t8b :
            ∀ (gasResource : LegalKernel.ResourceId) (budgetUnits weiPerBudgetUnit : Nat)
              (poolActor signer : LegalKernel.ActorId)
              (es : LegalKernel.Authority.ExtendedState)
              (pricing : LegalKernel.Authority.BudgetPricing)
              (freeTier actionCost currentEpoch : Nat),
              es.budgetPolicy =
                  LegalKernel.Authority.BudgetPolicy.bounded freeTier actionCost currentEpoch →
                gasResource ≠ 0 ∧ gasResource ≠ 1 →
                  LegalKernel.Authority.claimBudgetRefund_gate
                      (LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                        weiPerBudgetUnit poolActor)
                      signer es pricing ≠
                    Bool.true :=
          @Authority.refund_rejected_when_non_canonical_resource
        let _t9 :
            ∀ (gasResource : LegalKernel.ResourceId) (budgetUnits weiPerBudgetUnit : Nat)
              (poolActor signer : LegalKernel.ActorId)
              (es : LegalKernel.Authority.ExtendedState)
              (pricing : LegalKernel.Authority.BudgetPricing)
              (freeTier actionCost currentEpoch : Nat),
              es.budgetPolicy =
                  LegalKernel.Authority.BudgetPolicy.bounded freeTier actionCost currentEpoch →
                weiPerBudgetUnit ≠ pricing.refundRate gasResource →
                  LegalKernel.Authority.claimBudgetRefund_gate
                      (LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                        weiPerBudgetUnit poolActor)
                      signer es pricing ≠
                    Bool.true :=
          @Authority.refund_rejected_when_rate_mismatch
        let _t10 :
            ∀ (gasResource : LegalKernel.ResourceId) (budgetUnits weiPerBudgetUnit : Nat)
              (poolActor signer : LegalKernel.ActorId)
              (es : LegalKernel.Authority.ExtendedState)
              (pricing : LegalKernel.Authority.BudgetPricing)
              (freeTier actionCost currentEpoch : Nat),
              es.budgetPolicy =
                  LegalKernel.Authority.BudgetPolicy.bounded freeTier actionCost currentEpoch →
                budgetUnits >
                    LegalKernel.Bridge.refundableBudget es.epochBudgets signer currentEpoch
                      freeTier actionCost →
                  LegalKernel.Authority.claimBudgetRefund_gate
                      (LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                        weiPerBudgetUnit poolActor)
                      signer es pricing ≠
                    Bool.true :=
          @Authority.refund_rejected_when_over_refundable
        let _t11 :
            ∀ (gasResource : LegalKernel.ResourceId) (budgetUnits weiPerBudgetUnit : Nat)
              (poolActor signer : LegalKernel.ActorId)
              (es : LegalKernel.Authority.ExtendedState)
              (pricing : LegalKernel.Authority.BudgetPricing)
              (freeTier actionCost currentEpoch : Nat),
              es.budgetPolicy =
                  LegalKernel.Authority.BudgetPolicy.bounded freeTier actionCost currentEpoch →
                LegalKernel.getBalance es.base gasResource poolActor <
                    budgetUnits * weiPerBudgetUnit →
                  LegalKernel.Authority.claimBudgetRefund_gate
                      (LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                        weiPerBudgetUnit poolActor)
                      signer es pricing ≠
                    Bool.true :=
          @Authority.refund_rejected_when_pool_insolvent
        let _t11b : ∀ (gasResource : ResourceId)
            (budgetUnits weiPerBudgetUnit : Nat) (poolActor signer : ActorId)
            (es : ExtendedState) (pricing : BudgetPricing)
            (freeTier actionCost currentEpoch : Nat),
            es.budgetPolicy = BudgetPolicy.bounded freeTier actionCost currentEpoch →
            pricing.refundRate gasResource = 0 →
            Authority.claimBudgetRefund_gate
                (Action.claimBudgetRefund gasResource budgetUnits weiPerBudgetUnit poolActor)
                signer es pricing ≠ true :=
          Authority.refund_rejected_when_rate_disabled
        -- Production-path (bridge-aware) admission mirrors.  The two
        -- refund-specific mirrors close the GP.9.1 soundness gap: the
        -- runtime entry's refund consume + free-tier preservation are
        -- proven for an ARBITRARY deployment `refundRate`, not only the
        -- disabled default.
        let _t12 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (idx : Nat)
              (h : LegalKernel.Bridge.BridgeAdmissibleWith verify P d es st)
              (freeTier actionCost currentEpoch : Nat),
              es.budgetPolicy =
                  LegalKernel.Authority.BudgetPolicy.bounded freeTier actionCost currentEpoch →
                st.signer ≠ LegalKernel.Bridge.bridgeActor →
                  (∀ (r : LegalKernel.ResourceId) (recipient poolActor : LegalKernel.ActorId)
                      (ua pa : LegalKernel.Amount) (bg : Nat)
                      (dep : LegalKernel.Bridge.DepositId) (sa : LegalKernel.Amount),
                      st.action ≠
                        LegalKernel.Authority.Action.depositWithFee r recipient poolActor ua pa
                          bg dep sa) →
                    (∀ (gr : LegalKernel.ResourceId) (ga : LegalKernel.Amount) (bi : Nat)
                        (pa : LegalKernel.ActorId),
                        st.action ≠
                          LegalKernel.Authority.Action.topUpActionBudget gr ga bi pa) →
                      (∀ (recipient : LegalKernel.ActorId) (gr : LegalKernel.ResourceId)
                          (ga : LegalKernel.Amount) (bi : Nat) (pa : LegalKernel.ActorId),
                          st.action ≠
                            LegalKernel.Authority.Action.topUpActionBudgetFor recipient gr ga bi
                              pa) →
                        (∀ (gr : LegalKernel.ResourceId) (bu w : Nat)
                            (pa : LegalKernel.ActorId),
                            st.action ≠
                              LegalKernel.Authority.Action.claimBudgetRefund gr bu w pa) →
                          ∀ (es' : LegalKernel.Authority.ExtendedState),
                            LegalKernel.Bridge.apply_bridge_admissible_with_budget verify P d es
                                  st idx h =
                                Option.some es' →
                              LegalKernel.Authority.EpochBudgetState.currentBudget
                                  es'.epochBudgets st.signer currentEpoch freeTier =
                                LegalKernel.Authority.EpochBudgetState.currentBudget
                                    es.epochBudgets st.signer currentEpoch freeTier -
                                  actionCost :=
          @admission_consumes_budget_on_success_bridge
        let _t13 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState) (gasResource : LegalKernel.ResourceId)
              (budgetUnits weiPerBudgetUnit : Nat) (poolActor signer : LegalKernel.ActorId)
              (nonce : LegalKernel.Authority.Nonce) (sig : LegalKernel.Authority.Signature)
              (idx : Nat)
              (h :
                LegalKernel.Bridge.BridgeAdmissibleWith verify P d es
                  {
                    action :=
                      LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                        weiPerBudgetUnit poolActor,
                    signer := signer, nonce := nonce, sig := sig })
              (pricing : LegalKernel.Authority.BudgetPricing)
              (freeTier actionCost currentEpoch : Nat),
              es.budgetPolicy =
                  LegalKernel.Authority.BudgetPolicy.bounded freeTier actionCost currentEpoch →
                signer ≠ LegalKernel.Bridge.bridgeActor →
                  LegalKernel.Authority.claimBudgetRefund_gate
                        (LegalKernel.Authority.Action.claimBudgetRefund gasResource budgetUnits
                          weiPerBudgetUnit poolActor)
                        signer es pricing =
                      Bool.true →
                    ∀ (es' : LegalKernel.Authority.ExtendedState),
                      LegalKernel.Bridge.apply_bridge_admissible_with_budget verify P d es
                            {
                              action :=
                                LegalKernel.Authority.Action.claimBudgetRefund gasResource
                                  budgetUnits weiPerBudgetUnit poolActor,
                              signer := signer, nonce := nonce, sig := sig }
                            idx h pricing =
                          Option.some es' →
                        LegalKernel.Authority.EpochBudgetState.currentBudget es'.epochBudgets
                            signer currentEpoch freeTier =
                          LegalKernel.Authority.EpochBudgetState.currentBudget es.epochBudgets
                              signer currentEpoch freeTier -
                            (actionCost + budgetUnits) :=
          @admission_refund_consumes_budget_bridge
        let _t14 : ∀ (verify : PublicKey → ByteArray → Signature → Bool)
            (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
            (gasResource : ResourceId) (budgetUnits weiPerBudgetUnit : Nat)
            (poolActor signer : ActorId) (nonce : Nonce) (sig : Signature)
            (idx : Nat)
            (h : BridgeAdmissibleWith verify P d es
              { action := Action.claimBudgetRefund gasResource budgetUnits
                            weiPerBudgetUnit poolActor,
                signer := signer, nonce := nonce, sig := sig })
            (pricing : BudgetPricing)
            (freeTier actionCost currentEpoch : Nat),
            es.budgetPolicy = BudgetPolicy.bounded freeTier actionCost currentEpoch →
            signer ≠ bridgeActor →
            Authority.claimBudgetRefund_gate
                (Action.claimBudgetRefund gasResource budgetUnits weiPerBudgetUnit poolActor)
                signer es pricing = true →
            ∀ {es' : ExtendedState},
              apply_bridge_admissible_with_budget verify P d es
                  { action := Action.claimBudgetRefund gasResource budgetUnits
                                weiPerBudgetUnit poolActor,
                    signer := signer, nonce := nonce, sig := sig }
                  idx h pricing = some es' →
              freeTier ≤ es'.epochBudgets.currentBudget signer currentEpoch freeTier :=
          admission_refund_preserves_free_tier_bridge
        -- The four rate-generic agreement corollaries the mirrors rest on
        -- now thread `refundRate` (the S1 generalisation).
        let _t15 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (idx : Nat)
              (h : LegalKernel.Bridge.BridgeAdmissibleWith verify P d es st)
              (pricing : optParam LegalKernel.Authority.BudgetPricing {}),
              Option.map (fun e => e.epochBudgets)
                  (LegalKernel.Bridge.apply_bridge_admissible_with_budget verify P d es st idx h
                    pricing) =
                Option.map (fun e => e.epochBudgets)
                  (LegalKernel.Authority.apply_admissible_with_budget verify P d es st
                    (LegalKernel.Bridge.BridgeAdmissibleWith.toAdmissibleWith h) pricing) :=
          @apply_bridge_admissible_with_budget_epochBudgets_eq
        let _t16 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (idx : Nat)
              (h : LegalKernel.Bridge.BridgeAdmissibleWith verify P d es st)
              (pricing : optParam LegalKernel.Authority.BudgetPricing {}),
              LegalKernel.Bridge.apply_bridge_admissible_with_budget verify P d es st idx h
                    pricing =
                  Option.none ↔
                LegalKernel.Authority.apply_admissible_with_budget verify P d es st
                    (LegalKernel.Bridge.BridgeAdmissibleWith.toAdmissibleWith h) pricing =
                  Option.none :=
          @apply_bridge_admissible_with_budget_none_iff
        let _t17 : ∀ (verify : PublicKey → ByteArray → Signature → Bool)
            (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
            (st : SignedAction) (idx : Nat)
            (h : BridgeAdmissibleWith verify P d es st)
            {pricing : BudgetPricing} {es' : ExtendedState},
            apply_bridge_admissible_with_budget verify P d es st idx h pricing
                = some es' →
            ∃ esK,
              apply_admissible_with_budget verify P d es st
                  (BridgeAdmissibleWith.toAdmissibleWith h) pricing = some esK
                ∧ esK.epochBudgets = es'.epochBudgets :=
          apply_bridge_admissible_with_budget_kernel_epochBudgets
        -- GP.9.1 round-trip non-profitability seal — the economic gate
        -- closing the top-up → refund pool-drain vector (the topUp side of
        -- the refund mechanism: the rate pin alone could not bound how
        -- cheaply budget was acquired).
        let _t18 :
            LegalKernel.Authority.Action → LegalKernel.Authority.BudgetPricing → Bool :=
          @Authority.topUpPriceCheck
        let _t19 :
            ∀ (action : LegalKernel.Authority.Action)
              (pricing : LegalKernel.Authority.BudgetPricing),
              (∀ (gr : LegalKernel.ResourceId) (ga : LegalKernel.Amount) (bi : Nat)
                  (pa : LegalKernel.ActorId),
                  action ≠ LegalKernel.Authority.Action.topUpActionBudget gr ga bi pa) →
                (∀ (recipient : LegalKernel.ActorId) (gr : LegalKernel.ResourceId)
                    (ga : LegalKernel.Amount) (bi : Nat) (pa : LegalKernel.ActorId),
                    action ≠
                      LegalKernel.Authority.Action.topUpActionBudgetFor recipient gr ga bi pa) →
                  LegalKernel.Authority.topUpPriceCheck action pricing = Bool.true :=
          @Authority.topUpPriceCheck_true_of_ne
        let _t20 :
            ∀ (gasResource : LegalKernel.ResourceId) (gasAmount : LegalKernel.Amount)
              (budgetIncrement : Nat) (poolActor : LegalKernel.ActorId)
              (pricing : LegalKernel.Authority.BudgetPricing),
              LegalKernel.Authority.topUpPriceCheck
                  (.topUpActionBudget gasResource gasAmount budgetIncrement poolActor) pricing =
                Bool.true →
                budgetIncrement ≤ gasAmount :=
          @Authority.topUpPriceCheck_budget_le_gas
        let _t21 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState) (gasResource : LegalKernel.ResourceId)
              (gasAmount : LegalKernel.Amount) (budgetIncrement : Nat)
              (poolActor signer : LegalKernel.ActorId) (nonce : LegalKernel.Authority.Nonce)
              (sig : LegalKernel.Authority.Signature)
              (h :
                LegalKernel.Authority.AdmissibleWith verify P d es
                  {
                    action :=
                      LegalKernel.Authority.Action.topUpActionBudget gasResource gasAmount
                        budgetIncrement poolActor,
                    signer := signer, nonce := nonce, sig := sig })
              (pricing : LegalKernel.Authority.BudgetPricing)
              (es' : LegalKernel.Authority.ExtendedState),
              LegalKernel.Authority.apply_admissible_with_budget verify P d es
                    {
                      action :=
                        LegalKernel.Authority.Action.topUpActionBudget gasResource gasAmount
                          budgetIncrement poolActor,
                      signer := signer, nonce := nonce, sig := sig }
                    h pricing =
                  Option.some es' →
                budgetIncrement * pricing.refundRate gasResource ≤ gasAmount :=
          @Authority.topUpActionBudget_roundtrip_not_profitable
        let _t22 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState) (recipient : LegalKernel.ActorId)
              (gasResource : LegalKernel.ResourceId) (gasAmount : LegalKernel.Amount)
              (budgetIncrement : Nat) (poolActor signer : LegalKernel.ActorId)
              (nonce : LegalKernel.Authority.Nonce) (sig : LegalKernel.Authority.Signature)
              (h :
                LegalKernel.Authority.AdmissibleWith verify P d es
                  {
                    action :=
                      LegalKernel.Authority.Action.topUpActionBudgetFor recipient gasResource
                        gasAmount budgetIncrement poolActor,
                    signer := signer, nonce := nonce, sig := sig })
              (pricing : LegalKernel.Authority.BudgetPricing)
              (es' : LegalKernel.Authority.ExtendedState),
              LegalKernel.Authority.apply_admissible_with_budget verify P d es
                    {
                      action :=
                        LegalKernel.Authority.Action.topUpActionBudgetFor recipient gasResource
                          gasAmount budgetIncrement poolActor,
                      signer := signer, nonce := nonce, sig := sig }
                    h pricing =
                  Option.some es' →
                budgetIncrement * pricing.refundRate gasResource ≤ gasAmount :=
          @Authority.topUpActionBudgetFor_roundtrip_not_profitable
        let _t23 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState) (gasResource : LegalKernel.ResourceId)
              (gasAmount : LegalKernel.Amount) (budgetIncrement : Nat)
              (poolActor signer : LegalKernel.ActorId) (nonce : LegalKernel.Authority.Nonce)
              (sig : LegalKernel.Authority.Signature) (idx : Nat)
              (h :
                LegalKernel.Bridge.BridgeAdmissibleWith verify P d es
                  {
                    action :=
                      LegalKernel.Authority.Action.topUpActionBudget gasResource gasAmount
                        budgetIncrement poolActor,
                    signer := signer, nonce := nonce, sig := sig })
              (pricing : LegalKernel.Authority.BudgetPricing)
              (es' : LegalKernel.Authority.ExtendedState),
              LegalKernel.Bridge.apply_bridge_admissible_with_budget verify P d es
                    {
                      action :=
                        LegalKernel.Authority.Action.topUpActionBudget gasResource gasAmount
                          budgetIncrement poolActor,
                      signer := signer, nonce := nonce, sig := sig }
                    idx h pricing =
                  Option.some es' →
                budgetIncrement * pricing.refundRate gasResource ≤ gasAmount :=
          @topUpActionBudget_roundtrip_not_profitable_bridge
        -- The economic seal, ascribed: the whole content is the final
        -- inequality, and a name-only pin would not notice it flipping.
        let _t24 : ∀ (verify : PublicKey → ByteArray → Signature → Bool)
            (P : AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
            (recipient : ActorId) (gasResource : ResourceId) (gasAmount : Amount)
            (budgetIncrement : Nat) (poolActor signer : ActorId) (nonce : Nonce)
            (sig : Signature) (idx : Nat)
            (h : BridgeAdmissibleWith verify P d es
              { action := Action.topUpActionBudgetFor recipient gasResource
                            gasAmount budgetIncrement poolActor,
                signer := signer, nonce := nonce, sig := sig })
            (pricing : BudgetPricing) {es' : ExtendedState},
            apply_bridge_admissible_with_budget verify P d es
                { action := Action.topUpActionBudgetFor recipient gasResource
                              gasAmount budgetIncrement poolActor,
                  signer := signer, nonce := nonce, sig := sig }
                idx h pricing = some es' →
            budgetIncrement * pricing.refundRate gasResource ≤ gasAmount :=
          topUpActionBudgetFor_roundtrip_not_profitable_bridge
        pure ()
    }
  ]

end BudgetRefundTests
end LegalKernel.Test.Bridge
