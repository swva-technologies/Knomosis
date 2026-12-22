-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.PoolDrainBound — Workstream GP.7.3 (+ GP.7.5) test suite.

Exercises the per-step pool-drain facts
(`LegalKernel/Bridge/PoolDrainBound.lean`); the runtime-trace bound is
covered by `Test/Bridge/RuntimePoolDrain.lean`.  Coverage:

  * **Per-step drain (ETH + BOLD legs).**  An admitted `gasPoolActor`-signed
    capped transfer drains the chosen leg by exactly `amount` and leaves the
    other leg untouched (two-leg independence), within `legCap`, also at
    the zero-cap boundary and on the budget-gated runtime entry.
  * **Exhaustive external non-interference.**  `pool_nondecreasing_of_does_not_debit`
    on external credit / no-op / other-sender actions; the
    `doesNotDebitPoolAt` decidable predicate.
  * **The discipline that makes the bound hold.**  Over-cap, victim-sender,
    non-sequencer, off-leg, meta-action, zero-amount pool actions are NOT
    admitted under `intersect (gasPoolAuthorityPolicy …)`.
  * **Term-level API stability** for the per-step theorems.
-/

import LegalKernel
import LegalKernel.Bridge.GasPoolPolicy
import LegalKernel.Bridge.PoolDrainBound
import LegalKernel.Test.Framework
import LegalKernel.Test.MockCrypto

namespace LegalKernel.Test.Bridge
namespace PoolDrainBoundTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Test
open LegalKernel.Test.MockCrypto

/-! ## Fixtures -/

/-- The ETH-leg per-action cap. -/
def mEth : Amount := 1000

/-- The BOLD-leg per-action cap (distinct from `mEth`). -/
def mBold : Amount := 5000

/-- A regular (non-reserved) user actor. -/
def someUser : ActorId := 5

/-- The deployment id used by the admission fixtures. -/
def testDeploymentId : ByteArray := ByteArray.mk #[0x9A, 0x50]

/-- The genesis-wiring authority policy: the unrestricted base narrowed by
    `gasPoolAuthorityPolicy` (GP.7.2). -/
def pol : AuthorityPolicy :=
  AuthorityPolicy.unrestricted.intersect (gasPoolAuthorityPolicy mEth mBold)

/-- A zero-ETH-cap variant of `pol` for the boundary fixtures. -/
def polZeroEth : AuthorityPolicy :=
  AuthorityPolicy.unrestricted.intersect (gasPoolAuthorityPolicy 0 mBold)

/-- The starting kernel state: `gasPoolActor` holds 5000 ETH (resource 0)
    and 4000 BOLD (resource 1); `someUser` holds 3000 ETH. -/
def baseState : State :=
  setBalance
    (setBalance
      (setBalance genesisState 0 gasPoolActor 5000)
      1 gasPoolActor 4000)
    0 someUser 3000

/-- The starting `ExtendedState`: `baseState` balances, `gasPoolActor` and
    `someUser` registered, empty nonce ledger and local-policy table. -/
def es0 : ExtendedState :=
  { base     := baseState
  , nonces   := NonceState.empty
  , registry := KeyRegistry.empty.register gasPoolActor (mockPubKey gasPoolActor.toNat)
                  |>.register someUser (mockPubKey someUser.toNat) }

/-- A `pol`-admissible `SignedAction` for `action` signed by `signer`,
    at the nonce `es` expects, with a `mockSign` signature. -/
def mkSignedAction (action : Action) (signer : ActorId)
    (es : ExtendedState) : SignedAction :=
  let nonce := expectsNonce es signer
  let msg := signingInput action signer nonce testDeploymentId
  { action := action
  , signer := signer
  , nonce  := nonce
  , sig    := mockSign (mockPubKey signer.toNat) msg }

/-- The pool-control hypothesis under `pol` (discharged by the connector). -/
def poolCtl : ∀ (es : ExtendedState) (st : SignedAction),
    AdmissibleWith mockVerify pol testDeploymentId es st → st.signer = gasPoolActor →
    gasPoolActorAuthorized mEth mBold gasPoolActor st.action :=
  fun _ st h hs => by obtain ⟨_, hg⟩ := h.1; rw [hs] at hg; exact hg

/-! ## Test cases -/

/-- All GP.7.3 / GP.7.5 test cases. -/
def tests : List TestCase :=
  [ -- ## Per-step ETH-leg drain
    { name := "GP.7.3: ETH-leg pool transfer drains exactly `amount`; bound holds"
    , body := do
        let st := mkSignedAction (.transfer 0 gasPoolActor sequencerActor 800) gasPoolActor es0
        if hb : BridgeAdmissibleWith mockVerify pol testDeploymentId es0 st then
          let h := hb.toAdmissibleWith
          let post := apply_admissible_with mockVerify pol testDeploymentId es0 st h
          assertEq (expected := (4200 : Amount))
            (actual := getBalance post.base 0 gasPoolActor) "post ETH balance"
          let _step : getBalance es0.base 0 gasPoolActor ≤
              getBalance post.base 0 gasPoolActor + mEth :=
            pool_signed_step_drain_le_eth mockVerify pol testDeploymentId es0 st mEth mBold h
              rfl (poolCtl es0 st h rfl)
          assert (decide (getBalance post.base 0 gasPoolActor + mEth ≥
              getBalance es0.base 0 gasPoolActor)) "single-step bound numeric"
        else
          throw <| IO.userError "pol rejected a capped ETH-leg pool transfer"
    }
  , -- ## Per-step BOLD-leg drain + leg independence
    { name := "GP.7.5: BOLD-leg pool transfer drains BOLD, leaves ETH untouched"
    , body := do
        let st := mkSignedAction (.transfer 1 gasPoolActor sequencerActor 3000) gasPoolActor es0
        if hb : BridgeAdmissibleWith mockVerify pol testDeploymentId es0 st then
          let h := hb.toAdmissibleWith
          let post := apply_admissible_with mockVerify pol testDeploymentId es0 st h
          assertEq (expected := (5000 : Amount))
            (actual := getBalance post.base 0 gasPoolActor) "ETH untouched by BOLD transfer"
          assertEq (expected := (1000 : Amount))
            (actual := getBalance post.base 1 gasPoolActor) "BOLD drained"
          let _step : getBalance es0.base 1 gasPoolActor ≤
              getBalance post.base 1 gasPoolActor + mBold :=
            pool_signed_step_drain_le_bold mockVerify pol testDeploymentId es0 st mEth mBold h
              rfl (poolCtl es0 st h rfl)
          assert (decide (getBalance post.base 1 gasPoolActor + mBold ≥
              getBalance es0.base 1 gasPoolActor)) "BOLD bound numeric"
        else
          throw <| IO.userError "pol rejected a capped BOLD-leg pool transfer"
    }
  , -- ## Two-leg independence (raw law level)
    { name := "GP.7.5: per_resource_pool_independence — ETH transfer leaves BOLD"
    , body := do
        -- A pool transfer over resource 0 leaves the pool's resource-1 balance.
        assertEq
          (expected := getBalance baseState 1 gasPoolActor)
          (actual := getBalance ((Laws.transfer 0 gasPoolActor sequencerActor 700).apply_impl
            baseState) 1 gasPoolActor) "ETH transfer leaves BOLD"
        let _pf : getBalance ((Laws.transfer 0 gasPoolActor sequencerActor 700).apply_impl
            baseState) 1 gasPoolActor = getBalance baseState 1 gasPoolActor :=
          per_resource_pool_independence 0 1 baseState 700 (by decide)
        pure ()
    }
  , -- ## Exhaustive external discharge — credit-only action
    { name := "GP.7.3: external user mint does not drain the pool (exhaustive discharge)"
    , body := do
        let st := mkSignedAction (.mint 0 someUser 999) someUser es0
        if hb : BridgeAdmissibleWith mockVerify pol testDeploymentId es0 st then
          let h := hb.toAdmissibleWith
          let post := apply_admissible_with mockVerify pol testDeploymentId es0 st h
          assertEq (expected := (5000 : Amount))
            (actual := getBalance post.base 0 gasPoolActor) "pool unchanged by external mint"
          let _nd : getBalance es0.base 0 gasPoolActor ≤
              getBalance post.base 0 gasPoolActor :=
            pool_nondecreasing_of_does_not_debit mockVerify pol testDeploymentId es0 st 0 h
              (by decide)
        else
          throw <| IO.userError "pol rejected an external mint"
    }
  , -- ## Exhaustive external discharge — other-sender transfer
    { name := "GP.7.3: external user transfer does not drain the pool"
    , body := do
        let st := mkSignedAction (.transfer 0 someUser sequencerActor 500) someUser es0
        if hb : BridgeAdmissibleWith mockVerify pol testDeploymentId es0 st then
          let h := hb.toAdmissibleWith
          let post := apply_admissible_with mockVerify pol testDeploymentId es0 st h
          assertEq (expected := (5000 : Amount))
            (actual := getBalance post.base 0 gasPoolActor) "pool unchanged by external transfer"
          let _nd : getBalance es0.base 0 gasPoolActor ≤
              getBalance post.base 0 gasPoolActor :=
            pool_nondecreasing_of_does_not_debit mockVerify pol testDeploymentId es0 st 0 h
              (Or.inr (by decide))
        else
          throw <| IO.userError "pol rejected an external self-sender transfer"
    }
  , -- ## doesNotDebitPoolAt is decidable + classifies correctly
    { name := "GP.7.3: doesNotDebitPoolAt classifies credit/no-op/debit actions"
    , body := do
        -- credit-only: True
        assert (decide (Action.doesNotDebitPoolAt 0 someUser (.mint 0 someUser 5)))
          "mint qualifies"
        -- other-sender transfer at the bounded leg: sender ≠ pool ⇒ qualifies
        assert (decide (Action.doesNotDebitPoolAt 0 someUser (.transfer 0 someUser sequencerActor 5)))
          "other-sender transfer qualifies"
        -- pool-source transfer at the bounded leg: does NOT qualify
        assert (decide (¬ Action.doesNotDebitPoolAt 0 someUser (.transfer 0 gasPoolActor sequencerActor 5)))
          "pool-source transfer does not qualify"
        -- pool-source transfer on the OTHER leg: qualifies (off the bounded leg)
        assert (decide (Action.doesNotDebitPoolAt 0 someUser (.transfer 1 gasPoolActor sequencerActor 5)))
          "off-leg pool transfer qualifies"
    }
  , -- ## Runtime-entry lift: the bound over the LITERAL budget-gated bridge entry
    { name := "GP.7.3: pool_signed_step_drain_le_budget bounds the production runtime entry"
    , body := do
        -- A permissive budget policy so `gasPoolActor` (not budget-exempt)
        -- clears the gate.  The free tier is granted on epoch advance, so
        -- `currentEpoch = 1 > 0` (a fresh actor's `lastEpoch`) gives it the
        -- `freeTier` balance; the kernel drain is unaffected by the budget gate.
        let esB : ExtendedState := { es0 with budgetPolicy := .bounded 10 1 1 0 }
        let st := mkSignedAction (.transfer 0 gasPoolActor sequencerActor 800) gasPoolActor esB
        if hb : BridgeAdmissibleWith mockVerify pol testDeploymentId esB st then
          match hsuc : apply_bridge_admissible_with_budget mockVerify pol testDeploymentId esB st 0 hb with
          | some es' =>
              -- The runtime entry produces the SAME kernel drain: 5000 − 800.
              assertEq (expected := (4200 : Amount))
                (actual := getBalance es'.base 0 gasPoolActor) "runtime-entry post ETH balance"
              let hauth : gasPoolActorAuthorized mEth mBold gasPoolActor st.action :=
                poolCtl esB st hb.toAdmissibleWith rfl
              let _bound : getBalance esB.base 0 gasPoolActor ≤
                  getBalance es'.base 0 gasPoolActor + legCap mEth mBold 0 :=
                pool_signed_step_drain_le_budget mockVerify pol testDeploymentId esB st
                  mEth mBold 0 0 hb hsuc rfl hauth
              assert (decide (getBalance esB.base 0 gasPoolActor ≤
                  getBalance es'.base 0 gasPoolActor + legCap mEth mBold 0))
                "runtime-entry drain bound numeric"
          | none => throw <| IO.userError "budget gate rejected a budgeted pool transfer"
        else
          throw <| IO.userError "pol rejected the pool transfer (runtime lift)"
    }
  , -- ## The discipline that makes the bound hold
    { name := "GP.7.3 discipline: over-cap pool transfer is NOT admitted"
    , body := do
        let st := mkSignedAction (.transfer 0 gasPoolActor sequencerActor 1001) gasPoolActor es0
        if (BridgeAdmissibleWith mockVerify pol testDeploymentId es0 st) then
          throw <| IO.userError "pol admitted an over-cap pool transfer"
        else pure ()
    }
  , { name := "GP.7.3 discipline: victim-sender pool transfer is NOT admitted"
    , body := do
        let st := mkSignedAction (.transfer 0 someUser sequencerActor 100) gasPoolActor es0
        if (BridgeAdmissibleWith mockVerify pol testDeploymentId es0 st) then
          throw <| IO.userError "pol admitted a victim-sender pool transfer"
        else pure ()
    }
  , { name := "GP.7.3 discipline: off-leg pool transfer is NOT admitted"
    , body := do
        let st := mkSignedAction (.transfer 5 gasPoolActor sequencerActor 100) gasPoolActor es0
        if (BridgeAdmissibleWith mockVerify pol testDeploymentId es0 st) then
          throw <| IO.userError "pol admitted an off-leg pool transfer"
        else pure ()
    }
  , { name := "GP.7.3 discipline: pool meta-action (revoke) is NOT admitted"
    , body := do
        let st := mkSignedAction .revokeLocalPolicy gasPoolActor es0
        if (BridgeAdmissibleWith mockVerify pol testDeploymentId es0 st) then
          throw <| IO.userError "pol admitted a pool meta-action"
        else pure ()
    }
  , -- ## Zero-cap boundary
    { name := "GP.7.3 boundary: positive ETH drain is inadmissible at mEth = 0"
    , body := do
        let st := mkSignedAction (.transfer 0 gasPoolActor sequencerActor 1) gasPoolActor es0
        if (BridgeAdmissibleWith mockVerify polZeroEth testDeploymentId es0 st) then
          throw <| IO.userError "zero-cap policy admitted a positive ETH drain"
        else pure ()
    }
  , { name := "GP.7.3 boundary: BOLD claim still works at mEth = 0; ETH non-decreasing"
    , body := do
        let st := mkSignedAction (.transfer 1 gasPoolActor sequencerActor 2000) gasPoolActor es0
        if hb : BridgeAdmissibleWith mockVerify polZeroEth testDeploymentId es0 st then
          let h := hb.toAdmissibleWith
          let post := apply_admissible_with mockVerify polZeroEth testDeploymentId es0 st h
          assertEq (expected := (5000 : Amount))
            (actual := getBalance post.base 0 gasPoolActor) "ETH untouched under zero cap"
          let _zero : getBalance es0.base 0 gasPoolActor ≤
              getBalance post.base 0 gasPoolActor + legCap 0 mBold 0 :=
            pool_signed_step_drain_le mockVerify polZeroEth testDeploymentId es0 st 0 mBold 0 h
              rfl (by obtain ⟨_, hg⟩ := h.1; exact hg)
        else
          throw <| IO.userError "zero-cap policy rejected a BOLD claim"
    }
  , { name := "GP.7.3 discipline: non-sequencer pool transfer is NOT admitted"
    , body := do
        let st := mkSignedAction (.transfer 0 gasPoolActor someUser 100) gasPoolActor es0
        if (BridgeAdmissibleWith mockVerify pol testDeploymentId es0 st) then
          throw <| IO.userError "pol admitted a non-sequencer pool transfer"
        else pure ()
    }
  , { name := "GP.7.3 edge: zero-amount pool transfer is NOT admitted (fails pre)"
    , body := do
        let st := mkSignedAction (.transfer 0 gasPoolActor sequencerActor 0) gasPoolActor es0
        if (BridgeAdmissibleWith mockVerify pol testDeploymentId es0 st) then
          throw <| IO.userError "pol admitted a zero-amount pool transfer"
        else pure ()
    }
  , { name := "GP.7.3: at-cap (amount = mEth) ETH transfer admitted; drains mEth"
    , body := do
        let st := mkSignedAction (.transfer 0 gasPoolActor sequencerActor 1000) gasPoolActor es0
        if hb : BridgeAdmissibleWith mockVerify pol testDeploymentId es0 st then
          let h := hb.toAdmissibleWith
          let post := apply_admissible_with mockVerify pol testDeploymentId es0 st h
          assertEq (expected := (4000 : Amount))
            (actual := getBalance post.base 0 gasPoolActor) "post ETH balance at cap"
        else
          throw <| IO.userError "pol rejected an at-cap pool transfer"
    }
  , { name := "GP.7.3: pool transfer admitted under declared gasPoolPolicy + intersect"
    , body := do
        -- Genesis-wiring fidelity: BOTH the `gasPoolPolicy` LocalPolicy AND
        -- the intersected `gasPoolAuthorityPolicy` are in force.
        let esD : ExtendedState :=
          { es0 with localPolicies :=
              LocalPolicies.empty.declare gasPoolActor (gasPoolPolicy mEth mBold) }
        let st := mkSignedAction (.transfer 0 gasPoolActor sequencerActor 900) gasPoolActor esD
        if hb : BridgeAdmissibleWith mockVerify pol testDeploymentId esD st then
          let h := hb.toAdmissibleWith
          let post := apply_admissible_with mockVerify pol testDeploymentId esD st h
          assertEq (expected := (4100 : Amount))
            (actual := getBalance post.base 0 gasPoolActor) "post balance (genesis-wiring shape)"
        else
          throw <| IO.userError "genesis-wiring policy rejected a capped pool transfer"
    }
  , -- ## Term-level API stability
    { name := "GP.7.3: term-level API stability (per-step facts)"
    , body := do
        let _t1 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (mEth mBold : LegalKernel.Amount)
              (rLeg : LegalKernel.ResourceId)
              (h : LegalKernel.Authority.AdmissibleWith verify P d es st),
              st.signer = LegalKernel.Bridge.gasPoolActor →
                LegalKernel.Bridge.gasPoolActorAuthorized mEth mBold
                    LegalKernel.Bridge.gasPoolActor st.action →
                  LegalKernel.getBalance es.base rLeg LegalKernel.Bridge.gasPoolActor ≤
                    LegalKernel.getBalance
                        (LegalKernel.Authority.apply_admissible_with verify P d es st h).base
                        rLeg LegalKernel.Bridge.gasPoolActor +
                      LegalKernel.Bridge.legCap mEth mBold rLeg :=
          @pool_signed_step_drain_le
        let _t2 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (mEth mBold : LegalKernel.Amount)
              (h : LegalKernel.Authority.AdmissibleWith verify P d es st),
              st.signer = LegalKernel.Bridge.gasPoolActor →
                LegalKernel.Bridge.gasPoolActorAuthorized mEth mBold
                    LegalKernel.Bridge.gasPoolActor st.action →
                  LegalKernel.getBalance es.base 0 LegalKernel.Bridge.gasPoolActor ≤
                    LegalKernel.getBalance
                        (LegalKernel.Authority.apply_admissible_with verify P d es st h).base 0
                        LegalKernel.Bridge.gasPoolActor +
                      mEth :=
          @pool_signed_step_drain_le_eth
        let _t3 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (mEth mBold : LegalKernel.Amount)
              (h : LegalKernel.Authority.AdmissibleWith verify P d es st),
              st.signer = LegalKernel.Bridge.gasPoolActor →
                LegalKernel.Bridge.gasPoolActorAuthorized mEth mBold
                    LegalKernel.Bridge.gasPoolActor st.action →
                  LegalKernel.getBalance es.base 1 LegalKernel.Bridge.gasPoolActor ≤
                    LegalKernel.getBalance
                        (LegalKernel.Authority.apply_admissible_with verify P d es st h).base 1
                        LegalKernel.Bridge.gasPoolActor +
                      mBold :=
          @pool_signed_step_drain_le_bold
        let _t5 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (rLeg : LegalKernel.ResourceId)
              (h : LegalKernel.Authority.AdmissibleWith verify P d es st),
              LegalKernel.Bridge.Action.doesNotDebitPoolAt rLeg st.signer st.action →
                LegalKernel.getBalance es.base rLeg LegalKernel.Bridge.gasPoolActor ≤
                  LegalKernel.getBalance
                    (LegalKernel.Authority.apply_admissible_with verify P d es st h).base rLeg
                    LegalKernel.Bridge.gasPoolActor :=
          @pool_nondecreasing_of_does_not_debit
        let _t14 :
            ∀ (rTransfer rOther : LegalKernel.ResourceId) (s : LegalKernel.State)
              (amount : LegalKernel.Amount),
              rTransfer ≠ rOther →
                LegalKernel.getBalance
                    ((LegalKernel.Laws.transfer rTransfer LegalKernel.Bridge.gasPoolActor
                          LegalKernel.Bridge.sequencerActor amount).apply_impl
                      s)
                    rOther LegalKernel.Bridge.gasPoolActor =
                  LegalKernel.getBalance s rOther LegalKernel.Bridge.gasPoolActor :=
          @per_resource_pool_independence
        let _t15 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (amount : LegalKernel.Amount)
              (h : LegalKernel.Authority.AdmissibleWith verify P d es st),
              st.signer = LegalKernel.Bridge.gasPoolActor →
                st.action =
                    LegalKernel.Authority.Action.transfer 1 LegalKernel.Bridge.gasPoolActor
                      LegalKernel.Bridge.sequencerActor amount →
                  (LegalKernel.Laws.transfer 1 LegalKernel.Bridge.gasPoolActor
                          LegalKernel.Bridge.sequencerActor amount).pre
                      es.base →
                    LegalKernel.getBalance
                        (LegalKernel.Authority.apply_admissible_with verify P d es st h).base 0
                        LegalKernel.Bridge.gasPoolActor =
                      LegalKernel.getBalance es.base 0 LegalKernel.Bridge.gasPoolActor :=
          @pool_balance_eth_leg_independent_of_bold_actions
        let _t16 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (amount : LegalKernel.Amount)
              (h : LegalKernel.Authority.AdmissibleWith verify P d es st),
              st.signer = LegalKernel.Bridge.gasPoolActor →
                st.action =
                    LegalKernel.Authority.Action.transfer 0 LegalKernel.Bridge.gasPoolActor
                      LegalKernel.Bridge.sequencerActor amount →
                  (LegalKernel.Laws.transfer 0 LegalKernel.Bridge.gasPoolActor
                          LegalKernel.Bridge.sequencerActor amount).pre
                      es.base →
                    LegalKernel.getBalance
                        (LegalKernel.Authority.apply_admissible_with verify P d es st h).base 1
                        LegalKernel.Bridge.gasPoolActor =
                      LegalKernel.getBalance es.base 1 LegalKernel.Bridge.gasPoolActor :=
          @pool_balance_bold_leg_independent_of_eth_actions
        let _t20 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction)
              (h : LegalKernel.Authority.AdmissibleWith verify P d es st),
              (LegalKernel.Authority.apply_admissible_with verify P d es st h).base =
                LegalKernel.step_impl es.base
                  (LegalKernel.Authority.Action.toTransition st.action st.signer) :=
          @apply_admissible_with_base
        let _t21 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (mEth mBold : LegalKernel.Amount)
              (rLeg : LegalKernel.ResourceId) (idx : Nat)
              (h : LegalKernel.Bridge.BridgeAdmissibleWith verify P d es st)
              (pricing : LegalKernel.Authority.BudgetPricing)
              (es' : LegalKernel.Authority.ExtendedState),
              LegalKernel.Bridge.apply_bridge_admissible_with_budget verify P d es st idx h
                    pricing =
                  Option.some es' →
                st.signer = LegalKernel.Bridge.gasPoolActor →
                  LegalKernel.Bridge.gasPoolActorAuthorized mEth mBold
                      LegalKernel.Bridge.gasPoolActor st.action →
                    LegalKernel.getBalance es.base rLeg LegalKernel.Bridge.gasPoolActor ≤
                      LegalKernel.getBalance es'.base rLeg LegalKernel.Bridge.gasPoolActor +
                        LegalKernel.Bridge.legCap mEth mBold rLeg :=
          @pool_signed_step_drain_le_budget
        let _t22 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (rLeg : LegalKernel.ResourceId)
              (idx : Nat) (h : LegalKernel.Bridge.BridgeAdmissibleWith verify P d es st)
              (pricing : LegalKernel.Authority.BudgetPricing)
              (es' : LegalKernel.Authority.ExtendedState),
              LegalKernel.Bridge.apply_bridge_admissible_with_budget verify P d es st idx h
                    pricing =
                  Option.some es' →
                LegalKernel.Bridge.Action.doesNotDebitPoolAt rLeg st.signer st.action →
                  LegalKernel.getBalance es.base rLeg LegalKernel.Bridge.gasPoolActor ≤
                    LegalKernel.getBalance es'.base rLeg LegalKernel.Bridge.gasPoolActor :=
          @pool_nondecreasing_of_does_not_debit_budget
        let _t23 :
            ∀
              (verify :
                LegalKernel.Authority.PublicKey →
                  ByteArray → LegalKernel.Authority.Signature → Bool)
              (P : LegalKernel.Authority.AuthorityPolicy) (d : ByteArray)
              (es : LegalKernel.Authority.ExtendedState)
              (st : LegalKernel.Authority.SignedAction) (idx : Nat)
              (h : LegalKernel.Bridge.BridgeAdmissibleWith verify P d es st)
              (pricing : LegalKernel.Authority.BudgetPricing)
              (es' : LegalKernel.Authority.ExtendedState),
              LegalKernel.Bridge.apply_bridge_admissible_with_budget verify P d es st idx h
                    pricing =
                  Option.some es' →
                es'.base =
                  (LegalKernel.Authority.apply_admissible_with verify P d es st
                      (LegalKernel.Bridge.BridgeAdmissibleWith.toAdmissibleWith h)).base :=
          @apply_bridge_admissible_with_budget_base_eq_apply
        pure ()
    }
  ]

end PoolDrainBoundTests
end LegalKernel.Test.Bridge
