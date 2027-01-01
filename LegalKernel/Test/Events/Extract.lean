-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Events.Extract — Phase-5 WU 5.6 tests for the
`extractEvents` function.

We exercise the per-action event-emission contract by constructing
hand-built `(pre, post)` `ExtendedState` pairs and verifying the
expected event list.  The pre/post pairs are *constructed*, not
*applied via the kernel* — this isolates `extractEvents`'s logic
from the kernel's apply path.
-/

import LegalKernel.Test.Framework
import LegalKernel.Events.Extract

namespace LegalKernel.Test.Events
namespace ExtractTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Events

/-- The dummy signature used in test fixtures. -/
def dummySig : Signature := ⟨#[0x99]⟩

/-- A pre-state with actor 1 holding 100 of resource 1.  Used by
    most balance-change tests. -/
def preStateOneHundred : ExtendedState :=
  { base    := setBalance ({ balances := ∅ }) 1 1 100
  , nonces  := { next := ∅ }
  , registry := KeyRegistry.empty }

/-- Post-state for a successful "transfer 30 from 1 to 2" action. -/
def postTransfer : ExtendedState :=
  let s' := setBalance preStateOneHundred.base 1 1 70
  let s'' := setBalance s' 1 2 30
  { base := s'', nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 },
    registry := KeyRegistry.empty }

/-- `st`, charged one unit of which actor 9 gets it for posting. -/
def posted (st : SignedAction) : LedgerAction :=
  st.toLedger { charge := 2, poster := 9, pay := 1 }

/-- `st`, charged one unit that nobody gets. -/
def charged (st : SignedAction) : LedgerAction := st.toLedger { charge := 1 }

/-- A transfer of 30 from actor 1 to actor 2 emits two `balanceChanged`
    events, what the signer was charged, what the poster was paid, and the
    nonce. -/
def transferEmitsThreeEvents : TestCase := {
  name := "a transfer emits balances + budgetConsumed + posterPaid + nonce"
  body := do
    let st : SignedAction := ⟨.transfer 1 1 2 30, 1, 0, dummySig, {}⟩
    assertEq (expected := [Event.balanceChanged 1 1 100 70, .balanceChanged 1 2 0 30,
        .budgetConsumed 1 2, .posterPaid 9 1, .nonceAdvanced 1 0 1])
      (actual := extractEvents preStateOneHundred postTransfer (posted st)) "events"
}

/-- A sale names its units and their price, beside the two balances it
    moved. -/
def sellBudgetEmitsSold : TestCase := {
  name := "sellBudget emits balances + budgetSold + budgetConsumed + posterPaid + nonce"
  body := do
    let pre : ExtendedState := { ExtendedState.empty with
      base := setBalance { balances := ∅ } 0 Bridge.gasPoolActor (5 * weiPerBudgetUnit) }
    let action : Action := .sellBudget 3
    let post := { pre with
      base := step_impl pre.base (action.toTransition 5)
      nonces := { next := (∅ : Std.TreeMap _ _ _).insert 5 1 } }
    assertEq (expected :=
        [ Event.balanceChanged 0 Bridge.gasPoolActor (5 * weiPerBudgetUnit) (2 * weiPerBudgetUnit)
        , .balanceChanged 0 5 0 (3 * weiPerBudgetUnit)
        , .budgetSold 5 3 (3 * weiPerBudgetUnit)
        , .budgetConsumed 5 2, .posterPaid 9 1, .nonceAdvanced 5 0 1 ])
      (actual := extractEvents pre post (posted ⟨action, 5, 0, dummySig, {}⟩)) "events"
}

/-- `freezeResource` emits only the nonce event + a
    budgetConsumed event. -/
def freezeOneEvent : TestCase := {
  name := "freezeResource emits nonce + budgetConsumed events"
  body := do
    let post : ExtendedState :=
      { preStateOneHundred with
        nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 } }
    let st := charged ⟨.revokeLocalPolicy, 1, 0, dummySig, {}⟩
    let evs := extractEvents preStateOneHundred post st
    -- 2 = 1 budgetConsumed + 1 nonceAdvanced.
    assertEq (2 : Nat) evs.length "event count"
    let expected : List Event :=
      [.budgetConsumed 1 1, .nonceAdvanced 1 0 1]
    if evs == expected then pure ()
    else throw <| IO.userError s!"unexpected events: {repr evs}"
}

/-- What the L1 inbox runs is paid for there: no charge, nobody paid, no
    nonce used. -/
def queuedEmitsNoCharge : TestCase := {
  name := "a queued action emits no budgetConsumed, posterPaid or nonceAdvanced"
  body := do
    let st : LedgerAction := ⟨.revokeLocalPolicy, 1, .queued⟩
    assertEq (expected := ([] : List Event))
      (actual := extractEvents preStateOneHundred preStateOneHundred st) "events"
}

/-- Term-level API pin of `extractEvents_emits_budgetConsumed`. -/
def emitsBudgetConsumedAPI : TestCase := {
  name := "extractEvents_emits_budgetConsumed API stable"
  body := do
    let _proof : ∀ (pre post : ExtendedState) (st : LedgerAction),
        0 < st.terms.charge →
        Event.budgetConsumed st.signer st.terms.charge ∈ extractEvents pre post st :=
      extractEvents_emits_budgetConsumed
    let _paid : ∀ (pre post : ExtendedState) (st : LedgerAction), 0 < st.terms.pay →
        Event.posterPaid st.terms.poster st.terms.pay ∈ extractEvents pre post st :=
      extractEvents_emits_posterPaid
    let _sold : ∀ (pre post : ExtendedState) (units : Nat) (signer : ActorId) (origin : Origin),
        Event.budgetSold signer units (weiPerBudgetUnit * units) ∈
          extractEvents pre post ⟨.sellBudget units, signer, origin⟩ :=
      extractEvents_sellBudget_emits_sold
    pure ()
}

/-- `replaceKey` should emit identityRegistered + nonceAdvanced +
    a budgetConsumed event for the non-bridge signer. -/
def replaceKeyTwoEvents : TestCase := {
  name := "replaceKey emits registration + nonce + budgetConsumed events"
  body := do
    let pk : PublicKey := ⟨#[0x42]⟩
    let post : ExtendedState :=
      { preStateOneHundred with
        nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 }
        registry := KeyRegistry.empty.register 5 pk }
    let st := charged ⟨.replaceKey 5 pk, 1, 0, dummySig, {}⟩
    let evs := extractEvents preStateOneHundred post st
    -- 3 = identityRegistered + budgetConsumed + nonceAdvanced.
    assertEq (3 : Nat) evs.length "event count"
}

/-- `withdraw` of 50 by actor 1 emits withdrawalRequested + balanceChanged + nonceAdvanced +
    a budgetConsumed event for the signer. -/
def withdrawFourEvents : TestCase := {
  name := "withdraw emits request + balance + nonce + budgetConsumed events"
  body := do
    let post : ExtendedState :=
      { base := setBalance preStateOneHundred.base 1 1 50
      , nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 }
      , registry := KeyRegistry.empty }
    let st := charged ⟨.withdraw 1 1 50 Bridge.EthAddress.zero 0, 1, 0, dummySig, {}⟩
    let evs := extractEvents preStateOneHundred post st
    -- 4 = withdrawalRequested + balanceChanged + budgetConsumed + nonceAdvanced.
    assertEq (4 : Nat) evs.length "event count"
}

/-- Self-transfer (sender = receiver, amount > 0) emits no balance
    events (zero delta) but still emits the nonce event +
    the budgetConsumed event for the non-bridge
    signer. -/
def selfTransferOneEvent : TestCase := {
  name := "self-transfer emits only nonce + budgetConsumed events"
  body := do
    -- Self-transfer leaves the balance unchanged; only the nonce advances.
    let post : ExtendedState :=
      { preStateOneHundred with
        nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 } }
    let st := charged ⟨.transfer 1 1 1 30, 1, 0, dummySig, {}⟩
    let evs := extractEvents preStateOneHundred post st
    -- Self-transfer at the same actor: oldV = newV, so no balanceChanged.
    -- 2 = budgetConsumed + nonceAdvanced.
    assertEq (2 : Nat) evs.length "event count"
}

/-- Determinism: equal inputs produce equal event lists. -/
def determinism : TestCase := {
  name := "extractEvents is deterministic"
  body := do
    let st : SignedAction := ⟨.transfer 1 1 2 30, 1, 0, dummySig, {}⟩
    let evs1 := extractEvents preStateOneHundred postTransfer st
    let evs2 := extractEvents preStateOneHundred postTransfer st
    if evs1 == evs2 then pure ()
    else throw <| IO.userError "non-deterministic extractEvents"
}

/-- Term-level API: `extractEvents_nonempty`. -/
def nonemptyAPI : TestCase := {
  name := "extractEvents_nonempty API stability"
  body := do
    let _proof : ∀ (pre post : ExtendedState) (st : SignedAction),
                   extractEvents pre post st ≠ [] :=
      extractEvents_nonempty
    pure ()
}

/-! ## Workstream C.5 — bridge event extraction tests -/

/-- A deposit emits `depositCredited` (Workstream C.5). -/
def depositEmitsCredited : TestCase := {
  name := "deposit emits depositCredited event"
  body := do
    let pre : ExtendedState := preStateOneHundred
    let post : ExtendedState :=
      { base := setBalance preStateOneHundred.base 1 5 200
      , nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 }
      , registry := KeyRegistry.empty }
    let st : SignedAction := ⟨.deposit 1 5 200 99, 1, 0, dummySig, {}⟩
    let evs := extractEvents pre post st
    -- Should contain a depositCredited event.
    let depEvs := evs.filter (· matches Event.depositCredited _ _ _ _)
    assertEq (1 : Nat) depEvs.length "depositCredited count"
}

/-- A withdrawal emits `withdrawalRequested` (Workstream C.5). -/
def withdrawEmitsRequested : TestCase := {
  name := "withdraw emits withdrawalRequested event"
  body := do
    let pre : ExtendedState := preStateOneHundred
    let post : ExtendedState :=
      { base := setBalance preStateOneHundred.base 1 1 70
      , nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 }
      , registry := KeyRegistry.empty }
    let st : SignedAction :=
      ⟨.withdraw 1 1 30 LegalKernel.Bridge.EthAddress.zero 2, 1, 0, dummySig, {}⟩
    let evs := extractEvents pre post st
    let wdEvs := evs.filter (· matches Event.withdrawalRequested _ _ _ _ _)
    assertEq (1 : Nat) wdEvs.length "withdrawalRequested count"
}

/-- A zero-amount deposit still emits the depositCredited event. -/
def depositZeroAmountEmitsCredited : TestCase := {
  name := "deposit with zero amount still emits depositCredited"
  body := do
    let pre : ExtendedState := preStateOneHundred
    let post : ExtendedState :=
      { pre with nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 } }
    let st : SignedAction := ⟨.deposit 1 5 0 99, 1, 0, dummySig, {}⟩
    let evs := extractEvents pre post st
    let depEvs := evs.filter (· matches Event.depositCredited _ _ _ _)
    assertEq (1 : Nat) depEvs.length "depositCredited still emitted"
}

/-- Term-level API: `extractEvents_deposit_emits_credited`. -/
def depositEmitsCreditedAPI : TestCase := {
  name := "extractEvents_deposit_emits_credited: term-level API"
  body := do
    let _proof : ∀ (pre post : ExtendedState) (r : ResourceId)
                   (recipient : ActorId) (amount : Amount)
                   (d : LegalKernel.Bridge.DepositId)
                   (signer : ActorId) (origin : Origin),
                   Event.depositCredited r recipient amount d ∈
                   extractEvents pre post
                     ⟨.deposit r recipient amount d, signer, origin⟩ :=
      extractEvents_deposit_emits_credited
    pure ()
}

/-- Term-level API: `extractEvents_withdraw_emits_requested`. -/
def withdrawEmitsRequestedAPI : TestCase := {
  name := "extractEvents_withdraw_emits_requested: term-level API"
  body := do
    let _proof : ∀ (pre post : ExtendedState) (r : ResourceId)
                   (sender : ActorId) (amount : Amount)
                   (rcp : LegalKernel.Bridge.EthAddress) (maxFee : Amount)
                   (signer : ActorId) (origin : Origin),
                   Event.withdrawalRequested r sender amount rcp pre.bridge.nextWdId ∈
                   extractEvents pre post
                     ⟨.withdraw r sender amount rcp maxFee, signer, origin⟩ :=
      extractEvents_withdraw_emits_requested
    pure ()
}

/-! ## Workstream LP / LP.10 — local-policy event extraction tests -/

/-- A `declareLocalPolicy` action emits a `localPolicyDeclared` event. -/
def declareEmitsLocalPolicyDeclared : TestCase := {
  name := "declareLocalPolicy emits localPolicyDeclared event"
  body := do
    let pre : ExtendedState := preStateOneHundred
    let post : ExtendedState :=
      { pre with nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 } }
    let p : LocalPolicy := { clauses := [.denyTags [0]] }
    let st := charged ⟨.declareLocalPolicy p, 1, 0, dummySig, {}⟩
    let evs := extractEvents pre post st
    let lpEvs := evs.filter (· matches Event.localPolicyDeclared _ _)
    assertEq (1 : Nat) lpEvs.length "localPolicyDeclared count"
}

/-- A `revokeLocalPolicy` action emits a `localPolicyRevoked` event. -/
def revokeEmitsLocalPolicyRevoked : TestCase := {
  name := "revokeLocalPolicy emits localPolicyRevoked event"
  body := do
    let pre : ExtendedState := preStateOneHundred
    let post : ExtendedState :=
      { pre with nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 } }
    let st := charged ⟨.revokeLocalPolicy, 1, 0, dummySig, {}⟩
    let evs := extractEvents pre post st
    let lpEvs := evs.filter (· matches Event.localPolicyRevoked _)
    assertEq (1 : Nat) lpEvs.length "localPolicyRevoked count"
}

/-- A `declareLocalPolicy` emits exactly the LP semantic event +
    budgetConsumed + nonce-advance.  No balance events. -/
def declareTwoEvents : TestCase := {
  name := "declareLocalPolicy emits LP event + budgetConsumed + nonce event"
  body := do
    let pre : ExtendedState := preStateOneHundred
    let post : ExtendedState :=
      { pre with nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 } }
    let p : LocalPolicy := { clauses := [] }
    let st := charged ⟨.declareLocalPolicy p, 1, 0, dummySig, {}⟩
    let evs := extractEvents pre post st
    -- 3 = LP + budgetConsumed + nonce.
    assertEq (3 : Nat) evs.length "event count: LP + budgetConsumed + nonce"
}

/-- A `revokeLocalPolicy` emits exactly the LP semantic event +
    budgetConsumed + nonce-advance. -/
def revokeTwoEvents : TestCase := {
  name := "revokeLocalPolicy emits LP event + budgetConsumed + nonce event"
  body := do
    let pre : ExtendedState := preStateOneHundred
    let post : ExtendedState :=
      { pre with nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 } }
    let st := charged ⟨.revokeLocalPolicy, 1, 0, dummySig, {}⟩
    let evs := extractEvents pre post st
    -- 3 = LP + budgetConsumed + nonce.
    assertEq (3 : Nat) evs.length "event count: LP + budgetConsumed + nonce"
}

/-- The signer is the actor recorded in the LP event (per LP.10:
    "LP actions are by construction signer-mutating only"). -/
def lpEventCarriesSigner : TestCase := {
  name := "LP events carry the signer as actor"
  body := do
    let pre : ExtendedState := preStateOneHundred
    let post : ExtendedState :=
      { pre with nonces := { next := (∅ : Std.TreeMap _ _ _).insert 7 1 } }
    let p : LocalPolicy := { clauses := [.denyTags [0]] }
    let st := charged ⟨.declareLocalPolicy p, 7, 0, dummySig, {}⟩
    let evs := extractEvents pre post st
    -- The localPolicyDeclared event should carry actor=7 (the signer).
    if evs.any (fun e => match e with
                          | .localPolicyDeclared 7 _ => true
                          | _ => false) then pure ()
    else throw <| IO.userError "localPolicyDeclared did not carry signer"
}

/-- LP-event emission is deterministic: equal inputs produce equal events. -/
def lpEventDeterministic : TestCase := {
  name := "LP-event emission is deterministic"
  body := do
    let pre : ExtendedState := preStateOneHundred
    let post : ExtendedState :=
      { pre with nonces := { next := (∅ : Std.TreeMap _ _ _).insert 1 1 } }
    let p : LocalPolicy := { clauses := [.denyTags [0]] }
    let st := charged ⟨.declareLocalPolicy p, 1, 0, dummySig, {}⟩
    let evs1 := extractEvents pre post st
    let evs2 := extractEvents pre post st
    if evs1 == evs2 then pure ()
    else throw <| IO.userError "non-deterministic LP event extraction"
}

/-- Term-level API: `extractEvents_declareLocalPolicy_emits_localPolicyDeclared`. -/
def declareEmitsAPI : TestCase := {
  name := "extractEvents_declareLocalPolicy_emits_localPolicyDeclared: term-level API"
  body := do
    let _proof : ∀ (pre post : ExtendedState) (p : LocalPolicy)
                   (signer : ActorId) (origin : Origin),
                   Event.localPolicyDeclared signer p ∈
                   extractEvents pre post
                     ⟨.declareLocalPolicy p, signer, origin⟩ :=
      extractEvents_declareLocalPolicy_emits_localPolicyDeclared
    pure ()
}

/-- Term-level API: `extractEvents_revokeLocalPolicy_emits_localPolicyRevoked`. -/
def revokeEmitsAPI : TestCase := {
  name := "extractEvents_revokeLocalPolicy_emits_localPolicyRevoked: term-level API"
  body := do
    let _proof : ∀ (pre post : ExtendedState)
                   (signer : ActorId) (origin : Origin),
                   Event.localPolicyRevoked signer ∈
                   extractEvents pre post
                     ⟨.revokeLocalPolicy, signer, origin⟩ :=
      extractEvents_revokeLocalPolicy_emits_localPolicyRevoked
    pure ()
}

/-- All tests. -/
def tests : List TestCase :=
  [transferEmitsThreeEvents, sellBudgetEmitsSold, freezeOneEvent, replaceKeyTwoEvents,
   withdrawFourEvents,
   selfTransferOneEvent,
   determinism, nonemptyAPI,
   depositEmitsCredited, withdrawEmitsRequested,
   depositZeroAmountEmitsCredited,
   depositEmitsCreditedAPI, withdrawEmitsRequestedAPI,
   -- LP.10:
   declareEmitsLocalPolicyDeclared, revokeEmitsLocalPolicyRevoked,
   declareTwoEvents, revokeTwoEvents,
   lpEventCarriesSigner, lpEventDeterministic,
   declareEmitsAPI, revokeEmitsAPI,
   -- GP.6.4:
   queuedEmitsNoCharge,
   emitsBudgetConsumedAPI]

end ExtractTests
end LegalKernel.Test.Events
