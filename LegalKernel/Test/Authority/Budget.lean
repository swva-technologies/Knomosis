-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Authority.Budget: action budgets through the runtime's
admission entry.

A budget is prepaid ETH, one unit to the gwei.  The cases drive
`apply_bridge_admissible_with_budget` with the mock verifier: what an
action costs, what a deposit and a top-up buy, who may buy for whom, and
which attempts are refused.
-/

import LegalKernel
import LegalKernel.Test.Framework
import LegalKernel.Test.MockCrypto

namespace LegalKernel.Test.Authority
namespace BudgetTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Test
open LegalKernel.Test.MockCrypto

/-- A deployment id, so signatures cover a non-empty one. -/
def depl : ByteArray := ByteArray.mk #[0xCA, 0xFE, 0xBA, 0xBE]

/-- Actors 10 and 20 hold a million gwei each; both and the
    gas pool are registered; actor 10 has a budget of 5. -/
def start : ExtendedState :=
  { ExtendedState.empty with
    base := [10, 20, gasPoolActor].foldl
      (fun s a => setBalance s 0 a (1000000 * weiPerBudgetUnit)) genesisState
    registry := [gasPoolActor, 10, 20].foldl
      (fun r a => r.register a (mockPubKey a.toNat)) KeyRegistry.empty
    budgets := BudgetState.empty.credit 10 5 }

/-- Actor 8 posts the actions, for one unit of the two each costs. -/
def rates : Terms := { charge := 2, poster := 8, pay := 1 }

/-- `action`, signed by `signer` with the nonce `es` expects. -/
def signed (es : ExtendedState) (signer : ActorId) (action : Action) : SignedAction :=
  let nonce := expectsNonce es signer
  { action, signer, nonce,
    sig := mockSign (mockPubKey signer.toNat) (signingInput action signer nonce {} depl), limits := {} }

/-- One entry through the runtime's gates; `none` when a gate or the
    budget refuses it, an error when it is not even admissible. -/
def runEntry (es : ExtendedState) (st : LedgerAction) : IO (Option ExtendedState) :=
  if h : BridgeAdmissibleWith mockVerify AuthorityPolicy.unrestricted depl es st then
    pure (apply_bridge_admissible_with_budget mockVerify _ depl es st 0 h)
  else throw (IO.userError s!"{repr st.action} is not admissible")

/-- `action`, signed by `signer`. -/
def run (es : ExtendedState) (signer : ActorId) (action : Action) : IO (Option ExtendedState) :=
  runEntry es ((signed es signer action).toLedger rates)

/-- `action`, a deposit in L1's record. -/
def deposited (es : ExtendedState) (action : Action) : IO ExtendedState := do
  match ← runEntry es ⟨action, bridgeActor, .deposited⟩ with
  | some es' => pure es'
  | none => throw (IO.userError s!"{repr action} was refused")

/-- `run`, expecting acceptance. -/
def accept (es : ExtendedState) (signer : ActorId) (action : Action) : IO ExtendedState := do
  match ← run es signer action with
  | some es' => pure es'
  | none => throw (IO.userError s!"{repr action} was refused")

/-- `run`, expecting refusal by a gate or the budget. -/
def refuse (why : String) (es : ExtendedState) (signer : ActorId) (action : Action) : IO Unit := do
  assertThat (← run es signer action).isNone why

/-- A one-wei transfer, which buys nothing. -/
def move (sender : ActorId) : Action := .transfer 0 sender 20 1

/-- `es` with actor 20 letting `delegates` top it up. -/
def consenting (es : ExtendedState) (delegates : List ActorId) : ExtendedState :=
  { es with localPolicies :=
      es.localPolicies.declare 20 { clauses := [.allowTopUpFrom delegates] } }

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "an action costs its signer the charge, pays its poster and nobody else"
    , body := do
        let es ← accept start 10 (move 10)
        assertEq (expected := 3) (actual := es.budgets.balance 10) "5 - 2"
        assertEq (expected := 0) (actual := es.budgets.balance 20) "recipient"
        assertEq (expected := 1) (actual := es.budgets.balance 8) "poster"
        assertEq (expected := start.bridge.nextWdId) (actual := es.bridge.nextWdId) "bridge" }
  , { name := "a signer who cannot pay is refused, at the exact boundary"
    , body := do
        let es ← accept (← accept start 10 (move 10)) 10 (.transfer 0 10 20 2)
        refuse "one unit left, two needed" es 10 (move 10)
        refuse "no budget at all" start 20 (.transfer 0 20 10 1)
        let exact := { start with budgets := BudgetState.empty.credit 20 2 }
        let es ← accept exact 20 (.transfer 0 20 10 1)
        assertEq (expected := 0) (actual := es.budgets.balance 20) "spent to zero" }
  , { name := "a poster is paid for its own actions too"
    , body := do
        let budgets := nextBudgets rates .revokeLocalPolicy 8 (BudgetState.empty.credit 8 2)
        assertEq (expected := some 1) (actual := budgets.map (·.balance 8)) "2 - 2 + 1"
        assertThat (nextBudgets rates .revokeLocalPolicy 8 (BudgetState.empty.credit 8 1)).isNone
          "its pay cannot cover its own charge" }
  , { name := "a deposit is not charged"
    , body := do
        let es ← deposited start (.deposit 0 20 7 1)
        for a in [bridgeActor, 10, 20] do
          assertEq (start.budgets.balance a) (es.budgets.balance a) s!"budget of {a}" }
  , { name := "a fee deposit buys one unit per gwei the pool keeps"
    , body := do
        -- 9 gwei and a remainder reach the pool; 3 gwei seed the reserve.
        let es ← deposited start
          (.depositWithFee 20 7 (12 * weiPerBudgetUnit + 5) 1 (3 * weiPerBudgetUnit))
        assertEq (expected := 9) (actual := es.budgets.balance 20) "whole gwei only"
        assertEq (expected := 5) (actual := es.budgets.balance 10) "another actor"
        assertEq (expected := getBalance start.base 0 gasPoolActor + 9 * weiPerBudgetUnit + 5)
          (actual := getBalance es.base 0 gasPoolActor) "pool"
        assertEq (expected := 3 * weiPerBudgetUnit)
          (actual := getBalance es.base 0 ammReserveActor) "reserve" }
  , { name := "a deposit without a fee buys nothing"
    , body := do
        let es ← deposited start (.depositWithFee 20 7 0 1 0)
        assertEq (expected := 0) (actual := es.budgets.balance 20) "no fee, no budget" }
  , { name := "a top-up pays the pool the exact price and is charged after its credit"
    , body := do
        let es ← accept start 20 (.topUpActionBudget 20 40)
        assertEq (expected := 38) (actual := es.budgets.balance 20) "0 + 40 - 2"
        assertEq (expected := getBalance start.base 0 20 - 40 * weiPerBudgetUnit)
          (actual := getBalance es.base 0 20) "signer pays"
        assertEq (expected := getBalance start.base 0 gasPoolActor + 40 * weiPerBudgetUnit)
          (actual := getBalance es.base 0 gasPoolActor) "pool is paid"
        refuse "a top-up below its own cost, from nothing" start 20 (.topUpActionBudget 20 1) }
  , { name := "selling budget takes the units and pays the exact price from the pool"
    , body := do
        let es ← accept start 10 (.sellBudget 3)
        assertEq (expected := 0) (actual := es.budgets.balance 10) "5 - 2 - 3"
        assertEq (expected := getBalance start.base 0 10 + 3 * weiPerBudgetUnit)
          (actual := getBalance es.base 0 10) "the seller is paid"
        assertEq (expected := getBalance start.base 0 gasPoolActor - 3 * weiPerBudgetUnit)
          (actual := getBalance es.base 0 gasPoolActor) "by the pool"
        refuse "the units and the charge, one short" start 10 (.sellBudget 4)
        refuse "nothing to sell" start 20 (.sellBudget 1) }
  , { name := "a top-up for another actor needs that actor's consent"
    , body := do
        refuse "no clause" start 10 (.topUpActionBudget 20 9)
        refuse "another delegate" (consenting start [30]) 10 (.topUpActionBudget 20 9)
        refuse "an empty clause" (consenting start []) 10 (.topUpActionBudget 20 9)
        let es ← accept (consenting start [30, 10]) 10 (.topUpActionBudget 20 9)
        assertEq (expected := 9) (actual := es.budgets.balance 20) "recipient"
        assertEq (expected := 3) (actual := es.budgets.balance 10) "the signer pays the charge"
        -- The clause that counts is the recipient's, not the signer's.
        let own := { start with localPolicies :=
          start.localPolicies.declare 10 { clauses := [.allowTopUpFrom [10]] } }
        refuse "the signer's own clause" own 10 (.topUpActionBudget 20 9) }
  , { name := "the gas pool cannot buy budget from itself"
    , body := do
        let rich := { start with budgets := start.budgets.credit gasPoolActor 100 }
        refuse "for itself" rich gasPoolActor (.topUpActionBudget gasPoolActor 9)
        refuse "for a consenting actor" (consenting rich [gasPoolActor]) gasPoolActor
          (.topUpActionBudget 20 9) }
  , { name := "a top-up of nothing, or beyond the signer's ETH, is inadmissible"
    , body := do
        for units in [0, 1000001] do
          let st := signed start 10 (.topUpActionBudget 10 units)
          assertThat (!decide (BridgeAdmissibleWith mockVerify AuthorityPolicy.unrestricted
            depl start st)) s!"{units} units" }
  , { name := "a credit that would pass the budget's 8-byte head is refused"
    , body := do
        let near := { start with budgets := start.budgets.credit 20 (256 ^ 8 - 10) }
        refuse "one past" near 20 (.topUpActionBudget 20 10)
        discard <| accept near 20 (.topUpActionBudget 20 9) }
  , { name := "the total budget and the pool's cover move together"
    , body := do
        let covered (es : ExtendedState) : Bool :=
          decide (weiPerBudgetUnit * es.budgets.total ≤ getBalance es.base 0 gasPoolActor)
        let es ← deposited start
          (.depositWithFee 20 7 (12 * weiPerBudgetUnit + 5) 1 (3 * weiPerBudgetUnit))
        let es ← accept es 20 (.topUpActionBudget 20 40)
        let es ← accept es 20 (.transfer 0 20 10 1)
        assertEq (expected := 5 + 9 + 38 - 2 + 2) (actual := es.budgets.total) "total"
        assertThat (covered start && covered es) "the pool covers every unspent unit" }
  , { name := "budget theorems: term-level API"
    , body := do
        let _moves : ∀ {terms : Terms} {action : Action} {signer : ActorId} {b b' : BudgetState},
            nextBudgets terms action signer b = some b' → ∀ a,
            b'.balance a + budgetChargeTo (terms.charge + budgetSold action) signer a =
              b.balance a + budgetCreditTo action a + terms.payTo a :=
          @budget_changes_only_by_grant_or_charge
        let _never : ∀ (terms : Terms) (units : Nat) (signer : ActorId) (b : BudgetState),
            terms.charge ≤ units → (nextBudgets terms (.topUpActionBudget signer units) signer b).isSome :=
          @topUp_never_stranded
        let _consent : ∀ (es : ExtendedState) (recipient signer : ActorId),
            delegatedTopUpConsentBool es recipient signer = true ↔
              ∃ delegates, LocalPolicyClause.allowTopUpFrom delegates ∈
                (es.localPolicies.lookup recipient).clauses ∧ signer ∈ delegates :=
          @delegatedTopUpConsentBool_iff
        pure () } ]

end BudgetTests
end LegalKernel.Test.Authority
