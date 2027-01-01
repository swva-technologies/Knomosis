-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Checks.Agents
import LegalKernel.Checks.Deals
import LegalKernel.Checks.Rooms
import LegalKernel.Checks.Swaps
import LegalKernel.Runtime.Step

/-!
# LegalKernel.Checks.Action — everything the ledger asks of a signed action

Remediation plan LI.7.  An action has conditions besides those of its law:
the money has to be there, its number has to be the next, its cost has to fit
the budget and what the signer agreed to.  `actionAnswers` is all of them in
the order a person would want to hear them, and `runs_iff_answers` proves that
the list is complete: the ledger runs the action exactly when every answer on
it is yes and the signature is good.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Checks

open LegalKernel.Authority
open LegalKernel.Bridge (BridgeAdmissibleWith apply_bridge_admissible_with_budget_eq_some_iff)
open LegalKernel.Governance (Turn treasuryOf)
open LegalKernel.Runtime (RuntimeConfig runtimeStep)

/-- A check that is no law's own, with the values it compares. -/
inductive ActionCheck
  /-- The deployment takes such an action from the signer. -/
  | takesIt (yes : Bool)
  /-- The signer has a key to sign with. -/
  | hasKey (yes : Bool)
  /-- The action has the signer's next number. -/
  | nextAction (named next : Nonce)
  /-- The signer's own policy lets it through. -/
  | ownPolicy (yes : Bool)
  /-- The account that pays has enough. -/
  | enoughMoney (resource : ResourceId) (payer : ActorId) (has pays : Amount)
  /-- Something is paid. -/
  | paysSomething (pays : Amount)
  /-- What an account gets can be added to what it has. -/
  | roomForMoney (payee : ActorId) (has gets : Amount)
  /-- The law of a kind that no user signs takes it. -/
  | lawTakesIt (yes : Bool)
  /-- The action touches no room's money. -/
  | notARoomsMoney (yes : Bool)
  /-- A deal that a room opens is paid by the room. -/
  | roomPays (payer room : ActorId)
  /-- Every number can be written down. -/
  | fieldsFit (yes : Bool)
  /-- A new key has a key's length. -/
  | keyLength (bytes : Nat)
  /-- The bridge can number one more withdrawal. -/
  | roomForWithdrawal (next : Nat)
  /-- What is added to a budget can be written down. -/
  | roomForBudget (yes : Bool)
  /-- The budget's owner agreed that the signer buys for it. -/
  | mayTopUp (yes : Bool)
  /-- The budget is enough. -/
  | enoughBudget (has needs : Nat)
  /-- It costs no more than the signer agreed to. -/
  | costAgreed (cost most : Nat)
  /-- It runs no later than the signer agreed to. -/
  | inTimeAgreed (now last : Turn)
  /-- Who asked for a relayer gets one. -/
  | relayedIfAsked (yes : Bool)
  /-- The draw is the one that L1 made. -/
  | trueDraw (yes : Bool)
  deriving Repr, DecidableEq

/-- Whether the values pass. -/
def ActionCheck.holds : ActionCheck → Bool
  | .takesIt yes | .hasKey yes | .ownPolicy yes | .lawTakesIt yes | .notARoomsMoney yes
  | .fieldsFit yes | .roomForBudget yes | .mayTopUp yes | .relayedIfAsked yes | .trueDraw yes => yes
  | .nextAction named next => named = next
  | .enoughMoney _ _ has pays => pays ≤ has
  | .paysSomething pays => 0 < pays
  | .roomForMoney _ has gets => has + gets < Laws.maxAmount
  | .roomPays payer room => payer = room
  | .keyLength bytes => bytes = compressedKeySize ∨ bytes = 0
  | .roomForWithdrawal next => next + 1 < 256 ^ 8
  | .enoughBudget has needs => needs ≤ has
  | .costAgreed cost most => cost ≤ most
  | .inTimeAgreed now last => now ≤ last

/-- **The sentences.**  A sentence says when `holds` is true of the values. -/
def ActionCheck.said : ActionCheck → Said
  | .takesIt _ =>
    ⟨"takesIt", "This must be a kind of action that the ledger takes from accounts like yours. You can only spend your own money and change your own key.", []⟩
  | .hasKey _ => ⟨"hasKey", "Your account must have a signing key.", []⟩
  | .nextAction n x =>
    ⟨"nextAction", "The action's number must be your account's next one, so that no action runs twice.",
      [("the action's number", n), ("your next number", x)]⟩
  | .ownPolicy _ => ⟨"ownPolicy", "No rule that you set for your own account may forbid the action.", []⟩
  | .enoughMoney r p h n =>
    ⟨"enoughMoney", "The account that pays must have at least what the action pays out.",
      [("the kind of money", r.toNat), ("the account that pays", p.toNat), ("what it has", h), ("what it pays", n)]⟩
  | .paysSomething n => ⟨"paysSomething", "The amount must be more than 0.", [("the amount", n)]⟩
  | .roomForMoney p h g =>
    ⟨"roomForMoney", "What an account gets and what it has, added up, must be below 2 to the power of 256 of the smallest unit.",
      [("the account that gets it", p.toNat), ("what it has", h), ("what it gets", g)]⟩
  | .lawTakesIt _ => ⟨"lawTakesIt", "The ledger's rule for this kind of action must allow it.", []⟩
  | .notARoomsMoney _ =>
    ⟨"notARoomsMoney", "The action must not take a room's money. Only a vote of the room can pay it out.", []⟩
  | .roomPays p r =>
    ⟨"roomPays", "The payer in the deal's terms must be the room's own account.",
      [("the payer", p.toNat), ("the room's account", r.toNat)]⟩
  | .fieldsFit _ => ⟨"fieldsFit", "Every number and text in the action must be small enough for the ledger to write down.", []⟩
  | .keyLength n =>
    ⟨"keyLength", "The new key must have 33 bytes, or none at all to switch signing off.", [("bytes of the new key", n)]⟩
  | .roomForWithdrawal n =>
    ⟨"roomForWithdrawal", "The withdrawal's number must be below 18446744073709551615 (one less than 2 to the power of 64).",
      [("the withdrawal's number", n)]⟩
  | .roomForBudget _ =>
    ⟨"roomForBudget", "Every action budget that grows must stay below 2 to the power of 64 units.", []⟩
  | .mayTopUp _ =>
    ⟨"mayTopUp", "If you buy action budget for another account, that account must have allowed you to. The gas pool's own account cannot buy any.", []⟩
  | .enoughBudget h n =>
    ⟨"enoughBudget", "Your action budget must cover the action's cost plus any budget that the action sells.",
      [("your budget", h), ("the cost plus what it sells", n)]⟩
  | .costAgreed c m =>
    ⟨"costAgreed", "The action must cost no more than the most you agreed to.",
      [("what it costs", c), ("the most you agreed to", m)]⟩
  | .inTimeAgreed n l =>
    ⟨"inTimeAgreed", "The action must run no later than the last turn you agreed to. That turn itself is in time.",
      [("the turn now", n.toNat), ("the last turn you agreed to", l.toNat)]⟩
  | .relayedIfAsked _ => ⟨"relayedIfAsked", "If you asked for a relayer, a relayer must send the action.", []⟩
  | .trueDraw _ => ⟨"trueDraw", "The action must name the number that Ethereum drew for the period.", []⟩

/-- The nearest values that would pass, where the signer or time can bring
    them about. -/
def ActionCheck.near : ActionCheck → Option ActionCheck
  | .nextAction _ next => some (.nextAction next next)
  | .enoughMoney r payer _ pays => some (.enoughMoney r payer pays pays)
  | .paysSomething _ => some (.paysSomething 1)
  | .roomPays _ room => some (.roomPays room room)
  | .enoughBudget _ needs => some (.enoughBudget needs needs)
  | .costAgreed cost _ => some (.costAgreed cost cost)
  | .inTimeAgreed now _ => some (.inTimeAgreed now now)
  | _ => none

/-- What a person is told of the check. -/
def ActionCheck.answer (c : ActionCheck) : Answer := .of holds said near c

/-! ## The lists -/

/-- What a payment of `amount` asks (`Laws.transfer`). -/
def payChecks (s : State) (r : ResourceId) (payer payee : ActorId) (amount : Amount) : List ActionCheck :=
  [.enoughMoney r payer (getBalance s r payer) amount, .paysSomething amount,
   .roomForMoney payee (getBalance (setBalance s r payer (getBalance s r payer - amount)) r payee) amount]

/-- What the credits of a deal ask, one after another. -/
def creditChecks (r : ResourceId) : Laws.Credits → State → List ActionCheck
  | [], _ => []
  | (a, x) :: cs, s =>
    .roomForMoney a (getBalance s r a) x :: creditChecks r cs (setBalance s r a (getBalance s r a + x))

/-- What a payment that a law may make asks. -/
def someChecks (s : State) : Option (ResourceId × ActorId × ActorId × Amount) → List ActionCheck
  | some (r, payer, payee, amount) => payChecks s r payer payee amount
  | none => []

/-- What the law of the balances asks (`Action.toTransition`). -/
def moneyChecks (s : State) (signer : ActorId) : Action → List ActionCheck
  | .transfer r payer payee amount => payChecks s r payer payee amount
  | .withdraw r payer amount _ _ =>
    [.paysSomething amount, .enoughMoney r payer (getBalance s r payer) amount]
  | .topUpActionBudget _ units => payChecks s 0 signer Bridge.gasPoolActor (weiPerBudgetUnit * units)
  | .sellBudget units => payChecks s 0 Bridge.gasPoolActor signer (weiPerBudgetUnit * units)
  | .room a => someChecks s a.payment?
  | .agent a => someChecks s a.payment?
  | .swap a => match a.payment signer with
    | (r, payer, payee, amount) => payChecks s r payer payee amount
  | .deal a => match a.payment? signer with
    | some (r, payer, credits) =>
      .enoughMoney r payer (getBalance s r payer) credits.total ::
        creditChecks r credits (Laws.debited r payer credits.total s)
    | none => []
  | .replaceKey .. | .declareLocalPolicy .. | .revokeLocalPolicy => []
  | a@(.deposit ..) | a@(.depositWithFee ..) => [.lawTakesIt (decide ((a.toTransition signer).pre s))]

/-- What the gates in front of the budgets ask (`widthGate`, `topUpGate`). -/
def gateChecks (es : ExtendedState) (st : LedgerAction) : List ActionCheck :=
  .fieldsFit (decide (Encoding.Action.fieldsBounded st.action)) ::
    (match st.action with
      | .replaceKey _ pk => [.keyLength pk.size]
      | .withdraw .. => [.roomForWithdrawal es.bridge.nextWdId]
      | .deposit .. | .depositWithFee .. => [.lawTakesIt (decide (es.bridge.nextDeposit + 1 < 2 ^ 64))]
      | .topUpActionBudget .. => [.mayTopUp (topUpGate st.action st.signer es)]
      | _ => []) ++
    [.roomForBudget (budgetCreditFits st es.budgets.balance),
     .enoughBudget ((creditBudgets st.action es.budgets).balance st.signer)
      (st.terms.charge + budgetSold st.action)]

/-- Does the deployment take such an action from the signer? -/
def kindCheck (cfg : RuntimeConfig) (st : LedgerAction) : ActionCheck :=
  .takesIt (decide (cfg.policy.authorized st.signer st.action) && !st.depositId?.isSome)

/-- What the signer's consent asks, the signature apart. -/
def consentChecks (cfg : RuntimeConfig) (es : ExtendedState) (now : Turn) (st : LedgerAction) :
    List ActionCheck :=
  [kindCheck cfg st, .hasKey (es.registry[st.signer]?.any (·.size ≠ 0)),
   .ownPolicy (decide (localPolicyPermits es st.signer st.action))] ++
  match st.origin with
  | .signed nonce _ terms limits =>
    [.nextAction nonce (expectsNonce es st.signer), .costAgreed terms.charge limits.maxCharge.toNat,
     .inTimeAgreed now limits.lastTurn, .relayedIfAsked (terms.relayed || !limits.relayOnly)]
  | _ => []

/-- What the swap rounds ask of an action that orders or settles. -/
def swapAnswers (es : ExtendedState) (now : Turn) (signer : ActorId) (a : Action) : List Answer :=
  match a.swap? signer with
  | some (account, a) => (swapChecks now account (reserveOf es.base) es.swaps a).map SwapCheck.answer
  | none => []

/-- What the action's own law asks: of the rooms, their agents, the swap
    rounds or the deals. -/
def lawAnswers (es : ExtendedState) (now : Turn) (signer : ActorId) : Action → List Answer
  | .room a =>
    (roomChecks now signer es.governance a).map RoomCheck.answer ++
      match a with
      | .enact room number (.deal terms) =>
        (ActionCheck.roomPays terms.payer (treasuryOf room)).answer ::
          (openDealChecks now es.deals number terms).map DealCheck.answer
      | .enact room _ effect => (setUpChecks now room (es.records.declared (.room a)) effect).map AgentCheck.answer
      | _ => []
  | .agent a =>
    (agentChecks now signer (Action.heldBefore es.base (.agent a)) (es.records.declared (.agent a)) a).map AgentCheck.answer ++
      swapAnswers es now signer (.agent a)
  | a =>
    swapAnswers es now signer a ++
    (match a with
      | .deal a => (dealChecks now signer es.deals a).map DealCheck.answer
      | _ => []) ++
    [(ActionCheck.notARoomsMoney ((a.controls signer).all (· < Governance.firstTreasury))).answer]

/-- What the ledger asks of an action of a kind that it takes. -/
def takenAnswers (cfg : RuntimeConfig) (es : ExtendedState) (position : Nat) (st : LedgerAction) :
    List Answer :=
  lawAnswers es (Governance.turnOf position) st.signer st.action ++
    (moneyChecks es.base st.signer st.action ++ gateChecks es st ++
      consentChecks cfg es (Governance.turnOf position) st).map ActionCheck.answer

/-- **Everything the ledger asks of the action**, if it stood at `position`.
    Of a kind that it does not take it asks nothing more. -/
def actionAnswers (cfg : RuntimeConfig) (es : ExtendedState) (position : Nat) (st : LedgerAction) :
    List Answer :=
  if (kindCheck cfg st).holds then takenAnswers cfg es position st else [(kindCheck cfg st).answer]

/-! ## The lists are complete -/

/-- The payment's checks are the transfer's precondition. -/
theorem payChecks_iff (s : State) (r : ResourceId) (payer payee : ActorId) (amount : Amount) :
    (∀ c ∈ payChecks s r payer payee amount, c.holds) ↔ (Laws.transfer r payer payee amount).pre s := by
  simp [payChecks, ActionCheck.holds, Laws.transfer, Laws.AmountBounded]

/-- The credits' checks are the bound on each of them. -/
theorem creditChecks_iff (r : ResourceId) (cs : Laws.Credits) (s : State) :
    (∀ c ∈ creditChecks r cs s, c.holds) ↔ Laws.CreditsBounded r cs s := by
  induction cs generalizing s with
  | nil => simp [creditChecks, Laws.CreditsBounded]
  | cons c cs ih =>
    simp only [creditChecks, List.forall_mem_cons, ih, Laws.CreditsBounded]
    simp [ActionCheck.holds, Laws.AmountBounded]

/-- The money's checks are the precondition of the law that moves it. -/
theorem moneyChecks_iff (s : State) (signer : ActorId) (a : Action) :
    (∀ c ∈ moneyChecks s signer a, c.holds) ↔ (a.toTransition signer).pre s := by
  cases a with
  | transfer | topUpActionBudget | sellBudget => exact payChecks_iff ..
  | swap a => exact payChecks_iff ..
  | withdraw => simp [moneyChecks, Action.toTransition, Laws.withdraw, ActionCheck.holds]
  | room a | agent a =>
    simp only [moneyChecks, Action.toTransition]
    split
    · next h => simp only [h]; exact payChecks_iff ..
    · next h => simp [h, someChecks, Laws.noop]
  | deal a =>
    simp only [moneyChecks, Action.toTransition]
    split
    · next h =>
      simp only [h, List.forall_mem_cons, creditChecks_iff]
      simp [ActionCheck.holds, Laws.payOut]
    · next h => simp [h, Laws.noop]
  | replaceKey | declareLocalPolicy | revokeLocalPolicy =>
    simp [moneyChecks, Action.toTransition, Laws.noop]
  | deposit | depositWithFee =>
    simp [moneyChecks, ActionCheck.holds]

/-- The gates' checks are the two gates and a budget that is enough. -/
theorem gateChecks_iff (es : ExtendedState) (st : LedgerAction) :
    (∀ c ∈ gateChecks es st, c.holds) ↔
      widthGate st es = true ∧ topUpGate st.action st.signer es = true ∧
        (nextBudgets st.terms st.action st.signer es.budgets).isSome := by
  have h_paid : (nextBudgets st.terms st.action st.signer es.budgets).isSome ↔
      st.terms.charge + budgetSold st.action ≤ (creditBudgets st.action es.budgets).balance st.signer := by
    unfold nextBudgets BudgetState.charge
    split <;> simp [*]
  rw [h_paid]
  unfold gateChecks widthGate widthGateAt
  cases st.action <;>
    simp [ActionCheck.holds, registeredKeyFits, countersFit, topUpGate, and_assoc, and_comm, and_left_comm]

/-- The law's answers are the gate of the records. -/
theorem lawAnswers_iff (es : ExtendedState) (now : Turn) (signer : ActorId) (a : Action) :
    (∀ x ∈ lawAnswers es now signer a, x.holds) ↔
      es.records.accepts now a signer es.base = true := by
  simp only [Records.accepts, ExtendedState.records, Bool.and_eq_true, and_assoc]
  have h_free (p : Prop) [Decidable p] {α : Type} (x : α) : (if p then some x else none).isSome ↔ p := by
    split <;> simp [*]
  cases a with
  | room a =>
    simp only [lawAnswers, List.forall_mem_append, List.forall_mem_map, RoomCheck.answer, Answer.of, ← roomChecks_iff]
    refine and_congr_right fun h_room => ?_
    have h_swaps : nextSwaps now (.room a) signer es.base es.swaps = some es.swaps := rfl
    rw [h_swaps]
    split
    · simp only [List.forall_mem_cons, List.forall_mem_map, DealCheck.answer, Answer.of, ← openDealChecks_iff]
      simp only [nextDeals, nextLaws, lawRule, enactLaw]
      split <;> simp_all [ActionCheck.answer, Answer.of, ActionCheck.holds]
    · next room number effect h_deal =>
      cases effect with
      | shares resource each count window =>
        have h_there : ((es.records.declared (.room (.enact room number (.shares resource each count window))))
            (.proposal room number)).isSome := by
          cases hp : es.governance.proposal? room number with
          | none => simp [Governance.RoomAction.apply, hp] at h_room
          | some p =>
            have h_get : es.records.get (.proposal room number) = some p := hp
            simp [Records.declared, Records.reader, Action.lawWrites, Action.lawReads, h_get]
        simp only [List.forall_mem_map, AgentCheck.answer, Answer.of, ← setUpChecks_iff _ _ number _ _ h_there]
        simp only [nextDeals, nextLaws, lawRule, Option.isSome_map, Option.isSome_some, true_and]
        rfl
      | deal terms => exact (h_deal _ rfl).elim
      | _ => simp [setUpChecks, nextDeals, nextLaws, lawRule, enactLaw]
    · next h_deal h_enact =>
      cases a with
      | enact => exact (h_enact _ _ _ rfl).elim
      | _ => simp [nextDeals, nextLaws, lawRule]
  | swap a =>
    simp only [lawAnswers, swapAnswers, Action.swap?, List.forall_mem_append, List.forall_mem_map, SwapCheck.answer,
      Answer.of, ← swapChecks_iff]
    simp [nextGovernance, nextSwaps, nextDeals, nextLaws, lawRule, Action.swap?, h_free, ActionCheck.answer, Answer.of,
      ActionCheck.holds, and_comm]
  | agent a =>
    simp only [lawAnswers, List.forall_mem_append, List.forall_mem_map, AgentCheck.answer, Answer.of, ← agentChecks_iff]
    simp only [nextGovernance, nextDeals, nextLaws, lawRule, nextSwaps, swapAnswers]
    split <;> simp [*, SwapCheck.answer, Answer.of, ← swapChecks_iff, and_comm] <;> first | rfl | exact fun _ => rfl
  | deal a =>
    simp only [lawAnswers, List.forall_mem_append, List.forall_mem_map, DealCheck.answer, Answer.of, ← dealChecks_iff]
    simp [nextGovernance, nextSwaps, nextDeals, nextLaws, lawRule, swapAnswers, Action.swap?, h_free, ActionCheck.answer,
      Answer.of, ActionCheck.holds, and_comm]
  | _ =>
    simp [lawAnswers, nextGovernance, nextSwaps, nextDeals, nextLaws, lawRule, swapAnswers, Action.swap?, h_free,
      ActionCheck.answer, Answer.of, ActionCheck.holds]

/-- The signature is good under the account's key. -/
def SignatureGood (cfg : RuntimeConfig) (es : ExtendedState) (st : LedgerAction) : Prop :=
  match st.origin with
  | .signed nonce sig _ limits => ∃ pk, es.registry[st.signer]? = some pk ∧
      cfg.verify pk (signingInput st.action st.signer nonce limits cfg.deploymentId) sig = true
  | _ => False

/-- With a good signature and what the law of the balances asks, the consent's
    checks are admissibility and the signer's limits. -/
theorem consentChecks_iff (cfg : RuntimeConfig) (es : ExtendedState) (now : Turn) (st : LedgerAction) :
    ((∀ c ∈ consentChecks cfg es now st, c.holds) ∧ SignatureGood cfg es st) ∧
        (st.action.toTransition st.signer).pre es.base ↔
      (∃ n s t l, st.origin = .signed n s t l) ∧
        BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es st ∧ limitsGate st now = true := by
  obtain ⟨a, signer, origin⟩ := st
  cases origin with
  | queued | deposited => simp [SignatureGood]
  | signed nonce sig terms limits =>
    unfold SignatureGood BridgeAdmissibleWith AdmissibleWith Authentic limitsGate consentChecks kindCheck
    cases hk : es.registry[signer]? <;> cases hd : LedgerAction.depositId? ⟨a, signer, .signed nonce sig terms limits⟩ <;>
      simp [ActionCheck.holds, *] <;> grind

/-- Leaving the rest out changes no answer. -/
theorem actionAnswers_iff (cfg : RuntimeConfig) (es : ExtendedState) (position : Nat) (st : LedgerAction) :
    (∀ x ∈ actionAnswers cfg es position st, x.holds) ↔ ∀ x ∈ takenAnswers cfg es position st, x.holds := by
  unfold actionAnswers
  split
  · exact Iff.rfl
  · next h =>
    refine ⟨fun all => absurd (all _ (List.mem_singleton_self _)) h, fun all => absurd (all (kindCheck cfg st).answer ?_) h⟩
    simp only [takenAnswers, consentChecks, List.mem_append, List.mem_map]
    exact .inr ⟨_, .inr (.inl (List.mem_cons_self ..)), rfl⟩

/-- **The list is everything.**  The ledger runs a signed action at a place
    exactly when every answer is yes and the signature is good under the
    account's key. -/
theorem runs_iff_answers (cfg : RuntimeConfig) (es : ExtendedState) (position : Nat) (st : LedgerAction)
    (h_signed : ∃ n s t l, st.origin = .signed n s t l) :
    (∃ es', runtimeStep cfg es position st = .ok es') ↔
      (∀ x ∈ actionAnswers cfg es position st, x.holds) ∧ SignatureGood cfg es st := by
  have h_consent := consentChecks_iff cfg es (Governance.turnOf position) st
  simp only [h_signed, true_and] at h_consent
  simp only [Runtime.runtimeStep_ok_iff, apply_bridge_admissible_with_budget_eq_some_iff, actionAnswers_iff, takenAnswers,
    List.forall_mem_append, List.forall_mem_map, lawAnswers_iff, ActionCheck.answer, Answer.of, moneyChecks_iff,
    gateChecks_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨es', h, hw, ht, hl, hr, b, hb, -⟩
    have := h_consent.mpr ⟨h, hl⟩
    exact ⟨⟨hr, ⟨this.2, hw, ht, ⟨b, hb⟩⟩, this.1.1⟩, this.1.2⟩
  · rintro ⟨⟨hr, ⟨hp, hw, ht, ⟨b, hb⟩⟩, hc⟩, hsig⟩
    have := h_consent.mp ⟨⟨hc, hsig⟩, hp⟩
    exact ⟨_, this.1, hw, ht, this.2, hr, b, hb, rfl⟩

end Checks
end LegalKernel
