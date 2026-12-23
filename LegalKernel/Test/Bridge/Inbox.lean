-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel
import LegalKernel.Meta.Witnesses
import LegalKernel.Test.Framework

/-!
# Tests for the L1 inbox (plan unit DA.6a)

* An entry's turn opens at least 64 blocks after it, entries stand behind
  each other, one that does not fit goes to the next turn, and a flood or an
  early last turn gets an entry refused.
* A caller has one account, another caller another, and a refused call gives
  no number out.
* An owner whose key was stolen gets the account back through the inbox: the
  thief has moved the nonce and spent the budget, and afterwards the old key
  signs nothing.
-/

namespace LegalKernel.Test.Bridge
namespace InboxTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Meta.Witnesses (queueLane acceptAllCfg nonceWitnessGenesis)

/-- Address `n`. -/
def address (n : Nat) : EthAddress :=
  ⟨n % ethAddressBound, Nat.mod_lt _ (by unfold ethAddressBound; exact Nat.two_pow_pos 160)⟩

/-- A call of address `n` in `block`, for any turn up to 1000. -/
def call (n : Nat) (action : Action) (block : Nat := 0) : InboxCall :=
  ⟨address n, action, block, 1000⟩

/-- An entry of `slots` slots in `block`, for any turn up to 1000. -/
def entry (block slots : Nat) : InboxEntry := ⟨block, slots, 1000⟩

/-- When an entry runs. -/
def turns : TestCase := {
  name := "an entry waits 64 blocks and then for the next turn to open"
  body := do
    for (block, turn) in [(0, 3), (26, 3), (27, 4), (56, 4), (57, 5)] do
      assertEq turn (entry block 1).due s!"block {block}"
      assertEq [⟨turn, 0, 1⟩] (queueLane.schedule [entry block 1]) s!"placed, block {block}"
}

/-- Entries stand in the order they came, and do not straddle two turns. -/
def places : TestCase := {
  name := "entries stand behind each other, and one that does not fit waits a turn"
  body := do
    let placed := queueLane.schedule (List.replicate 10 (entry 0 10) ++ [entry 0 5, entry 0 4])
    assertEq [⟨4, 5, 4⟩, ⟨4, 0, 5⟩, ⟨3, 90, 10⟩] (placed.take 3) "the last three"
    assertEq 100 (usedIn 3 placed) "the first turn"
    -- An entry of an earlier size that would still fit turn 3 stays behind.
    assertEq [⟨4, 9, 4⟩] ((queueLane.record placed (entry 0 4)).take 1) "no overtaking"
    assertEq [⟨5, 0, 1⟩] ((queueLane.record placed (entry 60 1)).take 1) "a later turn"
}

/-- What is refused. -/
def refusals : TestCase := {
  name := "an entry too large, empty, too late for its sender or past the horizon is refused"
  body := do
    let refused (placed : List Placement) (e : InboxEntry) : Bool := queueLane.record placed e == placed
    assert (refused [] (entry 0 11)) "eleven slots"
    assert (refused [] (entry 0 0)) "no slots"
    assert (refused [] ⟨0, 1, 2⟩) "its sender accepts turn 2"
    assert (! refused [] ⟨0, 1, 3⟩) "its sender accepts turn 3"
    -- Ten entries of ten slots fill a turn, so 580 fill turns 3 to 60.
    let flood := queueLane.schedule (List.replicate 580 (entry 0 10))
    assertEq 60 (lastTurn flood) "the last turn of the flood"
    assert (refused flood (entry 0 10)) "turn 61 is past the horizon"
    assert (! refused flood (entry 0 4)) "what still fits turn 60 is taken"
    assert (! refused flood (entry 30 10)) "a turn later the horizon has moved"
}

/-- Accounts and callers. -/
def callers : TestCase := {
  name := "a caller has one account, and nobody else has it"
  body := do
    let mine : Action := .transfer 0 5 6 1
    let calls := [call 11 mine, call 12 mine, call 11 .revokeLocalPolicy, call 12 mine]
    let inbox := Inbox.ofCalls queueLane calls
    assertEq [5, 4, 5, 4] (inbox.queue.map (·.action.signer)) "accounts, the newest first"
    -- The slot an entry starts at holds it; no other holds anything.
    for (slot, signer) in [(0, some 4), (1, some 5), (2, some 4), (3, some 5), (4, none)] do
      assertEq signer ((inbox.actionAt 3 slot).map (·.signer)) s!"slot {slot}"
    assert ((inbox.actionAt 4 0).isNone) "the next turn is empty"
    -- A refused call gives no number out.
    let late : InboxCall := { call 13 mine with latest := 0 }
    let inbox := Inbox.ofCalls queueLane (calls ++ [late, call 14 mine])
    assert (inbox.book.lookup (address 13)).isNone "a refused caller has no account"
    assertEq (some 6) (inbox.book.lookup (address 14)) "the next caller gets the next number"
}

/-- The state after `st`, or a failed test. -/
def step (es : ExtendedState) (st : LedgerAction) : IO ExtendedState :=
  match runtimeStep acceptAllCfg es 0 st with
  | .ok es' => pure es'
  | .error e => throw <| IO.userError s!"refused: {repr e}"

/-- Whether the runtime refuses `st`. -/
def refuses (es : ExtendedState) (st : LedgerAction) : Bool :=
  !(runtimeStep acceptAllCfg es 0 st).toBool

/-- The stolen key. -/
def stolenKey : TestCase := {
  name := "an owner replaces a stolen key through the inbox, whatever the thief did"
  body := do
    let signed (nonce : Nat) : LedgerAction := ⟨.freezeResource 0, 7, .signed nonce default⟩
    -- The thief signs until the budget of ten is spent.
    let es ← (List.range 10).foldlM (fun es nonce => step es (signed nonce)) nonceWitnessGenesis
    assertEq 0 (es.budgets.balance 7) "the budget is spent"
    assert (refuses es (signed 10)) "a signed action needs a budget"
    let disabled ← step es ⟨.replaceKey 7 .empty, 7, .queued⟩
    assertEq 10 (expectsNonce disabled 7) "the nonce stays"
    assertEq 0 (disabled.budgets.balance 7) "the budget stays"
    let funded := { disabled with budgets := disabled.budgets.credit 7 5 }
    assert (refuses funded (signed 10)) "the disabled key signs nothing"
    -- The owner still acts through the inbox, and can set a new key.
    let es ← step funded ⟨.freezeResource 1, 7, .queued⟩
    let es ← step es ⟨.replaceKey 7 ⟨Array.replicate 33 3⟩, 7, .queued⟩
    let es ← step es (signed 10)
    assertEq 4 (es.budgets.balance 7) "only the signed action cost anything"
}

/-- The policy an account set for itself binds its queued actions too. -/
def queuedPolicy : TestCase := {
  name := "a queued action is held to its account's own policy and to the width gate"
  body := do
    let es ← step nonceWitnessGenesis
      ⟨.declareLocalPolicy { clauses := [.denyTags [3]] }, 7, .queued⟩
    assert (refuses es ⟨.freezeResource 0, 7, .queued⟩) "the policy denies it"
    assert (refuses es ⟨.replaceKey 7 ⟨#[1, 2]⟩, 7, .queued⟩) "a key of two bytes"
    assert (! refuses es ⟨.revokeLocalPolicy, 7, .queued⟩) "the owner can take the policy back"
}

/-- The statements downstream units rely on. -/
def apiPins : TestCase := {
  name := "API pins"
  body := do
    let _ : ∀ (lane : Lane) (calls : List InboxCall),
        (Inbox.ofCalls lane calls).places = lane.schedule (calls.map InboxCall.entry) :=
      @Inbox.places_ofCalls
    let _ : ∀ (lane : Lane) (calls : List InboxCall), ∀ e ∈ (Inbox.ofCalls lane calls).queue,
        (Inbox.ofCalls lane calls).actionAt e.place.turn e.place.first = some e.action :=
      @Inbox.actionAt_place
    let _ : ∀ (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat) (action : Action)
        (signer : ActorId) (nonces : NonceState),
        runtimeStep cfg { es with nonces := nonces } idx ⟨action, signer, .queued⟩ =
          (runtimeStep cfg es idx ⟨action, signer, .queued⟩).map fun es' =>
            { es' with nonces := nonces } := @queued_ignores_nonce
    let _ : ∀ (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat) (st : SignedAction)
        (key : PublicKey), es.registry[st.signer]? = some key → key.size = 0 →
        runtimeStep cfg es idx st = .error .notAdmissible := @disabled_key_never_signs
    pure ()
}

/-- The suite. -/
def tests : List TestCase :=
  [turns, places, refusals, callers, stolenKey, queuedPolicy, apiPins]

end InboxTests
end LegalKernel.Test.Bridge
