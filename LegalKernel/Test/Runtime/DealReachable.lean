-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.DealWitnesses
import LegalKernel.Runtime.ActionList
import LegalKernel.Test.Deals.Laws

/-!
# LegalKernel.Test.Runtime.DealReachable — deals over a run

A pool, a ruling with its appeal, a room's deal and one that nobody decides
go through the runtime, together with what it refuses; and the API pins of
the theorems about deals.
-/

namespace LegalKernel.Test.Runtime.DealReachable

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Deals
open LegalKernel.Governance
open LegalKernel.Meta (dealCfg)
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Deals.Laws

/-- What everybody starts with: accounts 7 and 8 and the treasury of room 2
    have 5,000 units each. -/
def genesis : ExtendedState :=
  { ExtendedState.empty with
    registry := ([5, 6, 7, 8, 9, 42] ++ (List.range 31).map (100 + ·)).foldl
      (fun keys a => keys.register (.ofNat a) ⟨#[1]⟩) KeyRegistry.empty
    base := [7, 8, treasuryOf 2].foldl (setBalance · 1 · 5000) genesisState }

/-- The terms that the members of room 2 vote for.  Account 6 acts for the
    room. -/
def roomTerms : DealTerms := { terms with payer := treasuryOf 2, agent := 6, payee := 9 }

/-- One turn to vote in, and the next five to enact in. -/
private def rule : VoteRule :=
  { quorumBps := 5000, thresholdBps := 5000, minApprovals := 1, window := 1, delay := 0, grace := 5 }

/-- Every action of the run, in the order of its turns. -/
def actions : List (Turn × ActorId × Action) :=
  let deals (steps : List Step) := steps.map fun (now, signer, a) => (now, signer, Action.deal a)
  let second := { terms with amount := 100, fallback := 40, last := 6730 }
  deals poolSteps ++
  [ (6600, 5, .room (.openRoom 2 42 43 textHash ⟨9, by decide⟩ rule rule)),
    (6600, 42, .room (.setRole 2 6 true)),
    (6719, 6, .room (.propose 2 0 (.deal roomTerms))),
    (6719, 6, .room (.castVote 2 0 .approve)),
    (6720, 9, .room (.enact 2 0 (.deal roomTerms))) ] ++
  deals ((6720, 9, .accept (treasuryOf 2, 0)) :: appealed.take 1 ++
    [(6720, 7, .openDeal 1 second)] ++ appealed.drop 1 ++
    [(6844, 5, .setPlace 1 (drawn random true 0) 0), (6844, 9, .close (7, 1) 1 8 8 130 0 0)] ++
    appealVotes 0 7 .payee ++ appealVotes 7 8 .payer ++ [(6960, 9, closing 2400 1080 10 7)])

/-- The run: each action at the next position of its turn. -/
def positioned : List (Nat × ActorId × Action) :=
  (actions.foldl (init := ((0, 0), [])) fun ((turn, used), out) (now, signer, a) =>
    let used := if now = turn then used else 0
    ((now, used + 1), (now.toNat * slotsPerTurn + used, signer, a) :: out)).2.reverse

/-- The entries, each with its signer's next nonce, and the state before
    each and after the last. -/
def replay : Except String (List (Nat × LedgerAction × ExtendedState) × ExtendedState) :=
  positioned.foldlM (init := ([], genesis)) fun (out, es) (pos, signer, action) => do
    let st : LedgerAction := ⟨action, signer, .signed (expectsNonce es signer) default⟩
    match runtimeStep dealCfg es pos st with
    | .error _ => throw s!"the action at {pos} is refused: {repr action}"
    | .ok next => return (out ++ [(pos, st, es)], next)

/-- The run, or an error. -/
def played : IO (List (Nat × LedgerAction × ExtendedState) × ExtendedState) :=
  match replay with
  | .ok out => pure out
  | .error e => throw <| IO.userError e

/-- The run ends with the payments of the rules, and the court keeps what the
    room's deal still holds. -/
def run : TestCase := {
  name := "JL.1: a ruling, its appeal, a room's deal and a refund go through the runtime"
  body := do
    let (entries, after) ← played
    let has (a : ActorId) := getBalance after.base 1 a
    assertEq [3830, 5780, 1700, 3300] [has 7, has 8, has (treasuryOf 2), has courtActor] "balances"
    assertEq [3300, 0] [after.deals.owed 1, after.deals.owed 0] "what the open deals hold"
    assertEq (some (roomTerms, true))
      ((after.deals.deal? (treasuryOf 2, 0)).map fun d => (d.terms, d.accepted)) "the room's deal"
    let removed := drawn random true 0
    assertEq (some ⟨100 + removed, 0, none, some 6844⟩) (after.deals.place? 1 removed)
      "a juror who was removed, and voted"
    assertEq (some 2) (after.deals.count? 7) "account 7's deals"
    -- Each of the first three jurors has its 40 units, and the others 18.
    let ballots := entries.filterMap fun (_, st, _) => dealBallot st
    assertEq (List.replicate 3 40 ++ List.replicate 15 18) (ballots.map fun (_, juror) => has juror) "the jurors"
    -- At every state the court covers the deals, and a count is the ballots so far.
    for (_, _, es) in entries do
      assertThat (es.deals.owed 1 ≤ getBalance es.base 1 courtActor) "the court is short"
    let before := entries.map (·.2.2)
    let casts := before.filterMap fun es => (es.deals.deal? (7, 0)).map fun d =>
      d.first.elim 0 (·.cast) + d.appeal.elim 0 (·.1.cast)
    assertEq (some 18) casts.max? "the count before the deal closes"
}

/-- The runtime refuses what is late, early, twice or another's. -/
def refusals : TestCase := {
  name := "JL.1: the runtime refuses an entry that the deal's law refuses"
  body := do
    let (entries, after) ← played
    let refused (what : String) (es : ExtendedState) (pos : Nat) (signer : ActorId)
        (action : Action) : IO Unit :=
      let st : LedgerAction := ⟨action, signer, .signed (expectsNonce es signer) default⟩
      assertThat (runtimeStep dealCfg es pos st matches .error _) s!"{what} is accepted"
    for (pos, st, es) in entries do
      let .deal a := st.action | continue
      -- Again, right after it was taken.
      let .ok next := runtimeStep dealCfg es pos st | throw <| IO.userError "refused"
      refused s!"{repr a}, twice" next (pos + 1) st.signer st.action
      match a with
      | .ballot id pool onAppeal seat place period random choice resource pay =>
        refused "a stranger's ballot" es pos 9 st.action
        refused "a ballot a turn before the draw" es (6839 * slotsPerTurn) st.signer st.action
        refused "a ballot for more pay" es pos st.signer
          (.deal (.ballot id pool onAppeal seat place period random choice resource (pay + 1)))
      | _ => pure ()
    refused "a closing of a deal that is gone" after (8000 * slotsPerTurn) 9
      (.deal (closing 2400 1080 10 7))
}

/-- Nothing but a deal takes from the court, and nobody signs for it. -/
def courtClosed : TestCase := {
  name := "JL.1: no other action takes from the court"
  body := do
    let (_, after) ← played
    let after := { after with registry := after.registry.register courtActor ⟨#[1]⟩ }
    for signer in [7, courtActor] do
      for action in [Action.transfer 1 courtActor 7 1,
          .withdraw 1 courtActor 1 EthAddress.zero 0, .burn 1 courtActor 1,
          .deal (.openDeal 0 { terms with payer := courtActor, agent := courtActor })] do
        let st : LedgerAction := ⟨action, signer, .signed (expectsNonce after signer) default⟩
        assertThat (runtimeStep dealCfg after (7001 * slotsPerTurn) st matches .error _)
          s!"kind {action.tag} signed by {signer}"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "JL.2: API stability"
  body := do
    let _ : CourtGuardedPolicy binaryTable.toPolicy := binaryTable_courtGuarded
    let _ : ∀ (cfg : RuntimeConfig), CourtGuardedPolicy cfg.policy →
        ∀ (p : ReplayPoint) (log : List (Nat × LedgerAction)), p.state.deals = .empty →
        (runtimeFold cfg p log).idx ≤ 2 ^ 64 → ∀ r : ResourceId,
        (runtimeFold cfg p log).state.deals.owed r ≤
          getBalance (runtimeFold cfg p log).state.base r courtActor := @court_holds_what_it_owes
    let _ : ∀ (cfg : RuntimeConfig), CourtGuardedPolicy cfg.policy →
        ∀ (p : ReplayPoint) (log : List (Nat × LedgerAction)), p.state.deals = .empty →
        (runtimeFold cfg p log).idx ≤ 2 ^ 64 →
        Kept (runtimeFold cfg p log).state.deals
          ((runtimeFold cfg p log).idx / slotsPerTurn) := @deals_kept
    let _ : ∀ (cfg : RuntimeConfig), CourtGuardedPolicy cfg.policy →
        ∀ (p : ReplayPoint) (log : List (Nat × LedgerAction)), p.state.deals = .empty →
        (runtimeFold cfg p log).idx ≤ 2 ^ 64 → ∀ {n : DealId} {d : Deal},
        (runtimeFold cfg p log).state.deals.deal? n = some d → ∀ {now : Turn},
        (runtimeFold cfg p log).idx / slotsPerTurn ≤ now.toNat →
        d.terms.last.toNat + 24 * dayTurns ≤ now.toNat → ∀ anyone : ActorId,
        ∃ appellant toPayer toPayee toAppellant,
          (nextDeals now (.deal (.close n d.terms.resource d.terms.payee appellant
            toPayer toPayee toAppellant)) anyone (runtimeFold cfg p log).state.deals).isSome ∧
          toPayer + toPayee + toAppellant ≤
            getBalance (runtimeFold cfg p log).state.base d.terms.resource courtActor :=
      @deal_always_closes
    let _ : ∀ (cfg : RuntimeConfig), CourtGuardedPolicy cfg.policy →
        ∀ (p : ReplayPoint) (log : List (Nat × LedgerAction)), p.state.deals = .empty →
        (runtimeFold cfg p log).idx ≤ 2 ^ 64 → ∀ {n : DealId} {d : Deal},
        (runtimeFold cfg p log).state.deals.deal? n = some d →
        ∀ {now : Turn} {signer : ActorId} {resource : ResourceId}
          {payee appellant : ActorId} {toPayer toPayee toAppellant : Amount},
        (nextDeals now (.deal (.close n resource payee appellant toPayer toPayee
          toAppellant)) signer (runtimeFold cfg p log).state.deals).isSome →
        resource = d.terms.resource ∧ toPayer + toPayee + toAppellant = d.held :=
      @close_pays_what_is_held
    let _ : ∀ (cfg : RuntimeConfig), CourtGuardedPolicy cfg.policy →
        ∀ (p : ReplayPoint) (before later : List (Nat × LedgerAction)), p.state.deals = .empty →
        ∀ {q : ReplayPoint}, q = runtimeFold cfg p before →
        (runtimeFold cfg q later).idx ≤ 2 ^ 64 → ∀ {n : DealId} {d : Deal},
        q.state.deals.deal? n = some d → ∀ (place : UInt64) (start : Turn),
        (∀ m', (runtimeFold cfg q later).state.deals.place? d.terms.pool place = some m' →
          m'.sits d.opened start = true →
            ∃ m, q.state.deals.place? d.terms.pool place = some m ∧ m.actor = m'.actor ∧
              m.sits d.opened start = true) ∧
        ∀ m, q.state.deals.place? d.terms.pool place = some m → m.sits d.opened start = true →
          ∃ m', (runtimeFold cfg q later).state.deals.place? d.terms.pool place = some m' ∧
            m'.actor = m.actor ∧ (m'.sits d.opened start = true ∨
              ∃ st ∈ runtimeFoldLogged cfg q later, st.signer = m.actor ∧
                st.action = .deal (.setPlace d.terms.pool place 0)) := @jury_fixed_at_opening
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : LedgerAction)
        {n : DealId} {pool : PoolId} {ap : Bool} {seat place period random : UInt64}
        {choice : Side} {resource : ResourceId} {pay : Amount},
        st.action = .deal (.ballot n pool ap seat place period random choice resource pay) →
        runtimeStep cfg es idx st = .ok es' →
        ∃ d r m, es.deals.deal? n = some d ∧ d.round ap = some r ∧
          es.deals.place? d.terms.pool place = some m ∧ m.actor = st.signer ∧
          m.since.toNat + standingTurns ≤ d.opened.toNat ∧
          pick random n ap seat % d.places.toNat = place.toNat ∧
          r.start.toNat / drawTurns + 1 < period.toNat ∧
          st.signer ≠ d.terms.payer ∧ st.signer ≠ d.terms.agent ∧ st.signer ≠ d.terms.payee ∧
          es.deals.ballot? n st.signer = none ∧ es'.deals.ballot? n st.signer = some choice :=
      @juror_is_drawn
    let _ : ∀ {s s' : DealState} {now : Turn} {signer : ActorId}, Kept s now.toNat →
        ∀ {n : DealId} {pool : PoolId} {ap : Bool} {seat place period random : UInt64}
          {choice : Side} {resource : ResourceId} {pay : Amount},
        (DealAction.ballot n pool ap seat place period random choice resource pay).apply now
          signer s = some s' →
        now.toNat / periodTurns < period.toNat + drawPeriods := @ballot_draw_recent
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)),
        ((runtimeFoldLogged cfg p log).filterMap dealBallot).Nodup := @juror_votes_once
    let _ : ∀ (cfg : RuntimeConfig), CourtGuardedPolicy cfg.policy →
        ∀ (p : ReplayPoint) (log : List (Nat × LedgerAction)), p.state.deals = .empty →
        p.state.governance = .empty → (runtimeFold cfg p log).idx ≤ 2 ^ 64 →
        ∀ {n : DealId} {d : Deal}, (runtimeFold cfg p log).state.deals.deal? n = some d →
        d.first.elim 0 (·.cast) + d.appeal.elim 0 (·.1.cast) =
          ((runtimeFoldLogged cfg p log).filterMap dealBallot |>.filter (·.1 = n)).length :=
      @tally_is_ballots
    let _ : ∀ {d : Deal} {now : Nat}, d.Good now → ∀ {t : Turn} {res : Deal.Result} {l : Side},
        d.result t = some res → res.loser = some l → d.offer l.other = some res.share :=
      @Deal.ruling_is_an_offer
    let _ : ∀ {d : Deal} {now later : Turn} {res : Deal.Result}, d.result now = some res →
        now ≤ later → d.result later = some res := @Deal.result_final
    let _ : ∀ {d : Deal} {res : Deal.Result},
        (res.loser = some .payee →
          (d.split res).1 = d.terms.amount - res.share + d.terms.deposit) ∧
        (res.loser = some .payer → d.byPayee.isSome →
          (d.split res).2.1 = res.share + d.terms.deposit) := @Deal.loser_pays
    pure ()
}

/-- The tests of deals over a run. -/
def tests : List TestCase := [run, refusals, courtClosed, apiPins]

end LegalKernel.Test.Runtime.DealReachable
