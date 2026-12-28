-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Checks.Action
import LegalKernel.Runtime.L1Deposits
import LegalKernel.Runtime.Loop

/-!
# LegalKernel.Runtime.Question — would this action run now?

Remediation plan LI.7.  An app asks before the wallet opens, so the action has
no signature yet.  The answer is everything the ledger asks of the action where
it would stand now, with the values it compares and what would make a condition
hold (`Checks.actionAnswers`).  `question_right` proves that the answer is what
happens: signed well and sent at once, the action runs exactly when every
condition holds.

An answer is about now.  Another action that comes first can change it.

This module is non-TCB.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Checks

/-- An answer about an action that has not been signed. -/
structure Outlook where
  /-- The turn it would run in. -/
  turn    : Nat
  /-- What it would cost, in budget units. -/
  charge  : Nat
  /-- The conditions. -/
  answers : List Answer
  deriving Repr, DecidableEq

/-- The action would run. -/
def Outlook.runs (o : Outlook) : Bool := o.answers.all (·.holds)

/-- **Would the action run now?**  `draws` are L1's, which the action may name
    one of.  Somebody who asks for a relayer is answered as if one had sent the
    action, at the price of a posting. -/
def RuntimeState.outlook (rs : RuntimeState) (draws : Nat → Option UInt64) (st : SignedAction) : Outlook :=
  let position := rs.placeOf st
  let terms := rs.termsAt position st
  let terms := { terms with relayed := terms.relayed || st.limits.relayOnly }
  let turn := position / Governance.slotsPerTurn
  let draw := match namedDraw? st.action with
    | some _ => [(ActionCheck.trueDraw (trueDraw draws turn st.action)).answer]
    | none => []
  { turn, charge := terms.charge
    answers := draw ++ actionAnswers (rs.config fun _ _ _ => false) rs.state position (st.toLedger terms) }

/-- **The answer is what happens.**  An action that need not be relayed runs,
    signed well and sent now, exactly when every condition holds.  Here
    `processPureWith` is what a submission does.  Before it the server refuses
    a false draw, and while no turn is open to the action it answers neither
    the question nor the submission (`Server.closed?`). -/
@[headline "LI" "The answer before signing is what then happens"]
theorem question_right (verify : PublicKey → ByteArray → Signature → Bool) (rs : RuntimeState)
    (draws : Nat → Option UInt64) (st : SignedAction) (h_direct : st.limits.relayOnly = false) :
    (trueDraw draws (rs.placeOf st / Governance.slotsPerTurn) st.action = true ∧
        ∃ result, processPureWith verify rs.deploymentId rs st = .ok result) ↔
      (rs.outlook draws st).runs = true ∧ SignatureGood (rs.config verify) rs.state st := by
  let position := rs.placeOf st
  let ledger := st.toLedger (rs.termsAt position st)
  have h_step : (∃ result, processPureWith verify rs.deploymentId rs st = .ok result) ↔
      ∃ es', runtimeStep (rs.config verify) rs.state position ledger = .ok es' := by
    unfold processPureWith
    cases h : runtimeStep (rs.config verify) rs.state position ledger <;>
      simp only [show runtimeStep { rs.config verify with deploymentId := rs.deploymentId } rs.state
        (rs.placeOf st) (st.toLedger (rs.termsAt (rs.placeOf st) st)) = _ from h] <;> simp
  have h_runs : (rs.outlook draws st).runs = true ↔
      trueDraw draws (position / Governance.slotsPerTurn) st.action = true ∧
        ∀ x ∈ actionAnswers (rs.config verify) rs.state position ledger, x.holds = true := by
    have h_same : actionAnswers (rs.config fun _ _ _ => false) rs.state position ledger =
      actionAnswers (rs.config verify) rs.state position ledger := rfl
    simp only [RuntimeState.outlook, Outlook.runs, h_direct, Bool.or_false, List.all_append, Bool.and_eq_true]
    refine and_congr ?_ (List.all_eq_true.trans (by rw [← h_same]))
    cases h : namedDraw? st.action <;> simp [position, trueDraw, h, ActionCheck.answer, Answer.of, ActionCheck.holds]
  rw [h_step, h_runs, runs_iff_answers _ _ _ _ ⟨_, _, _, _, rfl⟩, and_assoc]
  exact Iff.rfl

/-! ## The answer as JSON -/

/-- A list in brackets. -/
private def jsonList (items : List String) : String := "[" ++ ",".intercalate items ++ "]"

/-- A labelled value.  Numbers are strings, for they can be longer than a
    reader's. -/
private def jsonValue (label : String) (value : Option Nat) : String :=
  s!"\{\"label\":{label.quote},\"value\":{value.elim "null" (s!"\"{·}\"")}}"

/-- One condition. -/
private def jsonAnswer (a : Answer) : String :=
  s!"\{\"name\":{a.name.quote},\"text\":{a.text.quote},\"holds\":{a.holds},\"values\":" ++
    jsonList (a.values.map fun (l, v) => jsonValue l v) ++ ",\"change\":" ++
    jsonList (a.change.map fun (l, v) => jsonValue l (some v)) ++ "}"

/-- The answer that `knomosis serve` gives (docs/abi.md §8.2). -/
def Outlook.json (o : Outlook) : String :=
  s!"\{\"runs\":{o.runs},\"turn\":\"{o.turn}\",\"charge\":\"{o.charge}\",\"conditions\":" ++
    jsonList (o.answers.map jsonAnswer) ++ "}"

end Runtime
end LegalKernel
