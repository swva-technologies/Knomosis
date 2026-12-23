-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.VerifierAdmission — admission, decided from the
cells a bundle opens (Genesis Plan §15B; remediation plan AD.2a, AD.2b).

The terminal step computes what an admitted action does.  Whether the
action was admissible is a question about the pre-state too, and a
sequencer that logs one the runtime would refuse has published a false
root.  So the verifier has to answer it, from the opened cells and the
deployment's policy table.

There is one admission rule.  The verifier does not restate it: it
writes the opened cells into an empty state and asks the runtime's own
predicate about the result.  `admission_congr` is why that is sound:
the rule looks at the cells `admissionCells` names and at nothing else.
`verifierAdmissible_iff` states the result for a bundle: one that opens
the step's cells against the pre-root, whoever built it, gets the
runtime's own verdict.

The two bulk actions are outside: their preconditions read every balance
of a resource, and `FaultProofAdjudicable` excludes them.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.FaultProof.Terminate
import LegalKernel.Authority.PolicyTable
import LegalKernel.Runtime.Decide

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding (Action.fieldsBounded)

/-! ## Admission reads nothing else -/

/-- A balance after one write, at any cell. -/
private theorem getBalance_setBalance (s : State) (r r' : ResourceId) (a a' : ActorId)
    (v : Amount) :
    getBalance (setBalance s r a v) r' a' = if r = r' ∧ a = a' then v else getBalance s r' a' := by
  split
  · next h => obtain ⟨rfl, rfl⟩ := h; exact getBalance_setBalance_same s r a v
  · next h => exact getBalance_setBalance_other s r r' a a' v (by
      rcases Classical.em (r = r') with hr | hr
      · exact .inr fun ha => h ⟨hr, ha⟩
      · exact .inl hr)

/-- A law's precondition reads only the balances the action writes. -/
private theorem pre_congr {es es' : ExtendedState} {a : Action} {signer : ActorId}
    (h_adj : FaultProofAdjudicable a = true)
    (h : ∀ r x, CellTag.balance r x ∈ a.writeCells signer →
      getBalance es.base r x = getBalance es'.base r x) :
    (a.toTransition signer).pre es.base ↔ (a.toTransition signer).pre es'.base := by
  cases a with
  | distributeOthers => cases h_adj
  | proportionalDilute => cases h_adj
  | room a =>
    simp only [Action.toTransition]
    cases h_pay : a.payment? with
    | none => exact Iff.rfl
    | some p =>
      have h_cells := payment_cells h_pay signer
      simp only [Laws.transfer, Laws.AmountBounded, getBalance_setBalance,
        h _ _ (List.mem_append_left _ h_cells.1), h _ _ (List.mem_append_left _ h_cells.2)]
  | _ =>
    simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
      CellTag.balance.injEq, or_imp, forall_and, and_imp, forall_eq_apply_imp_iff,
      forall_eq] at h
    first
      | exact Iff.rfl
      | simp only [Action.toTransition, Laws.transfer, Laws.mint, Laws.burn, Laws.reward,
          Laws.deposit, Laws.withdraw, Laws.depositWithFee, Laws.reclaimAmmReserves,
          Laws.reserveSwap, Laws.reserveQuote,
          Laws.reserveQuoteDomainBounded, Laws.AmountBounded, getBalance_setBalance, h]

/-- Every action writes its signer's nonce and budget. -/
theorem signer_mem_writeCells (a : Action) (signer : ActorId) :
    CellTag.nonce signer ∈ a.writeCells signer ∧ CellTag.budget signer ∈ a.writeCells signer := by
  cases a <;> simp [Action.writeCells]

/-- **Admission is a function of the cells `admissionCells` names**: two
    states that hold the same there admit the same actions and pass the
    same budget gates. -/
theorem admission_congr {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray} {es es' : ExtendedState} {st : LedgerAction}
    {idx : Nat} (h_adj : FaultProofAdjudicable st.action = true)
    (h : ∀ t ∈ admissionCells st.action st.signer, cellDatum es t = cellDatum es' t) :
    (BridgeAdmissibleWith verify P d es st ↔ BridgeAdmissibleWith verify P d es' st) ∧
      stepGatesAdmit es st idx = stepGatesAdmit es' st idx := by
  have written {t : CellTag} (ht : t ∈ st.action.writeCells st.signer) :
      cellDatum es t = cellDatum es' t :=
    h t (List.mem_cons_of_mem _ (List.mem_append_left _ ht))
  have read {t : CellTag} (ht : t ∈ st.action.readCells st.signer) :
      cellDatum es t = cellDatum es' t :=
    h t (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
  have h_cost : es.actionCost = es'.actionCost := CellDatum.counter.inj (h _ List.mem_cons_self)
  have h_nonce : expectsNonce es st.signer = expectsNonce es' st.signer :=
    CellDatum.counter.inj (written (signer_mem_writeCells _ _).1)
  have budget {x : ActorId} (hx : CellTag.budget x ∈ st.action.writeCells st.signer) :
      es.budgets.balance x = es'.budgets.balance x := CellDatum.counter.inj (written hx)
  have h_key : es.registry[st.signer]? = es'.registry[st.signer]? :=
    CellDatum.key.inj (read List.mem_cons_self)
  have policy {x : ActorId} (hx : CellTag.localPolicy x ∈ st.action.readCells st.signer) :
      es.localPolicies.lookup x = es'.localPolicies.lookup x :=
    congrArg (·.getD .empty) (CellDatum.policy.inj (read hx))
  have h_policy := policy (List.mem_cons_of_mem _ List.mem_cons_self)
  have consumed {i : DepositId} (hi : CellTag.bridgeConsumed i ∈ st.action.writeCells st.signer) :
      es.bridge.consumed.contains i = es'.bridge.consumed.contains i := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, Std.TreeMap.contains_eq_isSome_getElem?,
      CellDatum.deposit.inj (written hi)]
  have disabled (hm : CellTag.bridgeAmmDisabled ∈ st.action.readCells st.signer) :
      es.bridge.ammDisabled = es'.bridge.ammDisabled := CellDatum.flag.inj (read hm)
  refine ⟨?_, ?_⟩
  · have h_auth : Authentic verify d es st ↔ Authentic verify d es' st := by
      unfold Authentic; rw [h_nonce, h_key]
    unfold BridgeAdmissibleWith AdmissibleWith localPolicyPermits
    rw [h_auth, h_policy, pre_congr h_adj fun r x hx => CellDatum.amount.inj (written hx)]
    refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr Iff.rfl
      (and_congr ?_ (and_congr ?_ Iff.rfl))))))
    · exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr'
        fun _ => forall_congr' fun h_act => by rw [consumed (by simp [h_act, Action.writeCells])]
    · exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr'
        fun _ => forall_congr' fun _ => forall_congr' fun h_act => by
          rw [consumed (by simp [h_act, Action.writeCells])]
    · exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h_act => by
        rw [CellDatum.key.inj (written (t := .registry _) (by simp [h_act, Action.writeCells]))]
    · exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr'
        fun _ => forall_congr' fun h_act => by
          rw [disabled (by simp [h_act, Action.readCells])]
    · exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr'
        fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h_act => by
          rw [disabled (by simp [h_act, Action.readCells])]
  · have h_width : widthGate st.action es = widthGate st.action es' := by
      have h_id : withdrawalIdFits st.action es.bridge.nextWdId
          = withdrawalIdFits st.action es'.bridge.nextWdId := by
        cases h_act : st.action with
        | withdraw =>
          rw [CellDatum.counter.inj
            (written (t := .bridgeNextWdId) (by simp [h_act, Action.writeCells]))]
        | _ => rfl
      have h_credit : budgetCreditFits st.action es.budgets.balance
          = budgetCreditFits st.action es'.budgets.balance := by
        unfold budgetCreditFits
        cases h_c : budgetCredit st.action with
        | none => rfl
        | some p => simp only [budget (mem_writeCells_budget_credited _ _ _ _ h_c)]
      unfold widthGate widthGateAt
      rw [h_id, h_credit]
    have h_topUp : topUpGate st.action st.signer es = topUpGate st.action st.signer es' := by
      unfold topUpGate
      split
      · next h_act =>
        unfold delegatedTopUpConsentBool
        rw [policy (by simp [h_act, Action.readCells])]
      · rfl
    have h_pays : (nextBudgets (st.cost es.actionCost) st.action st.signer es.budgets).isSome
        = (nextBudgets (st.cost es'.actionCost) st.action st.signer es'.budgets).isSome := by
      rw [Bool.eq_iff_iff, Option.isSome_iff_ne_none, Option.isSome_iff_ne_none, ne_eq, ne_eq,
        nextBudgets_eq_none_iff, nextBudgets_eq_none_iff, h_cost,
        budget (signer_mem_writeCells _ _).2]
    have h_rooms := (nextGovernance_congr (Governance.turnOf idx) st.action st.signer
      fun t ht => roomDatum_of_cellDatum (h t (List.mem_cons_of_mem _ ht))).1
    unfold stepGatesAdmit
    rw [h_width, h_topUp, h_pays, h_rooms]

/-! ## The verifier's check -/

/-- **Is the action admissible, by the opened cells and the policy table
    alone?**  The runtime's own rule, evaluated on the opened cells; a
    missing cell admits nothing. -/
def verifierAdmissible (verify : PublicKey → ByteArray → Signature → Bool) (T : PolicyTable)
    (d : ByteArray) (read : CellValueReader) (st : LedgerAction) (l2LogIndex : Nat) : Bool :=
  match openedState read (admissionCells st.action st.signer) with
  | none    => false
  | some es => FaultProofAdjudicable st.action &&
      decide (BridgeAdmissibleWith verify T.toPolicy d es st) && stepGatesAdmit es st l2LogIndex

/-- **On cells read from a state, the verifier's check is the runtime's
    admission** at that state. -/
theorem verifierAdmissible_of_reads
    (verify : PublicKey → ByteArray → Signature → Bool) (T : PolicyTable) (d : ByteArray)
    (es : ExtendedState) (st : LedgerAction) (idx : Nat) (read : CellValueReader)
    (h_adj : FaultProofAdjudicable st.action = true) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_read : ∀ t ∈ admissionCells st.action st.signer, read t = some (getCellValue es t)) :
    verifierAdmissible verify T d read st idx
      = decide (BridgeAdmissibleWith verify T.toPolicy d es st ∧ stepGatesAdmit es st idx = true) := by
  obtain ⟨es', h_opened, h_cells⟩ := openedState_of_reads es h_bounds read _ h_read
  obtain ⟨h_adm, h_gate⟩ := admission_congr (verify := verify) (P := T.toPolicy) (d := d) h_adj
    (idx := idx) h_cells
  unfold verifierAdmissible
  rw [h_opened]
  simp only [h_adj, Bool.true_and, h_gate, decide_eq_decide.mpr h_adm]
  simp [Bool.decide_and]

/-- An action the width gate refuses is admitted on neither side. -/
private theorem stepGatesAdmit_of_unbounded {st : LedgerAction} (es : ExtendedState)
    (idx : Nat) (h : ¬ Action.fieldsBounded st.action) : stepGatesAdmit es st idx = false := by
  simp [stepGatesAdmit, widthGate, widthGateAt, h]

/-- **The verifier admits exactly what the runtime admits.**  Whatever
    bundle a responder submits, if it opens the step's cells against the
    true pre-root, the check on its values and the policy table is the
    runtime's admission at that state.

    `verifierPreimages` names the responder's own strings, so getting a
    different verdict exhibits a collision inside that finite set. -/
@[headline "AD" "The verifier admits what the runtime admits"]
theorem verifierAdmissible_iff {H : ByteArray → ByteArray} (hH : Hash32 H)
    (verify : PublicKey → ByteArray → Signature → Bool) (T : PolicyTable) (d : ByteArray)
    (es : ExtendedState) (st : LedgerAction) (idx : Nat) (b : MultiBundle)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (verifierPreimages H es st b) (cutHash H))
    (h_adj : FaultProofAdjudicable st.action = true)
    (h_ok : bundleShapeOk H (commitExtendedStateWith H es) st.action st.signer b = true) :
    verifierAdmissible verify T d (bundleValueAt b) st idx = true ↔
      BridgeAdmissibleWith verify T.toPolicy d es st ∧ stepGatesAdmit es st idx = true := by
  by_cases h_action : Action.fieldsBounded st.action
  case neg =>
    unfold verifierAdmissible
    cases openedState (bundleValueAt b) (admissionCells st.action st.signer) <;>
      simp [stepGatesAdmit_of_unbounded _ _ h_action]
  obtain ⟨h_src, h_read⟩ := bundleReads_of_shapeOk hH es st b h_wf h_bounds h_action h_cf h_ok
  have h_inj := (stepCells_keyInjective es st _ h_wf h_action (bundleNextWdId_lt b)
    (collisionFreeOn_stepCells h_cf)).mono fun _ => List.mem_append_left _
  rw [h_src] at h_inj
  rw [verifierAdmissible_of_reads verify T d es st idx _ h_adj h_bounds fun t ht =>
    h_read t (mem_multiFrontierOf_of_admissionCells es st h_inj t ht), decide_eq_true_iff]

end FaultProof
end LegalKernel
