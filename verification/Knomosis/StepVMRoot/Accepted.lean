-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Rest

/-!
Knomosis.StepVMRoot.Accepted: what a bundle that the specification accepts
has, which is all that the contract looks for before it answers (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

section Balances

variable {read : BalanceReader} {plan : List ((ResourceId × ActorId) × Nat)}

/-- A movement of money looks at both balances. -/
theorem transfer_needs {r : ResourceId} {a b : ActorId} {v : Nat} (h : deriveTransferBalances read r a b v = some plan) :
    (∃ x, read r a = some x) ∧ ∃ y, read r b = some y := by
  unfold deriveTransferBalances at h
  cases h1 : read r a <;> cases h2 : read r b <;> simp_all

/-- A withdrawal looks at its balance. -/
theorem withdraw_needs {r : ResourceId} {a : ActorId} {v : Nat} (h : deriveWithdrawBalance read r a v = some plan) : ∃ x, read r a = some x := by
  unfold deriveWithdrawBalance at h
  cases h1 : read r a <;> simp_all

/-- And a deposit. -/
theorem deposit_needs {r : ResourceId} {a : ActorId} {v : Nat} (h : deriveDepositBalance read r a v = some plan) : ∃ x, read r a = some x := by
  unfold deriveDepositBalance at h
  cases h1 : read r a <;> simp_all

/-- A deposit with a fee looks at three. -/
theorem fee_needs {r : ResourceId} {a b c : ActorId} {u p q : Nat} (h : deriveDepositWithFeeBalances read r a b u p q c = some plan) :
    (∃ x, read r a = some x) ∧ (∃ x, read r b = some x) ∧ ∃ x, read r c = some x := by
  unfold deriveDepositWithFeeBalances at h
  cases h1 : read r a <;> cases h2 : read r b <;> cases h3 : read r c <;> simp_all

/-- A payment to several looks at every balance. -/
theorem payOut_needs {r : ResourceId} {payer x : ActorId} {cs : Laws.Credits} (h : derivePayOutBalances read r payer cs = some plan)
    (hx : x ∈ payer :: cs.map Prod.fst) : ∃ v, read r x = some v := by
  unfold derivePayOutBalances at h
  dsimp only at h
  split at h
  · next ha => exact Option.isSome_iff_exists.1 (List.all_eq_true.1 ha x hx)
  · exact nomatch h

/-- **A plan needs each balance that the action writes.** -/
theorem plan_needs {a : Action} {signer : ActorId} {id : Nat} {r : ResourceId} {u : ActorId}
    (h : plannedBalances read a signer = some plan) (hm : .balance r u ∈ tailCells a signer id) : ∃ v, read r u = some v := by
  unfold tailCells at hm
  unfold plannedBalances at h
  cases a with
  | room a =>
    rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> simp [Action.writeCells, RoomAction.writeCells] at hm
    all_goals
      have h := transfer_needs h
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.1
      · exact h.2
  | deal a =>
    simp only [Action.writeCells, DealAction.writeCells, List.append_nil, List.append_assoc, List.mem_append] at hm
    have hp : .balance r u ∈ paymentCells (a.payment? signer) := by
      rcases hm with hm | hm | hm
      · exact hm
      · cases a <;> simp [DealAction.writes] at hm
      · simp at hm
    cases e : a.payment? signer with
    | none => rw [e] at hp; exact absurd hp List.not_mem_nil
    | some p =>
      obtain ⟨r', payer, cs⟩ := p
      simp only [e] at h
      rw [e] at hp
      obtain ⟨y, hy, e'⟩ := List.mem_map.1 hp
      obtain ⟨rfl, rfl⟩ := CellTag.balance.inj e'
      exact payOut_needs h hy
  | swap a =>
    cases a <;> simp [Action.writeCells, SwapAction.writeCells] at hm <;> have h := transfer_needs h <;>
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first | exact h.1 | exact h.2
  | agent a =>
    cases a <;> simp [Action.writeCells, AgentAction.writeCells, paymentCells, Agents.AgentAction.payment?,
      SwapAction.writeCells, Action.lawWrites] at hm <;> have h := transfer_needs h <;>
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first | exact h.1 | exact h.2
  | _ =>
    simp [Action.writeCells] at hm
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := hm; first | exact withdraw_needs h | exact deposit_needs h)
      | (have h := transfer_needs h; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact h.1 | exact h.2)
      | (have h := fee_needs h; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact h.1 | exact h.2.1 | exact h.2.2)

end Balances

variable {ctx : Env} {o : U256} {n : Nat} {tag : Nat → CellTag} {st : LedgerAction} {id : Nat} {b : MultiBundle}

/-- The bundle's balances are read as the contract reads them. -/
theorem reader_balance (r : ResourceId) (u : ActorId) :
    bundleBalanceReader b r u = (bundleValueAt b (.balance r u)).bind fun v => amountOf v.data.toList := by
  unfold bundleBalanceReader amountOf
  cases bundleValueAt b (.balance r u) <;> rfl

/-- What the balance in place `j` of an action's cells held before it, and nothing where there is none. -/
def heldAt (read : BalanceReader) (a : Action) (signer : ActorId) (id j : Nat) : Nat :=
  match (tailCells a signer id)[j]? with
  | some (.balance r u) => (read r u).getD 0
  | _ => 0

/-- An opened balance is one of the action's. -/
theorem balance_is (O : Opening ctx o n tag (bundleValueAt b)) {j v : Nat} (hj : j < 4) :
    BalanceIs ctx o n ((verifierCells st id).map rawOf) j v ↔
      (match (tailCells st.action st.signer id)[j]? with
        | some (.balance r u) => bundleBalanceReader b r u = some v
        | _ => v = 0) := by
  have htail {t : CellTag} (h : (tailCells st.action st.signer id)[j]? = some t) : (verifierCells st id)[j + 1]? = some t := by
    unfold verifierCells
    rw [write_cells, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
    exact h
  unfold BalanceIs
  rw [List.getElem?_map]
  cases h : (verifierCells st id)[j + 1]? with
  | none =>
    have : (tailCells st.action st.signer id)[j]? = none := by
      cases h' : (tailCells st.action st.signer id)[j]? with
      | none => rfl
      | some t => exact nomatch h.symm.trans (htail h')
    rw [this]; rfl
  | some t =>
    by_cases ht : ∃ r u, t = .balance r u
    · obtain ⟨r, u, rfl⟩ := ht
      rw [early_balance hj h]
      refine (Iff.of_eq (ite_eq_left rfl)).trans ?_
      show _ ↔ bundleBalanceReader b r u = some v
      rw [reader_balance]
      exact O.balance
    · have hk : t.kindIndex.toU256 ≠ 0 := by
        have hs := kindIndex_small t
        intro e
        have e := congrArg U256.toNat e
        rw [toNat_word (by omega)] at e
        cases t <;> simp [CellTag.kindIndex, LegalKernel.Authority.RecordKey.kind, LegalKernel.Authority.LawKey.kind] at e ht
        all_goals exact absurd e (by decide +kernel)
      have : (match (tailCells st.action st.signer id)[j]? with
          | some (.balance r u) => bundleBalanceReader b r u = some v
          | _ => v = 0) = (v = 0) := by
        split
        · next r u h' => exact absurd ⟨r, u, Option.some.inj (h.symm.trans (htail h'))⟩ ht
        · rfl
      rw [this]
      exact Iff.of_eq (ite_eq_right hk)

/-- **The balances that the contract finds are those of the bundle.** -/
theorem balances_are (O : Opening ctx o n tag (bundleValueAt b)) {v : Nat → Nat} (hv : ∀ j < 4, v j < 2 ^ 256) :
    BalancesAre ctx o n ((verifierCells st id).map rawOf) v ↔
      (∀ r u, .balance r u ∈ tailCells st.action st.signer id → ∃ v, bundleBalanceReader b r u = some v) ∧
      ∀ j < 4, v j = heldAt (bundleBalanceReader b) st.action st.signer id j := by
  have key {j v : Nat} (hj : j < 4) : BalanceIs ctx o n ((verifierCells st id).map rawOf) j v ↔
      (∀ r u, (tailCells st.action st.signer id)[j]? = some (.balance r u) → ∃ v, bundleBalanceReader b r u = some v) ∧
        v = heldAt (bundleBalanceReader b) st.action st.signer id j := by
    rw [balance_is O hj]
    unfold heldAt
    split
    · next r u h =>
      rw [h]
      constructor
      · intro e; refine ⟨fun r' u' e' => ?_, by rw [e]; rfl⟩
        cases e'; exact ⟨v, e⟩
      · rintro ⟨h1, rfl⟩
        obtain ⟨v, e⟩ := h1 r u rfl
        rw [e]; rfl
    · next h => exact ⟨fun e => ⟨fun r u h' => absurd h' (h r u), e⟩, fun e => e.2⟩
  constructor
  · intro h
    refine ⟨fun r u hm => ?_, fun j hj => ((key hj).1 (h j hj).2).2⟩
    obtain ⟨j, hj, e⟩ := writes_balance (st := st) (id := id) (by rw [write_cells]; exact List.mem_cons_of_mem _ hm)
    exact ((key hj).1 (h j hj).2).1 r u e
  · rintro ⟨h, h0⟩ j hj
    exact ⟨hv j hj, (key hj).2 ⟨fun r u e => h r u (List.mem_iff_getElem?.2 ⟨_, e⟩), h0 j hj⟩⟩

/-- Each of them has a value. -/
theorem mapM_needs {α β : Type} {f : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | a :: l, ys, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, h1, ys', h2, -⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, h1⟩
    · exact mapM_needs h2 x hx

/-- **What an accepted bundle has**: a plan, and a value for each written cell, where the values fit. -/
theorem accepted {H : ByteArray → ByteArray} {pre r : StateCommit} {position : Nat}
    (h : verifierPostRootMultiWith H pre st position b = some r)
    (hinj : KeyInjectiveOn H (verifierCells st (bundleNextWdId b))) :
    bundleShapeOk H pre st b = true ∧
    (bundleWidthGate st b = true → ∃ plan, plannedBalances (bundleBalanceReader b) st.action st.signer = some plan ∧
      ∀ t ∈ verifierWriteCells st (bundleNextWdId b), ∃ v, derivedCellValue (bundleValueAt b) st position plan t = some v) := by
  unfold verifierPostRootMultiWith at h
  split at h
  next hc =>
    refine ⟨hc, fun hg => ?_⟩
    rw [hg] at h
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨plan, h3, post, h4, -⟩ := h
    refine ⟨plan, h3, fun t ht => ?_⟩
    have hm : t ∈ multiFrontierOf H st (bundleNextWdId b) :=
      mem_frontierOf_of_mem _ hinj t (List.mem_append_left _ ht)
    obtain ⟨y, hy⟩ := mapM_needs h4 t hm
    obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 hy
    unfold postCellValue at hv
    rw [ite_eq_left ht] at hv
    exact ⟨v, hv⟩
  next => cases h

/-- **The width gate**, on the contract's side. -/
theorem gate_iff {v1 v2 : Nat} (hw : InWords st.action) (O : Opening ctx o n tag (bundleValueAt b))
    (hB : Budgets ctx o n (buyerOf st.action).toNat (budgetCreditTotal st.action) st.terms.poster.toNat st.terms.pay
      (Checked st.action (bundleNextDeposit b) (bundleNextWdId b)) v1 v2) :
    bundleWidthGate st b = true ↔ AllFit (Checked st.action (bundleNextDeposit b) (bundleNextWdId b)) (buyerOf st.action).toNat
      (budgetCreditTotal st.action) st.terms.poster.toNat st.terms.pay v1 v2 ∧ Holdable st.action := by
  have hlt (u : ActorId) : ((bundleValueAt b (.budget u)).bind decodeNatCellValue).getD 0 < 2 ^ 64 := by
    cases h : (bundleValueAt b (.budget u)).bind decodeNatCellValue with
    | none => decide
    | some c => obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.1 h; exact decodeNatCellValue_lt h
  have e : bundleWidthGate st b = true ↔ Fitting st.action (bundleNextDeposit b) (bundleNextWdId b) ∧
      budgetCreditFits st (fun x => ((bundleValueAt b (.budget x)).bind decodeNatCellValue).getD 0) = true := by
    unfold bundleWidthGate widthGateAt Fitting
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rw [e, fitting_iff hw, and_right_comm]
  unfold AllFit
  refine and_congr_left fun _ => and_congr_right fun hw => ?_
  exact credits_fit hlt (fun h1 h2 h3 => O.counted (hB.buyer hw h1 h2 h3)) (fun h1 h2 h3 h4 => O.counted (hB.poster hw h1 h2 h3 h4))

end Knomosis.StepVMRoot
