-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.WriteTags

/-!
Knomosis.StepVMRoot.Post: the value that the contract gives a written cell is
the one that the specification derives (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

variable {ctx : CallContext} {Q : Res → Prop} {m m0 : Memory} {s : List U256} {o a d q ret : U256} {n i : Nat}
  {tag : Nat → CellTag} {read : CellValueReader} {st : LedgerAction}

/-- Whether the signer has signed it. -/
def Signed (st : LedgerAction) : Prop := match st.origin with | .signed .. => True | .queued | .deposited => False

/-- A budget grows by no more than its credits. -/
theorem movedBudget_le {c t tg recipient units signer charge poster pay : Nat} :
    movedBudget c t tg recipient units signer charge poster pay ≤
      t + (if tg = recipient then units else 0) + (if tg = poster then pay else 0) := by
  unfold movedBudget
  by_cases h : charge ≤ c + (if recipient = signer then units else 0)
  · rw [ite_eq_left h]; exact Nat.sub_le ..
  · rw [ite_eq_right h]; exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)

/-- Where a withdrawal names its recipient. -/
theorem recipient_at {r : ResourceId} {x : ActorId} {v fee : Nat} {rcp : Bridge.EthAddress} :
    ((fieldsOf (.withdraw r x v rcp fee)).drop 48).take 20 = (Bridge.EthAddress.toBytes rcp).data.toList := by
  have h : Has (fieldsOf (.withdraw r x v rcp fee)) 48 (Bridge.EthAddress.toBytes rcp).data.toList := by has
  have e : (Bridge.EthAddress.toBytes rcp).data.toList.length = 20 := by
    rw [Array.length_toList]; exact Bridge.EthAddress.toBytes_size rcp
  unfold Has at h
  rwa [e] at h

/-- **A balance's.** -/
theorem value_balance {id f0 f p qc r fits applies acc units sg sum po py l : Nat} {pos : U256} {plan : List ((ResourceId × ActorId) × Nat)}
    {bal : Nat → Nat} {rs : Nat → List UInt8} {ps : Nat} (O : Opening ctx o n tag read)
    (P : Planned m0 m f0 p f r (bal 0) (bal 1) (bal 2) fits applies acc units sg sum po py rs)
    (hc : ListAt m f qc ((verifierCells st id).map rawOf)) (hcells : ((verifierCells st id).map rawOf).length < 2 ^ 20)
    (hbounded : ∀ t ∈ verifierCells st id, t.KeyBounded) (hf0 : Free m0 f0) (hf : f + 2 ^ 34 < 2 ^ 64) (hn : n < 2 ^ 20) (hi : i < n)
    (hfi : ¬ Fine ctx o i → ∀ z, Q (.reverted z)) (hbal : ∀ j < 3, bal j < 2 ^ 256)
    (hplan : ∀ j < 3, ∀ r u, (tailCells st.action st.signer id)[j]? = some (.balance r u) →
      plannedBalanceAt plan r u = some (bal j)) {r' : ResourceId} {u : ActorId} (htag : tag i = .balance r' u)
    (ht : .balance r' u ∈ verifierWriteCells st id)
    (hsome : ∀ v, derivedCellValue read st ps plan (.balance r' u) = some v → Gives Q m f s v.data.toList) :
    Derives ctx Q 0 l d pos qc.toU256 a o n i p.toU256 ret s m := by
  have hraw := O.raw i hi
  rw [htag] at hraw
  obtain ⟨j0, hj0, h0⟩ := writes_balance ht
  have hgive {j : Nat} (hj : j < 3) (e : (tailCells st.action st.signer id)[j]? = some (.balance r' u)) :
      Gives Q m f s (encodeAmount (bal j)) :=
    hsome ⟨(encodeAmount (bal j)).toArray⟩ (by
      show (plannedBalanceAt plan r' u).map _ = _; rw [hplan j hj r' u e]; rfl)
  refine derive_balance (cells := (verifierCells st id).map rawOf) P hc hcells (congrArg Prod.fst hraw)
    (congrArg (fun c : Raw => c.2.1) hraw) (congrArg (fun c : Raw => c.2.2) hraw) hf0 hf hn hi
    hfi (hbal 0 (by omega)) (hbal 1 (by omega)) (hbal 2 (by omega)) (fun j hj hl e => ?_) (fun h => ?_)
  · rw [List.getElem_map] at e
    rw [List.length_map] at hl
    have e1 := rawOf_inj (u := .balance r' u) (hbounded _ (List.getElem_mem hl)) (balance_bounded r' u) e
    have e2 := early_balance hj ((List.getElem?_eq_getElem hl).trans (congrArg some e1))
    have := hgive hj e2
    rwa [show (if j = 0 then bal 0 else if j = 1 then bal 1 else bal 2) = bal j by
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      all_goals rfl]
  · obtain ⟨hl, e0⟩ := List.getElem?_eq_some_iff.1 h0
    have hv : verifierCells st id = .budget st.terms.poster :: (tailCells st.action st.signer id ++ st.action.readCells st.signer) := by
      unfold verifierCells; rw [write_cells]; rfl
    have hj' : j0 + 1 < ((verifierCells st id).map rawOf).length := by
      rw [List.length_map, hv, List.length_cons, List.length_append]; omega
    have e1 : (verifierCells st id)[j0 + 1]? = some (.balance r' u) := by
      rw [hv, List.getElem?_cons_succ, List.getElem?_append_left hl]; exact h0
    have e2 : ((verifierCells st id).map rawOf)[j0 + 1] = rawOf (.balance r' u) := by
      rw [List.getElem_map]; exact congrArg rawOf (List.getElem?_eq_some_iff.1 e1).2
    exact absurd e2 (h j0 hj0 hj')

/-- The signer has a next nonce, where the cell is its nonce.  A counter has 8 bytes; no account signs
2 ^ 64 times. -/
def NonceFits (read : CellValueReader) (st : LedgerAction) (t : CellTag) : Prop :=
  t = .nonce st.signer → Signed st → ∀ c, (read t).bind decodeNatCellValue = some c → c + 1 < 2 ^ 64

/-- **The value of a written cell.** -/
theorem value_of {id pos f0 f p qc r fits applies : Nat} {plan : List ((ResourceId × ActorId) × Nat)} {bal : Nat → Nat}
    {rs : Nat → List UInt8} (O : Opening ctx o n tag read)
    (hA : ActionIn ctx a (kindOf st.action) d (fieldsOf st.action) st.signer.toNat st.terms.charge st.terms.poster.toNat st.terms.pay)
    (hs1 : Signed st → wordOf ctx (a + Nat.toU256 96).toNat = yes False)
    (hs2 : ¬ Signed st → wordOf ctx (a + Nat.toU256 96).toNat = yes True)
    (P : Planned m0 m f0 p f r (bal 0) (bal 1) (bal 2) fits applies (buyerOf st.action).toNat (budgetCreditTotal st.action)
      st.signer.toNat (st.terms.charge + budgetSold st.action) st.terms.poster.toNat st.terms.pay rs)
    (hc : ListAt m f qc ((verifierCells st id).map rawOf)) (hf0 : Free m0 f0) (hf : f + 2 ^ 35 < 2 ^ 64)
    (hn : n < 2 ^ 20) (hi : i < n) (hcd : ctx.calldata.length < 2 ^ 32)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (hw : InWords st.action) (hsum : st.terms.charge + budgetSold st.action < 2 ^ 256) (hpay : st.terms.pay < 2 ^ 64)
    (hunits : budgetCreditTotal st.action < 2 ^ 64) (hbal : ∀ j < 3, bal j < 2 ^ 256)
    (hroom : ∀ u t, (read (.budget u)).bind decodeNatCellValue = some t →
      t + budgetCreditTo st.action u + st.terms.payTo u < 2 ^ 64)
    (hid : (∃ r x v rcp fee, st.action = .withdraw r x v rcp fee) →
      (read .bridgeNextWdId).bind decodeNatCellValue = some id ∧ id + 1 < 2 ^ 64)
    (hsums : ∀ x u p dep q, st.action = .depositWithFee x u p dep q → u + p < 2 ^ 256)
    (hpos : pos < 2 ^ 64)
    (hlast : NonceFits read st (tag i))
    (hplan : ∀ j < 3, ∀ r u, (tailCells st.action st.signer id)[j]? = some (.balance r u) →
      plannedBalanceAt plan r u = some (bal j))
    (hcells : ((verifierCells st id).map rawOf).length < 2 ^ 20) (hbounded : ∀ t ∈ verifierCells st id, t.KeyBounded)
    (ht : tag i ∈ verifierWriteCells st id)
    (hrec : 15 ≤ (tag i).kindIndex → derivedCellValue read st pos plan (tag i) = some ⟨(rs ((tag i).kindIndex - 15)).toArray⟩)
    (hsome : ∀ v, derivedCellValue read st pos plan (tag i) = some v → Gives Q m f s v.data.toList)
    (hnone : derivedCellValue read st pos plan (tag i) = none → ∀ z, Q (.reverted z)) :
    Enter prog ctx 174 ⟨i.toU256 :: qc.toU256 :: o :: n.toU256 :: a :: pos.toU256 :: p.toU256 :: ret :: s, m⟩ Q := by
  have hf' := P.grown.free
  have hfi : ¬ Fine ctx o i → ∀ z, Q (.reverted z) := fun h z => hr (fun h' => h (h' i hi)) z
  refine derive_kind (by omega) hi hfi hA fun _ => ?_
  have hraw := O.raw i hi
  have hval := O.value i hi
  have ek : kindAt ctx o i = (rawOf (tag i)).1 := congrArg Prod.fst hraw
  have ex : keyAAt ctx o i = (rawOf (tag i)).2.1 := congrArg (fun c : Raw => c.2.1) hraw
  have ey : keyBAt ctx o i = (rawOf (tag i)).2.2 := congrArg (fun c : Raw => c.2.2) hraw
  by_cases h15 : 15 ≤ (tag i).kindIndex
  · rw [ek]
    exact derive_record h15 (by cases tag i <;> simp [CellTag.kindIndex]) P (hsome _ (hrec h15))
  generalize htag : tag i = t at *
  rw [ek]
  cases t with
  | room | role | proposal | vote | swapPool | swapRound | swapOrder => exact absurd h15 (by simp [CellTag.kindIndex])
  | balance r u =>
    exact value_balance O P hc hcells hbounded hf0 (by omega) hn hi hfi hbal hplan htag ht hsome
  | nonce u =>
    obtain rfl := writes_nonce ht
    have hd : derivedCellValue read st pos plan (.nonce st.signer) = deriveNonceCellValue st ⟨(valueAt ctx o i).toArray⟩ := by
      show (read _).bind _ = _; rw [hval]; rfl
    by_cases hs : Signed st
    · have hd' : deriveNonceCellValue st ⟨(valueAt ctx o i).toArray⟩ = deriveCounterCellValue ⟨(valueAt ctx o i).toArray⟩ := by
        unfold deriveNonceCellValue; unfold Signed at hs; split <;> simp_all
      refine derive_counter (.inr ⟨rfl, hs1 hs⟩) hf' (by omega) (by omega) hi hfi hcd (fun h => ?_) fun c h1 h2 => ?_
      · cases e : decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ with
        | none => exact hnone (by rw [hd, hd', deriveCounterCellValue, e]; rfl)
        | some c => exact absurd e (h c (hlast rfl hs c (by rw [hval]; exact e)))
      · exact hsome _ (by rw [hd, hd', deriveCounterCellValue, h2]; rfl)
    · have hd' : deriveNonceCellValue st ⟨(valueAt ctx o i).toArray⟩ = some ⟨(valueAt ctx o i).toArray⟩ := by
        unfold deriveNonceCellValue; unfold Signed at hs; split <;> simp_all
      exact derive_nonce (hs2 hs) hf' (by omega) (by omega) hi hfi hcd (hsome _ (hd.trans hd'))
  | budget u =>
    have hbs := @Opening.budget _ _ _ _ _ O st.signer
    have hbu := @Opening.budget _ _ _ _ _ O u
    have hd : derivedCellValue read st pos plan (.budget u) = (read (.budget st.signer)).bind fun x =>
        (read (.budget u)).bind fun y => deriveBudgetCellValue x y st u := rfl
    have hd' {c t} (h1 : BudgetHeld ctx o n st.signer.toNat c) (h2 : BudgetHeld ctx o n u.toNat t) :
        derivedCellValue read st pos plan (.budget u) = some (natCellValue (movedBudget c t u.toNat (buyerOf st.action).toNat
          (budgetCreditTotal st.action) st.signer.toNat (st.terms.charge + budgetSold st.action) st.terms.poster.toNat st.terms.pay)) := by
      obtain ⟨v1, e1, e1'⟩ := Option.bind_eq_some_iff.1 (hbs.1 h1)
      obtain ⟨v2, e2, e2'⟩ := Option.bind_eq_some_iff.1 (hbu.1 h2)
      rw [hd, e1, e2, ← derive_moved]
      show deriveBudgetCellValue v1 v2 st u = _
      unfold deriveBudgetCellValue
      rw [e1', e2']; rfl
    refine derive_budget (tg := u.toNat) (sg := 0) hA P hf0 hunits (buyerOf st.action).toNat_lt hsum hf hn hi hcd hr ?_ u.toNat_lt
      st.terms.poster.toNat_lt hpay ((O.first (budget_bounded u)).2 ⟨hi, htag⟩) (fun h => hnone ?_) (fun h => hnone ?_)
      (fun c t h1 h2 => ?_) fun c t h1 h2 => hsome _ (hd' h1 h2)
    · exact ex
    · rw [hd]
      cases e : read (.budget st.signer) with
      | none => rfl
      | some v =>
        have : decodeNatCellValue v = none := Option.eq_none_iff_forall_ne_some.2 fun c hc' => h c (hbs.2 (by rw [e]; exact hc'))
        show (read (.budget u)).bind _ = none
        cases read (.budget u) with
        | none => rfl
        | some w => show deriveBudgetCellValue v w st u = none; unfold deriveBudgetCellValue; rw [this]; rfl
    · rw [hd]
      cases read (.budget st.signer) with
      | none => rfl
      | some v =>
        show (read (.budget u)).bind _ = none
        cases e : read (.budget u) with
        | none => rfl
        | some w =>
          have : decodeNatCellValue w = none := Option.eq_none_iff_forall_ne_some.2 fun c hc' => h c (hbu.2 (by rw [e]; exact hc'))
          show deriveBudgetCellValue v w st u = none
          unfold deriveBudgetCellValue
          cases decodeNatCellValue v with
          | none => rfl
          | some => rw [this]; rfl
    · have := hroom u t (hbu.1 h2)
      rw [credit_to, pay_to] at this
      exact Nat.lt_of_le_of_lt movedBudget_le this
  | registry u =>
    obtain ⟨key, ha⟩ := writes_registry ht
    refine derive_registry hA hf' (by omega) hcd (fun _ => ?_) (fun h => absurd h ?_)
    · have := hsome (deriveRegistryCellValue key) (by rw [derivedCellValue, ha])
      rw [ha]; exact this
    · rw [ha]
      simp only [fieldsOf, actionFieldsForL1, ByteArray.data_append, Array.toList_append, List.length_append,
        show ∀ v, (uint64BE v).data.toList.length = 8 from fun _ => rfl]
      omega
  | localPolicy u =>
    refine derive_policy hA hf' (by omega) hcd ?_
    rcases writes_policy ht with ⟨p, ha⟩ | ha
    · have := hsome (deriveDeclaredPolicyCellValue p) (by rw [derivedCellValue, ha])
      rw [ha]; exact this
    · have := hsome deriveRevokedPolicyCellValue (by rw [derivedCellValue, ha])
      rw [ha]; exact this
  | bridgeConsumed dep =>
    rcases writes_consumed ht with ⟨r, x, v, ha⟩ | ⟨x, u, p', q', ha⟩
    · rw [ha] at hw
      refine derive_consumed (r := r.toNat) (x := v) hA hf' (by omega) r.toNat_lt hw.2.2.1 (fun _ => ?_) (fun h => absurd ?_ h) ?_
      · rw [ha]; exact ⟨by has, by has⟩
      · rw [ha]; rfl
      · exact hsome (deriveConsumedCellValue { resource := r, amount := v }) (by rw [derivedCellValue, ha])
    · rw [ha] at hw
      refine derive_consumed (r := 0) (x := u + p') hA hf' (by omega) (by omega) (hsums x u p' dep q' ha) (fun h => absurd h ?_)
        (fun _ => ⟨u, p', ?_, ?_, rfl, rfl⟩) ?_
      · rw [ha]; exact of_decide_eq_true rfl
      · rw [ha]; has
      · rw [ha]; has
      · exact hsome (deriveConsumedCellValue { resource := 0, amount := u + p' }) (by rw [derivedCellValue, ha])
  | bridgePending w =>
    obtain ⟨rfl, r, x, v, rcp, fee, ha⟩ := writes_pending ht
    obtain ⟨-, hid'⟩ := hid ⟨r, x, v, rcp, fee, ha⟩
    rw [ha] at hw
    refine derive_pending (r := r.toNat) (x := v) (y := fee) (ps := pos) (id := w) hA hf' (by omega) r.toNat_lt hw.2.2.1 hw.2.2.2 (by omega) hi hfi
      ex (fun h => absurd ⟨hpos, by omega⟩ h) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · rw [ha]; long
    · rw [ha]; has
    · rw [ha]; has
    · rw [ha]; has
    · have := hsome _ (show derivedCellValue read st pos plan (.bridgePending w) = some (derivePendingCellValue
        { resource := r, recipient := rcp, amount := v, maxFee := fee, position := pos, wdId := w }) by rw [derivedCellValue, ha])
      have e : ((fieldsOf st.action).drop 48).take 20 = (Bridge.EthAddress.toBytes rcp).data.toList := by
        rw [ha]; exact recipient_at
      rw [e]
      exact this
  | bridgeNextWdId =>
    obtain ⟨h1, h2⟩ := hid (writes_counter ht)
    have hd : decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = some id := by rw [hval] at h1; exact h1
    refine derive_counter (.inl rfl) hf' (by omega) (by omega) hi hfi hcd (fun h => absurd hd (h id h2)) fun c _ h3 => ?_
    obtain rfl := Option.some.inj (hd.symm.trans h3)
    exact hsome _ (by rw [derivedCellValue, hval]; show deriveCounterCellValue _ = _; rw [deriveCounterCellValue, hd]; rfl)

/-- The contract refuses the last nonce. -/
theorem last_nonce {pos p qc : Nat} {f : Nat} (O : Opening ctx o n tag read)
    (hA : ActionIn ctx a (kindOf st.action) d (fieldsOf st.action) st.signer.toNat st.terms.charge st.terms.poster.toNat st.terms.pay)
    (hs1 : Signed st → wordOf ctx (a + Nat.toU256 96).toNat = yes False)
    (hf' : Free m f) (hf : f + 2 ^ 35 < 2 ^ 64) (hn : n < 2 ^ 20) (hi : i < n) (hcd : ctx.calldata.length < 2 ^ 32)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z)) (hlast : ¬ NonceFits read st (tag i)) (hrev : ∀ z, Q (.reverted z)) :
    Enter prog ctx 174 ⟨i.toU256 :: qc.toU256 :: o :: n.toU256 :: a :: pos.toU256 :: p.toU256 :: ret :: s, m⟩ Q := by
  have hfi : ¬ Fine ctx o i → ∀ z, Q (.reverted z) := fun h z => hr (fun h' => h (h' i hi)) z
  refine derive_kind (by omega) hi hfi hA fun _ => ?_
  unfold NonceFits at hlast
  simp only [Classical.not_imp, not_forall] at hlast
  obtain ⟨ht, hs, c, hc, hlast⟩ := hlast
  have ek : kindAt ctx o i = (rawOf (tag i)).1 := congrArg Prod.fst (O.raw i hi)
  rw [O.value i hi] at hc
  rw [ek, ht]
  refine derive_counter (.inr ⟨rfl, hs1 hs⟩) hf' (by omega) (by omega) hi hfi hcd (fun _ => hrev) fun c' h1 h2 => ?_
  have e := Option.some.inj (Eq.trans (Eq.symm hc) h2)
  omega

end Knomosis.StepVMRoot
