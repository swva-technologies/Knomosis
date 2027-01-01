-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Accepted
import Knomosis.StepVMRoot.Reply
import Knomosis.StepVMRoot.ActFits
import Knomosis.Opened

/-!
Knomosis.StepVMRoot.Whole: the step contract from its opened cells to its
answer is the specification's verifier (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.Deals LegalKernel.FaultProof.StepVMCoherence
open Knomosis.Opened (Canon opened_read opened_of)

/-- **The call data can be read**: every opened cell and the proof lie in them as the ABI says, there are at
most 32 cells with the witnesses, and the counters that the contract raises are counters with room. -/
structure Readable (ctx : CallContext) (o pf : U256) (n : Nat) (st : LedgerAction) (b : MultiBundle) : Prop where
  /-- Each opened cell. -/
  fine : ∀ i < n, Fine ctx o i
  /-- The proof's gaps. -/
  gaps : InData ctx pf pf 0
  /-- Its siblings. -/
  siblings : InData ctx pf (sibsHead pf) 5
  /-- Its witnesses. -/
  witnesses : InData ctx pf (witsHead pf) 6
  /-- How many. -/
  short : n + (lenOf ctx pf (witsHead pf)).toNat ≤ 32
  /-- A deposit finds the counter of deposits. -/
  deposits : kindOf st.action = 13 ∨ kindOf st.action = 19 → ∃ c, (bundleValueAt b .bridgeNextDeposit).bind decodeNatCellValue = some c
  /-- A withdrawal finds the counter of withdrawals. -/
  withdrawals : kindOf st.action = 14 → ∃ c, (bundleValueAt b .bridgeNextWdId).bind decodeNatCellValue = some c
  /-- The signer has a next nonce, where the step gives it one. -/
  nonce : bundleWidthGate st b = true → NonceFits (bundleValueAt b) st (.nonce st.signer)

/-- Whether the older laws, of rooms, of swaps and of deals, take the action on the state that was opened. -/
def OlderTake (st : LedgerAction) (position : Nat) (es : ExtendedState) : Prop :=
  (∀ a, st.action = .room a → (a.apply (Governance.turnOf position) st.signer es.governance).isSome) ∧
    (nextSwaps (Governance.turnOf position) st.action st.signer es.base es.swaps).isSome ∧
    (nextDeals (Governance.turnOf position) st.action st.signer es.deals).isSome

/-- Whether the newer ones do: those of a room's agent, of its budgets and of payments to all members. -/
def NewerTake (st : LedgerAction) (position : Nat) (es : ExtendedState) : Prop :=
  (nextLaws (Governance.turnOf position) st.action st.signer es.base es.records).isSome

/-- Whether the action, where a law of its own decides about it, finds a state that the laws let it change. -/
def recordsApply (read : CellValueReader) (st : LedgerAction) (position : Nat) : Prop :=
  HasLaw (kindOf st.action) → ∃ es, openedState read (admissionCells st) = some es ∧ OlderTake st position es ∧ NewerTake st position es

/-- **Whether the action applies**: every new value fits its cell, its balances allow it, so do rooms, swaps
and deals, and the signer's budget pays for it. -/
def stepApplies (b : MultiBundle) (st : LedgerAction) (position : Nat) : Prop :=
  bundleWidthGate st b = true ∧
    (newBalances st.action st.signer (heldAt (bundleBalanceReader b) st.action st.signer (bundleNextWdId b))).1 = 1 ∧
    recordsApply (bundleValueAt b) st position ∧
    st.terms.charge + budgetSold st.action ≤
      ((bundleValueAt b (.budget st.signer)).bind decodeNatCellValue).getD 0 + budgetCreditTo st.action st.signer

/-- The balances that the step writes have values. -/
def Balanced (b : MultiBundle) (st : LedgerAction) : Prop :=
  ∀ r u, .balance r u ∈ verifierWriteCells st (bundleNextWdId b) → ∃ v, bundleBalanceReader b r u = some v

/-- **What a contract of laws says of an action**, asked with `V` whether everything else fits: `E`, whether
the action fits, its own amounts included (`F`), and `ok`, whether its laws take it (`A`).  Where the action
fits, each balance and each cell of the kinds `reads` holds what such a cell may hold, and `rs` has the new value
of each cell of the kinds `writes`. -/
def Tells (reads writes : Nat → Prop) (F : Prop) (A : ExtendedState → Prop) (b : MultiBundle) (st : LedgerAction) (position : Nat)
    (V E ok : Prop) (rs : Nat → Bytes) : Prop :=
  (E ↔ V ∧ F) ∧ (E → Balanced b st →
    (∀ t ∈ admissionCells st, t.isRead = true → reads t.kindIndex → ∃ v, bundleValueAt b t = some v ∧ Canon t v) ∧
      ∀ es, openedState (bundleValueAt b) (admissionCells st) = some es → (ok ↔ A es) ∧
        ∀ t ∈ verifierWriteCells st (bundleNextWdId b), writes t.kindIndex →
          derivedCellValue (bundleValueAt b) st position [] t = some ⟨(rs (t.kindIndex - 15)).toArray⟩)

/-- **The older laws' contract**: it reads every cell but those of the newer laws. -/
def OlderTells (b : MultiBundle) (st : LedgerAction) (position : Nat) : Prop → Prop → Prop → (Nat → Bytes) → Prop :=
  Tells (· < 27) (fun k => 15 ≤ k ∧ k < 27) (Holdable st.action) (OlderTake st position) b st position

/-- **The newer laws' contract**: it reads every record but those of swaps and deals. -/
def NewerTells (b : MultiBundle) (st : LedgerAction) (position : Nat) : Prop → Prop → Prop → (Nat → Bytes) → Prop :=
  Tells (fun k => 15 ≤ k ∧ k < 19 ∨ 27 ≤ k) (27 ≤ ·) True (NewerTake st position) b st position

/-- **Such a contract answers as the specification does**: it fails only where the opened cells do not make a
state. -/
def LawsAnswer (F : Prop) (Says : Prop → Prop → Prop → (Nat → Bytes) → Prop) (V : Prop) (answers : Option Bytes → Prop)
    (b : MultiBundle) (st : LedgerAction) : Prop :=
  Replies answers ((V ∧ F) ∧ (Balanced b st → openedState (bundleValueAt b) (admissionCells st) = none)) (Says V)

/-- Whether the newer laws' contract is asked about an action. -/
def Gated : Action → Prop
  | .agent _ | .room (.enact _ _ (.agent ..)) | .room (.enact _ _ (.allowance ..)) | .room (.enact _ _ (.shares ..)) => True
  | _ => False

instance (a : Action) : Decidable (Gated a) := by unfold Gated; split <;> infer_instance

/-! ### Small facts -/

/-- New balances fit their cells, where the action is no deal's. -/
theorem movedBalances_lt {a : Action} {signer : ActorId} {x y z : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : z < 2 ^ 256) :
    (movedBalances a signer x y z).2.1 < 2 ^ 256 ∧ (movedBalances a signer x y z).2.2.1 < 2 ^ 256 ∧
      (movedBalances a signer x y z).2.2.2 < 2 ^ 256 := by
  have hm {p : Prop} [Decidable p] {x y v : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
      (moved p x y v).2.1 < 2 ^ 256 ∧ (moved p x y v).2.2 < 2 ^ 256 := by
    unfold moved; split <;> [split <;> [skip; split]; skip] <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hc {x v : Nat} (hx : x < 2 ^ 256) : (debited x v).2 < 2 ^ 256 ∧ (deposited x v).2 < 2 ^ 256 := by
    unfold debited deposited; refine ⟨?_, ?_⟩ <;> split <;> dsimp only <;> omega
  have hs {a x y z u p s : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : z < 2 ^ 256) :
      (shared a x y z u p s).2.1 < 2 ^ 256 ∧ (shared a x y z u p s).2.2.1 < 2 ^ 256 ∧ (shared a x y z u p s).2.2.2 < 2 ^ 256 := by
    unfold shared; extract_lets; split
    · next h => refine ⟨?_, h.2.2.1, h.2.2.2⟩; dsimp only; split <;> [exact h.2.2.2; split <;> [exact h.2.2.1; exact h.1]]
    · exact ⟨hx, hy, hz⟩
  unfold movedBalances
  split <;> first
    | exact ⟨(hm hx hy).1, (hm hx hy).2, hz⟩
    | exact ⟨(hc hx).1, hy, hz⟩
    | exact ⟨(hc hx).2, hy, hz⟩
    | exact hs hx hy hz
    | exact ⟨hx, hy, hz⟩

/-- What is left of a balance is no more than it was. -/
theorem debitsOf_le {cr : Nat → Nat} : ∀ {k i x y : Nat}, debitsOf cr k i x = some y → y ≤ x
  | 0, _, _, _, h => Nat.le_of_eq (Option.some.inj h).symm
  | k + 1, i, x, y, h => by
    unfold debitsOf at h
    split at h
    · exact nomatch h
    · exact Nat.le_trans (debitsOf_le h) (Nat.sub_le ..)

/-- Credits that fit leave balances that fit. -/
theorem creditsTo_lt {acc cr : Nat → Nat} : ∀ {k i : Nat} {l l' : Nat → Nat}, creditsTo acc cr k i l = some l' →
    (∀ j, l j < 2 ^ 256) → ∀ j, l' j < 2 ^ 256
  | 0, _, _, _, h, hl => Option.some.inj h ▸ hl
  | k + 1, i, l, l', h, hl => by
    unfold creditsTo at h
    split at h
    · next hc =>
      refine creditsTo_lt h fun j => ?_
      by_cases e : j = firstPlace acc i
      · rw [e, Function.update_self]; exact hc
      · rw [Function.update_of_ne e]; exact hl j
    · exact nomatch h

/-- **New balances fit their cells.** -/
theorem newBalances_lt {a : Action} {signer : ActorId} {b : Nat → Nat} (hb : ∀ j, b j < 2 ^ 256) (j : Nat) :
    (newBalances a signer b).2 j < 2 ^ 256 := by
  have key : three (movedBalances a signer (b 0) (b 1) (b 2)).2 b j < 2 ^ 256 := by
    obtain ⟨h0, h1, h2⟩ := movedBalances_lt (a := a) (signer := signer) (hb 0) (hb 1) (hb 2)
    match j with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | i + 3 => exact hb _
  cases a with
  | deal a =>
    simp only [newBalances]
    split
    · exact hb j
    · unfold paidOut
      split
      · next l h =>
        obtain ⟨rest, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        have hl := creditsTo_lt h2 fun j => by
          by_cases e : j = 0
          · rw [e, Function.update_self]; exact Nat.lt_of_le_of_lt (debitsOf_le h1) (hb 0)
          · rw [Function.update_of_ne e]; exact hb j
        dsimp only
        split
        · exact hl _
        · exact hb j
      · exact hb j
  | _ => exact key

/-- Credits to the first four places look at the first four balances. -/
theorem creditsTo_congr {acc cr : Nat → Nat} : ∀ {k i : Nat} {l l' : Nat → Nat}, i + k ≤ 4 → (∀ j < 4, l j = l' j) →
    match creditsTo acc cr k i l, creditsTo acc cr k i l' with
    | some x, some y => ∀ j < 4, x j = y j
    | none, none => True
    | _, _ => False
  | 0, _, _, _, _, h => h
  | k + 1, i, l, l', hk, h => by
    have hp : firstPlace acc i < 4 := Nat.lt_of_le_of_lt (firstPlace_le acc i) (by omega)
    unfold creditsTo
    rw [h _ hp]
    by_cases hc : l' (firstPlace acc i) + cr i < 2 ^ 256
    · rw [ite_eq_left hc, ite_eq_left hc]
      refine creditsTo_congr (by omega) fun j hj => ?_
      by_cases e : j = firstPlace acc i
      · rw [e, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h j hj
    · rw [ite_eq_right hc, ite_eq_right hc]; trivial

/-- A deal pays at most three accounts. -/
theorem payment_short {a : DealAction} {signer : ActorId} {r : ResourceId} {payer : ActorId} {cs : Laws.Credits}
    (h : a.payment? signer = some (r, payer, cs)) : cs.length ≤ 3 := by
  cases a <;> simp only [DealAction.payment?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨-, -, rfl⟩ := h <;> exact of_decide_eq_true rfl

/-- **New balances depend on the four balances alone.** -/
theorem newBalances_congr {a : Action} {signer : ActorId} {b b' : Nat → Nat} (h : ∀ j < 4, b j = b' j) :
    (newBalances a signer b).1 = (newBalances a signer b').1 ∧ ∀ j < 4, (newBalances a signer b).2 j = (newBalances a signer b').2 j := by
  have key : ∀ j < 4, three (movedBalances a signer (b 0) (b 1) (b 2)).2 b j = three (movedBalances a signer (b' 0) (b' 1) (b' 2)).2 b' j := by
    intro j hj
    rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]
    match j with
    | 0 | 1 | 2 => rfl
    | i + 3 => exact h _ hj
  cases a with
  | deal a =>
    simp only [newBalances]
    split
    · exact ⟨rfl, h⟩
    · next r payer cs hp =>
      have hn := payment_short hp
      unfold paidOut
      rw [h 0 (by omega)]
      cases e : debitsOf (credits (cs.map Prod.snd)) cs.length 1 (b' 0) with
      | none => exact ⟨rfl, h⟩
      | some rest =>
        have hc := creditsTo_congr (acc := partyOf payer cs) (cr := credits (cs.map Prod.snd)) (k := cs.length) (i := 1)
          (l := Function.update b 0 rest) (l' := Function.update b' 0 rest) (by omega) fun j hj => by
            by_cases e : j = 0
            · rw [e, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h j hj
        dsimp only [Option.bind_some]
        cases e1 : creditsTo (partyOf payer cs) (credits (cs.map Prod.snd)) cs.length 1 (Function.update b 0 rest) <;>
          cases e2 : creditsTo (partyOf payer cs) (credits (cs.map Prod.snd)) cs.length 1 (Function.update b' 0 rest) <;>
          rw [e1, e2] at hc
        · exact ⟨rfl, h⟩
        · exact hc.elim
        · exact hc.elim
        · refine ⟨rfl, fun j hj => ?_⟩
          dsimp only
          split
          · exact hc _ (Nat.lt_of_le_of_lt (firstPlace_le _ j) hj)
          · exact h j hj
  | _ => exact ⟨by unfold newBalances; dsimp only; rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)], key⟩

/-- An encoded balance is below 2 ^ 256. -/
theorem amountOf_lt {v : List UInt8} {x : Nat} (h : amountOf v = some x) : x < 2 ^ 256 := by
  unfold amountOf decodeAmount cborAmountHeadDecode at h
  split at h
  · next n e =>
    obtain rfl := Option.some.inj h
    split at e
    · cases e
    · split at e
      · cases e
      · exact lt_of_lt_of_eq (natFromBytesLE_lt 32 _ _ _ e) (by norm_num)
  · cases h

/-- What an action held is below it too. -/
theorem heldAt_lt {b : MultiBundle} {a : Action} {signer : ActorId} {id j : Nat} :
    heldAt (bundleBalanceReader b) a signer id j < 2 ^ 256 := by
  unfold heldAt
  split
  · next r u _ =>
    cases h : bundleBalanceReader b r u with
    | none => exact Nat.two_pow_pos _
    | some x =>
      rw [reader_balance] at h
      obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.1 h
      exact amountOf_lt h
  · exact Nat.two_pow_pos _

variable {st : LedgerAction} {id : Nat} {read : CellValueReader} {position : Nat} {plan : List ((ResourceId × ActorId) × Nat)}

/-- Kind 14 is a withdrawal. -/
theorem withdraw_of {a : Action} (h : kindOf a = 14) : ∃ r x v rcp fee, a = .withdraw r x v rcp fee := by
  cases a with
  | withdraw r x v rcp fee => exact ⟨r, x, v, rcp, fee, rfl⟩
  | room a => cases a <;> exact absurd h (of_decide_eq_true rfl)
  | swap a => cases a <;> exact absurd h (of_decide_eq_true rfl)
  | deal a => cases a <;> exact absurd h (of_decide_eq_true rfl)
  | agent a => cases a <;> exact absurd h (of_decide_eq_true rfl)
  | _ => exact absurd h (of_decide_eq_true rfl)

/-- Kinds 13 and 19 are deposits. -/
theorem deposit_of {a : Action} (h : kindOf a = 13 ∨ kindOf a = 19) :
    (∃ r x v dep, a = .deposit r x v dep) ∨ ∃ x u p dep q, a = .depositWithFee x u p dep q := by
  cases a with
  | deposit r x v dep => exact .inl ⟨r, x, v, dep, rfl⟩
  | depositWithFee x u p dep q => exact .inr ⟨x, u, p, dep, q, rfl⟩
  | room a => cases a <;> exact absurd h (of_decide_eq_true rfl)
  | swap a => cases a <;> exact absurd h (of_decide_eq_true rfl)
  | deal a => cases a <;> exact absurd h (of_decide_eq_true rfl)
  | agent a => cases a <;> exact absurd h (of_decide_eq_true rfl)
  | _ => exact absurd h (of_decide_eq_true rfl)

/-- Every action writes its signer's nonce and budget. -/
theorem signer_writes : .nonce st.signer ∈ verifierWriteCells st id ∧ .budget st.signer ∈ verifierWriteCells st id := by
  rw [write_cells]
  unfold tailCells
  cases st.action <;> simp [Action.writeCells]

/-- No action has more than twelve cells. -/
theorem few_cells : (verifierCells st id).length ≤ 12 := by
  unfold verifierCells
  rw [write_cells]
  unfold tailCells
  cases st.action with
  | room a => rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> exact of_decide_eq_true rfl
  | swap a => cases a <;> exact of_decide_eq_true rfl
  | deal a => cases a <;> exact of_decide_eq_true rfl
  | agent a => cases a <;> exact of_decide_eq_true rfl
  | _ => simp [Action.writeCells, Action.readCells]

/-- A step with a law of its own writes what its action declares. -/
theorem law_writes (hk : HasLaw (kindOf st.action)) :
    verifierWriteCells st id = .budget st.terms.poster :: st.action.writeCells st.signer := by
  unfold verifierWriteCells
  cases h : st.action with
  | withdraw => rw [h] at hk; exact absurd hk (show ¬ HasLaw 14 by decide)
  | _ => simp

/-- The cells of a step with a law of its own are those that admission reads. -/
theorem law_cells (hk : HasLaw (kindOf st.action)) : verifierCells st id = admissionCells st :=
  congrArg (· ++ st.action.readCells st.signer) (law_writes hk)

/-- Only an action with a law of its own has records. -/
theorem record_law {t : CellTag} (ht : t ∈ verifierWriteCells st id) (hk : 15 ≤ t.kindIndex) : HasLaw (kindOf st.action) := by
  rw [write_cells] at ht
  unfold tailCells at ht
  cases e : st.action with
  | room a => cases a <;> exact of_decide_eq_true rfl
  | swap a => cases a <;> exact of_decide_eq_true rfl
  | deal a => cases a <;> exact of_decide_eq_true rfl
  | agent a => cases a <;> exact of_decide_eq_true rfl
  | _ =>
    rw [e] at ht
    simp [Action.writeCells] at ht
    rcases ht with h | h | h | h | h | h | h | h <;> first | (subst h; exact absurd hk (of_decide_eq_true rfl)) | simp_all [CellTag.kindIndex]

/-- And each of theirs writes one. -/
theorem law_record (h : HasLaw (kindOf st.action)) : ∃ t ∈ verifierWriteCells st id, 15 ≤ t.kindIndex := by
  rw [write_cells]
  unfold tailCells
  cases e : st.action with
  | room a =>
    rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> simp [Action.writeCells, RoomAction.writeCells, CellTag.kindIndex, LegalKernel.Authority.RecordKey.kind, LegalKernel.Authority.LawKey.kind]
  | swap a => cases a <;> simp [Action.writeCells, SwapAction.writeCells, CellTag.kindIndex, LegalKernel.Authority.RecordKey.kind, LegalKernel.Authority.LawKey.kind]
  | deal a => cases a <;> simp [Action.writeCells, DealAction.writeCells, DealAction.writes, CellTag.kindIndex, RecordKey.kind, or_and_right, exists_or]
  | agent a => cases a <;> simp [Action.writeCells, AgentAction.writeCells, Action.lawWrites, CellTag.kindIndex, RecordKey.kind, LawKey.kind, or_and_right, exists_or]
  | _ => rw [e] at h; exact absurd h (of_decide_eq_true rfl)

/-- What holds of every cell of a list, by what each of them is. -/
theorem each_cell {ts : List CellTag} {P : Nat → Prop} [DecidablePred P] (h : ts.all (fun t => decide (P t.kindIndex)) = true) :
    ∀ t ∈ ts, P t.kindIndex := fun t ht => of_decide_eq_true (List.all_eq_true.1 h t ht)

/-- A list whose cells are records, or are not read as more than bytes. -/
theorem each_read {ts : List CellTag} (h : ts.all (fun t => !t.isRead || decide (15 ≤ t.kindIndex)) = true) :
    ∀ t ∈ ts, t.isRead = true → 15 ≤ t.kindIndex := fun t ht hr => by
  have := List.all_eq_true.1 h t ht
  rw [hr] at this
  exact of_decide_eq_true this

/-- **Where the newer laws' contract is not asked**, the action has no cell of theirs, and they take it. -/
theorem not_gated (h : ¬ Gated st.action) : (∀ t ∈ admissionCells st, t.kindIndex < 27) ∧ ∀ es, NewerTake st position es := by
  unfold admissionCells NewerTake
  cases e : st.action with
  | agent a => rw [e] at h; exact absurd trivial h
  | room a =>
    rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;>
      first | (rw [e] at h; exact absurd trivial h) | exact ⟨each_cell (P := (· < 27)) rfl, fun es => rfl⟩
  | swap a => cases a <;> exact ⟨each_cell (P := (· < 27)) rfl, fun es => rfl⟩
  | deal a => cases a <;> exact ⟨each_cell (P := (· < 27)) rfl, fun es => rfl⟩
  | _ => exact ⟨each_cell (P := (· < 27)) rfl, fun es => rfl⟩

/-- **Where the older laws' contract is not asked**, the action has no cell of swaps or deals and writes none of
rooms, and they take it. -/
theorem not_older (hk : HasLaw (kindOf st.action)) (h : ¬ AsksLaws (kindOf st.action) (Gated st.action)) :
    (∀ t ∈ admissionCells st, t.kindIndex < 19 ∨ 27 ≤ t.kindIndex) ∧
      (∀ t ∈ verifierWriteCells st id, t.kindIndex < 15 ∨ 27 ≤ t.kindIndex) ∧
      (∀ t ∈ st.action.readCells st.signer, t.isRead = true → 15 ≤ t.kindIndex) ∧ ∀ es, OlderTake st position es := by
  have hg : Gated st.action := Decidable.by_contra fun hg => h (.inl hg)
  rw [law_writes hk]
  unfold admissionCells OlderTake
  cases e : st.action with
  | agent a =>
    cases a <;> first
      | (rw [e] at h; exact absurd (.inr (.inr rfl)) h)
      | exact ⟨each_cell (P := fun k => k < 19 ∨ 27 ≤ k) rfl, each_cell (P := fun k => k < 15 ∨ 27 ≤ k) rfl,
          each_read rfl, fun es => ⟨nofun, rfl, rfl⟩⟩
  | room a => cases a <;> first | (rw [e] at hg; exact hg.elim) | (rw [e] at h; exact absurd (.inr (.inl rfl)) h)
  | _ => rw [e] at hg; exact hg.elim

/-- A record's new value does not need the plan. -/
theorem record_plan {t : CellTag} (hk : 15 ≤ t.kindIndex) (plan' : List ((ResourceId × ActorId) × Nat)) :
    derivedCellValue read st position plan t = derivedCellValue read st position plan' t := by
  cases t <;> first | rfl | exact absurd hk (of_decide_eq_true rfl)

/-- And there is none unless the opened cells make a state. -/
theorem record_none {t : CellTag} (hk : 15 ≤ t.kindIndex) (h : openedState read (admissionCells st) = none) :
    derivedCellValue read st position plan t = none := by
  cases t <;> first | (unfold derivedCellValue; rw [h]; rfl) | exact absurd hk (of_decide_eq_true rfl)

/-- A new budget needs the signer's. -/
theorem budget_needs {u : ActorId} {v : ByteArray} (h : derivedCellValue read st position plan (.budget u) = some v) :
    ∃ c, (read (.budget st.signer)).bind decodeNatCellValue = some c := by
  have h : ((read (.budget st.signer)).bind fun x => (read (.budget u)).bind fun y => deriveBudgetCellValue x y st u) = some v := h
  obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, h2, h⟩ := Option.bind_eq_some_iff.1 h
  rw [h1]
  cases e : decodeNatCellValue x with
  | none => unfold deriveBudgetCellValue at h; rw [e] at h; exact nomatch h
  | some c => exact ⟨c, e⟩

/-- A buyer's budget is written. -/
theorem buyer_writes (h : budgetCreditTotal st.action ≠ 0) : .budget (buyerOf st.action) ∈ verifierWriteCells st id := by
  rw [write_cells]
  unfold tailCells
  unfold budgetCreditTotal at h
  unfold buyerOf
  cases e : st.action <;> rw [e] at h <;> simp_all [budgetCredit, Action.writeCells]

/-- What an action buys is a word. -/
theorem units_word {a : Action} (hw : InWords a) : budgetCreditTotal a < 2 ^ 256 := by
  unfold budgetCreditTotal
  cases a with
  | depositWithFee _ _ pool _ seed =>
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self ..) (Nat.sub_le pool seed)) hw.2.1
  | topUpActionBudget x u => exact Nat.lt_trans hw.2 (Nat.pow_lt_pow_right (m := 64) (n := 256) Nat.one_lt_two (of_decide_eq_true rfl))
  | _ => exact Nat.two_pow_pos _

/-- A flag is up when its condition holds. -/
theorem flag_iff {P : Prop} [Decidable P] : (if P then 1 else 0) = 1 ↔ P := by split <;> simp_all

/-- A flag is 0 or 1. -/
theorem flag_lt {P : Prop} [Decidable P] : (if P then 1 else 0) < 2 := by split <;> omega

/-- Where the older laws are not asked, the action's amounts are bounded by their words alone. -/
theorem no_limits {a : Action} (h : ¬ (HasLaw (kindOf a) ∧ AsksLaws (kindOf a) (Gated a))) : Holdable a := by
  cases a with
  | deal a => cases a <;> exact absurd (of_decide_eq_true rfl) h
  | _ => trivial

/-- Each counter's kind is its alone. -/
theorem counter_kind {t u : CellTag} (hu : u = .bridgeNextDeposit ∨ u = .bridgeNextWdId) (h : t.kindIndex.toU256 = u.kindIndex.toU256) :
    t = u := by
  have h := congrArg U256.toNat h
  have := kindIndex_small t
  have := kindIndex_small u
  rw [toNat_word (by omega), toNat_word (by omega)] at h
  rcases hu with rfl | rfl <;> cases t <;> first | rfl | exact absurd h (of_decide_eq_true rfl)

/-- What a number was read from is its encoding. -/
theorem bytes_of_number {k : Nat} : ∀ {s r : Stream} {x : Nat}, natFromBytesLE s k = .ok (x, r) → s = natToBytesLE x k ++ r := by
  induction k with
  | zero => intro s r x h; simp only [natFromBytesLE, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2
  | succ k ih =>
    intro s r x h
    match s, h with
    | b :: s, h =>
      simp only [natFromBytesLE] at h
      split at h
      · next y t e =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hb := b.toNat_lt
        rw [ih e, natToBytesLE, show (b.toNat + 256 * y) % 256 = b.toNat by omega, show (b.toNat + 256 * y) / 256 = y by omega]
        simp
      · cases h

/-- A balance that can be read is its encoding. -/
theorem balance_canon {v : List UInt8} {x : Nat} (h : amountOf v = some x) : ∃ k < 256 ^ 32, (⟨v.toArray⟩ : ByteArray) = amountCellValue k := by
  unfold amountOf at h
  split at h
  · next k e =>
    have hk := Codec.amount.fits e
    refine ⟨k, hk, ?_⟩
    unfold decodeAmount cborAmountHeadDecode at e
    split at e
    · cases e
    · next b s =>
      split at e
      · cases e
      · next hb =>
        rw [bytes_of_number e, show b = cbeTagAmount by simpa using hb, List.append_nil]
        rfl
  · cases h

/-! ### Two contracts of laws -/

/-- **Which contract is asked**, as the step contract reads it from the action's kind and its effect. -/
theorem gates_of {ctx : Env} {d : U256} {a : Action} (h : BytesIn ctx d (fieldsOf a)) :
    Gates ctx (kindOf a) d (fieldsOf a).length (Gated a) := by
  cases a with
  | agent a => cases a <;> exact .agent (of_decide_eq_true rfl) trivial
  | room a =>
    cases a with
    | enact room k e =>
      have hx : Has (fieldsOf (.room (.enact room k e))) 18 (Encodable.encode (T := Nat) e.ctorIdx) := by
        cases e <;> exact has_skip (xs := Encodable.encode room) (o := 9) (has_skip (xs := Encodable.encode k) (o := 0) (has_head _ _))
      have ht : e.ctorIdx < 7 := by cases e <;> exact of_decide_eq_true rfl
      exact .enact rfl (by cases e <;> exact of_decide_eq_true rfl) (by omega) (readUint18 h hx (by omega))
    | _ => exact .other (of_decide_eq_true rfl) (of_decide_eq_true rfl) id
  | swap a => cases a <;> exact .other (of_decide_eq_true rfl) (of_decide_eq_true rfl) id
  | deal a => cases a <;> exact .other (of_decide_eq_true rfl) (of_decide_eq_true rfl) id
  | _ => exact .other (of_decide_eq_true rfl) (of_decide_eq_true rfl) id

/-- A contract that answers leaves its caller with what it says. -/
theorem LawsAnswer.replies {F V Z : Prop} {Says : Prop → Prop → Prop → (Nat → Bytes) → Prop} {answers : Option Bytes → Prop}
    {b : MultiBundle} (h : LawsAnswer F Says V answers b st)
    (hz : V ∧ F → (Balanced b st → openedState (bundleValueAt b) (admissionCells st) = none) → Z) : Replies answers Z (Says V) :=
  ⟨fun e => hz (h.1 e).1 (h.1 e).2, h.2⟩

section Says

variable {b : MultiBundle} {V E ok : Prop} {rs : Nat → Bytes}

/-- What the first of them says fits is what does, asked or not. -/
theorem older_fits (h : Asks (AsksLaws (kindOf st.action) (Gated st.action)) (OlderTells b st position) V E ok rs) :
    E ↔ V ∧ Holdable st.action :=
  h.elim (fun h => h.2.1) fun h => h.2.1.trans (iff_self_and.2 fun _ => no_limits fun h' => h.1 h'.2)

/-- So is what both say. -/
theorem says_fits (h : LawSays (OlderTells b st position) (NewerTells b st position) (kindOf st.action) (Gated st.action) V E ok rs) :
    E ↔ V ∧ Holdable st.action := by
  unfold LawSays at h
  split at h
  · obtain ⟨E1, ok1, ok2, rs1, rs2, h1, h2, -⟩ := h
    exact (h2.elim (fun h => h.2.1.trans (and_iff_left trivial)) fun h => h.2.1).trans (older_fits h1)
  · next hk => exact h.1.trans (iff_self_and.2 fun _ => no_limits fun h' => hk h'.1)

/-- **Both contracts together say what the specification does** about the records. -/
theorem says_records (h : LawSays (OlderTells b st position) (NewerTells b st position) (kindOf st.action) (Gated st.action) V E ok rs)
    (hE : E) (hB : Balanced b st) (hv : ∀ t ∈ admissionCells st, ∃ v, bundleValueAt b t = some v) :
    (ok ↔ recordsApply (bundleValueAt b) st position) ∧ ∀ t ∈ verifierWriteCells st (bundleNextWdId b), 15 ≤ t.kindIndex →
      derivedCellValue (bundleValueAt b) st position [] t = some ⟨(rs (t.kindIndex - 15)).toArray⟩ := by
  unfold LawSays at h
  split at h
  next hk =>
    obtain ⟨E1, ok1, ok2, rs1, rs2, h1, h2, hok, rfl⟩ := h
    have hE1 : E1 := h2.elim (fun h => (h.2.1.1 hE).1) fun h => h.2.1.1 hE
    have older (ha : AsksLaws (kindOf st.action) (Gated st.action)) :=
      (h1.resolve_right fun h => h.1 ha).2.2 hE1 hB
    have newer (ha : Gated st.action) := (h2.resolve_right fun h => h.1 ha).2.2 hE hB
    obtain ⟨es, hes⟩ := opened_of fun t ht => by
      obtain ⟨v, e⟩ := hv t ht
      refine ⟨v, e, fun hr => ?_⟩
      have key : ∃ w, bundleValueAt b t = some w ∧ Canon t w := by
        by_cases ha : AsksLaws (kindOf st.action) (Gated st.action)
        · by_cases h27 : t.kindIndex < 27
          · exact (older ha).1 t ht hr h27
          · exact (newer (Decidable.by_contra fun hg => h27 ((not_gated (position := position) hg).1 t ht))).1 t ht hr (by omega)
        · have hg : Gated st.action := Decidable.by_contra fun hg => ha (.inl hg)
          obtain ⟨k1, -, k2, -⟩ := not_older (id := 0) (position := position) hk ha
          by_cases h15 : 15 ≤ t.kindIndex
          · exact (newer hg).1 t ht hr (by have := k1 t ht; omega)
          · have hw := (List.mem_append.1 (law_cells (id := bundleNextWdId b) hk ▸ ht)).resolve_right fun h => h15 (k2 t h hr)
            obtain ⟨r, x, rfl⟩ : ∃ r x, t = .balance r x := by
              cases t <;> first
                | exact ⟨_, _, rfl⟩
                | (cases hr; done)
                | exact absurd (by simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind]) h15
            obtain ⟨w, hw⟩ := hB r x hw
            rw [reader_balance, e] at hw
            exact ⟨v, e, balance_canon hw⟩
      obtain ⟨w, hw, hc⟩ := key
      rwa [Option.some.inj (e.symm.trans hw)]
    have o1 : ok1 ↔ OlderTake st position es := by
      by_cases ha : AsksLaws (kindOf st.action) (Gated st.action)
      · exact ((older ha).2 es hes).1
      · exact iff_of_true (h1.resolve_left fun h => ha h.1).2.2.1 ((not_older (id := 0) hk ha).2.2.2 es)
    have o2 : ok2 ↔ NewerTake st position es := by
      by_cases hg : Gated st.action
      · exact ((newer hg).2 es hes).1
      · exact iff_of_true (h2.resolve_left fun h => hg h.1).2.2.1 ((not_gated hg).2 es)
    refine ⟨?_, fun t ht h15 => ?_⟩
    · rw [hok, o1, o2]
      constructor
      · exact fun h _ => ⟨es, hes, h⟩
      · intro h
        obtain ⟨es', h', h⟩ := h hk
        cases hes.symm.trans h'
        exact h
    · have hm : t ∈ admissionCells st := law_cells (id := bundleNextWdId b) hk ▸ List.mem_append_left _ ht
      unfold joined
      by_cases hj : Gated st.action ∧ 12 ≤ t.kindIndex - 15
      · rw [ite_eq_left hj]
        exact ((newer hj.1).2 es hes).2 t ht (by omega)
      · rw [ite_eq_right hj]
        by_cases hg : Gated st.action
        · have h27 : t.kindIndex < 27 := by
            have : ¬ 12 ≤ t.kindIndex - 15 := fun h => hj ⟨hg, h⟩
            omega
          by_cases ha : AsksLaws (kindOf st.action) (Gated st.action)
          · exact ((older ha).2 es hes).2 t ht ⟨h15, h27⟩
          · have := (not_older (position := position) hk ha).2.1 t ht; omega
        · exact ((older (.inl hg)).2 es hes).2 t ht ⟨h15, (not_gated (position := position) hg).1 t hm⟩
  next hk => exact ⟨iff_of_true h.2.1 fun h' => absurd h' hk, fun t ht h15 => absurd (record_law ht h15) hk⟩

end Says

/-! ### The whole -/

variable {ctx : Env} {n : Nat} {o pf : U256} {tag : Nat → CellTag}

/-- What the contract's walk accepts, the specification's test accepts, and the other way round. -/
theorem accepts_of {pre : U256} {r : StateCommit} {new : Nat → List UInt8} (hcd : ctx.calldata.length < 2 ^ 63) (hn : 0 < n)
    (hnd : ((List.range n).map tag).Nodup)
    (hf : pathSort keccak ((List.range n).map tag) = frontierOf keccak (frontierCells ctx o pf n tag st))
    (hinj : KeyInjectiveOn keccak (frontierCells ctx o pf n tag st))
    (hok : ∀ i < n, (openedOf ctx o tag new i).Ok)
    (R : Readable ctx o pf n st (bundleOf ctx o pf n tag))
    (h : verifierPostRootMultiWith keccak (wordBytes pre) st position (bundleOf ctx o pf n tag) = some r) :
    Accepts ctx pf pre ((List.range n).map (openedOf ctx o tag new)) := by
  refine ⟨R.gaps, R.siblings, R.witnesses, fun e => ?_, ?_,
    (shape_ok hcd R.gaps R.siblings hnd hf hok).1 (accepted h hinj).1⟩
  · have := congrArg List.length e
    simp at this; omega
  · rw [List.length_map, List.length_range]; exact R.short

/-- **A call of the step contract**, up to its opened cells: cell `i` is `tag i`, together they are the cells
that action `st` has to open, and the action stands at `4 + act`. -/
structure Called (ctx : CallContext) (x act pf d : U256) (n : Nat) (tag : Nat → CellTag) (st : LedgerAction) (position : Nat)
    (queued relayed : Bool) : Prop where
  /-- The call data are short. -/
  data : ctx.calldata.length < 2 ^ 32
  /-- So is the list of cells. -/
  few : n < 2 ^ 20
  /-- Its length. -/
  length : wordOf ctx (Nat.toU256 4 + x).toNat = n.toU256
  /-- Where the proof is. -/
  proof : Nat.toU256 4 + wordOf ctx 132 = pf
  /-- Which cell each one is. -/
  raw : ∀ i < n, tag i ∈ frontierCells ctx (x + Nat.toU256 36) pf n tag st ∧ rawAt ctx (x + Nat.toU256 36) i = rawOf (tag i)
  /-- No cell stands twice. -/
  nodup : ((List.range n).map tag).Nodup
  /-- Together they are the step's. -/
  all : pathSort keccak ((List.range n).map tag) = frontierOf keccak (frontierCells ctx (x + Nat.toU256 36) pf n tag st)
  /-- Their keys fit. -/
  bounded : ∀ t ∈ frontierCells ctx (x + Nat.toU256 36) pf n tag st, t.KeyBounded
  /-- No two of them have one place in the tree. -/
  keys : KeyInjectiveOn keccak (frontierCells ctx (x + Nat.toU256 36) pf n tag st)
  /-- Its numbers fit their words. -/
  words : InWords st.action
  /-- The action. -/
  action : ActionIn ctx (Nat.toU256 4 + act) (kindOf st.action) d (fieldsOf st.action) st.signer.toNat st.terms.charge
    st.terms.poster.toNat st.terms.pay
  /-- How it came. -/
  flags : FlagsIn ctx (Nat.toU256 4 + act) queued relayed
  /-- A signed action did not come through the queue. -/
  signed : Signed st ↔ queued = false
  /-- What it costs is a word. -/
  cost : st.terms.charge + budgetSold st.action < 2 ^ 256
  /-- Its place in the log. -/
  place : wordOf ctx 0x44 = position.toU256
  /-- The place is an index of 8 bytes. -/
  index : position < 2 ^ 64
  /-- No value of theirs, old or new, has the digest of the absent one without being it. -/
  distinct : ∀ i < n, ∀ v, (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag) (tag i) = some v ∨
    ∃ plan, plannedBalances (bundleBalanceReader (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st.action st.signer = some plan ∧
      derivedCellValue (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st position plan (tag i) = some v) →
    Distinct (tag i) v.data.toList

section Called

variable {x act pre d : U256} {queued relayed : Bool} {Q : Res → Prop} {m M : Memory} {s : List U256} {f q : Nat}

/-- The bundle's values. -/
theorem Called.opening (C : Called ctx x act pf d n tag st position queued relayed) :
    Opening ctx (x + Nat.toU256 36) n tag (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) :=
  opening_of (fun i hi => (C.raw i hi).2) (fun i hi => C.bounded _ (C.raw i hi).1) C.nodup

/-- Each cell of the step is there. -/
theorem Called.cover (C : Called ctx x act pf d n tag st position queued relayed) :
    ∀ t ∈ frontierCells ctx (x + Nat.toU256 36) pf n tag st, ∃ i < n, tag i = t := fun t ht => by
  have h1 := (pathSort_perm ((List.range n).map tag)).mem_iff.1 (C.all ▸ mem_frontierOf_of_mem _ C.keys t ht)
  obtain ⟨i, hi, e⟩ := List.mem_map.1 h1
  exact ⟨i, List.mem_range.1 hi, e⟩

/-- There is at least one. -/
theorem Called.some (C : Called ctx x act pf d n tag st position queued relayed) : 0 < n := by
  obtain ⟨i, hi, -⟩ := C.cover (.budget st.terms.poster) (List.mem_append_left _ (by rw [write_cells]; exact List.mem_cons_self))
  omega

/-- **From the plan to the answer.** -/
theorem answer_enter (C : Called ctx x act pf d n tag st position queued relayed)
    (hc : ListAt m f q ((frontierCells ctx (x + Nat.toU256 36) pf n tag st).map rawOf))
    (hrev : ¬ (Readable ctx (x + Nat.toU256 36) pf n st (bundleOf ctx (x + Nat.toU256 36) pf n tag) ∧
      ∃ r, verifierPostRootMultiWith keccak (wordBytes pre) st position (bundleOf ctx (x + Nat.toU256 36) pf n tag) = some r) →
        ∀ z, Q (.reverted z))
    (hfin : ∀ (r : U256) (ap : Nat), Readable ctx (x + Nat.toU256 36) pf n st (bundleOf ctx (x + Nat.toU256 36) pf n tag) →
      verifierPostRootMultiWith keccak (wordBytes pre) st position (bundleOf ctx (x + Nat.toU256 36) pf n tag) = some (wordBytes r) →
      ap < 2 → (ap = 1 ↔ stepApplies (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position) →
      Q (.finished (r.toBytes ++ ap.toU256.toBytes)))
    {f' r fits applies : Nat} {off : U256} {bal : Nat → Nat} {rs : Nat → List UInt8} {plan : List ((ResourceId × ActorId) × Nat)}
    (hf' : f' < 2 ^ 58) (hfit : fits < 2) (happ : applies < 2)
    (hpf : Nat.toU256 4 + off = pf)
    (P : Planned m M f f f' r bal fits applies (buyerOf st.action).toNat (budgetCreditTotal st.action)
      st.signer.toNat (st.terms.charge + budgetSold st.action) st.terms.poster.toNat st.terms.pay rs)
    (hgate : bundleWidthGate st (bundleOf ctx (x + Nat.toU256 36) pf n tag) = true ↔ fits ≠ 0)
    (hap : applies = 1 ↔ stepApplies (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position)
    (hdep : kindOf st.action = 13 ∨ kindOf st.action = 19 →
      ∃ c, (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag) .bridgeNextDeposit).bind decodeNatCellValue = some c)
    (hcount : kindOf st.action = 14 →
      ∃ c, (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag) .bridgeNextWdId).bind decodeNatCellValue = some c)
    (hplan : fits ≠ 0 → plannedBalances (bundleBalanceReader (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st.action st.signer = some plan ∧
      ∀ j < 4, ∀ r u, (tailCells st.action st.signer (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)))[j]? = some (.balance r u) →
        plannedBalanceAt plan r u = some (bal j))
    (hbal : ∀ j < 4, bal j < 2 ^ 256)
    (hunits : fits ≠ 0 → budgetCreditTotal st.action < 2 ^ 64 ∧ st.terms.pay < 2 ^ 64)
    (hrec : fits ≠ 0 → ∀ t ∈ verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)), 15 ≤ t.kindIndex →
      derivedCellValue (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st position [] t = some ⟨(rs (t.kindIndex - 15)).toArray⟩) :
    Ends prog ctx t_0508_c142 ⟨f.toU256 :: x :: act :: (ctx.calldata.length.toU256 - off) :: pf :: off ::
      (verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag))).length.toU256 :: pre ::
        q.toU256 :: q.toU256 :: s, M⟩ Q := by
  have O := C.opening
  have hfree := hc.free
  have hr : (¬ ∀ i < n, Fine ctx (x + Nat.toU256 36) i) → ∀ z, Q (.reverted z) := fun h => hrev fun h' => h h'.1.fine
  have hread : ∀ i < n, Distinct (tag i) (valueAt ctx (x + Nat.toU256 36) i) := fun i hi => C.distinct i hi _ (.inl (O.value i hi))
  have hnew : ∀ i < n, Distinct (tag i) (newOf ctx (x + Nat.toU256 36) tag (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st
      (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)) position plan fits i) := fun i hi => by
    unfold newOf
    split
    · next hw =>
      cases h : derivedCellValue (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st position plan (tag i) with
      | none => exact hread i hi
      | some v => exact C.distinct i hi v (.inr ⟨plan, (hplan hw.1).1, h⟩)
    · exact hread i hi
  have hcd : ctx.calldata.length < 2 ^ 63 := by have := C.data; omega
  refine verdict_enter (bal := bal) (rs := rs) (plan := plan) (position := position) C.data C.few hf' C.length hfit happ hc C.bounded P O hr
    (fun h1 i hi ht Q' M' g ret s' hg P' hc' hrev' hsome => ?_) (fun i hi => ⟨hread i hi, hnew i hi⟩) hpf
    (fun h => hrev fun ⟨R, r, h'⟩ => h (accepts_of hcd C.some C.nodup C.all C.keys (fun i hi => openedOf_ok (hread i hi) (hnew i hi)) R h'))
    fun hgood hacc r hroot => ?_
  · obtain ⟨u1, u2⟩ := hunits h1
    obtain ⟨p1, p2⟩ := hplan h1
    have hg := hgate.2 h1
    have hgt := hg
    unfold bundleWidthGate widthGateAt at hgt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgt
    obtain ⟨⟨-, w3⟩, w4⟩ := hgt
    have hs1 : Signed st → wordOf ctx (Nat.toU256 4 + act + Nat.toU256 96).toNat = yes False := fun h => by
      rw [C.flags.queuedAt]; exact yes_congr (by rw [C.signed.1 h]; decide)
    have hs2 : ¬ Signed st → wordOf ctx (Nat.toU256 4 + act + Nat.toU256 96).toNat = yes True := fun h => by
      rw [C.flags.queuedAt]; exact yes_congr (by rw [Bool.eq_true_of_not_eq_false fun h' => h (C.signed.2 h')]; decide)
    rw [C.place]
    by_cases hl : NonceFits (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st (tag i)
    · refine value_of (bal := bal) (rs := rs) (plan := plan) O C.action hs1 hs2 P' hc' (by omega) C.few hi C.data (fun h z => hrev' z (hr h z))
        C.words C.cost u2 u1 hbal (fun u t ht => ?_) (fun hd => ?_) (fun hwd => ?_) C.index hl p2 ?_ C.bounded ht
        (fun hk => (record_plan hk []).trans (hrec h1 _ ht hk)) (fun v hv => hsome v hv hl) (fun hnone => fun z => hrev' z (hrev (fun h => ?_) z))
      · obtain ⟨v, -, hv⟩ := Option.bind_eq_some_iff.1 ht
        have := budget_lt_of_fits w4 u (by rw [ht]; exact decodeNatCellValue_lt hv)
        rw [ht] at this
        exact this
      · obtain ⟨c, hc''⟩ := hdep (by rcases hd with ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> exact of_decide_eq_true rfl)
        have hid : bundleNextDeposit (bundleOf ctx (x + Nat.toU256 36) pf n tag) = c := by unfold bundleNextDeposit; rw [hc'']; rfl
        refine ⟨c, hc'', ?_⟩
        rw [hid] at w3
        rcases hd with ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ <;> rw [e] at w3 <;> exact of_decide_eq_true w3
      · obtain ⟨r', x', v, rcp, fee, e⟩ := hwd
        obtain ⟨c, hc''⟩ := hcount (by rw [e]; rfl)
        have hid : bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag) = c := by unfold bundleNextWdId; rw [hc'']; rfl
        rw [e] at w3
        rw [hid] at w3 ⊢
        refine ⟨hc'', ?_⟩
        have := of_decide_eq_true w3
        omega
      · rw [List.length_map]; have := few_cells (st := st) (id := bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)); omega
      · obtain ⟨r', hr'⟩ := h.2
        obtain ⟨-, h3⟩ := accepted hr' C.keys
        obtain ⟨plan', h3, h4⟩ := h3 hg
        obtain rfl := Option.some.inj (h3.symm.trans p1)
        obtain ⟨v, hv⟩ := h4 _ ht
        exact nomatch hnone.symm.trans hv
    · exact last_nonce O C.action hs1 hc'.free (by omega) C.few hi C.data (fun h z => hrev' z (hr h z)) hl
        fun z => hrev' z (hrev (fun h => hl fun e => e ▸ h.1.nonce hg rfl) z)
  · obtain ⟨g1, g2, g3, -, g4, g5⟩ := hacc
    rw [List.length_map, List.length_range] at g4
    have R : Readable ctx (x + Nat.toU256 36) pf n st (bundleOf ctx (x + Nat.toU256 36) pf n tag) :=
      ⟨fun i hi => (hgood i hi).1, g1, g2, g3, g4, hdep, hcount, fun hg => by
        obtain ⟨i, hi, e⟩ := C.cover (.nonce st.signer) (List.mem_append_left _ signer_writes.1)
        rw [← e]
        exact ((hgood i hi).2 (hgate.1 hg) (e ▸ signer_writes.1)).2⟩
    refine hfin r applies R ?_ happ hap
    rw [← hroot]
    refine verifier_post hcd g1 g2 C.nodup C.all (fun i hi => openedOf_ok (hread i hi) (hnew i hi)) g5 (fun hg i _ => ?_) fun hg => ?_
    · have : ¬ fits ≠ 0 := fun h => by rw [hgate.2 h] at hg; cases hg
      exact ite_eq_right fun h => this h.1
    · have h1 := hgate.1 hg
      refine ⟨plan, (hplan h1).1, fun i hi => ?_⟩
      unfold postCellValue newOf
      by_cases ht : tag i ∈ verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag))
      · obtain ⟨⟨v, hv⟩, -⟩ := (hgood i hi).2 h1 ht
        rw [ite_eq_left ht, ite_eq_left ⟨h1, ht⟩, hv]; rfl
      · rw [ite_eq_right ht, ite_eq_right fun h => ht h.2]
        exact O.value i hi

/-- What a caller goes on with, weakened. -/
theorem then_mono {Q Q' : Res → Prop} {k : SFunc} (h : ∀ r, Q r → Q' r) : ∀ r, Then prog ctx k Q r → Then prog ctx k Q' r := by
  intro r hr
  cases r <;> first | exact h _ hr | exact Ends.mono hr h

/-- **From the opened cells to the answer.**  Where the specification has a root and the call data can be
read, the contract returns that root, with whether the action applies.  Otherwise it reverts. -/
theorem whole_enter {answers : U256 → Bytes → Option Bytes → Prop} {Q' Q'' : Res → Prop} {off : U256}
    (hQ2 : Asking prog ctx answers Q'' Q') (hQ : Asking prog ctx answers Q' Q) (hQ' : ∀ r, Q r → Q' r) (hQ3 : ∀ r, Q' r → Q'' r)
    (hf : f < 2 ^ 40)
    (C : Called ctx x act pf d n tag st position queued relayed)
    (hc : ListAt m f q ((frontierCells ctx (x + Nat.toU256 36) pf n tag st).map rawOf))
    (hpf : Nat.toU256 4 + off = pf) (h160 : 160 ≤ f)
    (hlaws : (∀ i < n, (valueAt ctx (x + Nat.toU256 36) i).length ≤ ctx.calldata.length) → HasLaw (kindOf st.action) →
      (AsksLaws (kindOf st.action) (Gated st.action) → ∀ (V : Prop) [Decidable V],
        LawsAnswer (Holdable st.action) (OlderTells (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position) V
          (answers ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and (lawsWord ctx)) (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
            st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 0x44) (passed ctx (x + Nat.toU256 36)) n V)) (bundleOf ctx (x + Nat.toU256 36) pf n tag) st) ∧
      (Gated st.action → ∀ (V : Prop) [Decidable V],
        LawsAnswer True (NewerTells (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position) V
          (answers ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and (gateWord ctx)) (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
            st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 0x44) (passed ctx (x + Nat.toU256 36)) n V)) (bundleOf ctx (x + Nat.toU256 36) pf n tag) st))
    (hrev : ¬ (Readable ctx (x + Nat.toU256 36) pf n st (bundleOf ctx (x + Nat.toU256 36) pf n tag) ∧
      ∃ r, verifierPostRootMultiWith keccak (wordBytes pre) st position (bundleOf ctx (x + Nat.toU256 36) pf n tag) = some r) →
        ∀ z, Q (.reverted z))
    (hfin : ∀ (r : U256) (ap : Nat), Readable ctx (x + Nat.toU256 36) pf n st (bundleOf ctx (x + Nat.toU256 36) pf n tag) →
      verifierPostRootMultiWith keccak (wordBytes pre) st position (bundleOf ctx (x + Nat.toU256 36) pf n tag) = some (wordBytes r) →
      ap < 2 → (ap = 1 ↔ stepApplies (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position) →
      Q (.finished (r.toBytes ++ ap.toU256.toBytes))) :
    AtPlan ctx Q'' m q n (Nat.toU256 4 + act) (x + Nat.toU256 36) (x :: act :: (ctx.calldata.length.toU256 - off) :: pf :: off ::
      (verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag))).length.toU256 :: pre ::
        q.toU256 :: q.toU256 :: s) := by
  have O := C.opening
  have A := C.action
  have hfree := hc.free
  have hr : (¬ ∀ i < n, Fine ctx (x + Nat.toU256 36) i) → ∀ z, Q (.reverted z) := fun h => hrev fun h' => h h'.1.fine
  have hl : (fieldsOf st.action).length < 2 ^ 32 := by have := A.fields.high; have := C.data; omega
  -- What the specification accepts has a value for each written cell.
  have hacc : bundleWidthGate st (bundleOf ctx (x + Nat.toU256 36) pf n tag) = true →
      ¬ (∃ plan, plannedBalances (bundleBalanceReader (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st.action st.signer = some plan ∧
        ∀ t ∈ verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)), ∃ v,
          derivedCellValue (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st position plan t = some v) →
      ∀ z, Q (.reverted z) := fun hg h => hrev fun ⟨_, r, h'⟩ => h ((accepted h' C.keys).2 hg)
  have hgate {v1 v2} := gate_iff (v1 := v1) (v2 := v2) C.words O
  have hopened {u : ActorId} (hu : .budget u ∈ verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)))
      (h : ∀ i < n, ¬ Is ctx (x + Nat.toU256 36) (Nat.toU256 13) u.toNat.toU256 0 i) : False := by
    obtain ⟨i, hi, e⟩ := C.cover _ (List.mem_append_left _ hu)
    exact h i hi ((O.is (budget_bounded u) hi).2 e)
  have hwritten {v : Nat → Nat} (h : BalancesAre ctx (x + Nat.toU256 36) n
      ((frontierCells ctx (x + Nat.toU256 36) pf n tag st).map rawOf) v) : Balanced (bundleOf ctx (x + Nat.toU256 36) pf n tag) st :=
    fun r u hm => by
      rw [write_cells] at hm
      exact ((balances_are O fun j hj => (h j hj).1).1 h).1 r u ((List.mem_cons.1 hm).resolve_left nofun)
  have hbalanced {plan : List ((ResourceId × ActorId) × Nat)}
      (h : plannedBalances (bundleBalanceReader (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st.action st.signer = some plan) :
      Balanced (bundleOf ctx (x + Nat.toU256 36) pf n tag) st := fun r u hm => by
    rw [write_cells] at hm
    exact plan_needs h ((List.mem_cons.1 hm).resolve_left nofun)
  have ecells : (frontierCells ctx (x + Nat.toU256 36) pf n tag st).map rawOf = rawOf (.budget st.terms.poster) ::
      ((tailCells st.action st.signer (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag))).map rawOf ++
        (st.action.readCells st.signer).map rawOf) := by
    unfold frontierCells verifierCells
    rw [write_cells, List.map_append]; rfl
  have hhigh := hc.array.high
  have emask (w : U256) : (Nat.toU256 1 <<< 160 - Nat.toU256 1).and ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and w) =
      (Nat.toU256 1 <<< 160 - Nat.toU256 1).and w :=
    U256.toNat_inj _ _ (by simp only [U256.toNat_and, ← Nat.and_assoc, Nat.and_self])
  have hvals : ∀ t ∈ admissionCells st, HasLaw (kindOf st.action) → ∃ v, bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag) t = some v := fun t ht hk => by
    obtain ⟨i, hi, e⟩ := C.cover t ((law_cells (id := bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)) hk).symm ▸ ht : t ∈ verifierCells st _)
    exact ⟨_, e ▸ O.value i hi⟩
  -- A contract of laws fails only where the specification has no root.
  have hfail {v1 v2} (hB : Budgets ctx (x + Nat.toU256 36) n (buyerOf st.action).toNat (budgetCreditTotal st.action) st.terms.poster.toNat
      st.terms.pay (Checked st.action (bundleNextDeposit (bundleOf ctx (x + Nat.toU256 36) pf n tag)) (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag))) v1 v2) (hk : HasLaw (kindOf st.action))
      (h1 : AllFit (Checked st.action (bundleNextDeposit (bundleOf ctx (x + Nat.toU256 36) pf n tag)) (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag))) (buyerOf st.action).toNat
        (budgetCreditTotal st.action) st.terms.poster.toNat st.terms.pay v1 v2 ∧ Holdable st.action)
      (h2 : Balanced (bundleOf ctx (x + Nat.toU256 36) pf n tag) st → openedState (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) (admissionCells st) = none) : ∀ z, Q (.reverted z) := by
    refine hacc ((hgate hB).2 h1) fun ⟨plan, h3, h4⟩ => ?_
    obtain ⟨t, ht, hk'⟩ := law_record hk
    obtain ⟨v, hv⟩ := h4 t ht
    exact nomatch (record_none hk' (h2 (hbalanced h3))).symm.trans hv
  unfold AtPlan
  refine plan_enter (Q := Then prog ctx t_0508_c142 Q) (cells := (frontierCells ctx (x + Nat.toU256 36) pf n tag st).map rawOf)
    (W := Checked st.action (bundleNextDeposit (bundleOf ctx (x + Nat.toU256 36) pf n tag)) (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)))
    (R := ((kindOf st.action = 13 ∨ kindOf st.action = 19) ∧ (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag) .bridgeNextDeposit).bind decodeNatCellValue = none) ∨
      kindOf st.action = 14 ∧ (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag) .bridgeNextWdId).bind decodeNatCellValue = none)
    (F := newBalances st.action st.signer) (G := Gated st.action) (Law := OlderTells (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position)
    (Gate := NewerTells (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position)
    hQ2.call hQ.call (then_mono hQ') (then_mono hQ3) hc h160 (by omega) C.few C.data A C.flags (fun _ => gates_of A.fields)
    (buys_of A.fields C.words) (buyerOf st.action).toNat_lt ?hun
    (sells_of A.fields C.words) C.cost (fits_of A.fields hl C.words C.data (by have := C.few; omega) ?hid ?hR0)
    (fun _ _ _ _ h hE => (h.1.1 hE).1) (fun _ _ _ _ h hE => (h.1.1 hE).1)
    (fun _ _ _ _ h hE => ecells ▸ balances_of A.fields C.words ((says_fits h).1 hE).2 C.data)
    hr ?hR ?hr1 ?hr2 ?hL ?hT ?hz ?hs ?hno ?hyes
  case hun => exact units_word C.words
  case hid =>
    have key {u : CellTag} (hu : u = .bridgeNextDeposit ∨ u = .bridgeNextWdId) (hm : u ∈ verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag))) :
        ∃ i < n, kindAt ctx (x + Nat.toU256 36) i = u.kindIndex.toU256 ∧
          (∀ j < i, kindAt ctx (x + Nat.toU256 36) j ≠ u.kindIndex.toU256) ∧
          bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag) u = some ⟨(valueAt ctx (x + Nat.toU256 36) i).toArray⟩ := by
      obtain ⟨i, hi, ht⟩ := C.cover u (List.mem_append_left _ hm)
      have hkind (j : Nat) (hj : j < n) : kindAt ctx (x + Nat.toU256 36) j = (tag j).kindIndex.toU256 := congrArg Prod.fst (O.raw j hj)
      refine ⟨i, hi, by rw [hkind i hi, ht], fun j hj h => ?_, ht ▸ O.value i hi⟩
      rw [hkind j (by omega)] at h
      have := O.distinct _ (by omega) _ hi ((counter_kind hu h).trans ht.symm)
      omega
    rintro K c (⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩)
    · obtain ⟨i, hi, h1, h2, hval⟩ := key (.inl rfl) (by
        rw [write_cells]; rcases deposit_of hk with ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> simp [tailCells, Action.writeCells])
      refine ⟨i, hi, h1, h2, fun h => .inl ⟨hk, by rw [hval]; exact h⟩, fun v hv => ⟨?_, fun h => ?_⟩⟩
      · unfold bundleNextDeposit; rw [hval]; show v = (decodeNatCellValue _).getD 0; rw [hv]; rfl
      · rcases h with ⟨-, h⟩ | ⟨h, -⟩
        · rw [hval] at h; exact nomatch h.symm.trans hv
        · omega
    · obtain ⟨i, hi, h1, h2, hval⟩ := key (.inr rfl) (by
        obtain ⟨_, _, _, _, _, e⟩ := withdraw_of hk
        rw [write_cells, e]; simp [tailCells, Action.writeCells])
      refine ⟨i, hi, h1, h2, fun h => .inr ⟨hk, by rw [hval]; exact h⟩, fun v hv => ⟨?_, fun h => ?_⟩⟩
      · unfold bundleNextWdId; rw [hval]; show v = (decodeNatCellValue _).getD 0; rw [hv]; rfl
      · rcases h with ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · rw [hval] at h; exact nomatch h.symm.trans hv
  case hR0 => omega
  case hR =>
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine hrev fun ⟨R, _⟩ => ?_
    · obtain ⟨c, h3⟩ := R.deposits h1
      exact nomatch h2.symm.trans h3
    · obtain ⟨c, h3⟩ := R.withdrawals h1
      exact nomatch h2.symm.trans h3
  case hr1 => exact fun _ h1 h2 => (hopened (buyer_writes h1) h2).elim
  case hr2 => exact fun _ _ h2 => (hopened (by rw [write_cells]; exact List.mem_cons_self) h2).elim
  case hL =>
    rw [emask]
    exact fun hk ha v1 v2 hB hshort => ((hlaws hshort hk).1 ha _).replies (hfail hB hk)
  case hT =>
    rw [emask]
    exact fun hk hg v1 v2 hB E1 ok1 _ rs1 h1 hshort =>
      ((hlaws hshort hk).2 hg _).replies fun h => hfail hB hk ((older_fits h1).1 h.1)
  case hz =>
    intro v1 v2 E ok rs hB hlaw hE i hi hno
    refine hacc ((hgate hB).2 ((says_fits hlaw).1 hE)) fun ⟨plan, h1, _⟩ => ?_
    exact hno _ (((balances_are O fun j _ => heldAt_lt).2 ⟨fun r u h => plan_needs h1 h, fun _ _ => rfl⟩) i hi).2
  case hs =>
    intro v1 v2 v E ok rs hB hlaw hE _ _ _ hno
    refine hacc ((hgate hB).2 ((says_fits hlaw).1 hE)) fun ⟨plan, _, h2⟩ => ?_
    obtain ⟨v, hv⟩ := h2 _ signer_writes.2
    obtain ⟨c, hc'⟩ := budget_needs hv
    exact hno c (O.budget.2 hc')
  case hno =>
    intro hnr M' f' r v1 v2 E ok rs hf' hB hlaw hE P
    have hg : ¬ bundleWidthGate st (bundleOf ctx (x + Nat.toU256 36) pf n tag) = true := fun h => hE ((says_fits hlaw).2 ((hgate hB).1 h))
    exact answer_enter C hc hrev hfin (bal := fun _ => 0) (plan := []) (by omega) (by omega) (by omega) hpf P
      (iff_of_false hg (fun h => h rfl)) (iff_of_false (by omega) fun h => hg h.1)
      (fun hk => Option.ne_none_iff_exists'.1 fun h => hnr (.inl ⟨hk, h⟩)) (fun hk => Option.ne_none_iff_exists'.1 fun h => hnr (.inr ⟨hk, h⟩)) (fun h => absurd rfl h) (fun _ _ => Nat.two_pow_pos _)
      (fun h => absurd rfl h) (fun h => absurd rfl h)
  case hyes =>
    intro hnr M' f' r v1 v2 v E ok dec rs c hf' hB hlaw hE hbal hheld P
    have hfit := (says_fits hlaw).1 hE
    have hg := (hgate hB).2 hfit
    have hread := hwritten hbal
    obtain ⟨b, hv⟩ := (balances_are O fun j hj => (hbal j hj).1).1 hbal
    have hbig (j : Nat) (hj : j < 4) := (hbal j hj).1
    obtain ⟨plan, p1, p2⟩ := plan_of (read := bundleBalanceReader (bundleOf ctx (x + Nat.toU256 36) pf n tag)) (signer := st.signer) (b := v)
      (hbig 0 (by omega)) fun j hj r u h => by
      obtain ⟨w, hw⟩ := b r u (List.mem_iff_getElem?.2 ⟨j, h⟩)
      rw [hv j hj]
      unfold heldAt; rw [h]; dsimp only; rw [hw]; rfl
    obtain ⟨hrecords, hrs⟩ : (ok ↔ recordsApply (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st position) ∧
        ∀ t ∈ verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)), 15 ≤ t.kindIndex →
          derivedCellValue (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st position [] t =
            some ⟨(rs (t.kindIndex - 15)).toArray⟩ := by
      by_cases hk : HasLaw (kindOf st.action)
      · exact says_records hlaw hE hread fun t ht => hvals t ht hk
      · unfold LawSays at hlaw
        rw [ite_eq_right hk] at hlaw
        exact ⟨iff_of_true hlaw.2.1 fun h => absurd h hk, fun t ht h15 => absurd (record_law ht h15) hk⟩
    refine answer_enter C hc hrev hfin (bal := (newBalances st.action st.signer v).2) (plan := plan) (rs := rs) (fits := 1)
      (by omega) (by omega) flag_lt hpf P (iff_of_true hg (by omega)) ?_
      (fun hk => Option.ne_none_iff_exists'.1 fun h => hnr (.inl ⟨hk, h⟩)) (fun hk => Option.ne_none_iff_exists'.1 fun h => hnr (.inr ⟨hk, h⟩)) (fun _ => ⟨p1, p2⟩) (fun j hj => by rw [(newBalances_congr hv).2 j hj]; exact newBalances_lt (fun _ => heldAt_lt) j)
      (fun _ => ⟨?_, ?_⟩) fun _ t ht hk => ?_
    · have hcr := credit_to st.action st.signer
      have hc' (h1 : (newBalances st.action st.signer v).1 = 1) (h2 : ok) := O.budget.1 (hheld ⟨h1, h2⟩)
      unfold stepApplies
      rw [flag_iff, ← (newBalances_congr hv).1]
      constructor
      · intro h'
        refine ⟨hg, h'.1.1, hrecords.1 h'.1.2, ?_⟩
        rw [hc' h'.1.1 h'.1.2, hcr]
        simpa only [Option.getD_some, eq_comm] using h'.2
      · rintro ⟨-, h1, h2, h3⟩
        refine ⟨⟨h1, hrecords.2 h2⟩, ?_⟩
        rw [hc' h1 (hrecords.2 h2), hcr] at h3
        simpa only [Option.getD_some, eq_comm] using h3
    · rcases hfit.1.2.1 with h | h
      · rw [h]; exact Nat.two_pow_pos _
      · exact h.1
    · rcases hfit.1.2.2 with h | h
      · rw [h]; exact Nat.two_pow_pos _
      · exact h.2.1
    · exact hrs t ht hk

end Called

end Knomosis.StepVMRoot
