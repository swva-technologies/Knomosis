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

/-!
Knomosis.StepVMRoot.Whole: the step contract from its opened cells to its
answer is the specification's verifier (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

/-- **The call data can be read**: every opened cell and the proof lie in them as the ABI says, there are at
most 32 cells with the witnesses, and the two counters that the contract raises are counters with room. -/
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
  /-- A withdrawal finds the counter of withdrawals. -/
  counter : kindOf st.action = 14 → ∃ c, (bundleValueAt b .bridgeNextWdId).bind decodeNatCellValue = some c
  /-- The signer has a next nonce, where the step gives it one. -/
  nonce : bundleWidthGate st b = true → NonceFits (bundleValueAt b) st (.nonce st.signer)

/-- Whether the law of rooms or of swaps lets the action change their state. -/
def recordsApply (read : CellValueReader) (st : LedgerAction) (position : Nat) : Prop :=
  match st.action with
  | .room a => ∃ es, openedState read (admissionCells st) = some es ∧
      (a.apply (Governance.turnOf position) st.signer es.governance).isSome
  | .swap a => ∃ es, openedState read (admissionCells st) = some es ∧
      (a.apply (Governance.turnOf position) st.signer (reserveOf es.base) es.swaps).isSome
  | _ => True

/-- **Whether the action applies**: every new value fits its cell, its balances allow it, so do rooms and
swaps, and the signer's budget pays for it. -/
def stepApplies (b : MultiBundle) (st : LedgerAction) (position : Nat) : Prop :=
  let held := heldAt (bundleBalanceReader b) st.action st.signer (bundleNextWdId b)
  bundleWidthGate st b = true ∧ (newBalances st.action st.signer (held 0) (held 1) (held 2)).1 = 1 ∧
    recordsApply (bundleValueAt b) st position ∧
    st.terms.charge + budgetSold st.action ≤
      ((bundleValueAt b (.budget st.signer)).bind decodeNatCellValue).getD 0 + budgetCreditTo st.action st.signer

/-- **The laws' contract answers as the specification does**: it fails only where the opened cells do not make
a state, and otherwise says whether the law applies, with the new value of each cell of a room or a swap. -/
def LawsAnswer (answers : Option Bytes → Prop) (b : MultiBundle) (st : LedgerAction) (position : Nat) : Prop :=
  HasLaw (kindOf st.action) →
    (∀ r u, .balance r u ∈ verifierWriteCells st (bundleNextWdId b) → ∃ v, bundleBalanceReader b r u = some v) →
    (answers none → openedState (bundleValueAt b) (admissionCells st) = none) ∧
    ∀ out, answers (some out) → ∃ (ok : Prop) (_ : Decidable ok) (rs : Nat → Bytes), out = reply ok rs ∧ out.length < 2 ^ 40 ∧
      (ok ↔ recordsApply (bundleValueAt b) st position) ∧
      ∀ t ∈ verifierWriteCells st (bundleNextWdId b), 15 ≤ t.kindIndex →
        derivedCellValue (bundleValueAt b) st position [] t = some ⟨(rs (t.kindIndex - 15)).toArray⟩

/-! ### Small facts -/

/-- New balances fit their cells. -/
theorem newBalances_lt {a : Action} {signer : ActorId} {x y z : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : z < 2 ^ 256) :
    ∀ j < 3, third (newBalances a signer x y z) j < 2 ^ 256 := by
  have hm {p : Prop} [Decidable p] {x y v : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
      (moved p x y v).2.1 < 2 ^ 256 ∧ (moved p x y v).2.2 < 2 ^ 256 := by
    unfold moved; split <;> [split <;> [skip; split]; skip] <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hc {x v : Nat} (hx : x < 2 ^ 256) : (credited x v).2 < 2 ^ 256 ∧ (debited x v).2 < 2 ^ 256 ∧ (deposited x v).2 < 2 ^ 256 := by
    unfold credited debited deposited; refine ⟨?_, ?_, ?_⟩ <;> split <;> dsimp only <;> omega
  have hs {a x y z u p s : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : z < 2 ^ 256) :
      (shared a x y z u p s).2.1 < 2 ^ 256 ∧ (shared a x y z u p s).2.2.1 < 2 ^ 256 ∧ (shared a x y z u p s).2.2.2 < 2 ^ 256 := by
    unfold shared; extract_lets; split
    · next h => refine ⟨?_, h.2.2.1, h.2.2.2⟩; dsimp only; split <;> [exact h.2.2.2; split <;> [exact h.2.2.1; exact h.1]]
    · exact ⟨hx, hy, hz⟩
  have key : (newBalances a signer x y z).2.1 < 2 ^ 256 ∧ (newBalances a signer x y z).2.2.1 < 2 ^ 256 ∧
      (newBalances a signer x y z).2.2.2 < 2 ^ 256 := by
    unfold newBalances
    split <;> first
      | exact ⟨(hm hx hy).1, (hm hx hy).2, hz⟩
      | exact ⟨(hc hx).1, hy, hz⟩
      | exact ⟨(hc hx).2.1, hy, hz⟩
      | exact ⟨(hc hx).2.2, hy, hz⟩
      | exact hs hx hy hz
      | exact ⟨hx, hy, hz⟩
  intro j hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · exact key.1
  · exact key.2.1
  · exact key.2.2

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
  | room a => rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ <;>
      simp [Action.writeCells, RoomAction.writeCells, Action.readCells, RoomAction.readCells]
  | swap a => cases a <;> simp [Action.writeCells, SwapAction.writeCells, Action.readCells, SwapAction.readCells]
  | _ => simp [Action.writeCells, Action.readCells]

/-- Only rooms and swaps have records. -/
theorem record_law {t : CellTag} (ht : t ∈ verifierWriteCells st id) (hk : 15 ≤ t.kindIndex) : HasLaw (kindOf st.action) := by
  rw [write_cells] at ht
  unfold tailCells at ht
  cases e : st.action with
  | room a => cases a <;> exact of_decide_eq_true rfl
  | swap a => cases a <;> exact of_decide_eq_true rfl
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
    rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ <;> simp [Action.writeCells, RoomAction.writeCells, CellTag.kindIndex]
  | swap a => cases a <;> simp [Action.writeCells, SwapAction.writeCells, CellTag.kindIndex]
  | _ => rw [e] at h; exact absurd h (of_decide_eq_true rfl)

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

/-- Where no law is asked, none is in the way. -/
theorem no_records (h : ¬ HasLaw (kindOf st.action)) : recordsApply read st position := by
  unfold recordsApply
  cases e : st.action with
  | room a => rw [e] at h; cases a <;> exact absurd (of_decide_eq_true rfl) h
  | swap a => rw [e] at h; cases a <;> exact absurd (of_decide_eq_true rfl) h
  | _ => trivial

/-- The counter's kind is its alone. -/
theorem counter_kind {t : CellTag} (h : t.kindIndex.toU256 = Nat.toU256 6) : t = .bridgeNextWdId := by
  have h := congrArg U256.toNat h
  have := kindIndex_small t
  rw [toNat_word (by omega), toNat_word (by omega)] at h
  cases t <;> first | rfl | exact absurd h (of_decide_eq_true rfl)

/-! ### The whole -/

variable {ctx : CallContext} {n : Nat} {o pf : U256} {tag : Nat → CellTag}

/-- What the contract's walk accepts, the specification's test accepts, and the other way round. -/
theorem accepts_of {pre : U256} {r : StateCommit} {new : Nat → List UInt8} (hcd : ctx.calldata.length < 2 ^ 63)
    (hpf : Nat.toU256 4 + wordOf ctx 132 = pf) (hn : 0 < n)
    (hnd : ((List.range n).map tag).Nodup)
    (hf : pathSort keccak ((List.range n).map tag) = frontierOf keccak (frontierCells ctx o pf n tag st))
    (hinj : KeyInjectiveOn keccak (frontierCells ctx o pf n tag st))
    (hok : ∀ i < n, (openedOf ctx o tag new i).Ok)
    (R : Readable ctx o pf n st (bundleOf ctx o pf n tag))
    (h : verifierPostRootMultiWith keccak (wordBytes pre) st position (bundleOf ctx o pf n tag) = some r) :
    Accepts ctx pf pre ((List.range n).map (openedOf ctx o tag new)) := by
  refine ⟨R.gaps, R.siblings, R.witnesses, fun e => ?_, ?_,
    (shape_ok hcd hpf R.gaps R.siblings hnd hf hok).1 (accepted h hinj).2.1⟩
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
  /-- The action's kind is one that L1 judges. -/
  judged : FaultProofAdjudicable st.action = true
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
    {f' r fits applies : Nat} {bal : Nat → Nat} {rs : Nat → List UInt8} {plan : List ((ResourceId × ActorId) × Nat)}
    (hf' : f' < 2 ^ 58) (hfit : fits < 2) (happ : applies < 2)
    (P : Planned m M f f f' r (bal 0) (bal 1) (bal 2) fits applies (buyerOf st.action).toNat (budgetCreditTotal st.action)
      st.signer.toNat (st.terms.charge + budgetSold st.action) st.terms.poster.toNat st.terms.pay rs)
    (hgate : bundleWidthGate st (bundleOf ctx (x + Nat.toU256 36) pf n tag) = true ↔ fits ≠ 0)
    (hap : applies = 1 ↔ stepApplies (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position)
    (hcount : kindOf st.action = 14 →
      ∃ c, (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag) .bridgeNextWdId).bind decodeNatCellValue = some c)
    (hplan : fits ≠ 0 → plannedBalances (bundleBalanceReader (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st.action st.signer = some plan ∧
      ∀ j < 3, ∀ r u, (tailCells st.action st.signer (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)))[j]? = some (.balance r u) →
        plannedBalanceAt plan r u = some (bal j))
    (hbal : ∀ j < 3, bal j < 2 ^ 256)
    (hunits : fits ≠ 0 → budgetCreditTotal st.action < 2 ^ 64 ∧ st.terms.pay < 2 ^ 64)
    (hrec : fits ≠ 0 → ∀ t ∈ verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)), 15 ≤ t.kindIndex →
      derivedCellValue (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st position [] t = some ⟨(rs (t.kindIndex - 15)).toArray⟩) :
    Ends prog ctx t_1154_c157 ⟨f.toU256 :: x :: act ::
      (verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag))).length.toU256 :: pre :: q.toU256 :: s, M⟩ Q := by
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
    (fun h1 i hi ht Q' M' g ret s' hg P' hc' hrev' hsome => ?_) (fun i hi => ⟨hread i hi, hnew i hi⟩) C.proof
    (fun h => hrev fun ⟨R, r, h'⟩ => h (accepts_of hcd C.proof C.some C.nodup C.all C.keys (fun i hi => openedOf_ok (hread i hi) (hnew i hi)) R h'))
    fun hgood hacc r hroot => ?_
  · obtain ⟨u1, u2⟩ := hunits h1
    obtain ⟨p1, p2⟩ := hplan h1
    have hg := hgate.2 h1
    have hgt := hg
    unfold bundleWidthGate widthGateAt at hgt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgt
    obtain ⟨⟨⟨w1, -⟩, w3⟩, w4⟩ := hgt
    have hs1 : Signed st → wordOf ctx (Nat.toU256 4 + act + Nat.toU256 96).toNat = yes False := fun h => by
      rw [C.flags.queuedAt]; exact yes_congr (by rw [C.signed.1 h]; decide)
    have hs2 : ¬ Signed st → wordOf ctx (Nat.toU256 4 + act + Nat.toU256 96).toNat = yes True := fun h => by
      rw [C.flags.queuedAt]; exact yes_congr (by rw [Bool.eq_true_of_not_eq_false fun h' => h (C.signed.2 h')]; decide)
    rw [C.place]
    by_cases hl : NonceFits (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st (tag i)
    · refine value_of (bal := bal) (rs := rs) (plan := plan) O C.action hs1 hs2 P' hc' hfree (by omega) C.few hi C.data (fun h z => hrev' z (hr h z))
        C.words C.cost u2 u1 hbal (fun u t ht => ?_) (fun hwd => ?_) (fun a u p dep q' e => ?_) C.index hl p2 ?_ C.bounded ht
        (fun hk => (record_plan hk []).trans (hrec h1 _ ht hk)) (fun v hv => hsome v hv hl) (fun hnone => fun z => hrev' z (hrev (fun h => ?_) z))
      · obtain ⟨v, -, hv⟩ := Option.bind_eq_some_iff.1 ht
        have := budget_lt_of_fits w4 u (by rw [ht]; exact decodeNatCellValue_lt hv)
        rw [ht] at this
        exact this
      · obtain ⟨r', x', v, rcp, fee, e⟩ := hwd
        obtain ⟨c, hc''⟩ := hcount (by rw [e]; rfl)
        have hid : bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag) = c := by unfold bundleNextWdId; rw [hc'']; rfl
        rw [e] at w3
        rw [hid] at w3 ⊢
        refine ⟨hc'', ?_⟩
        have := of_decide_eq_true w3
        omega
      · rw [e] at w1
        have := w1.2.1
        omega
      · rw [List.length_map]; have := few_cells (st := st) (id := bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)); omega
      · obtain ⟨r', hr'⟩ := h.2
        obtain ⟨-, -, h3⟩ := accepted hr' C.keys
        obtain ⟨plan', h3, h4⟩ := h3 hg
        obtain rfl := Option.some.inj (h3.symm.trans p1)
        obtain ⟨v, hv⟩ := h4 _ ht
        exact nomatch hnone.symm.trans hv
    · exact last_nonce O C.action hs1 hc'.free (by omega) C.few hi C.data (fun h z => hrev' z (hr h z)) hl
        fun z => hrev' z (hrev (fun h => hl fun e => e ▸ h.1.nonce hg rfl) z)
  · obtain ⟨g1, g2, g3, -, g4, g5⟩ := hacc
    rw [List.length_map, List.length_range] at g4
    have R : Readable ctx (x + Nat.toU256 36) pf n st (bundleOf ctx (x + Nat.toU256 36) pf n tag) :=
      ⟨fun i hi => (hgood i hi).1, g1, g2, g3, g4, hcount, fun hg => by
        obtain ⟨i, hi, e⟩ := C.cover (.nonce st.signer) (List.mem_append_left _ signer_writes.1)
        rw [← e]
        exact ((hgood i hi).2 (hgate.1 hg) (e ▸ signer_writes.1)).2⟩
    refine hfin r applies R ?_ happ hap
    rw [← hroot]
    refine verifier_post hcd C.judged C.proof g1 g2 C.nodup C.all (fun i hi => openedOf_ok (hread i hi) (hnew i hi)) g5 (fun hg i _ => ?_) fun hg => ?_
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
theorem whole_enter {answers : U256 → Bytes → Option Bytes → Prop} {Q' : Res → Prop}
    (hQ : Asking prog ctx answers Q' Q) (hQ' : ∀ r, Q r → Q' r) (hf : f < 2 ^ 40)
    (C : Called ctx x act pf d n tag st position queued relayed)
    (hc : ListAt m f q ((frontierCells ctx (x + Nat.toU256 36) pf n tag st).map rawOf))
    (hlaws : (∀ i < n, (valueAt ctx (x + Nat.toU256 36) i).length ≤ ctx.calldata.length) → LawsAnswer (answers ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and (lawsWord ctx))
        (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
          st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 0x44) (passed ctx (x + Nat.toU256 36)) n))
      (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position)
    (hrev : ¬ (Readable ctx (x + Nat.toU256 36) pf n st (bundleOf ctx (x + Nat.toU256 36) pf n tag) ∧
      ∃ r, verifierPostRootMultiWith keccak (wordBytes pre) st position (bundleOf ctx (x + Nat.toU256 36) pf n tag) = some r) →
        ∀ z, Q (.reverted z))
    (hfin : ∀ (r : U256) (ap : Nat), Readable ctx (x + Nat.toU256 36) pf n st (bundleOf ctx (x + Nat.toU256 36) pf n tag) →
      verifierPostRootMultiWith keccak (wordBytes pre) st position (bundleOf ctx (x + Nat.toU256 36) pf n tag) = some (wordBytes r) →
      ap < 2 → (ap = 1 ↔ stepApplies (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position) →
      Q (.finished (r.toBytes ++ ap.toU256.toBytes))) :
    AtPlan ctx Q' m q n (Nat.toU256 4 + act) (x + Nat.toU256 36) (x :: act ::
      (verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag))).length.toU256 :: pre :: q.toU256 :: s) := by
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
      ∀ z, Q (.reverted z) := fun hg h => hrev fun ⟨_, r, h'⟩ => h ((accepted h' C.keys).2.2 hg)
  have hgate {v1 v2} := gate_iff (st := st) (v1 := v1) (v2 := v2) O
  have hopened {u : ActorId} (hu : .budget u ∈ verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)))
      (h : ∀ i < n, ¬ Is ctx (x + Nat.toU256 36) (Nat.toU256 13) u.toNat.toU256 0 i) : False := by
    obtain ⟨i, hi, e⟩ := C.cover _ (List.mem_append_left _ hu)
    exact h i hi ((O.is (budget_bounded u) hi).2 e)
  have hwritten {x' y z : Nat} (h : BalancesAre ctx (x + Nat.toU256 36) n
      ((frontierCells ctx (x + Nat.toU256 36) pf n tag st).map rawOf) x' y z) : ∀ r u,
      .balance r u ∈ verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)) →
        ∃ v, bundleBalanceReader (bundleOf ctx (x + Nat.toU256 36) pf n tag) r u = some v := fun r u hm => by
    rw [write_cells] at hm
    exact ((balances_are O).1 h).1 r u ((List.mem_cons.1 hm).resolve_left nofun)
  unfold AtPlan
  refine laws_enter hfree (by omega) fun m1 g1 => ?_
  have hc1 := hc.grown g1
  steps_mem []
  refine plan_enter (Q := Then prog ctx t_1154_c157 Q) (cells := (frontierCells ctx (x + Nat.toU256 36) pf n tag st).map rawOf)
    (W := Fitting st.action (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)))
    (R := kindOf st.action = 14 ∧ (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag) .bridgeNextWdId).bind decodeNatCellValue = none)
    (F := newBalances st.action st.signer)
    (Law := fun ok rs => (ok ↔ recordsApply (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st position) ∧
      ∀ t ∈ verifierWriteCells st (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)), 15 ≤ t.kindIndex →
        derivedCellValue (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st position [] t = some ⟨(rs (t.kindIndex - 15)).toArray⟩)
    hQ.call (then_mono hQ') hc1 (by omega) C.few C.data A C.flags (buys_of A.fields C.judged C.words) (buyerOf st.action).toNat_lt ?hun
    (sells_of A.fields C.judged C.words) C.cost (fits_of A.fields hl C.judged C.words C.data (by have := C.few; omega) ?hid ?hR0)
    (balances_of A.fields C.judged C.words) hr ?hR ?hr1 ?hr2 ?hz ?hs ?h0 ?h1 ?hno ?hyes
  case hun => exact units_word C.words
  case hid =>
    intro hk
    obtain ⟨r, y, v, rcp, fee, e⟩ := withdraw_of hk
    obtain ⟨i, hi, ht⟩ := C.cover .bridgeNextWdId (List.mem_append_left _ (by
      rw [write_cells, e]; simp [tailCells, Action.writeCells]))
    have hval : bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag) .bridgeNextWdId = some ⟨(valueAt ctx (x + Nat.toU256 36) i).toArray⟩ :=
      ht ▸ O.value i hi
    have hkind (j : Nat) (hj : j < n) : kindAt ctx (x + Nat.toU256 36) j = (tag j).kindIndex.toU256 := congrArg Prod.fst (O.raw j hj)
    refine ⟨i, hi, by rw [hkind i hi, ht]; rfl, fun j hj h => ?_, fun h => ⟨hk, by rw [hval]; exact h⟩, fun v hv => ⟨?_, fun h => ?_⟩⟩
    · rw [hkind j (by omega)] at h
      have := O.distinct _ (by omega) _ hi ((counter_kind h).trans ht.symm)
      omega
    · unfold bundleNextWdId; rw [hval]; show v = (decodeNatCellValue _).getD 0; rw [hv]; rfl
    · have h2 := h.2; rw [hval] at h2; exact nomatch h2.symm.trans hv
  case hR0 => exact fun h h' => h h'.1
  case hR =>
    rintro ⟨h1, h2⟩
    refine hrev fun ⟨R, _⟩ => ?_
    obtain ⟨c, h3⟩ := R.counter h1
    exact nomatch h2.symm.trans h3
  case hr1 => exact fun _ h1 h2 => (hopened (buyer_writes h1) h2).elim
  case hr2 => exact fun _ _ h2 => (hopened (by rw [write_cells]; exact List.mem_cons_self) h2).elim
  case hz =>
    intro v1 v2 hB hfit hno
    refine hacc ((hgate hB).2 hfit) fun ⟨plan, h1, _⟩ => ?_
    exact hno _ _ _ ((balances_are O).2 ⟨fun r u h => plan_needs h1 h, rfl, rfl, rfl⟩)
  case hs =>
    intro v1 v2 y0 y1 y2 ok rs hB hfit _ _ _ _ hno
    refine hacc ((hgate hB).2 hfit) fun ⟨plan, _, h2⟩ => ?_
    obtain ⟨v, hv⟩ := h2 _ signer_writes.2
    obtain ⟨c, hc'⟩ := budget_needs hv
    exact hno c (O.budget.2 hc')
  case h0 =>
    intro hk v1 v2 y0 y1 y2 hB hfit hbal hshort hans
    refine hacc ((hgate hB).2 hfit) fun ⟨plan, _, h2⟩ => ?_
    obtain ⟨t, ht, hk'⟩ := law_record hk
    obtain ⟨v, hv⟩ := h2 t ht
    exact nomatch (record_none hk' ((hlaws hshort hk (hwritten hbal)).1 hans)).symm.trans hv
  case h1 =>
    intro hk y0 y1 y2 hbal hshort out hans
    obtain ⟨ok, dec, rs, h1, h2, h3, h4⟩ := (hlaws hshort hk (hwritten hbal)).2 out hans
    exact ⟨ok, dec, rs, h1, h2, h3, h4⟩
  case hno =>
    intro hnr M' f' v1 v2 hf' hB hfit P
    have hg : ¬ bundleWidthGate st (bundleOf ctx (x + Nat.toU256 36) pf n tag) = true := fun h => hfit ((hgate hB).1 h)
    exact answer_enter C hc1 hrev hfin (bal := fun _ => 0) (plan := []) (by omega) (by omega) (by omega) P
      (iff_of_false hg (fun h => h rfl)) (iff_of_false (by omega) fun h => hg h.1)
      (fun hk => Option.ne_none_iff_exists'.1 fun h => hnr ⟨hk, h⟩) (fun h => absurd rfl h) (fun _ _ => Nat.two_pow_pos _)
      (fun h => absurd rfl h) (fun h => absurd rfl h)
  case hyes =>
    intro hnr M' f' r v1 v2 y0 y1 y2 ok dec rs c hf' hB hfit hbal hlaw hheld P
    have hg := (hgate hB).2 hfit
    obtain ⟨b, rfl, rfl, rfl⟩ := (balances_are O).1 hbal
    have hread {j : Nat} : ∀ r u, (tailCells st.action st.signer (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)))[j]? =
        some (.balance r u) → bundleBalanceReader (bundleOf ctx (x + Nat.toU256 36) pf n tag) r u =
          some (heldAt (bundleBalanceReader (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st.action st.signer
            (bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag)) j) := fun r u h => by
      obtain ⟨v, hv⟩ := b r u (List.mem_iff_getElem?.2 ⟨j, h⟩)
      unfold heldAt; rw [h]; dsimp only; rw [hv]; rfl
    obtain ⟨plan, p1, p2⟩ := plan_of (signer := st.signer) C.judged heldAt_lt hread hread hread
    have hrecords : ok ↔ recordsApply (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st position := by
      unfold LawSays at hlaw
      split at hlaw
      · exact hlaw.1
      · next h => exact iff_of_true hlaw.1 (no_records h)
    refine answer_enter C hc1 hrev hfin (bal := third (newBalances st.action st.signer _ _ _)) (plan := plan) (rs := rs) (fits := 1)
      (by omega) (by omega) flag_lt P (iff_of_true hg (by omega)) ?_
      (fun hk => Option.ne_none_iff_exists'.1 fun h => hnr ⟨hk, h⟩) (fun _ => ⟨p1, p2⟩) (newBalances_lt heldAt_lt heldAt_lt heldAt_lt)
      (fun _ => ⟨?_, ?_⟩) fun _ t ht hk => ?_
    · have hcr := credit_to st.action st.signer
      have hc' (h1 : (newBalances st.action st.signer _ _ _).1 = 1) (h2 : ok) := O.budget.1 (hheld ⟨h1, h2⟩)
      unfold stepApplies
      rw [flag_iff]
      constructor
      · intro h'
        refine ⟨hg, h'.1.1, hrecords.1 h'.1.2, ?_⟩
        rw [hc' h'.1.1 h'.1.2, hcr]
        simpa only [Option.getD_some, eq_comm] using h'.2
      · rintro ⟨-, h1, h2, h3⟩
        refine ⟨⟨h1, hrecords.2 h2⟩, ?_⟩
        rw [hc' h1 (hrecords.2 h2), hcr] at h3
        simpa only [Option.getD_some, eq_comm] using h3
    · rcases hfit.2.1 with h | h
      · rw [h]; exact Nat.two_pow_pos _
      · exact h.1
    · rcases hfit.2.2 with h | h
      · rw [h]; exact Nat.two_pow_pos _
      · exact h.2.1
    · unfold LawSays at hlaw
      rw [ite_eq_left (record_law ht hk)] at hlaw
      exact hlaw.2 t ht hk

end Called

end Knomosis.StepVMRoot
