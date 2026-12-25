-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Bytes
import Knomosis.StepVMRoot.Entry
import Blanc.Lift.CalldataSelectorWord

/-!
Knomosis.StepVMRoot.Contract: what `KnomosisStepVMRoot` answers, for every call, as
a theorem about its deployed bytes (MV.1d).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority

/-! ### What a call says -/

/-- The state root before the step. -/
def preRootIn (ctx : CallContext) : ByteArray := wordBytes (wordOf ctx 4)

/-- Where the opened cells begin. -/
def cellsPlace (ctx : CallContext) : U256 := wordOf ctx 100 + Nat.toU256 36

/-- How many there are. -/
def cellCount (ctx : CallContext) : Nat := (wordOf ctx (Nat.toU256 4 + wordOf ctx 100).toNat).toNat

/-- Where their proof is. -/
def proofPlace (ctx : CallContext) : U256 := Nat.toU256 4 + wordOf ctx 132

/-- `tag i` is the cell that the call data open in place `i`. -/
def Labels (ctx : CallContext) (tag : Nat → CellTag) : Prop :=
  ∀ i < cellCount ctx, rawAt ctx (cellsPlace ctx) i = rawOf (tag i)

/-- **The bundle in the call data**, once its cells are named. -/
noncomputable def bundleIn (ctx : CallContext) (tag : Nat → CellTag) : MultiBundle :=
  bundleOf ctx (cellsPlace ctx) (proofPlace ctx) (cellCount ctx) tag

/-- **The step in the call data** is `st`, at `position` of the log: an action that a ledger can hold. -/
structure Poses (ctx : CallContext) (st : LedgerAction) (position : Nat) (queued relayed : Bool) : Prop where
  /-- The action can be encoded. -/
  words : Action.fieldsBounded st.action
  /-- The call data hold it. -/
  action : ∃ d, ActionIn ctx (Nat.toU256 4 + wordOf ctx 36) (kindOf st.action) d (fieldsOf st.action) st.signer.toNat
    st.terms.charge st.terms.poster.toNat st.terms.pay
  /-- They say how it came. -/
  flags : FlagsIn ctx (Nat.toU256 4 + wordOf ctx 36) queued relayed
  /-- A signed action did not come through the queue. -/
  signed : Signed st ↔ queued = false
  /-- What it costs is a word. -/
  cost : st.terms.charge + budgetSold st.action < 2 ^ 256
  /-- Its place in the log. -/
  place : wordOf ctx 68 = position.toU256
  /-- The place is an index of 8 bytes. -/
  index : position < 2 ^ 64

/-- **No collision of keccak-256 among the few inputs of this call.** -/
structure CollisionFree (ctx : CallContext) (st : LedgerAction) (position : Nat) : Prop where
  /-- No two cells of the step have one place in the tree. -/
  keys : ∀ id, Counter ctx (cellsPlace ctx) (cellCount ctx) id → KeyInjectiveOn keccak (verifierCells st id)
  /-- No value of theirs, old or new, has the digest of the absent one without being it. -/
  values : ∀ tag, Labels ctx tag → ∀ i < cellCount ctx, ∀ v, (bundleValueAt (bundleIn ctx tag) (tag i) = some v ∨
    ∃ plan, plannedBalances (bundleBalanceReader (bundleIn ctx tag)) st.action st.signer = some plan ∧
      derivedCellValue (bundleValueAt (bundleIn ctx tag)) st position plan (tag i) = some v) →
    Distinct (tag i) v.data.toList

/-- What a run of the contract was told: a call that it made returned `out`, or failed. -/
def Told (T : Frame.Run.Node) (ctx : CallContext) (target : U256) (input : Bytes) : Option Bytes → Prop
  | some out => Evm.Asked T ctx target input out
  | none => Unanswered T ctx target input

/-- **The laws' contract kept to the specification** in this run, wherever it was asked. -/
def LawsKept (T : Frame.Run.Node) (ctx : CallContext) (st : LedgerAction) (position : Nat) (queued relayed : Bool) : Prop :=
  ∀ tag, Labels ctx tag →
    frontierShapeOk keccak (verifierCells st (bundleNextWdId (bundleIn ctx tag))) ((bundleIn ctx tag).cells.map Prod.fst) = true →
    LawsAnswer (Told T ctx ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and (lawsWord ctx))
        (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
          st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 68) (passed ctx (cellsPlace ctx)) (cellCount ctx)))
      (bundleIn ctx tag) st position

/-! ### What the contract answers -/

/-- **The answer that the specification gives**: with a root, the call data open a bundle that the
verifier accepts, the root is the one it computes, and the flag says whether the action applies.  With a
refusal, they hold no bundle that can be read and that the verifier accepts. -/
def Correct (ctx : CallContext) (st : LedgerAction) (position : Nat) : Res → Prop
  | .finished out => ∃ tag r applies, Labels ctx tag ∧
      verifierPostRootMultiWith keccak (preRootIn ctx) st position (bundleIn ctx tag) = some (wordBytes r) ∧
      applies < 2 ∧ (applies = 1 ↔ stepApplies (bundleIn ctx tag) st position) ∧ out = r.toBytes ++ applies.toU256.toBytes
  | .reverted _ => ∀ tag, Labels ctx tag → Framed ctx →
      Readable ctx (cellsPlace ctx) (proofPlace ctx) (cellCount ctx) st (bundleIn ctx tag) →
      verifierPostRootMultiWith keccak (preRootIn ctx) st position (bundleIn ctx tag) = none
  | _ => False

/-- The cells of an accepted bundle are the step's. -/
theorem accepted_shape {ctx : CallContext} {st : LedgerAction} {position : Nat} {tag : Nat → CellTag} {pre r : StateCommit}
    (h : verifierPostRootMultiWith keccak pre st position (bundleIn ctx tag) = some r) :
    FaultProofAdjudicable st.action = true ∧
      pathSort keccak ((List.range (cellCount ctx)).map tag) =
        frontierOf keccak (verifierCells st (bundleNextWdId (bundleIn ctx tag))) := by
  unfold verifierPostRootMultiWith at h
  split at h
  next hc =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
    refine ⟨h1, ?_⟩
    have h3 := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h2).1
    rw [show (bundleIn ctx tag).cells.map Prod.fst = (List.range (cellCount ctx)).map tag by
      unfold bundleIn bundleOf; rw [List.map_map]; rfl] at h3
    exact h3
  next => cases h

/-- **The contract's answer.**  On a call of `KnomosisStepVMRoot`'s step function that poses a step of the
ledger, the program that the deployed bytes lift to answers as the specification does. -/
theorem contract_enter {ctx : CallContext} {st : LedgerAction} {position : Nat} {queued relayed : Bool}
    {answers : U256 → Bytes → Option Bytes → Prop}
    (hl : ctx.calldata.length < 2 ^ 25) (hsel : ctx.calldata.take 4 = [0x3c, 0x65, 0x1d, 0x8e])
    (P : Poses ctx st position queued relayed) (N : CollisionFree ctx st position)
    (L : ∀ tag, Labels ctx tag →
      frontierShapeOk keccak (verifierCells st (bundleNextWdId (bundleIn ctx tag))) ((bundleIn ctx tag).cells.map Prod.fst) = true →
      LawsAnswer (answers ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and (lawsWord ctx))
        (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
          st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 68) (passed ctx (cellsPlace ctx)) (cellCount ctx)))
        (bundleIn ctx tag) st position) :
    Enter prog ctx 0 ⟨[], .empty⟩ (Settled prog ctx answers (Correct ctx st position)) := by
  obtain ⟨d, ha⟩ := P.action
  have h4 : 4 ≤ ctx.calldata.length := by
    have := congrArg List.length hsel
    simp only [List.length_take, List.length_cons, List.length_nil] at this; omega
  have hs : wordOf ctx 0 >>> 224 = Nat.toU256 0x3c651d8e :=
    calldataSelectorWord_shr (by rw [← calldataSelector_take_four, hsel]; decide) (by omega)
  refine select_enter (by omega) h4 hs ?_
  refine frame_enter (by omega) (fun hF z => .inl fun tag _ F => absurd F hF) fun F => ?_
  have hn : cellCount ctx < 2 ^ 20 := by have := F.count.2; unfold cellCount; omega
  have A : Asked ctx (wordOf ctx 100) (wordOf ctx 36) (proofPlace ctx) d (cellCount ctx) st position queued relayed :=
    ⟨by omega, hn, (eq_word rfl), rfl, P.words, ha, P.flags, P.signed, P.cost, P.place, P.index, N.keys, N.values⟩
  refine front_enter A settled_asking (fun _ h => .inl h) (f := 128) ?_ (by omega) (fun tag C => L tag (fun i hi => (C.raw i hi).2) ?_)
    (fun hno z tag ht _ R => ?_) fun tag C r ap R h1 h2 h3 => ⟨tag, r, ap, fun i hi => (C.raw i hi).2, h1, h2, h3, rfl⟩
  · refine ⟨wordAt_same rfl, by omega, by omega, ?_⟩
    rw [wordAt_other (.inl (by omega))]
    decide +kernel
  · refine beq_iff_eq.2 ?_
    rw [show (bundleIn ctx tag).cells.map Prod.fst = (List.range (cellCount ctx)).map tag by
      unfold bundleIn bundleOf; rw [List.map_map]; rfl]
    exact C.all
  · by_contra hne
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨hj, hall⟩ := accepted_shape hr
    have hnd : ((List.range (cellCount ctx)).map tag).Nodup :=
      (((pathSort_perm _).symm.trans (.of_eq hall)).nodup_iff.2 (frontierOf_keys_nodup keccak_32 _).of_map)
    have hid : bundleNextWdId (bundleIn ctx tag) < 2 ^ 64 := by
      unfold bundleNextWdId
      cases h : (bundleValueAt (bundleIn ctx tag) .bridgeNextWdId).bind decodeNatCellValue with
      | none => decide
      | some c => obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.1 h; exact decodeNatCellValue_lt h
    have hcells := cells_bounded P.words hid (st := st)
    have hmem (i : Nat) (hi : i < cellCount ctx) : tag i ∈ verifierCells st (bundleNextWdId (bundleIn ctx tag)) :=
      mem_frontierOf _ _ (hall ▸ (pathSort_perm _).mem_iff.2 (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
    have hc : Counter ctx (cellsPlace ctx) (cellCount ctx) (bundleNextWdId (bundleIn ctx tag)) := by
      by_cases hk : ∀ i < cellCount ctx, kindAt ctx (cellsPlace ctx) i ≠ Nat.toU256 6
      · refine .inl ⟨hk, ?_⟩
        exact nextId_of (pf := proofPlace ctx) ht hnd (.inl ⟨hk, rfl⟩)
      · push Not at hk
        obtain ⟨i, hi, h1⟩ := hk
        have h2 : kindAt ctx (cellsPlace ctx) i = (tag i).kindIndex.toU256 := congrArg Prod.fst (ht i hi)
        have h3 := counter_kind (h2 ▸ h1)
        obtain ⟨c, h4⟩ := R.counter (counter_cell (h3 ▸ hmem i hi))
        have h5 := h4
        rw [← h3] at h5
        unfold bundleIn at h5
        rw [bundle_value hnd hi] at h5
        exact .inr ⟨i, hi, h1, by rw [show bundleNextWdId (bundleIn ctx tag) = c by unfold bundleNextWdId; rw [h4]; rfl]; exact h5⟩
    exact hno tag ⟨by omega, hn, (eq_word rfl), rfl, fun i hi => ⟨hmem i hi, ht i hi⟩, hnd, hall, hcells, N.keys _ hc, hj,
      inWords_of_bounded P.words, ha, P.flags, P.signed, P.cost, P.place, P.index, N.values tag ht⟩ ⟨R, r, hr⟩

/-- **The step contract is its specification**, by its deployed bytes.  A call of the step function that
poses a step of the ledger, and that does not halt exceptionally, returns the root that
`verifierPostRootMultiWith` computes from the bundle in the call data, with the flag that says whether
the action applies; or it reverts, and then the call data hold no bundle that the verifier accepts. -/
theorem contract_correct {x : Frame.Running} {ex : Frame.Exit} {st : LedgerAction} {position : Nat} {queued relayed : Bool}
    (hcode : x.context.code = Lift.KnomosisStepVMRoot.code) (hpc : x.pc = 0)
    (hstack : x.state.machine.stack = []) (hmem : x.state.machine.memory = .empty)
    (hrules : x.context.block.rules.stateGas = none) (t : Frame.Run x (.exit (.ok ex))) (hstops : Stops ex)
    (hl : x.context.calldata.length < 2 ^ 25) (hsel : x.context.calldata.take 4 = [0x3c, 0x65, 0x1d, 0x8e])
    (P : Poses x.context st position queued relayed) (N : CollisionFree x.context st position)
    (L : LawsKept ⟨x, .ok ex, t⟩ x.context st position queued relayed) :
    match ex with
    | .finished out _ => Correct x.context st position (.finished out)
    | .reverted out _ => Correct x.context st position (.reverted out)
    | .halted .. => False := by
  obtain ⟨r, hr, hs⟩ := of_program hcode hpc hstack hmem hstops t (contract_enter hl hsel P N L)
  obtain ⟨r, hr, hq⟩ := settled_sound hstops hrules hr (fun _ _ _ h => h) (fun _ _ h => h) hs
  cases r with
  | finished out => cases ex <;> first | exact hr.elim | (cases hr; exact hq)
  | reverted out => cases ex <;> first | exact hr.elim | (cases hr; exact hq)
  | _ => exact hq.elim

end Knomosis.StepVMRoot
