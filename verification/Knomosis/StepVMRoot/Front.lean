-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Whole

/-!
Knomosis.StepVMRoot.Front: the step contract from the read call data to its
answer: which cells the step takes, that the opened ones are those, and then
`whole_enter` (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.Deals LegalKernel.FaultProof.StepVMCoherence

variable {ctx : Env} {n position id : Nat} {st : LedgerAction} {x act pre pf d : U256} {tag : Nat → CellTag}
  {queued relayed : Bool}

/-! ### The cells -/

/-- An action that can be posted has numbers that fit their words. -/
theorem inWords_of_bounded {a : Action} (h : Action.fieldsBounded a) : InWords a := by
  cases a with
  | depositWithFee x u p dep s =>
    obtain ⟨-, h1, h2, h3⟩ := h
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right ..) h1, Nat.lt_of_le_of_lt (Nat.le_add_left ..) h1, h2, h3⟩
  | declareLocalPolicy p => exact ⟨h.1, h.2.1⟩
  | replaceKey => trivial
  | deal a =>
    cases a with
    | openPool => exact ⟨Nat.lt_trans h.1 (of_decide_eq_true rfl), Nat.lt_trans h.2 (of_decide_eq_true rfl)⟩
    | openDeal => exact ⟨h.1, Nat.lt_trans h.2.1 (of_decide_eq_true rfl), Nat.lt_trans h.2.2.1 (of_decide_eq_true rfl), Nat.lt_trans h.2.2.2 (of_decide_eq_true rfl)⟩
    | _ => exact h
  | _ => exact h

/-- The cells of a step have keys that fit. -/
theorem cells_bounded (h : Action.fieldsBounded st.action) (hid : id < 2 ^ 64) : ∀ t ∈ verifierCells st id, t.KeyBounded := by
  have wide {d : Nat} (h : d < 2 ^ 64) : d < 256 ^ 32 := Nat.lt_of_lt_of_le h (by decide)
  intro t ht
  refine CellTag.keyBounded_of_bridge (fun d he => wide ?_) (fun w he => wide ?_) <;> subst he <;>
    rcases List.mem_append.1 ht with ht | ht
  · rcases writes_consumed ht with ⟨_, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> rw [e] at h
    · exact h.2.2.2
    · exact h.2.2.1
  · exact absurd ht (by
      cases st.action with
      | room a => rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;> simp [Action.readCells, RoomAction.readCells, Governance.RoomAction.reads, roomCell]
      | swap a => cases a <;> simp [Action.readCells, SwapAction.readCells]
      | deal a => cases a <;> simp [Action.readCells, DealAction.readCells]
      | _ => simp [Action.readCells])
  · rw [(writes_pending ht).1]; exact hid
  · exact absurd ht (by
      cases st.action with
      | room a => rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;> simp [Action.readCells, RoomAction.readCells, Governance.RoomAction.reads, roomCell]
      | swap a => cases a <;> simp [Action.readCells, SwapAction.readCells]
      | deal a => cases a <;> simp [Action.readCells, DealAction.readCells]
      | _ => simp [Action.readCells])

/-- Only a withdrawal takes the counter of withdrawals. -/
theorem counter_cell (h : .bridgeNextWdId ∈ verifierCells st id) : kindOf st.action = 14 := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨_, _, _, _, _, e⟩ := writes_counter h
    rw [e]; rfl
  · exact absurd h (by
      cases st.action with
      | room a => rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;> simp [Action.readCells, RoomAction.readCells, Governance.RoomAction.reads, roomCell]
      | swap a => cases a <;> simp [Action.readCells, SwapAction.readCells]
      | deal a => cases a <;> simp [Action.readCells, DealAction.readCells]
      | _ => simp [Action.readCells])

/-! ### The call -/

/-- **The counter of withdrawals as the opened cells give it**: zero where none of them is the counter. -/
def Counter (ctx : CallContext) (o : U256) (n id : Nat) : Prop :=
  (∀ i < n, kindAt ctx o i ≠ Nat.toU256 6) ∧ id = 0 ∨
    ∃ i < n, kindAt ctx o i = Nat.toU256 6 ∧ decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = some id

/-- **The call data as the entry point has read them**: the arrays start at `x` and `pf`, the action at `act`. -/
structure Asked (ctx : CallContext) (x act pf d : U256) (n : Nat) (st : LedgerAction) (position : Nat)
    (queued relayed : Bool) : Prop where
  /-- The call data are short. -/
  data : ctx.calldata.length < 2 ^ 32
  /-- So is the list of cells. -/
  few : n < 2 ^ 20
  /-- Its length. -/
  length : wordOf ctx (Nat.toU256 4 + x).toNat = n.toU256
  /-- Where the proof is. -/
  proof : Nat.toU256 4 + wordOf ctx 132 = pf
  /-- The action could be posted. -/
  words : Action.fieldsBounded st.action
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
  /-- No two cells of the step have one place in the tree. -/
  keys : ∀ id, Counter ctx (x + Nat.toU256 36) n id → KeyInjectiveOn keccak (verifierCells st id)
  /-- No value of theirs, old or new, has the digest of the absent one without being it. -/
  distinct : ∀ tag : Nat → CellTag, (∀ i < n, rawAt ctx (x + Nat.toU256 36) i = rawOf (tag i)) →
    ∀ i < n, ∀ v, (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag) (tag i) = some v ∨
      ∃ plan, plannedBalances (bundleBalanceReader (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st.action st.signer = some plan ∧
        derivedCellValue (bundleValueAt (bundleOf ctx (x + Nat.toU256 36) pf n tag)) st position plan (tag i) = some v) →
      Distinct (tag i) v.data.toList

/-- The bundle's counter is what the contract found. -/
theorem nextId_of {o : U256} (hraw : ∀ i < n, rawAt ctx o i = rawOf (tag i)) (hnd : ((List.range n).map tag).Nodup)
    (h : Counter ctx o n id) :
    bundleNextWdId (bundleOf ctx o pf n tag) = id := by
  have hk (i : Nat) (hi : i < n) : kindAt ctx o i = (tag i).kindIndex.toU256 := congrArg Prod.fst (hraw i hi)
  unfold bundleNextWdId
  rcases h with ⟨h, rfl⟩ | ⟨i, hi, h1, h2⟩
  · rw [bundle_none fun ht => ?_]
    · rfl
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 ht
      have hi := List.mem_range.1 hi
      exact h i hi (by rw [hk i hi, e]; rfl)
  · rw [hk i hi] at h1
    rw [← counter_kind h1, bundle_value hnd hi]
    show (decodeNatCellValue _).getD 0 = id
    rw [h2]; rfl

section Asked

variable {Q Q' : Res → Prop} {answers : U256 → Bytes → Option Bytes → Prop} {m : Memory} {s : List U256} {f : Nat} {a : U256}

/-- A place in the action, from either end. -/
theorem action_place {k : Nat} : Nat.toU256 4 + act + Nat.toU256 k = act + Nat.toU256 (k + 4) := by
  refine U256.toNat_inj _ _ ?_
  rw [U256.toNat_add, U256.toNat_add, U256.toNat_add, U256.toNat_toU256, U256.toNat_toU256, U256.toNat_toU256]
  simp only [Nat.lowBits_eq]; omega

/-- L1 does not judge the two bulk actions. -/
theorem bulk_enter {k : Nat} {signer poster l i : U256} (hk : k = 6 ∨ k = 7) (h : ∀ z, Q (.reverted z)) :
    Ends prog ctx t_0f05_c283 ⟨poster :: k.toU256 :: d :: signer :: i :: l :: x :: act :: a :: s, m⟩ Q := by
  rcases hk with rfl | rfl <;> steps_lit [lit_sub, code 15, code 16, code 49, code 160, code 160, code 133, code 47, code 48, code 51] <;> exact h _

/-- The action, where the first half of the contract looks for it. -/
theorem Asked.at (A : Asked ctx x act pf d n st position queued relayed) :
    ActionAt ctx act (kindOf st.action) d (fieldsOf st.action) st.signer.toNat := by
  have h := A.action
  have h1 := h.inside
  have h2 := h.len
  have h3 := h.data
  have h4 := h.signerAt
  rw [action_place] at h1 h2 h3 h4
  exact ⟨h.kind, h.small, h1, h2, h3, h4⟩

/-- **From the read call data to the answer.** -/
theorem front_enter (A : Asked ctx x act pf d n st position queued relayed)
    (hQ : Asking prog ctx answers Q' Q) (hQ' : ∀ r, Q r → Q' r) (hm : Free m f) (h288 : 288 ≤ f) (hf : f ≤ 2 ^ 34)
    (hs : (ctx.slots (Nat.toU256 0)).isSome) (hpre : wordOf ctx 4 = pre)
    (hlaws : ∀ tag, Called ctx x act pf d n tag st position queued relayed → (∀ i < n, (valueAt ctx (x + Nat.toU256 36) i).length ≤ ctx.calldata.length) →
      ∀ (V : Prop) [Decidable V], LawsAnswer V (answers ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and (lawsWord ctx))
        (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
          st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 0x44) (passed ctx (x + Nat.toU256 36)) n V))
      (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position)
    (hrev : (∀ tag, Called ctx x act pf d n tag st position queued relayed →
      ¬ (Readable ctx (x + Nat.toU256 36) pf n st (bundleOf ctx (x + Nat.toU256 36) pf n tag) ∧
        ∃ r, verifierPostRootMultiWith keccak (wordBytes pre) st position (bundleOf ctx (x + Nat.toU256 36) pf n tag) = some r)) →
      ∀ z, Q (.reverted z))
    (hfin : ∀ tag, Called ctx x act pf d n tag st position queued relayed → ∀ (r : U256) (ap : Nat),
      Readable ctx (x + Nat.toU256 36) pf n st (bundleOf ctx (x + Nat.toU256 36) pf n tag) →
      verifierPostRootMultiWith keccak (wordBytes pre) st position (bundleOf ctx (x + Nat.toU256 36) pf n tag) = some (wordBytes r) →
      ap < 2 → (ap = 1 ↔ stepApplies (bundleOf ctx (x + Nat.toU256 36) pf n tag) st position) →
      Q (.finished (r.toBytes ++ ap.toU256.toBytes))) :
    Ends prog ctx t_0ebc_c283 ⟨x :: act :: a :: s, m⟩ Q' := by
  have hn := A.few
  have hd := A.data
  have hrev' (h : ∀ tag, Called ctx x act pf d n tag st position queued relayed →
      Readable ctx (x + Nat.toU256 36) pf n st (bundleOf ctx (x + Nat.toU256 36) pf n tag) → False) : ∀ z, Q' (.reverted z) :=
    fun z => hQ' _ (hrev (fun tag C h' => h tag C h'.1) z)
  have hfine : (¬ ∀ i < n, Fine ctx (x + Nat.toU256 36) i) → ∀ z, Q' (.reverted z) := fun h => hrev' fun _ _ h' => h h'.fine
  -- Once the counter is known, the rest is the same for all.
  have key (m' : Memory) (f' id : Nat) (hm' : Free m' f') (hlow : 288 ≤ f') (hf' : f' ≤ 2 ^ 35) (hid : id < 2 ^ 64)
      (h : Counter ctx (x + Nat.toU256 36) n id) :
      Enter prog ctx 121 ⟨(Nat.toU256 4 + act) :: Nat.toU256 0xed9 :: act :: x :: id.toU256 :: a :: s, m'⟩
        (Then prog ctx t_0ed9_c283 Q') := by
    have hA := A.at
    rw [hA.kind_enter, then_returned]
    steps [hA.fields_enter, hA.signer_enter A.action.signer_lt]
    rw [show act + Nat.toU256 164 = Nat.toU256 4 + act + Nat.toU256 160 from action_place.symm, A.action.poster_enter, then_returned]
    have hw := A.words
    have hbig := hlow
    by_cases hj : FaultProofAdjudicable st.action = true
    · have hcells := cells_bounded hw hid
      refine writes_of (id := id) ⟨hm', by omega, A.action.fields, A.action.signer_lt⟩ hj (inWords_of_bounded hw) fun m1 p f1 k1 hf1 => ?_
      refine first_place hm' k1 (by have := k1.grown.le; omega) hA A.action.signer_lt A.action.poster_lt fun m2 k2 => ?_
      refine reads_of ⟨k2.grown.free, by have := k2.grown.le; omega, A.action.fields, A.action.signer_lt⟩ hj fun m3 rp f3 k3 hf3 => ?_
      have hcs : (some (raw 13 st.terms.poster.toNat 0) :: (tailCells st.action st.signer id).map fun t => some (rawOf t)) =
          ((verifierWriteCells st id).map rawOf).map some := by
        rw [write_cells, List.map_map]; rfl
      have hlen := few_cells (st := st) (id := id)
      rw [verifierCells, List.length_append] at hlen
      refine merge (ws := (verifierWriteCells st id).map rawOf) (rs := (st.action.readCells st.signer).map rawOf) k3.grown.free
        (hcs ▸ k2.cells.grown k3.grown) k3.cells (by rw [List.length_map, List.length_map]; omega) fun m4 q k4 => ?_
      have hlist : ListAt m4 _ q ((verifierCells st id).map rawOf) := ⟨k4.grown.free, by
        rw [verifierCells, List.map_append]; exact k4.cells, fun c hc => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
        have := kindIndex_small t
        show t.kindIndex.toU256.toNat < 256
        rw [toNat_word (by omega)]; exact this⟩
      have hback (tag : Nat → CellTag) (C : Called ctx x act pf d n tag st position queued relayed) :
          bundleNextWdId (bundleOf ctx (x + Nat.toU256 36) pf n tag) = id := nextId_of (fun i hi => (C.raw i hi).2) C.nodup h
      refine shape_enter hlist hs A.length (by omega) hfine (fun ho => hrev' fun tag C _ => ho ?_) fun m5 g5 ho => ?_
      · have h1 := C.raw
        have h2 := C.all
        rw [frontierCells, hback tag C] at h2
        exact opens_of_frontier (fun i hi => (h1 i hi).2) hcells (A.keys id h) h2
      obtain ⟨tag, h1, h2, h3⟩ := frontier_of_opens ho hcells (A.keys id h)
      have hb := nextId_of (pf := pf) (fun i hi => (h1 i hi).2) h2 h
      have C : Called ctx x act pf d n tag st position queued relayed :=
        ⟨A.data, A.few, A.length, A.proof, by rw [frontierCells, hb]; exact h1, h2, by rw [frontierCells, hb]; exact h3,
          by rw [frontierCells, hb]; exact hcells, by rw [frontierCells, hb]; exact A.keys id h, hj, inWords_of_bounded hw,
          A.action, A.flags, A.signed, A.cost, A.place, A.index, A.distinct tag fun i hi => (h1 i hi).2⟩
      have := whole_enter (pre := pre) (s := q.toU256 :: ((st.action.readCells st.signer).map rawOf).length.toU256 :: act :: rp.toU256 ::
          (verifierWriteCells st id).length.toU256 :: x :: q.toU256 :: a :: s) hQ hQ' ?_ C
        (by rw [frontierCells, hb]; exact hlist.grown g5) hpre (hlaws tag C)
        (fun hno => hrev fun tag' C' hyes => ?_) (hfin tag C)
      · rw [hb] at this
        rw [List.length_map]; exact this
      · rw [List.length_map, List.length_map]; omega
      · have e : bundleOf ctx (x + Nat.toU256 36) pf n tag' = bundleOf ctx (x + Nat.toU256 36) pf n tag := by
          unfold bundleOf
          congr 1
          refine List.map_congr_left fun i hi => ?_
          have hi := List.mem_range.1 hi
          rw [rawOf_inj (C'.bounded _ (C'.raw i hi).1) (C.bounded _ (C.raw i hi).1) ((C'.raw i hi).2.symm.trans (C.raw i hi).2)]
        rw [e] at hyes
        exact hno hyes
    · refine bulk_enter ?_ fun z => hQ' _ (hrev (fun tag C => absurd C.judged hj) z)
      cases e : st.action <;> rw [e] at hj <;> first | exact absurd rfl hj | exact .inl rfl | exact .inr rfl
  steps [A.length]
  refine nextId_enter (by omega) hm hd (by omega) hfine (fun h0 => ?_) (fun i hi h1 _ h2 => ?_) fun i hi h1 _ m' f' v g hf' hv h2 => ?_
  · steps []
    exact key m f 0 hm h288 (by omega) (by omega) (.inl ⟨h0, rfl⟩)
  · steps []
    refine hrev' fun tag C R => ?_
    have hk : kindAt ctx (x + Nat.toU256 36) i = (tag i).kindIndex.toU256 := congrArg Prod.fst (C.raw i hi).2
    rw [hk] at h1
    have ht := counter_kind h1
    obtain ⟨c, hc⟩ := R.counter (counter_cell (ht ▸ (C.raw i hi).1))
    rw [← ht, bundle_value C.nodup hi] at hc
    exact nomatch h2.symm.trans hc
  · steps []
    exact key m' f' v g.free (Nat.le_trans h288 g.le) (by omega) hv (.inr ⟨i, hi, h1, h2⟩)

end Asked

end Knomosis.StepVMRoot
