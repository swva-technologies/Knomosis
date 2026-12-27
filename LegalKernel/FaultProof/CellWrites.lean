-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.CellWrites — the cell-write primitives, and the
per-step completeness obligation the fault proof consumes.

Two concerns, kept together because the second is stated over the
first.

**The primitives.**  A step's writes are a list of `(cell, value)`
pairs.  `applyCellWrites` lands them, and the two `getCellValue_…`
laws say a written cell reads back its value while an unwritten one
does not move.  `CellTag.appendOnly` names the three kinds `setCell`
declines to clear, because no `Action` un-consumes a deposit, retires
a pending withdrawal or removes a registry entry inside one step.

**The obligation.**  `WriteSetComplete pre post st` says
the advance moves no cell `LedgerAction.writeCellsAt` omits.  That is the
hypothesis `verifierPostRootMulti_complete` (`Terminate.lean`) takes —
via `agreeOffOpened_openedOf` — so it is what makes the merged walk's
"one wire, two roots" argument sound: a cell the frontier does not
open is a cell the step does not move, hence a sibling both roots
share.  `writeSetComplete_of_field_footprints` reduces it to one
footprint per field, and `StepWriteSets.lean` supplies them for all
variants.

This module once also hosted the CHAINED fold — `canonicalCellChain`,
`ChainCoherent` and the per-link coherence machinery — which was the
consensus surface before the pre-root multiproof replaced it.  That is
gone; what survives is what the multiproof still consumes.

**Why cells and not states.**  Two reasons, and the second is the
load-bearing one.

`ExtendedState` EQUALITY is out of reach: `Std.TreeMap` is a balanced
search tree, the production advance and a `setCell` chain insert the
same bindings in different orders, and Lean core has no pointwise
lemma concluding `=` on it.  It does have an extensional EQUIVALENCE —
`TreeMap.Equiv` (`~m`), built from pointwise lookups by
`Equiv.of_forall_constGet?_eq` and reduced to `toList` equality by
`equiv_iff_toList_eq` — which would carry through `stateCellEntries`
to the root.  So map-level agreement is reachable in principle.

It is also the WRONG target, and that is the real reason.  Map
agreement is strictly stronger than what the root observes:
`stateCellEntries` drops canonically-absent cells, so a balance
written to zero and a balance never written are cell-identical and
root-identical while their maps differ pointwise.
A transfer of a whole balance leaves a zero, so that pair is
reachable — a per-variant proof phrased over maps would be attempting
a hypothesis that is FALSE on a real action.  Pinned by
`faultproof-cell-writes`'s "cell agreement is STRICTLY WEAKER than map
agreement".

`docs/dev_history/state_root_merkleisation_plan.md` §4.
-/

import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.CanonicalBounds
import LegalKernel.FaultProof.StateCellsInjective
import LegalKernel.FaultProof.RoomCells
import LegalKernel.FaultProof.SwapCells
import LegalKernel.FaultProof.DealCells
import LegalKernel.FaultProof.StepVariants
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding

/-! ## A step's writes as a list -/

/-- One cell write: the cell and the value it takes. -/
abbrev CellWrite := CellTag × ByteArray

/-- Apply a write list in order.  The state a step's writes produce,
    read off the writes alone. -/
def applyCellWrites (es : ExtendedState) : List CellWrite → ExtendedState
  | []           => es
  | (t, v) :: ws => applyCellWrites (setCell es t v) ws

/-- **Writes are local, in bulk.**  A cell no write in the list names
    reads exactly as it did before.

    The list-level form of `getCellValue_setCell_ne`, and what every
    per-variant proof uses to dispose of the infinitely many cells a
    step does not touch. -/
theorem getCellValue_applyCellWrites_of_not_written :
    ∀ (ws : List CellWrite) (es : ExtendedState) (t : CellTag),
      (∀ w ∈ ws, w.1 ≠ t) →
      getCellValue (applyCellWrites es ws) t = getCellValue es t := by
  intro ws
  induction ws with
  | nil => intro _ _ _; rfl
  | cons w rest ih =>
    obtain ⟨t₀, v⟩ := w
    intro es t h
    show getCellValue (applyCellWrites (setCell es t₀ v) rest) t = _
    rw [ih (setCell es t₀ v) t (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))]
    exact getCellValue_setCell_ne es t t₀ v
      (fun he => h (t₀, v) List.mem_cons_self (he ▸ rfl))

/-- The value a written cell ends up holding: whatever `setCell` left
    there, provided no LATER write names the same cell.

    Stated with the read-back left to the caller because read-back is
    conditional — `setCell` decodes what it is handed, so a value
    outside the arm's encoder image is a no-op.  Composing this with
    `CellStore`'s per-kind read-back laws is what gives a variant its
    written values. -/
theorem getCellValue_applyCellWrites_of_written
    (pre : List CellWrite) (t : CellTag) (v : ByteArray) (post : List CellWrite)
    (es : ExtendedState) (h : ∀ w ∈ post, w.1 ≠ t) :
    getCellValue (applyCellWrites es (pre ++ (t, v) :: post)) t
      = getCellValue (setCell (applyCellWrites es pre) t v) t := by
  induction pre generalizing es with
  | nil => exact getCellValue_applyCellWrites_of_not_written post _ t h
  | cons w rest ih =>
    obtain ⟨t₀, v₀⟩ := w
    exact ih (setCell es t₀ v₀)

/-! ## The round-trip law

A step's write list sets each cell it names to the value the
production advance gives it — so every value written is one
`getCellValue` produced.  That is exactly the class the per-kind laws
above cover, and this composes them into the single statement the
write list needs.

The alternative would be for each per-variant
proofs to pick the right per-kind law for each of its up-to-six cells.
This does it once, over all fifteen kinds. -/

/-- The three cells `setCell` cannot clear.

    Writing the canonical absent marker at these kinds is a NO-OP,
    not an erase: no `Action` removes a registry entry, un-consumes a
    deposit or retires a pending withdrawal inside a single step, so
    the write primitive declines to express it and the fault proof
    cannot be shown a step that does.

    `localPolicy` is deliberately absent from this list — writing its
    absent marker IS a real erase, because `revokeLocalPolicy` needs
    one. -/
def CellTag.appendOnly : CellTag → Bool
  | .registry _       => true
  | .bridgeConsumed _ => true
  | .bridgePending _  => true
  | _                 => false

/-- A cell value built from a non-empty byte list has non-zero size —
    which is exactly what `setCell`'s absent-marker guard tests.

    Stated on `.size = 0` rather than on `= ByteArray.empty` because
    that is the form the guard takes, and because reducing
    `ByteArray.empty` under `simp` loops on `ByteArray.size`. -/
private theorem byteArray_mk_size_ne_zero (l : List UInt8) (h : l ≠ []) :
    ¬ (ByteArray.mk l.toArray).size = 0 := by
  intro hs
  simp [ByteArray.size] at hs
  exact h hs

/-- An entry written from its own bytes reads back, present or absent. -/
private theorem getElem?_writeEntry_self {κ α : Type} {cmp : κ → κ → Ordering}
    [Std.TransCmp cmp] [Encodable α] (m : Std.TreeMap κ α cmp) (k : κ) (o : Option α)
    (h_ne : ∀ v : α, Encodable.encode v ≠ [])
    (h : ∀ v, o = some v → Encodable.decode (Encodable.encode v) = .ok (v, [])) :
    (writeEntry m k (entryCellValue o))[k]? = o := by
  cases o with
  | none => simp [writeEntry, entryCellValue, Std.TreeMap.getElem?_erase_self]
  | some v =>
    have hd := h v rfl
    unfold writeEntry entryCellValue
    rw [ite_eq_right (byteArray_mk_size_ne_zero _ (h_ne v))]
    simp only [hd]
    exact Std.TreeMap.getElem?_insert_self

/-- At the append-only kinds an empty value holds nothing: every encoder
    opens with a head. -/
private theorem cellDatum_of_absent {es : ExtendedState} {t : CellTag}
    (h_kind : t.appendOnly = true) (h : getCellValue es t = canonicalAbsentValue t) :
    cellDatum es t = cellDatum .empty t := by
  have empty_ne {bs : List UInt8} (hb : bs ≠ []) : ByteArray.mk bs.toArray ≠ .empty := fun he =>
    byteArray_mk_size_ne_zero bs hb (congrArg ByteArray.size he)
  rw [getCellValue_eq_value] at h
  cases t with
  | registry a =>
    simp only [cellDatum] at h ⊢
    cases h_r : es.registry[a]? with
    | none => simp [ExtendedState.empty, KeyRegistry.empty]
    | some pk =>
      rw [h_r] at h
      exact absurd h (empty_ne (by simp [Encodable.encode, encodeBytesList, cborHeadEncode]))
  | bridgeConsumed d =>
    simp only [cellDatum] at h ⊢
    cases h_r : es.bridge.consumed[d]? with
    | none => simp [ExtendedState.empty, BridgeState.empty]
    | some rec =>
      rw [h_r] at h
      exact absurd h (empty_ne (by simp [Bridge.DepositRecord.encode, Encodable.encode, cborHeadEncode]))
  | bridgePending w =>
    simp only [cellDatum] at h ⊢
    cases h_r : es.bridge.pending[w]? with
    | none => simp [ExtendedState.empty, BridgeState.empty]
    | some pw =>
      rw [h_r] at h
      exact absurd h (empty_ne
        (by simp [Bridge.PendingWithdrawal.encode, Encodable.encode, cborHeadEncode]))
  | _ => cases h_kind

/-- **Writing what one state's cell reads makes another state hold it.**
    The decoded form of `getCellValue_setCell_getCellValue`, whose
    docstring explains the two side conditions. -/
theorem cellDatum_setCell_getCellValue
    (target source : ExtendedState) (t : CellTag)
    (h_bounds : ExtendedState.CanonicalBounds source)
    (h_append : t.appendOnly = true →
      getCellValue source t = canonicalAbsentValue t →
      getCellValue target t = canonicalAbsentValue t) :
    cellDatum (setCell target t (getCellValue source t)) t = cellDatum source t := by
  have amount {n : Nat} (h : n < 256 ^ 32) :
      decodeAmount (amountCellValue n).data.toList = .ok (n, []) := by
    simpa [amountCellValue] using amount_roundtrip_empty n h
  have nat {n : Nat} (h : n < 256 ^ 8) :
      Encodable.decode (T := Nat) (natCellValue n).data.toList = .ok (n, []) := by
    simpa [natCellValue] using nat_roundtrip_empty n h
  -- Writing the absent marker at an append-only kind changes nothing, and
  -- the target's cell is absent already.
  have absent (h_kind : t.appendOnly = true) (h_v : getCellValue source t = .empty)
      (h_abs : canonicalAbsentValue t = .empty) (h_id : setCell target t .empty = target) :
      cellDatum (setCell target t (getCellValue source t)) t = cellDatum source t := by
    rw [h_v, h_id, cellDatum_of_absent h_kind (h_v.trans h_abs.symm),
      cellDatum_of_absent h_kind (h_append h_kind (h_v.trans h_abs.symm))]
  have hz : ByteArray.empty.size = 0 := rfl
  cases t with
  | balance r a =>
    simp only [setCell, getCellValue_balance, cellDatum, LegalKernel.getBalance_setBalance_same,
      amount (getBalance_lt_of_canonicalBounds source r a h_bounds)]
  | nonce a =>
    simp only [setCell, getCellValue_nonce, cellDatum,
      nat (expectsNonce_lt_of_canonicalBounds source a h_bounds)]
    simp only [expectsNonce, LegalKernel.RBMap.find?_insert_self, Option.getD_some]
  | registry a =>
    cases h_r : source.registry[a]? with
    | none =>
      exact absent rfl (by rw [getCellValue_registry, h_r]) rfl (by simp only [setCell, hz, ite_true])
    | some pk =>
      have hne : ¬ (keyCellValue pk).size = 0 := byteArray_mk_size_ne_zero _
        (by simp [Encodable.encode, encodeBytesList, cborHeadEncode])
      have hd : Encodable.decode (T := ByteArray) (keyCellValue pk).data.toList = .ok (pk, []) := by
        simpa [keyCellValue] using byteArray_roundtrip_empty pk
          (registry_size_lt_of_canonicalBounds source a pk h_r h_bounds)
      simp only [setCell, getCellValue_registry, h_r, hne, ite_false, hd, cellDatum,
        LegalKernel.RBMap.find?_insert_self]
  | localPolicy a =>
    cases h_p : source.localPolicies[a]? with
    | none =>
      simp only [setCell, getCellValue_localPolicy, h_p, hz, ite_true, cellDatum,
        LocalPolicies.revoke, Std.TreeMap.getElem?_erase_self]
    | some p =>
      have hne : ¬ (policyCellValue p).size = 0 := byteArray_mk_size_ne_zero _
        (by simp [Encodable.encode, LocalPolicy.encode, encodeList, cborHeadEncode])
      have hd : Encodable.decode (T := LocalPolicy) (policyCellValue p).data.toList
          = .ok (p, []) := by
        simpa [policyCellValue] using localPolicy_roundtrip_empty p
          (localPolicy_bounded_of_canonicalBounds source a p h_p h_bounds)
      simp only [setCell, getCellValue_localPolicy, h_p, hne, ite_false, hd, cellDatum,
        LocalPolicies.declare, LegalKernel.RBMap.find?_insert_self]
  | bridgeConsumed d =>
    cases h_d : source.bridge.consumed[d]? with
    | none =>
      exact absent rfl (by rw [getCellValue_bridgeConsumed, h_d]) rfl
        (by simp only [setCell, hz, ite_true])
    | some rec =>
      have hne : ¬ (depositCellValue rec).size = 0 := byteArray_mk_size_ne_zero _
        (by simp [Bridge.DepositRecord.encode, Encodable.encode, cborHeadEncode])
      have hd : Bridge.DepositRecord.decode (depositCellValue rec).data.toList = .ok (rec, []) := by
        simpa [depositCellValue] using depositRecord_roundtrip rec []
          (depositRecord_bounded_of_canonicalBounds source d rec h_d h_bounds)
      simp only [setCell, getCellValue_bridgeConsumed, h_d, hne, ite_false, hd, cellDatum,
        BridgeState.markConsumed, LegalKernel.RBMap.find?_insert_self]
  | bridgePending w =>
    cases h_w : source.bridge.pending[w]? with
    | none =>
      exact absent rfl (by rw [getCellValue_bridgePending, h_w]) rfl
        (by simp only [setCell, hz, ite_true])
    | some pw =>
      obtain ⟨h_res, h_amt, h_fee, h_idx, h_wid⟩ :=
        pendingWithdrawal_bounded_of_canonicalBounds source w pw h_w h_bounds
      have hne : ¬ (withdrawalCellValue pw).size = 0 := byteArray_mk_size_ne_zero _
        (by simp [Bridge.PendingWithdrawal.encode, Encodable.encode, cborHeadEncode])
      have hd : Bridge.PendingWithdrawal.decode (withdrawalCellValue pw).data.toList = .ok (pw, []) := by
        simpa [withdrawalCellValue] using
          pendingWithdrawal_roundtrip pw [] h_res h_amt h_fee h_idx h_wid
      simp only [setCell, getCellValue_bridgePending, h_w, hne, ite_false, hd, cellDatum,
        LegalKernel.RBMap.find?_insert_self]
  | bridgeNextWdId =>
    simp only [setCell, getCellValue_bridgeNextWdId, nat h_bounds.bs_nxt, cellDatum]
  | budget a =>
    simp only [setCell, getCellValue_budget, cellDatum, nat (h_bounds.budget_val a),
      BudgetState.balance_insert, ite_true]
  | room r =>
    exact congrArg CellDatum.room (getElem?_writeEntry_self _ _ _
      (fun v => by cases v <;> simp [Encodable.encode, cborHeadEncode]) fun v hv => by
      simpa using room_roundtrip v [] (h_bounds.gov_room (r, v) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)))
  | role r a =>
    exact congrArg CellDatum.role (getElem?_writeEntry_self _ _ _
      (fun v => by cases v <;> simp [Encodable.encode, cborHeadEncode]) fun v _ => by
      simpa using uInt64_roundtrip v [])
  | proposal r n =>
    exact congrArg CellDatum.proposal (getElem?_writeEntry_self _ _ _
      (fun v => by cases v <;> simp [Encodable.encode, cborHeadEncode]) fun v hv => by
      simpa using proposal_roundtrip v [] (h_bounds.gov_effect ((r, n), v) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)))
  | vote r n a =>
    exact congrArg CellDatum.vote (getElem?_writeEntry_self _ _ _
      (fun v => by cases v <;> simp [Encodable.encode, cborHeadEncode]) fun v _ => by
      simpa using choice_roundtrip v [])
  | swapPool =>
    refine congrArg CellDatum.pool ?_
    show writeOption _ (entryCellValue source.swaps.pool) = _
    cases h : source.swaps.pool with
    | none => rfl
    | some p =>
      have hd := pool_roundtrip p [] (h_bounds.swap_pool p h)
      rw [List.append_nil] at hd
      unfold writeOption entryCellValue
      rw [ite_eq_right (byteArray_mk_size_ne_zero _ (by simp [Encodable.encode, cborHeadEncode]))]
      simp only [hd]
  | swapRound n =>
    exact congrArg CellDatum.round (getElem?_writeEntry_self _ _ _
      (fun v => by simp [Encodable.encode, encodeAmount, cborAmountHeadEncode]) fun v hv => by
      simpa using roundRecord_roundtrip v [] (h_bounds.swap_round (n, v) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)))
  | swapOrder n r a =>
    exact congrArg CellDatum.order (getElem?_writeEntry_self _ _ _
      (fun v => by simp [Encodable.encode, encodeAmount, cborAmountHeadEncode]) fun v hv => by
      simpa using order_roundtrip v [] (h_bounds.swap_order (((n, r), a), v) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)))
  | juryPool p =>
    exact congrArg CellDatum.juryPool (getElem?_writeEntry_self _ _ _
      (fun v => by simp [Encodable.encode, cborHeadEncode]) fun v hv => by
      simpa using juryPool_roundtrip v [] (h_bounds.jury_pool (p, v) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)))
  | juryPlace p i =>
    exact congrArg CellDatum.juryPlace (getElem?_writeEntry_self _ _ _
      (fun v => by simp [Encodable.encode, cborHeadEncode]) fun v _ => by
      simpa using place_roundtrip v [])
  | dealCount a =>
    exact congrArg CellDatum.dealCount (getElem?_writeEntry_self _ _ _
      (fun v => by simp [Encodable.encode, cborHeadEncode]) fun v _ => by
      simpa using uInt64_roundtrip v [])
  | deal d =>
    exact congrArg CellDatum.deal (getElem?_writeEntry_self _ _ _
      (fun v => by simp [Encodable.encode, cborHeadEncode]) fun v hv => by
      simpa using deal_roundtrip v [] (h_bounds.deal_fits (d, v) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)))
  | ballot d a =>
    exact congrArg CellDatum.ballot (getElem?_writeEntry_self _ _ _
      (fun v => by cases v <;> simp [Encodable.encode, cborHeadEncode]) fun v _ => by
      simpa using side_roundtrip v [])

/-- **`setCell` round-trips the reader's own output.**

    Writing the value a cell reads in one state into the same cell of
    another state makes it read that value there.  This is what makes
    a step's write list — "each declared cell, set to the value the
    advance gives it" — actually land what it names.

    Two side conditions, both real rather than technical:

      * `CanonicalBounds` on the SOURCE state, because `setCell`
        decodes the bytes it is handed and a value outside the arm's
        encoder image is a no-op.  This is the same hypothesis the
        commitment layer already carries, not a new one.
      * at the three `appendOnly` kinds, the target must not already
        hold a live entry the source lacks.  A step that would clear
        one is a step this primitive cannot express — see
        `CellTag.appendOnly`.

    Note what is NOT required: the two states need no relation beyond
    these.  In particular the target may be an intermediate state of a
    write chain, which is exactly how the per-variant proofs use it. -/
@[headline "B-3" "setCell round-trips the reader"]
theorem getCellValue_setCell_getCellValue
    (target source : ExtendedState) (t : CellTag)
    (h_bounds : ExtendedState.CanonicalBounds source)
    (h_append : t.appendOnly = true →
      getCellValue source t = canonicalAbsentValue t →
      getCellValue target t = canonicalAbsentValue t) :
    getCellValue (setCell target t (getCellValue source t)) t = getCellValue source t := by
  rw [getCellValue_eq_value (setCell _ _ _),
    cellDatum_setCell_getCellValue target source t h_bounds h_append, ← getCellValue_eq_value]

/-! ## A step's write list

Composing the pieces: a step writes each cell it declares, to the
value the advance gives that cell.  What remains for a variant is
COMPLETENESS — that the advance changes no cell the declaration omits
— and that is the per-variant obligation §4 is really about.  It is
also the property the bundle's sufficiency rests on: an L1 holding
openings only for the declared cells can compute the post-root exactly
when nothing else moved. -/

/-- The writes a step performs: each declared cell, set to the value
    the production advance gives it.

    Note this is a SPECIFICATION, not a computation the L1 performs —
    it reads the post-state.  The L1 is handed these values in the
    bundle and checks them against the pre-root; reproducing them
    on-chain is the step VM's handler job. -/
def stepCellWrites (pre post : ExtendedState) (st : LedgerAction) : List CellWrite :=
  (st.writeCellsAt pre).map (fun t => (t, getCellValue post t))

/-- **The declared write set is complete for a step.**

    The obligation each per-variant proof
    discharges, and the only one left after this module: the advance
    changes no cell the declaration omits.

    Stated over an arbitrary post-state rather than over
    `productionApplyBudget` directly so the per-variant proofs can be
    written against whichever form of the advance is convenient and
    composed here. -/
def WriteSetComplete (pre post : ExtendedState) (st : LedgerAction) : Prop :=
  ∀ t : CellTag, t ∉ st.writeCellsAt pre → getCellValue post t = getCellValue pre t

/-- **A complete write set reproduces the post-state's cells.**

    Given completeness, applying the step's write list to the
    pre-state yields a state whose every cell reads as the
    post-state's.  With `commitExtendedState_eq_of_cells_agree` that
    is root equality, and with
    `fold_canonicalCellChain_eq_commit_of_cells_agree` it is the
    number the L1 folds.

    The `NoDuplicates` hypothesis is what lets the written cells be
    read off one at a time; every `LedgerAction.writeCellsAt` arm satisfies it
    except at a self-transfer, where sender and receiver coincide — see
    `applyCellWrites`'s later-write-wins test. -/
theorem getCellValue_applyCellWrites_stepCellWrites
    (pre post : ExtendedState) (st : LedgerAction)
    (h_complete : WriteSetComplete pre post st)
    (h_nodup : (st.writeCellsAt pre).Nodup)
    (h_bounds : ExtendedState.CanonicalBounds post)
    (h_append : ∀ t : CellTag, t.appendOnly = true →
      getCellValue post t = canonicalAbsentValue t →
      getCellValue pre t = canonicalAbsentValue t)
    (t : CellTag) :
    getCellValue (applyCellWrites pre (stepCellWrites pre post st)) t
      = getCellValue post t := by
  by_cases h_mem : t ∈ st.writeCellsAt pre
  · -- A declared cell: split the list at its (unique) occurrence and
    -- read the write back.
    obtain ⟨l₁, l₂, h_split⟩ := List.append_of_mem h_mem
    have h_nd : (l₁ ++ t :: l₂).Nodup := h_split ▸ h_nodup
    obtain ⟨_, h_tail, h_cross⟩ := List.pairwise_append.mp h_nd
    have h_notin₁ : t ∉ l₁ := fun hc => h_cross t hc t List.mem_cons_self rfl
    have h_notin₂ : t ∉ l₂ := fun hc => (List.pairwise_cons.mp h_tail).1 t hc rfl
    have h_ws : stepCellWrites pre post st
        = l₁.map (fun t' => (t', getCellValue post t'))
          ++ (t, getCellValue post t)
            :: l₂.map (fun t' => (t', getCellValue post t')) := by
      unfold stepCellWrites; rw [h_split]; simp
    -- The writes before this one name other cells, so the state this
    -- one lands in still reads `pre` at `t` — which is what carries
    -- the append-only side condition inward.
    have h_mid : getCellValue
        (applyCellWrites pre (l₁.map (fun t' => (t', getCellValue post t')))) t
          = getCellValue pre t :=
      getCellValue_applyCellWrites_of_not_written _ pre t
        (fun w hw => by
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hw
          exact fun he => h_notin₁ (he ▸ ht'))
    rw [h_ws, getCellValue_applyCellWrites_of_written _ t _ _ pre
      (fun w hw => by
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hw
        exact fun he => h_notin₂ (he ▸ ht'))]
    exact getCellValue_setCell_getCellValue _ post t h_bounds
      (fun h_ao h_abs => h_mid.trans (h_append t h_ao h_abs))
  · -- An undeclared cell: no write names it, and completeness says
    -- the advance left it alone.
    rw [getCellValue_applyCellWrites_of_not_written _ pre t
      (fun w hw => by
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hw
        exact fun he => h_mem (he ▸ ht'))]
    exact (h_complete t h_mem).symm


/-! ## Completeness for the kernel-identity variants

`WriteSetComplete` quantifies over cells; every advance is defined by
what it does to the seven `ExtendedState` FIELDS.
`writeSetComplete_of_field_footprints` is the bridge: it takes one
footprint per field and produces the cell-level statement, so no
per-variant proof ever does a `cases t` over the fifteen tags.

Its hypotheses are equations on the state rather than a constructor
list.  That keeps it about behaviour: a future action satisfying them
gets completeness for free, and one that does not fails to instantiate
rather than slipping through a `| _ =>` catch-all. -/

/-- **Cell completeness from per-field footprints.**

    Each hypothesis says: this field moved only at keys the write set
    declares.  The six bridge scalars take an unconditional equation
    because no `Action` constructor touches them —
    `applyActionToBridgeState` writes `consumed`, `pending` and
    `nextWdId` and nothing else — so making them conditional would
    invite a caller to believe otherwise. -/
theorem writeSetComplete_of_field_footprints
    (pre post : ExtendedState) (st : LedgerAction)
    (h_bal : ∀ r a, CellTag.balance r a ∉ st.writeCellsAt pre →
      LegalKernel.getBalance post.base r a = LegalKernel.getBalance pre.base r a)
    (h_nonce : ∀ a, CellTag.nonce a ∉ st.writeCellsAt pre →
      Authority.expectsNonce post a = Authority.expectsNonce pre a)
    (h_reg : ∀ a, CellTag.registry a ∉ st.writeCellsAt pre →
      post.registry[a]? = pre.registry[a]?)
    (h_lp : ∀ a, CellTag.localPolicy a ∉ st.writeCellsAt pre →
      post.localPolicies[a]? = pre.localPolicies[a]?)
    (h_cons : ∀ d, CellTag.bridgeConsumed d ∉ st.writeCellsAt pre →
      post.bridge.consumed[d]? = pre.bridge.consumed[d]?)
    (h_pend : ∀ w, CellTag.bridgePending w ∉ st.writeCellsAt pre →
      post.bridge.pending[w]? = pre.bridge.pending[w]?)
    (h_nxt : CellTag.bridgeNextWdId ∉ st.writeCellsAt pre →
      post.bridge.nextWdId = pre.bridge.nextWdId)
    (h_eb : ∀ a, CellTag.budget a ∉ st.writeCellsAt pre →
      post.budgets.balance a = pre.budgets.balance a)
    (h_gov : ∀ t, t ∉ st.writeCellsAt pre →
      roomDatum post.governance t = roomDatum pre.governance t)
    (h_swaps : ∀ t, t ∉ st.writeCellsAt pre →
      swapDatum post.swaps t = swapDatum pre.swaps t)
    (h_deals : ∀ t, t ∉ st.writeCellsAt pre →
      dealDatum post.deals t = dealDatum pre.deals t) :
    WriteSetComplete pre post st := by
  intro t h_notin
  cases t with
  | balance r a =>
    rw [getCellValue_balance, getCellValue_balance, h_bal r a h_notin]
  | nonce a => rw [getCellValue_nonce, getCellValue_nonce, h_nonce a h_notin]
  | registry a => rw [getCellValue_registry, getCellValue_registry, h_reg a h_notin]
  | localPolicy a => rw [getCellValue_localPolicy, getCellValue_localPolicy, h_lp a h_notin]
  | bridgeConsumed d =>
    rw [getCellValue_bridgeConsumed, getCellValue_bridgeConsumed, h_cons d h_notin]
  | bridgePending w =>
    rw [getCellValue_bridgePending, getCellValue_bridgePending, h_pend w h_notin]
  | bridgeNextWdId =>
    rw [getCellValue_bridgeNextWdId, getCellValue_bridgeNextWdId, h_nxt h_notin]
  | budget a =>
    rw [getCellValue_budget, getCellValue_budget, h_eb a h_notin]
  | room _ | role _ _ | proposal _ _ | vote _ _ _ =>
    rw [getCellValue_eq_value, getCellValue_eq_value, cellDatum_eq_roomDatum _ rfl,
      cellDatum_eq_roomDatum _ rfl, h_gov _ h_notin]
  | swapPool | swapRound _ | swapOrder _ _ _ =>
    rw [getCellValue_eq_value, getCellValue_eq_value, cellDatum_eq_swapDatum _ rfl,
      cellDatum_eq_swapDatum _ rfl, h_swaps _ h_notin]
  | juryPool _ | juryPlace _ _ | dealCount _ | deal _ | ballot _ _ =>
    rw [getCellValue_eq_value, getCellValue_eq_value, cellDatum_eq_dealDatum _ rfl,
      cellDatum_eq_dealDatum _ rfl, h_deals _ h_notin]

/-! ## A state from opened cells -/

/-- Whether the cell is one that a room, swap or deal law reads. -/
def CellTag.isRead (t : CellTag) : Bool :=
  t.isRoom || t.isSwap || t.isDeal || t matches .balance ..

/-- The empty state with the cells `ts` written as `read` gives them;
    `none` when `read` lacks one, or gives a balance, room, swap or deal cell
    bytes that are not a value's encoding.  Any other cell's own derivation refuses
    such bytes. -/
def openedState (read : CellValueReader) (ts : List CellTag) : Option ExtendedState := do
  let cells ← ts.mapM fun t => (read t).map (t, ·)
  let es := applyCellWrites .empty cells
  if cells.all fun (t, v) => !t.isRead || getCellValue es t == v then some es else none

/-- Writing a state's own values into another makes the two hold the same
    wherever a value was written or they already agreed. -/
private theorem cellDatum_applyCellWrites (es : ExtendedState)
    (h_bounds : ExtendedState.CanonicalBounds es) : ∀ (ts : List CellTag) (target : ExtendedState),
      (∀ t, t.appendOnly = true → getCellValue es t = canonicalAbsentValue t →
        getCellValue target t = canonicalAbsentValue t) →
      ∀ t, t ∈ ts ∨ cellDatum target t = cellDatum es t →
        cellDatum (applyCellWrites target (ts.map fun u => (u, getCellValue es u))) t
          = cellDatum es t := by
  intro ts
  induction ts with
  | nil => intro _ _ t ht; exact ht.resolve_left List.not_mem_nil
  | cons u rest ih =>
    intro target h_absent t ht
    have h_self := cellDatum_setCell_getCellValue target es u h_bounds (h_absent u)
    refine ih _ (fun x h_kind h_v => ?_) t ?_
    · rcases Classical.em (x = u) with rfl | hx
      · rw [getCellValue_eq_value, h_self, ← getCellValue_eq_value, h_v]
      · rw [getCellValue_setCell_ne _ _ _ _ hx]; exact h_absent x h_kind h_v
    · rcases Classical.em (t = u) with rfl | hx
      · exact .inr h_self
      · rcases ht with ht | ht
        · exact .inl ((List.mem_cons.mp ht).resolve_left hx)
        · exact .inr ((cellDatum_setCell_ne target t u _ hx).trans ht)

/-- **Cells read from a state open to a state that holds the same there.** -/
theorem openedState_of_reads (es : ExtendedState) (h_bounds : ExtendedState.CanonicalBounds es)
    (read : CellValueReader) (ts : List CellTag)
    (h_read : ∀ t ∈ ts, read t = some (getCellValue es t)) :
    ∃ es', openedState read ts = some es' ∧ ∀ t ∈ ts, cellDatum es' t = cellDatum es t := by
  have h_ws : (ts.mapM fun t => (read t).map (t, ·))
      = some (ts.map fun t => (t, getCellValue es t)) := by
    clear h_bounds
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      rw [List.mapM_cons, h_read t List.mem_cons_self,
        ih fun u hu => h_read u (List.mem_cons_of_mem _ hu)]
      rfl
  have h_datum : ∀ t ∈ ts, cellDatum (applyCellWrites .empty
      (ts.map fun u => (u, getCellValue es u))) t = cellDatum es t := fun t ht =>
    cellDatum_applyCellWrites es h_bounds ts .empty (fun t h_kind _ => ?_) t (.inl ht)
  · refine ⟨_, ?_, h_datum⟩
    unfold openedState
    rw [h_ws]
    refine ite_eq_left (List.all_eq_true.mpr fun c hc => ?_)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    rw [Bool.or_eq_true, beq_iff_eq, getCellValue_eq_value, h_datum t ht, ← getCellValue_eq_value]
    exact .inr rfl
  rw [getCellValue_eq_value]
  cases t <;> first
    | exact Bool.noConfusion h_kind
    | simp [cellDatum, ExtendedState.empty, KeyRegistry.empty, BridgeState.empty,
        CellDatum.value, canonicalAbsentValue]

end FaultProof
end LegalKernel
