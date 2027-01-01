-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.LawGate.Ending
import Knomosis.LawGate.Enacted
import Knomosis.LawGate.Run
import Knomosis.StepLaws.Law
import Knomosis.StepVMRoot.Whole

/-!
Knomosis.LawGate.Law: what `KnomosisLawGate` answers, for every question
about a room's agent, its budgets or a payment to all members, as a theorem
about its deployed bytes (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel LegalKernel.Encoding LegalKernel.Authority LegalKernel.Agents LegalKernel.Governance LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code
open Knomosis.Opened hiding Holds mapM_some

variable {ctx : Env} {cs : Nat → Raw × Bytes} {n position : Nat} {st : LedgerAction} {u : Nat → CellTag} {b : MultiBundle} {xs : Bytes}

/-- An agent action's fields are its encoding, and the ledger can hold them. -/
theorem agent_fielded {a : AgentAction} (hx : xs = Codec.agentAction.encodeFields a) (ha : Action.fieldsBounded (.agent a)) :
    Fielded xs 0 (actionText (kindOf (.agent a))) (actionWords a) := by
  refine fielded_iff.2 ?_
  cases a <;> refine ⟨rfl, ?_, hx.trans ?_⟩
  all_goals first
    | (simp only [actionWords, tradeFields, List.forall_mem_cons]
       first
       | exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, ha, nofun⟩
       | exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, ha.1, ha.2, nofun⟩
       | exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, ha, nofun⟩
       | exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, ha, nofun⟩
       | exact ⟨UInt64.toNat_lt _, by rename_i p; cases p <;> (show _ < 2; decide), nofun⟩)
    | (simp only [actionWords, tradeFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]
       first | rfl | (rename_i p; cases p <;> rfl))

/-- **The fields of an action that is decided here.** -/
theorem readable_of {a : Action} (hg : Gated a) (ha : Action.fieldsBounded a) :
    ∃ e fs, Readable (kindOf a) e (fieldsOf a) fs := by
  cases a with
  | agent a =>
    have F := agent_fielded rfl ha
    refine ⟨0, actionWords a, by cases a <;> exact of_decide_eq_true rfl, by decide, fun h => ?_, ?_⟩
    · cases a <;> exact absurd h (of_decide_eq_false rfl)
    · cases a <;> exact F
  | room a =>
    obtain ⟨room, k, x, rfl⟩ : ∃ room k x, a = .enact room k x := by cases a <;> first | exact ⟨_, _, _, rfl⟩ | exact hg.elim
    obtain ⟨-, ⟨e, he, ht, fs, F⟩, -⟩ := room_readable (a := .enact room k x) rfl ha
    exact ⟨e, fs, of_decide_eq_true rfl, he, fun _ => ht (.inr rfl), F⟩
  | _ => exact hg.elim

/-! ### The cells -/

/-- **The records that an action declares are cells of its step**, of kinds that are read here. -/
theorem declared_cells (hg : Gated st.action) {k : RecordKey} (hk : k ∈ st.action.lawWrites.map .law ++ st.action.lawReads) :
    .record k ∈ admissionCells st ∧ k.kind ∈ cellKinds := by
  revert hg hk
  cases h : st.action with
  | agent a =>
    cases a <;> simp only [Action.lawWrites, Action.lawReads, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] <;> intro _ hk <;>
      (try casesm* _ ∨ _) <;> subst_vars <;>
      simp [admissionCells, h, Action.writeCells, Action.readCells, AgentAction.writeCells, AgentAction.readCells, Action.lawWrites, Action.lawReads, RecordKey.kind, LawKey.kind, cellKinds]
  | room a =>
    rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> first
      | exact fun hg => hg.elim
      | (simp only [Action.lawWrites, Action.lawReads, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; intro _ hk
         (try casesm* _ ∨ _) <;> subst_vars <;>
         simp [admissionCells, h, Action.writeCells, Action.readCells, RoomAction.writeCells, RecordKey.kind, LawKey.kind, cellKinds])
  | _ => exact fun hg => hg.elim

/-- **Two cells of one such kind are one.** -/
theorem gate_once (hg : Gated st.action) {t t' : CellTag} (h : t ∈ admissionCells st) (h' : t' ∈ admissionCells st) (e : t'.kindIndex = t.kindIndex)
    (hk : t.kindIndex ∈ cellKinds) : t' = t := by
  revert hg
  cases ha : st.action with
  | agent a =>
    intro _
    cases a <;> simp only [admissionCells, ha, Action.writeCells, Action.readCells, AgentAction.writeCells, AgentAction.readCells, SwapAction.writeCells, SwapAction.readCells, AgentAction.payment?,
        Option.map_some, Option.map_none, paymentCells, Action.lawWrites, Action.lawReads, Function.comp, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at h h' <;>
      casesm* _ ∨ _ <;> subst_vars <;> first | rfl | (simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind, cellKinds] at hk e)
  | room a =>
    rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> first
      | exact fun hg => hg.elim
      | (intro _
         simp only [admissionCells, ha, Action.writeCells, Action.readCells, RoomAction.writeCells, RoomAction.readCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h h'
         casesm* _ ∨ _ <;> subst_vars <;> first | rfl | (simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind, cellKinds] at hk e))
  | _ => exact fun hg => hg.elim

/-- **The newer laws' records that the step writes** are those that the action declares. -/
theorem newer_written (hg : Gated st.action) {id : Nat} {t : CellTag} (h : t ∈ verifierWriteCells st id) (hk : 27 ≤ t.kindIndex) :
    ∃ k ∈ st.action.lawWrites, t = .record (.law k) := by
  revert hg
  cases ha : st.action with
  | agent a =>
    intro _
    rw [law_writes (by rw [ha]; cases a <;> exact of_decide_eq_true rfl), ha] at h
    cases a <;> simp only [Action.writeCells, AgentAction.writeCells, SwapAction.writeCells, AgentAction.payment?,
        Option.map_some, Option.map_none, paymentCells, Action.lawWrites, Function.comp, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at h ⊢ <;>
      casesm* _ ∨ _ <;> subst_vars <;> first | exact ⟨_, .inl rfl, rfl⟩ | exact ⟨_, .inr rfl, rfl⟩ | exact ⟨_, rfl, rfl⟩ | (simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at hk)
  | room a =>
    rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> first
      | exact fun hg => hg.elim
      | (intro _
         rw [law_writes (by rw [ha]; exact of_decide_eq_true rfl), ha] at h
         simp only [Action.writeCells, RoomAction.writeCells, Action.lawWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
         casesm* _ ∨ _ <;> subst_vars <;> first | exact ⟨_, rfl, rfl⟩ | (simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at hk))
  | _ => exact fun hg => hg.elim

/-- A record cell is one that is read here exactly where its value has words. -/
theorem canon_said {k : RecordKey} (hk : k.kind ∈ cellKinds) {x : Bytes} : Canon (.record k) ⟨x.toArray⟩ ↔ ∃ g, Said k.kind x g := by
  constructor
  · rintro ⟨o, ho, e⟩
    exact ⟨_, (said_iff hk).2 ⟨o, ho, bytes_inj (e.trans (record_value o)), rfl⟩⟩
  · rintro ⟨g, h⟩
    obtain ⟨o, ho, rfl, -⟩ := (said_iff hk).1 h
    exact ⟨o, ho, (record_value o).symm⟩

/-- A cell of such a kind is a record's. -/
theorem record_of {t : CellTag} (h : 15 ≤ t.kindIndex) : ∃ k, t = .record k := by
  cases t using CellTag.casesOn with
  | record k => exact ⟨k, rfl⟩
  | _ => simp [CellTag.kindIndex] at h

/-! ### The answer -/

/-- **An answer that `Says` what it should**, or none where the cells make no state. -/
def Replied (F : Prop) (Says : Prop → Prop → Prop → (Nat → Bytes) → Prop) (V : Prop) (b : MultiBundle) (st : LedgerAction) : Res → Prop
  | .finished out => ∃ (E ok : Prop) (_ : Decidable E) (_ : Decidable ok) (rs : Nat → Bytes), out = reply E ok rs ∧ out.length < 2 ^ 40 ∧ Says V E ok rs
  | .reverted _ => (V ∧ F) ∧ (Balanced b st → openedState (bundleValueAt b) (admissionCells st) = none)
  | _ => False

/-- The kinds that are read here. -/
theorem read_kinds {j : Nat} : j ∈ cellKinds ↔ 15 ≤ j ∧ (j < 19 ∨ 27 ≤ j) ∧ j < 31 := by
  simp only [cellKinds, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- **What a declared record holds** is what was read. -/
theorem stored_of {es : ExtendedState} {P R : Nat → Nat} {m : Memory} {f W q k : Nat} {gs : Nat → List Field} (hg : Gated st.action)
    (O : Opens cs n (bundleValueAt b) (admissionCells st) u) (sound : ∀ t, Sound es t)
    (hv : ∀ i < n, 15 ≤ (u i).kindIndex → ((u i).kindIndex < 19 ∨ 27 ≤ (u i).kindIndex) → getCellValue es (u i) = ⟨(cs i).2.toArray⟩)
    (T : Got k xs m f W q P R (gateValues cs n) gs) :
    Stored (es.records.declared st.action) (st.action.lawWrites.map .law ++ st.action.lawReads) (gateValues cs n) gs := by
  intro k hk
  obtain ⟨hm, hj⟩ := declared_cells hg hk
  have hj' := read_kinds.1 hj
  have hd : es.records.declared st.action k = es.records.get k := ite_eq_left hk
  have hs : ∀ x, es.records.get k = some x → k.codec.Fits x := sound (.record k)
  have e15 : k.kind - 15 + 15 = k.kind := by omega
  have hval : gateValues cs n (k.kind - 15) = recordBytes (es.records.get k) := by
    refine gateValues_at (by rwa [e15]) (fun l hl e => ?_) fun h => ?_
    · rw [e15, O.kind hl] at e
      have hu : u l = .record k := gate_once hg hm (O.mem l hl) e hj
      have := hv l hl (by rw [hu]; exact hj'.1) (by rw [hu]; exact hj'.2.1)
      rw [hu] at this
      exact (bytes_inj ((record_value _).symm.trans this)).symm
    · obtain ⟨i, hi, e⟩ := O.all _ hm
      exact absurd ((O.kind hi).trans (by rw [e, e15]; rfl)) (h i hi)
  rw [hd]
  refine ⟨hval, ?_, hs⟩
  have := T.said (k.kind - 15) (by omega)
  rw [hval, e15] at this
  exact said_record hj hs this

/-- The cell that has a balance's key is the balance's. -/
theorem balance_cell {source : ResourceId} {x : ActorId} (O : Opens cs n (bundleValueAt b) (admissionCells st) u) {i : Nat}
    (hi' : i < n) (hc : (cs i).1 = (Nat.toU256 0, source.toNat.toU256, x.toNat.toU256)) : u i = .balance source x := by
  have g1 : (u i).kindIndex = 0 := (O.kind hi').symm.trans ((congrArg (fun r : Raw => r.1.toNat) hc).trans (show (Nat.toU256 0).toNat = 0 by decide +kernel))
  rw [O.name i hi'] at hc
  have g2 := congrArg (fun r : Raw => r.2.1) hc
  have g3 := congrArg (fun r : Raw => r.2.2) hc
  cases hx : u i with
  | balance r' x' =>
    rw [hx] at g2 g3
    have := source.toNat_lt; have := x.toNat_lt; have := r'.toNat_lt; have := x'.toNat_lt
    rw [UInt64.toNat_inj.1 ((StepVMRoot.word_inj (by omega) (by omega)).1 g2), UInt64.toNat_inj.1 ((StepVMRoot.word_inj (by omega) (by omega)).1 g3)]
  | _ => rw [hx] at g1; simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind] at g1

/-- The balance that a trade looks at. -/
theorem held_of {es : ExtendedState} {room : RoomId} {number : Swaps.RoundId} {source : ResourceId} {paid least : Amount} (ha : st.action = .agent (.trade room number source paid least))
    (O : Opens cs n (bundleValueAt b) (admissionCells st) u) (sound : ∀ t, Sound es t)
    (hv : ∀ i < n, ∀ r x, u i = .balance r x → Canon (u i) ⟨(cs i).2.toArray⟩ → getCellValue es (u i) = ⟨(cs i).2.toArray⟩)
    {i x : Nat} (hi : FirstCell cs n (Nat.toU256 0, source.toNat.toU256, (treasuryOf room).toNat.toU256) i) (hx : amountOf (cs i).2 = some x) :
    st.action.heldBefore es.base = x := by
  have hi' := hi.1
  have hu := balance_cell O hi' hi.2.1
  have hcan : Canon (u i) ⟨(cs i).2.toArray⟩ := by rw [hu]; exact balance_canon hx
  have e := hv i hi' _ _ hu hcan
  rw [hu] at e
  have e' : (cs i).2 = encodeAmount (getBalance es.base source (treasuryOf room)) := (bytes_inj e).symm
  rw [e', amountOf_self (sound (.balance source (treasuryOf room)))] at hx
  rw [ha]; exact Option.some.inj hx

set_option maxRecDepth 8000 in
/-- **The contract, from the call to the answer.** -/
theorem gate_answers {V : Prop} [Decidable V] (hg : Gated st.action)
    (h : Question ctx.toCallContext (kindOf st.action) (fieldsOf st.action) st.signer.toNat position cs n V) (hv : ctx.value = 0) (hn : n ≤ 64)
    (hpos : position < 2 ^ 64) (hw : Action.fieldsBounded st.action) (O : Opens cs n (bundleValueAt b) (admissionCells st) u)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25) :
    Enter prog ctx 0 ⟨[], .empty⟩ (Replied True (NewerTells b st position) V b st) := by
  obtain ⟨e, fs, Rd⟩ := readable_of hg hw
  have small {i : Nat} (hi : i < n) : (u i).kindIndex < 31 := by cases u i <;> simp [CellTag.kindIndex, RecordKey.kind, LawKey.kind]
  refine entry_enter h hv Rd (fun hV M f T hf => ?_) fun hV M W q hW T => ?_
  · exact answer_enter T (by omega) (fun _ _ => by simp) fun hl => ⟨False, False, inferInstance, inferInstance, _, rfl, hl, iff_of_false id fun h => hV h.1, False.elim⟩
  have word {i : Nat} (hi : i < n) : (cs i).1.1 = (u i).kindIndex.toU256 := by rw [O.name i hi]; rfl
  refine cells_enter h hn (by omega) (fun i hi => ⟨_, small hi, word hi⟩) hlen (fun i hi hk hs z => ?_) (fun hs M f P R gs hf T => ?_) n 0 _ _ _ _ M rfl (by omega) T nofun
  · rw [O.kind hi] at hk hs
    have h15 := (read_kinds.1 hk).1
    refine ⟨⟨hV, trivial⟩, fun _ => no_state O hi h15 fun hc => hs ?_⟩
    obtain ⟨k, e⟩ := record_of h15
    rw [e] at hc hk ⊢
    exact (canon_said hk).1 hc
  have canon : ∀ i < n, 15 ≤ (u i).kindIndex → ((u i).kindIndex < 19 ∨ 27 ≤ (u i).kindIndex) → Canon (u i) ⟨(cs i).2.toArray⟩ := fun i hi h15 hr => by
    have hk := read_kinds.2 ⟨h15, hr, small hi⟩
    have := hs i hi (by rwa [O.kind hi])
    rw [O.kind hi] at this
    obtain ⟨k, e⟩ := record_of h15
    rw [e] at hk this ⊢
    exact (canon_said hk).2 this
  obtain ⟨es, he, sound, hval, hbal⟩ := state_of (G := fun k => k < 19 ∨ 27 ≤ k) O canon
  have S := stored_of hg O sound hval T
  -- An answer that agrees with the rule.
  have answer {ok : Prop} [Decidable ok] {M : Memory} {f' : Nat} {P' : Nat → Nat} {w : Nat → Bytes} {L : Option LawValues}
      (hL : lawRule (turnOf position) st.signer (st.action.heldBefore es.base) (es.records.declared st.action) st.action = L) (hok : ok ↔ L.isSome)
      (hf' : f' ≤ 2 ^ 34 + 128) (T' : Table M f' 128 P' w) (hw : ∀ k ∈ st.action.lawWrites, w (k.kind - 15) = recordBytes (k := .law k) ((L.getD fun k => es.laws.get? k) k)) :
      Then prog ctx t_0326_c70 (Then prog ctx t_00b4_c0 (Replied True (NewerTells b st position) V b st)) (.returned ⟨yes ok :: Nat.toU256 128 :: Nat.toU256 180 :: Nat.toU256 1 :: [], M⟩) := by
    have next : nextLaws (turnOf position) st.action st.signer es.base es.records = L.map (es.laws.write st.action.lawWrites) := by rw [nextLaws, hL]; rfl
    have len : ∀ i < 16, (w i).length < 2 ^ 34 := fun i hi => by
      rcases T'.place i hi with ⟨-, e⟩ | e
      · rw [e]; simp
      · have := (T'.held i hi).high; omega
    refine judged ?_
    rw [← yes_is (p := True) trivial]
    refine answer_enter (E := True) T' (by omega) len fun hl => ⟨True, ok, inferInstance, inferInstance, _, rfl, hl, iff_of_true trivial ⟨hV, trivial⟩, fun _ hB => ⟨fun t ht hr hk => ?_, fun es' he' => ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := O.all t ht
      refine ⟨_, O.value i hi, ?_⟩
      exact canon i hi (by omega) (by omega)
    · obtain rfl := he es' he'
      refine ⟨by rw [hok, NewerTake, next, Option.isSome_map], fun t ht hk => ?_⟩
      obtain ⟨k, hk', rfl⟩ := newer_written hg ht hk
      have e : (es'.records.after (turnOf position) st.action st.signer es'.base).get (.law k) = (L.getD fun k => es'.laws.get? k) k := by
        show ((nextLaws (turnOf position) st.action st.signer es'.base es'.records).getD es'.laws).get? k = _
        rw [next]
        cases L with
        | none => rfl
        | some L => exact (LawRecords.get?_write L k _ _).trans (ite_eq_left hk')
      refine (show derivedCellValue (bundleValueAt b) st position [] (.record (.law k)) = some (Records.bytes ((es'.records.after (turnOf position) st.action st.signer es'.base).get (.law k))) by
        simp only [derivedCellValue, he', Option.map_some]).trans (congrArg some ?_)
      rw [e, record_value]
      exact congrArg (fun x : Bytes => (⟨x.toArray⟩ : ByteArray)) (hw k hk').symm
  have kept : ∀ k ∈ st.action.lawWrites, gateValues cs n (k.kind - 15) = recordBytes (k := .law k) (es.laws.get? k) := fun k hk => by
    have hm : .law k ∈ st.action.lawWrites.map RecordKey.law ++ st.action.lawReads := List.mem_append_left _ (List.mem_map_of_mem hk)
    exact (S _ hm).1.trans (congrArg recordBytes (ite_eq_left hm))
  have no_ {M : Memory} {f' : Nat} {P' : Nat → Nat} (hL : lawRule (turnOf position) st.signer (st.action.heldBefore es.base) (es.records.declared st.action) st.action = none)
      (hf' : f' ≤ 2 ^ 34) (T' : Table M f' 128 P' (gateValues cs n)) := answer (ok := False) hL (by simp) (by omega) T' kept
  have yes_ {L : LawValues} {M : Memory} {f' : Nat} {P' : Nat → Nat} {w : Nat → Bytes}
      (hL : lawRule (turnOf position) st.signer (st.action.heldBefore es.base) (es.records.declared st.action) st.action = some L)
      (hf' : f' ≤ 2 ^ 34 + 128) (T' : Table M f' 128 P' w) (hw : Written (gateValues cs n) w st.action.lawWrites L) := answer (ok := True) hL (by simp) hf' T' hw.1
  rw [yes_isnt id] at no_
  rw [yes_is trivial] at yes_
  refine rule_enter h (by have := Rd.kind; simp only [gateKinds, List.mem_cons, List.not_mem_nil, or_false] at this; omega) hpos st.signer.toNat_lt (fun h31 => ?_) fun h31 => ?_
  · obtain ⟨room, k, x, ha⟩ : ∃ room k x, st.action = .room (.enact room k x) := by
      revert hg h31
      cases st.action with
      | agent a => cases a <;> exact fun _ h => absurd h (of_decide_eq_false rfl)
      | room a => cases a <;> first | exact fun _ _ => ⟨_, _, _, rfl⟩ | exact fun h => h.elim
      | _ => exact fun h => h.elim
    have hr := T.rows
    rw [ha] at S no_ yes_ hg hw
    have bytes := h.bytes
    exact enact_enter hg hw (by rw [ha]; rfl) bytes (by decide) T.values hr hf S (fun hL M f' P' hf' hM => no_ hL hf' hM) fun L hL M f' P' w hf' hM hw => yes_ hL hf' hM hw
  · obtain ⟨a, ha⟩ : ∃ a, st.action = .agent a := by
      revert hg h31
      cases st.action with
      | agent a => exact fun _ _ => ⟨a, rfl⟩
      | room a => cases a <;> first | exact fun _ h => absurd rfl h | exact fun h => h.elim
      | _ => exact fun h => h.elim
    have hr := T.rows
    obtain ⟨e', fs', R', D⟩ := T.given
    have F := R'.fields
    have hh : ∀ room round source amount least, a = .trade room round source amount least →
      ∀ i x, FirstCell cs n (Nat.toU256 0, source.toNat.toU256, (treasuryOf room).toNat.toU256) i → amountOf (cs i).2 = some x → st.action.heldBefore es.base = x :=
      fun room round source amount least e i x hi hx => held_of (ha.trans (congrArg _ e)) O sound hbal hi hx
    rw [ha] at S no_ yes_ hw h F hh
    have F' := agent_fielded rfl hw
    have h28 : ¬ (kindOf (.agent a) = 28 ∨ kindOf (.agent a) = 31) := by cases a <;> exact of_decide_eq_false rfl
    rw [restText, ite_eq_right h28, List.append_nil] at F
    have ht : tagless (actionWords a) = actionWords a := tagless_self (by rw [F'.1]; cases a <;> exact of_decide_eq_true rfl)
    rw [F.inj F', ht] at D
    have h31 : kindOf (Action.agent a) ≠ 31 := fun h => h28 (.inr h)
    rw [ha]
    refine run_enter h (fun i hi => ⟨_, Nat.lt_trans (small hi) (by decide), word hi⟩) hlen T.values hr hf D hw S (fun room round source amount least e hno z => ?_) hh
      (fun hL M f' P' hf' hM => no_ hL hf' hM) fun L hL M f' P' w hf' hM hw => yes_ hL hf' hM hw
    refine ⟨⟨hV, trivial⟩, fun hB => False.elim ?_⟩
    subst e
    have hm : CellTag.balance source (treasuryOf room) ∈ verifierWriteCells st (bundleNextWdId b) := by
      rw [law_writes (by rw [ha]; exact of_decide_eq_true rfl)]
      simp [ha, Action.writeCells, AgentAction.writeCells, SwapAction.writeCells]
    obtain ⟨i, hi, e⟩ := O.all (.balance source (treasuryOf room)) (by
      rw [← law_cells (id := bundleNextWdId b) (by rw [ha]; exact of_decide_eq_true rfl)]
      exact List.mem_append_left _ hm)
    have hc := O.name i hi
    have hx := O.value i hi
    rw [e] at hc hx
    obtain ⟨x, hB⟩ := hB _ _ hm
    rw [reader_balance, hx] at hB
    obtain ⟨x, hx, e⟩ := balance_canon hB
    refine hno i x ⟨hi, hc, fun j hj hc => O.apart i hi j hj ((balance_cell O (by omega) hc).trans ‹u i = _›.symm)⟩ ?_
    rw [show (cs i).2 = encodeAmount x from bytes_inj e, amountOf_self hx]

end Knomosis.LawGate
