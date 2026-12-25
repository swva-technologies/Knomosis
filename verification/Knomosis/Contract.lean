-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Bytes
import Knomosis.StepLaws.Law
import Knomosis.StepLaws.SwapLaw
import Knomosis.StepVMRoot.Bytes
import Knomosis.StepVMRoot.Contract

/-!
Knomosis.Contract: what `KnomosisStepVMRoot` answers, for every call, as a
theorem about its deployed bytes and those of `KnomosisStepLaws`, which it
asks about rooms and swaps (MV.1e).
-/

namespace Knomosis

open Jaune Blanc.Lift Knomosis.Evm StepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority

variable {T : Frame.Run.Node} {ctx : CallContext} {st : LedgerAction} {position : Nat} {queued relayed : Bool}

/-- The address that the step contract asks: that of the first contract that it created. -/
def lawsAddress (ctx : CallContext) : U256 := (Nat.toU256 1 <<< 160 - Nat.toU256 1).and (lawsWord ctx)

/-- **The laws' contract is in place** in this run: a call to its address runs the bytes of
`KnomosisStepLaws`, and does not halt exceptionally. -/
structure LawsInPlace (T : Frame.Run.Node) (ctx : CallContext) : Prop where
  /-- A call can go one deeper. -/
  depth : ctx.depthLeft ≠ 0
  /-- What stands at the address. -/
  code : ∀ input c, Called T ctx (lawsAddress ctx) input c → c.child.message.context.code = Lift.KnomosisStepLaws.code
  /-- It is run. -/
  ran : ∀ input c, Called T ctx (lawsAddress ctx) input c → c.ran.isSome
  /-- It ends by itself. -/
  ends : ∀ input c, Called T ctx (lawsAddress ctx) input c → ∀ e sg tr, c.result ≠ .ok (.halt e sg tr)

/-- What a run of the step contract was told: a call that it made returned `out`, or failed. -/
def Told (T : Frame.Run.Node) (ctx : CallContext) (target : U256) (input : Bytes) : Option Bytes → Prop
  | some out => Evm.Asked T ctx target input out
  | none => Unanswered T ctx target input

/-- The cells of a step with a law of its own are those that admission reads. -/
theorem law_cells {id : Nat} (hk : HasLaw (kindOf st.action)) : verifierCells st id = admissionCells st := by
  unfold verifierCells verifierWriteCells admissionCells
  cases h : st.action with
  | withdraw => rw [h] at hk; exact absurd hk (show ¬ HasLaw 14 by decide)
  | _ => simp

/-- **The laws' contract keeps to the specification**, wherever the step contract asks it. -/
theorem laws_answer {tag : Nat → CellTag} (R : LawsInPlace T ctx) (hl : ctx.calldata.length < 2 ^ 25)
    (P : Poses ctx st position queued relayed) (N : CollisionFree ctx st position) (ht : Labels ctx tag)
    (hs : frontierShapeOk keccak (verifierCells st (bundleNextWdId (bundleIn ctx tag))) ((bundleIn ctx tag).cells.map Prod.fst) = true)
    (hlen : ∀ i < cellCount ctx, (valueAt ctx (cellsPlace ctx) i).length ≤ ctx.calldata.length) :
    LawsAnswer (Told T ctx (lawsAddress ctx)
        (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
          st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 68) (passed ctx (cellsPlace ctx)) (cellCount ctx)))
      (bundleIn ctx tag) st position := by
  intro hk hbal
  obtain ⟨d, ha⟩ := P.action
  -- The cells of the call are the step's, each once.
  have hall : pathSort keccak ((List.range (cellCount ctx)).map tag) = frontierOf keccak (admissionCells st) := by
    have h := beq_iff_eq.1 hs
    rwa [law_cells hk, show (bundleIn ctx tag).cells.map Prod.fst = (List.range (cellCount ctx)).map tag by
      unfold bundleIn bundleOf; rw [List.map_map]; rfl] at h
  have hnd : ((List.range (cellCount ctx)).map tag).Nodup :=
    (((pathSort_perm _).symm.trans (.of_eq hall)).nodup_iff.2 (frontierOf_keys_nodup keccak_32 _).of_map)
  have hmem (i : Nat) (hi : i < cellCount ctx) : tag i ∈ admissionCells st :=
    mem_frontierOf _ _ (hall ▸ (pathSort_perm _).mem_iff.2 (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  have hinj : KeyInjectiveOn keccak (admissionCells st) := by
    rw [← law_cells (id := 0) hk]
    refine N.keys 0 (.inl ⟨fun i hi h => ?_, rfl⟩)
    have h1 := counter_kind ((congrArg Prod.fst (ht i hi)).symm.trans h)
    have h2 := counter_cell (id := 0) (by rw [law_cells hk, ← h1]; exact hmem i hi)
    rw [h2] at hk
    exact absurd hk (by decide)
  have hcover (t : CellTag) (h : t ∈ admissionCells st) : ∃ i < cellCount ctx, tag i = t := by
    have := mem_frontierOf_of_mem _ hinj t h
    rw [← hall] at this
    obtain ⟨i, hi, e⟩ := List.mem_map.1 ((pathSort_perm _).mem_iff.1 this)
    exact ⟨i, List.mem_range.1 hi, e⟩
  have O : StepLaws.Opens (passed ctx (cellsPlace ctx)) (cellCount ctx) (bundleValueAt (bundleIn ctx tag)) (admissionCells st) tag :=
    ⟨ht, hmem, hcover, fun i hi => bundle_value hnd hi⟩
  have hfew : cellCount ctx ≤ 12 := by
    have h := (hnd.subperm fun t h => ?_).length_le.trans (few_cells (st := st) (id := 0))
    · simpa using h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
      rw [law_cells hk]; exact hmem i (List.mem_range.1 hi)
  have hsize (i : Nat) (hi : i < cellCount ctx) : (passed ctx (cellsPlace ctx) i).2.length < 2 ^ 25 := (hlen i hi).trans_lt hl
  have hxs : (fieldsOf st.action).length < 2 ^ 25 := by have := ha.fields.high; omega
  -- What the laws' contract answers to a call with these data.
  have answers {c : Frame.Run.Call} (C : Called T ctx (lawsAddress ctx)
        (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
          st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 68) (passed ctx (cellsPlace ctx)) (cellCount ctx)) c) :
      Enter StepLaws.prog c.child.message.context 0 ⟨[], .empty⟩
        (StepLaws.Answers (bundleValueAt (bundleIn ctx tag)) st position) := by
    have hq := C.calldata
    rw [P.place] at hq
    have hshort : c.child.message.context.calldata.length < 2 ^ 32 := by
      have h1 := cellBytes_length (n := cellCount ctx) (passed ctx (cellsPlace ctx)) hsize _ (Nat.le_refl _)
      rw [hq]
      simp only [question, List.length_append, U256.length_toBytes, List.length_cons, List.length_nil, actionArg_length,
        itemHeads_length]
      omega
    have Q := StepLaws.question_of hshort hq
    cases h : st.action with
    | room a =>
      have hkind : kindOf st.action = a.tag := by rw [h]; cases a <;> rfl
      have hfields : fieldsOf st.action = Encoding.RoomAction.encodeFields a := by rw [h]; rfl
      rw [hkind, hfields] at Q
      refine StepLaws.room_answers h Q C.value (by omega) P.index (by have := P.words; rwa [h] at this) O hsize
        (fun r x hb v hv => ?_) fun room k x e p hp => N.effects room k x (h.trans (congrArg _ e)) tag ht p hp
      have hw : .balance r x ∈ verifierWriteCells st (bundleNextWdId (bundleIn ctx tag)) := by
        refine (List.mem_append.1 (law_cells (id := _) hk ▸ hb)).resolve_right fun hr => ?_
        rw [h] at hr
        cases a <;> simp [Action.readCells, RoomAction.readCells] at hr
      obtain ⟨w, hw⟩ := hbal r x hw
      rw [reader_balance, hv] at hw
      exact StepLaws.balance_canon hw
    | swap a =>
      have hkind : kindOf st.action = a.tag := by rw [h]; cases a <;> rfl
      rw [hkind] at Q
      exact StepLaws.swap_answers h Q C.value (by omega) P.index (by have := P.words; rwa [h] at this) O hsize
    | _ => rw [h] at hk; exact absurd hk (of_decide_eq_false rfl)
  have told {c : Frame.Run.Call} {r : Frame.Result} (C : Called T ctx (lawsAddress ctx) _ c) (hr : c.result = .ok r) :=
    StepLaws.of_call C (R.code _ c C) (R.ran _ c C) hr (fun e sg tr h => R.ends _ c C e sg tr (hr.trans (congrArg _ h)))
      (Q := StepLaws.Answers (bundleValueAt (bundleIn ctx tag)) st position) (fun _ h => h) (fun _ _ _ h => h) (answers C)
  refine ⟨fun h => ?_, fun out h => ?_⟩
  · obtain h | ⟨c, C, r, hr, hf⟩ := h
    · exact absurd h R.depth
    · obtain ⟨h, -⟩ | ⟨-, h⟩ := told C hr
      · exact nomatch h.symm.trans hf
      · exact h
  · obtain ⟨c, C, g, sg, w, sub, tr, hr⟩ := h
    obtain ⟨-, h⟩ | ⟨h, -⟩ := told C hr
    · obtain ⟨ok, dec, rs, h1, h2, h3, h4⟩ := h
      exact ⟨ok, dec, rs, h1, h2, h3, fun t ht' => h4 t (law_cells (id := _) hk ▸ List.mem_append_left _ ht')⟩
    · exact nomatch h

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
    (L : LawsInPlace ⟨x, .ok ex, t⟩ x.context) :
    match ex with
    | .finished out _ => Correct x.context st position (.finished out)
    | .reverted out _ => Correct x.context st position (.reverted out)
    | .halted .. => False := by
  obtain ⟨r, hr, hs⟩ := of_program hcode hpc hstack hmem hstops t (contract_enter hl hsel P N fun _ ht hs hlen => laws_answer L hl P N ht hs hlen)
  obtain ⟨r, hr, hq⟩ := settled_sound hstops hrules hr (fun _ _ _ h => h) (fun _ _ h => h) hs
  cases r with
  | finished out => cases ex <;> first | exact hr.elim | (cases hr; exact hq)
  | reverted out => cases ex <;> first | exact hr.elim | (cases hr; exact hq)
  | _ => exact hq.elim

end Knomosis
