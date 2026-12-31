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
asks about rooms, swaps and deals (MV.1e).
-/

namespace Knomosis

open Jaune Blanc.Lift Knomosis.Evm StepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority

variable {T : Frame.Run.Node} {ctx : CallContext} {st : LedgerAction} {position : Nat} {queued relayed : Bool}

/-- The step contract's storage, as its constructor left it: the laws' contract's address, in slot 0. -/
def storing (ctx : CallContext) (laws : U256) : Env :=
  { ctx with slots := fun k => if k = Nat.toU256 0 then some laws else none }

/-- The address in a word. -/
def lawsAddress (laws : U256) : U256 := (Nat.toU256 1 <<< 160 - Nat.toU256 1).and laws

/-- **The laws' contract is in place** in this run: slot 0 of the step contract's storage holds `laws`, a call
to that address runs the bytes of `KnomosisStepLaws`, and it does not halt exceptionally. -/
structure LawsInPlace (T : Frame.Run.Node) (ctx : CallContext) (laws : U256) : Prop where
  /-- What the step contract reads in slot 0. -/
  stored : ∀ s s', StepIn T ctx s (.plain .sload) s' →
    (Jaune.State.get s.world.state ctx.recipient).storage.get (Nat.toU256 0) = laws
  /-- A call can go one deeper. -/
  depth : ctx.depthLeft ≠ 0
  /-- What stands at the address. -/
  code : ∀ input c, Called T ctx (lawsAddress laws) input c → c.child.message.context.code = Lift.KnomosisStepLaws.code
  /-- It is run. -/
  ran : ∀ input c, Called T ctx (lawsAddress laws) input c → c.ran.isSome
  /-- It ends by itself. -/
  ends : ∀ input c, Called T ctx (lawsAddress laws) input c → ∀ e sg tr, c.result ≠ .ok (.halt e sg tr)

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

/-- A balance that admission reads is one that the step writes, where the action is a room's or a deal's. -/
theorem balance_written {id : Nat} {r : ResourceId} {x : ActorId} (ha : (∃ a, st.action = .room a) ∨ ∃ a, st.action = .deal a)
    (hb : .balance r x ∈ admissionCells st) : .balance r x ∈ verifierWriteCells st id := by
  have hk : HasLaw (kindOf st.action) := by
    obtain ⟨a, h⟩ | ⟨a, h⟩ := ha <;> rw [h] <;> cases a <;> exact of_decide_eq_true rfl
  refine (List.mem_append.1 (law_cells (id := id) hk ▸ hb)).resolve_right fun hr => ?_
  obtain ⟨a, h⟩ | ⟨a, h⟩ := ha <;> rw [h] at hr
  · cases a with
    | enact _ _ x => cases x <;> simp [Action.readCells, RoomAction.readCells] at hr
    | _ => simp [Action.readCells, RoomAction.readCells] at hr
  · cases a <;> simp [Action.readCells, DealAction.readCells] at hr

/-- So where those that it writes have values, it holds an amount. -/
theorem balance_amount {b : MultiBundle} (ha : (∃ a, st.action = .room a) ∨ ∃ a, st.action = .deal a) (hbal : Balanced b st) (r : ResourceId)
    (x : ActorId) (hb : .balance r x ∈ admissionCells st) (v : ByteArray) (hv : bundleValueAt b (.balance r x) = some v) :
    StepLaws.Canon (.balance r x) v := by
  obtain ⟨w, hw⟩ := hbal r x (balance_written ha hb)
  rw [reader_balance, hv] at hw
  exact StepLaws.balance_canon hw

/-- **The cells of the call are the step's**, each once, where the step has a law of its own. -/
theorem cells_open {tag : Nat → CellTag} (hk : HasLaw (kindOf st.action)) (N : CollisionFree ctx st position) (ht : Labels ctx tag)
    (hs : frontierShapeOk keccak (verifierCells st (bundleNextWdId (bundleIn ctx tag))) ((bundleIn ctx tag).cells.map Prod.fst) = true) :
    StepLaws.Opens (passed ctx (cellsPlace ctx)) (cellCount ctx) (bundleValueAt (bundleIn ctx tag)) (admissionCells st) tag ∧
      cellCount ctx ≤ 12 := by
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
  have hval (i : Nat) (hi : i < cellCount ctx) :
      bundleValueAt (bundleIn ctx tag) (tag i) = some ⟨(passed ctx (cellsPlace ctx) i).2.toArray⟩ := by
    unfold bundleIn passed
    exact bundle_value (ctx := bare ctx) hnd hi
  have hone (i : Nat) (hi : i < cellCount ctx) (i' : Nat) (hi' : i' < i) (e : tag i' = tag i) : False :=
    Nat.ne_of_lt hi' (List.inj_on_of_nodup_map hnd (List.mem_range.2 (hi'.trans hi)) (List.mem_range.2 hi) e)
  refine ⟨⟨ht, hmem, hcover, hval, fun i hi i' hi' e => hone i hi i' hi' e⟩, ?_⟩
  have h := (hnd.subperm fun t h => ?_).length_le.trans (few_cells (st := st) (id := 0))
  · simpa using h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    rw [law_cells hk]; exact hmem i (List.mem_range.1 hi)

/-- **What the laws' contract answers** to a question about a room, a swap or a deal. -/
theorem laws_reply {env : Env} {cs : Nat → Raw × Bytes} {n : Nat} {tag : Nat → CellTag} {b : MultiBundle} {V : Prop} [Decidable V]
    (hk : HasLaw (kindOf st.action)) (hw : Action.fieldsBounded st.action) (hpos : position < 2 ^ 64)
    (D : ∀ a, st.action = .deal a → StepLaws.DrawAgrees a)
    (effects : ∀ room k x, st.action = .room (.enact room k x) → ∀ p : Governance.Proposal,
      bundleValueAt b (.proposal room k) = some (entryCellValue (some p)) →
      keccakBytes (Encodable.encode p.effect) = keccakBytes (Encodable.encode x) → Encodable.encode p.effect = Encodable.encode x)
    (O : StepLaws.Opens cs n (bundleValueAt b) (admissionCells st) tag) (hn : n ≤ 64) (hsize : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (hv : env.value = 0) (Q : StepLaws.Question env.toCallContext (kindOf st.action) (fieldsOf st.action) st.signer.toNat position cs n V) :
    Enter StepLaws.prog env 0 ⟨[], .empty⟩ (StepLaws.Answers V (Balanced b st) (bundleValueAt b) st position) := by
  cases h : st.action with
  | room a =>
    have hkind : kindOf st.action = a.tag := by rw [h]; cases a <;> rfl
    have hfields : fieldsOf st.action = Encoding.Codec.roomAction.encodeFields a := by rw [h]; rfl
    rw [hkind, hfields] at Q
    refine StepLaws.room_answers h Q hv hn hpos (by rwa [h] at hw) O hsize
      (balance_amount (.inl ⟨a, h⟩)) fun room k x e p hp => effects room k x (h.trans (congrArg _ e)) p hp
  | deal a =>
    have hkind : kindOf st.action = a.tag := by rw [h]; cases a <;> rfl
    have hfields : fieldsOf st.action = Codec.dealAction.encodeFields a := by rw [h]; rfl
    rw [hkind, hfields] at Q
    exact StepLaws.deal_answers h Q hv hn hpos (h ▸ inWords_of_bounded hw) O hsize
      (balance_amount (.inr ⟨a, h⟩)) (D a h)
  | swap a =>
    have hkind : kindOf st.action = a.tag := by rw [h]; cases a <;> rfl
    rw [hkind] at Q
    exact StepLaws.swap_answers h Q hv hn hpos (by rwa [h] at hw) O hsize
  | _ => rw [h] at hk; exact absurd hk (of_decide_eq_false rfl)

/-- **The laws' contract keeps to the specification**, wherever the step contract asks it. -/
theorem laws_answer {tag : Nat → CellTag} {laws : U256} {V : Prop} [Decidable V] (R : LawsInPlace T ctx laws) (hl : ctx.calldata.length < 2 ^ 25)
    (P : Poses ctx st position queued relayed) (N : CollisionFree ctx st position)
    (D : ∀ a, st.action = .deal a → StepLaws.DrawAgrees a) (ht : Labels ctx tag)
    (hs : frontierShapeOk keccak (verifierCells st (bundleNextWdId (bundleIn ctx tag))) ((bundleIn ctx tag).cells.map Prod.fst) = true)
    (hlen : ∀ i < cellCount ctx, (valueAt ctx (cellsPlace ctx) i).length ≤ ctx.calldata.length) :
    LawsAnswer V (Told T ctx (lawsAddress laws)
        (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
          st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 68) (passed ctx (cellsPlace ctx)) (cellCount ctx) V))
      (bundleIn ctx tag) st position := by
  intro hk
  obtain ⟨d, ha⟩ := P.action
  obtain ⟨O, hfew⟩ := cells_open hk N ht hs
  have hsize (i : Nat) (hi : i < cellCount ctx) : (passed ctx (cellsPlace ctx) i).2.length < 2 ^ 25 := (hlen i hi).trans_lt hl
  have hxs : (fieldsOf st.action).length < 2 ^ 25 := by have := ha.fields.high; omega
  -- What the laws' contract answers to a call with these data.
  have answers {c : Frame.Run.Call} (C : Called T ctx (lawsAddress laws)
        (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
          st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 68) (passed ctx (cellsPlace ctx)) (cellCount ctx) V) c) :
      Enter StepLaws.prog (bare c.child.message.context) 0 ⟨[], .empty⟩
        (StepLaws.Answers V (Balanced (bundleIn ctx tag) st) (bundleValueAt (bundleIn ctx tag)) st position) := by
    have hq := C.calldata
    rw [P.place] at hq
    have hshort : c.child.message.context.calldata.length < 2 ^ 32 := by
      have h1 := cellBytes_length (n := cellCount ctx) (passed ctx (cellsPlace ctx)) hsize _ (Nat.le_refl _)
      rw [hq]
      simp only [question, List.length_append, U256.length_toBytes, List.length_cons, List.length_nil, actionArg_length,
        itemHeads_length]
      omega
    exact laws_reply hk P.words P.index D (fun room k x h p hp => N.effects room k x h tag ht p hp) O (by omega) hsize C.value
      (StepLaws.question_of (ctx := bare c.child.message.context) hshort hq)
  have told {c : Frame.Run.Call} {r : Frame.Result} (C : Called T ctx (lawsAddress laws) _ c) (hr : c.result = .ok r) :=
    StepLaws.of_call C (R.code _ c C) (R.ran _ c C) hr (fun e sg tr h => R.ends _ c C e sg tr (hr.trans (congrArg _ h)))
      (Q := StepLaws.Answers V (Balanced (bundleIn ctx tag) st) (bundleValueAt (bundleIn ctx tag)) st position) (fun _ h => h) (fun _ _ _ h => h) (answers C)
  refine ⟨fun h => ?_, fun out h => ?_⟩
  · obtain h | ⟨c, C, r, hr, hf⟩ := h
    · exact absurd h R.depth
    · obtain ⟨h, -⟩ | ⟨-, h⟩ := told C hr
      · exact nomatch h.symm.trans hf
      · exact h
  · obtain ⟨c, C, g, sg, w, sub, tr, hr⟩ := h
    obtain ⟨-, h⟩ | ⟨h, -⟩ := told C hr
    · obtain ⟨E, ok, d1, d2, rs, h1, h2, h3, h4⟩ := h
      exact ⟨E, ok, d1, d2, rs, h1, h2, h3, fun he hb => ⟨(h4 he hb).1, fun t ht' =>
        (h4 he hb).2 t (law_cells (id := _) hk ▸ List.mem_append_left _ ht')⟩⟩
    · exact nomatch h

/-- **The step contract is its specification**, by its deployed bytes.  A call of the step function that
poses a step of the ledger, and that does not halt exceptionally, returns the root that
`verifierPostRootMultiWith` computes from the bundle in the call data, with the flag that says whether
the action applies; or it reverts, and then the call data hold no bundle that the verifier accepts. -/
theorem contract_correct {x : Frame.Running} {ex : Frame.Exit} {st : LedgerAction} {position : Nat} {queued relayed : Bool}
    (hcode : x.context.code = Lift.KnomosisStepVMRoot.code) (hpc : x.pc = 0)
    (hstack : x.state.machine.stack = []) (hmem : x.state.machine.memory = .empty)
    (t : Frame.Run x (.exit (.ok ex))) (hstops : Stops ex)
    (hl : x.context.calldata.length < 2 ^ 25) (hsel : x.context.calldata.take 4 = [0x3c, 0x65, 0x1d, 0x8e])
    (P : Poses x.context st position queued relayed) (N : CollisionFree x.context st position)
    (D : ∀ a, st.action = .deal a → StepLaws.DrawAgrees a) {laws : U256} (L : LawsInPlace ⟨x, .ok ex, t⟩ x.context laws) :
    match ex with
    | .finished out _ => Correct x.context st position (.finished out)
    | .reverted out _ => Correct x.context st position (.reverted out)
    | .halted .. => False := by
  have hw : ∀ op s s', StepIn ⟨x, .ok ex, t⟩ (storing x.context laws) s (.plain op) s' →
      (storing x.context laws).Holds s.world op := by
    intro op s s' h
    cases op with
    | sload =>
      intro k v hv
      unfold storing at hv
      dsimp only at hv
      split at hv
      · next e => rw [e, ← Option.some.inj hv]; exact L.stored s s' h
      · exact nomatch hv
    | extcodecopy => exact fun _ _ h => nomatch h
    | _ => trivial
  have hword : lawsWord (storing x.context laws) = laws := rfl
  obtain ⟨r, hr, hs⟩ := of_program (ctx := storing x.context laws) hcode hpc hstack hmem hstops t rfl rfl hw
    (contract_enter hl hsel P N rfl fun _ ht hs hlen V _ => hword ▸ laws_answer L hl P N D ht hs hlen)
  obtain ⟨r, hr, hq⟩ := settled_sound hstops rfl hw (fun _ _ _ h => h) (fun _ _ h => h) hr hs
  cases r with
  | finished out => cases ex <;> first | exact hr.elim | (cases hr; exact hq)
  | reverted out => cases ex <;> first | exact hr.elim | (cases hr; exact hq)
  | _ => exact hq.elim

end Knomosis
