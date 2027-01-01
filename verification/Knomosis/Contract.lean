-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Evm.Called
import Knomosis.LawGate.Law
import Knomosis.Lift.KnomosisLawGate.Check
import Knomosis.Lift.KnomosisStepLaws.Check
import Knomosis.StepLaws.Law
import Knomosis.StepLaws.SwapLaw
import Knomosis.StepVMRoot.Bytes
import Knomosis.StepVMRoot.Contract

/-!
Knomosis.Contract: what `KnomosisStepVMRoot` answers, for every call, as a
theorem about its deployed bytes and those of the two contracts that it asks:
`KnomosisStepLaws` about rooms, swaps and deals, and `KnomosisLawGate` about
a room's agent, its budgets and payments to all members (MV.1e).
-/

namespace Knomosis

open Jaune Blanc.Lift Knomosis.Evm StepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority

variable {T : Frame.Run.Node} {ctx : CallContext} {st : LedgerAction} {position : Nat} {queued relayed : Bool}

/-- The step contract's storage, as its constructor left it: the addresses of the older laws' contract in slot 0,
and of the newer laws' in slot 1. -/
def storing (ctx : CallContext) (laws gate : U256) : Env :=
  ⟨ctx, fun k => if k = Nat.toU256 0 then some laws else if k = Nat.toU256 1 then some gate else none⟩

/-- The address in a word. -/
def addressIn (word : U256) : U256 := (Nat.toU256 1 <<< 160 - Nat.toU256 1).and word

/-- **A contract of laws is in place** in this run: slot `slot` of the step contract's storage holds `word`, a call
to the address in it runs the bytes `code`, and it does not halt exceptionally. -/
structure InPlace (T : Frame.Run.Node) (ctx : CallContext) (slot : Nat) (word : U256) (code : ByteArray) : Prop where
  /-- What the step contract reads in the slot. -/
  stored : ∀ s s', StepIn T ctx s (.plain .sload) s' →
    (Jaune.State.get s.world.state ctx.recipient).storage.get slot.toU256 = word
  /-- A call can go one deeper. -/
  depth : ctx.depthLeft ≠ 0
  /-- What stands at the address. -/
  code : ∀ input c, Called T ctx (addressIn word) input c → c.child.message.context.code = code
  /-- It is run. -/
  ran : ∀ input c, Called T ctx (addressIn word) input c → c.ran.isSome
  /-- It ends by itself. -/
  ends : ∀ input c, Called T ctx (addressIn word) input c → ∀ e sg tr, c.result ≠ .ok (.halt e sg tr)

/-- What a run of the step contract was told: a call that it made returned `out`, or failed. -/
def Told (T : Frame.Run.Node) (ctx : CallContext) (target : U256) (input : Bytes) : Option Bytes → Prop
  | some out => Evm.Asked T ctx target input out
  | none => Unanswered T ctx target input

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
  · cases a <;> simp [Action.readCells, DealAction.reads] at hr

/-- So where those that it writes have values, it holds an amount. -/
theorem balance_amount {b : MultiBundle} (ha : (∃ a, st.action = .room a) ∨ ∃ a, st.action = .deal a) (hbal : Balanced b st) (r : ResourceId)
    (x : ActorId) (hb : .balance r x ∈ admissionCells st) (v : ByteArray) (hv : bundleValueAt b (.balance r x) = some v) :
    Opened.Canon (.balance r x) v := by
  obtain ⟨w, hw⟩ := hbal r x (balance_written ha hb)
  rw [reader_balance, hv] at hw
  exact balance_canon hw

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
    have h1 := counter_kind (u := .bridgeNextWdId) (.inr rfl) ((congrArg Prod.fst (ht i hi)).symm.trans h)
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

/-- What the older laws' contract answers is what it should. -/
theorem older_replied {V : Prop} {b : MultiBundle} (hk : HasLaw (kindOf st.action)) :
    ∀ r, StepLaws.Answers V (Balanced b st) (bundleValueAt b) st position r → LawGate.Replied (Holdable st.action) (OlderTells b st position) V b st r
  | .finished _, ⟨E, ok, d1, d2, rs, h1, h2, h3, h4⟩ => ⟨E, ok, d1, d2, rs, h1, h2, h3, fun he hb => ⟨(h4 he hb).1, fun es h =>
      ⟨((h4 he hb).2 es h).1, fun t ht hr => ((h4 he hb).2 es h).2 t (law_cells (id := _) hk ▸ List.mem_append_left _ ht) hr.1 hr.2⟩⟩⟩
  | .reverted _, h => h

/-- **What the older laws' contract answers** to a question about a room, a swap, a deal or an agent's trade. -/
theorem older_reply {env : Env} {cs : Nat → Raw × Bytes} {n : Nat} {tag : Nat → CellTag} {b : MultiBundle} {V : Prop} [Decidable V]
    (hk : HasLaw (kindOf st.action)) (ho : AsksLaws (kindOf st.action) (Gated st.action)) (hw : Action.fieldsBounded st.action) (hpos : position < 2 ^ 64)
    (D : ∀ a, st.action = .deal a → StepLaws.DrawAgrees a)
    (effects : ∀ room k x, st.action = .room (.enact room k x) → ∀ p : Governance.Proposal,
      bundleValueAt b (.proposal room k) = some (Records.bytes (k := .proposal room k) (some p)) →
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
  | agent a =>
    rw [h] at ho hw Q
    cases a with
    | trade => exact StepLaws.trade_answers h Q hv hn hpos hw.1 hw.2 O hsize
    | _ => exact absurd ho (of_decide_eq_false rfl)
  | _ => rw [h] at hk; exact absurd hk (of_decide_eq_false rfl)

/-- **A contract of laws keeps to the specification**, wherever the step contract asks it: it is enough that its
lifted program answers each such question as it should. -/
theorem laws_answer {tag : Nat → CellTag} {slot : Nat} {word : U256} {code : ByteArray} {C₀ : Blanc.Lift.Cert} {V F : Prop} [Decidable V]
    {Says : Prop → Prop → Prop → (Nat → Bytes) → Prop} {Answer : Res → Prop} (check : Blanc.Lift.Cert.check code C₀ = true) (R : InPlace T ctx slot word code)
    (hl : ctx.calldata.length < 2 ^ 25) (P : Poses ctx st position queued relayed) (N : CollisionFree ctx st position) (ht : Labels ctx tag)
    (hs : frontierShapeOk keccak (verifierCells st (bundleNextWdId (bundleIn ctx tag))) ((bundleIn ctx tag).cells.map Prod.fst) = true)
    (hlen : ∀ i < cellCount ctx, (valueAt ctx (cellsPlace ctx) i).length ≤ ctx.calldata.length) (hk : HasLaw (kindOf st.action))
    (replied : ∀ r, Answer r → LawGate.Replied F Says V (bundleIn ctx tag) st r)
    (answers : ∀ env : Env, env.value = 0 → StepLaws.Opens (passed ctx (cellsPlace ctx)) (cellCount ctx) (bundleValueAt (bundleIn ctx tag)) (admissionCells st) tag → cellCount ctx ≤ 64 →
      (∀ i < cellCount ctx, (passed ctx (cellsPlace ctx) i).2.length < 2 ^ 25) →
      StepLaws.Question env.toCallContext (kindOf st.action) (fieldsOf st.action) st.signer.toNat position (passed ctx (cellsPlace ctx)) (cellCount ctx) V →
      Enter C₀.prog env 0 ⟨[], .empty⟩ Answer) :
    LawsAnswer F Says V (Told T ctx (addressIn word)
        (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
          st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 68) (passed ctx (cellsPlace ctx)) (cellCount ctx) V))
      (bundleIn ctx tag) st := by
  obtain ⟨d, ha⟩ := P.action
  obtain ⟨O, hfew⟩ := cells_open hk N ht hs
  have hsize (i : Nat) (hi : i < cellCount ctx) : (passed ctx (cellsPlace ctx) i).2.length < 2 ^ 25 := (hlen i hi).trans_lt hl
  have hxs : (fieldsOf st.action).length < 2 ^ 25 := by have := ha.fields.high; omega
  -- What the contract answers to a call with these data.
  have answers {c : Frame.Run.Call} (C : Called T ctx (addressIn word)
        (question (actionArg (kindOf st.action) (fieldsOf st.action) st.signer.toNat queued st.terms.charge
          st.terms.poster.toNat st.terms.pay relayed) (wordOf ctx 68) (passed ctx (cellsPlace ctx)) (cellCount ctx) V) c) :
      Enter C₀.prog (bare c.child.message.context) 0 ⟨[], .empty⟩ Answer := by
    have hq := C.calldata
    rw [P.place] at hq
    have hshort : c.child.message.context.calldata.length < 2 ^ 32 := by
      have h1 := cellBytes_length (n := cellCount ctx) (passed ctx (cellsPlace ctx)) hsize _ (Nat.le_refl _)
      rw [hq]
      simp only [question, request, List.length_append, U256.length_toBytes, List.length_cons, List.length_nil, actionArg_length,
        itemHeads_length]
      omega
    exact answers _ C.value O (by omega) hsize (StepLaws.question_of (ctx := bare c.child.message.context) hshort hq)
  have told {c : Frame.Run.Call} {r : Frame.Result} (C : Called T ctx (addressIn word) _ c) (hr : c.result = .ok r) :=
    of_call check C (R.code _ c C) (R.ran _ c C) hr (fun e sg tr h => R.ends _ c C e sg tr (hr.trans (congrArg _ h)))
      (fun _ h => replied _ h) (fun _ _ _ h => replied _ h) (answers C)
  refine ⟨fun h => ?_, fun out h => ?_⟩
  · obtain h | ⟨c, C, r, hr, hf⟩ := h
    · exact absurd h R.depth
    · obtain ⟨h, -⟩ | ⟨-, h⟩ := told C hr
      · exact nomatch h.symm.trans hf
      · exact replied _ h
  · obtain ⟨c, C, g, sg, w, sub, tr, hr⟩ := h
    obtain ⟨-, h⟩ | ⟨h, -⟩ := told C hr
    · exact replied _ h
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
    (D : ∀ a, st.action = .deal a → StepLaws.DrawAgrees a) {laws gate : U256}
    (L : InPlace ⟨x, .ok ex, t⟩ x.context 0 laws Lift.KnomosisStepLaws.code) (G : InPlace ⟨x, .ok ex, t⟩ x.context 1 gate Lift.KnomosisLawGate.code) :
    match ex with
    | .finished out _ => Correct x.context st position (.finished out)
    | .reverted out _ => Correct x.context st position (.reverted out)
    | .halted .. => False := by
  have hw : ∀ s s', StepIn ⟨x, .ok ex, t⟩ (storing x.context laws gate) s (.plain .sload) s' → (storing x.context laws gate).Holds s.world := by
    intro s s' h k v hv
    unfold storing at hv
    dsimp only at hv
    split at hv
    · next e => rw [e, ← Option.some.inj hv]; exact L.stored s s' h
    · split at hv
      · next e => rw [e, ← Option.some.inj hv]; exact G.stored s s' h
      · exact nomatch hv
  obtain ⟨r, hr, hs⟩ := of_program (ctx := storing x.context laws gate) hcode hpc hstack hmem hstops t rfl hw
    (contract_enter hl hsel P N rfl rfl fun tag ht hs hlen hk =>
      ⟨fun ho V _ => laws_answer (Answer := StepLaws.Answers V _ _ st position) Lift.KnomosisStepLaws.cert_check L hl P N ht hs hlen hk (older_replied hk) fun _ hv O hn hsize Q =>
          older_reply hk ho P.words P.index D (fun room k x h p hp => N.effects room k x h tag ht p hp) O hn hsize hv Q,
        fun hg V _ => laws_answer Lift.KnomosisLawGate.cert_check G hl P N ht hs hlen hk (fun _ h => h) fun _ hv O hn hsize Q =>
          LawGate.gate_answers hg Q hv hn P.index P.words O hsize⟩)
  obtain ⟨r₁, hr₁, hq₁⟩ := settled_sound hstops hw hr (fun _ _ _ h => h) (fun _ _ h => h) hs
  clear hs hr
  obtain ⟨r, hr, hq⟩ := settled_sound hstops hw hr₁ (fun _ _ _ h => h) (fun _ _ h => h) hq₁
  cases r with
  | finished out => cases ex <;> first | exact hr.elim | (cases hr; exact hq)
  | reverted out => cases ex <;> first | exact hr.elim | (cases hr; exact hq)
  | _ => exact hq.elim

end Knomosis
