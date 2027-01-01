-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Asked
import Knomosis.StepLaws.Stored
import Knomosis.StepLaws.Call

/-!
Knomosis.StepLaws.Entry: from the first byte of `KnomosisStepLaws` to the
sixteen values of the opened cells (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance LegalKernel.Deals
open LegalKernel.Authority (Action)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret d : U256} {f : Nat}
  {k signer pos n q : Nat} {xs : Bytes} {cs : Nat → Raw × Bytes} {room E : Prop} [Decidable room] [Decidable E]

/-! ### What the fields say -/

/-- The letters after a kind's own: those of the effect that the fields end with. -/
def restText (k e : Nat) : List UInt8 := if k = 28 ∨ k = 31 then effectText e else []

/-- **The fields of a kind other than a swap's**: they are what its letters name, and the ledger can hold them if `E`. -/
structure Readable (k : Nat) (xs : Bytes) (E : Prop) [Decidable E] : Prop where
  /-- The kind is a room's or a deal's. -/
  kind : k ∈ lawKinds
  /-- The effect's number, and the fields. -/
  fields : ∃ e < 7, (k = 28 ∨ k = 31 → Tagged xs 18 0 8 e) ∧ ∃ fs, Fielded xs 0 (actionText k ++ restText k e) fs
  /-- Whether the ledger can hold them. -/
  fits : ∀ {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {d ret : U256}, BytesIn ctx d xs → Q (.returned ⟨yes E :: s, m⟩) →
    Enter prog ctx 224 ⟨k.toU256 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q

/-- A room action's are. -/
theorem room_readable {a : RoomAction} (hx : xs = Encoding.Codec.roomAction.encodeFields a) (ha : Encoding.RoomAction.fieldsBounded a) :
    Readable a.tag xs True where
  kind := by cases a <;> simp [lawKinds, RoomAction.tag]
  fits h hQ := fits_room h hx ha hQ
  fields := by
    have go {e : Nat} (he : e < 7) (h1 : a.tag = 28 ∨ a.tag = 31 → Tagged xs 18 0 8 e)
        (h2 : restText a.tag e = (effectOf a).elim [] (effectText <| effectTag ·)) :
        ∃ e < 7, (a.tag = 28 ∨ a.tag = 31 → Tagged xs 18 0 8 e) ∧ ∃ fs, Fielded xs 0 (actionText a.tag ++ restText a.tag e) fs :=
      ⟨e, he, h1, roomFields a, fielded_iff.2 ⟨by rw [room_letters, h2], fields_ok ha, hx.trans (room_bytes ha)⟩⟩
    cases he : effectOf a with
    | none =>
      have : ¬ (a.tag = 28 ∨ a.tag = 31) := by cases a <;> simp_all [effectOf, RoomAction.tag]
      exact go (e := 0) (by decide) (fun h => absurd h this) (by rw [he, restText, ite_eq_right this]; rfl)
    | some e =>
      have : a.tag = 28 ∨ a.tag = 31 := by cases a <;> simp_all [effectOf, RoomAction.tag]
      exact go (effectTag_lt e) (fun _ => (effect_at he hx).1) (by rw [he, restText, ite_eq_left this]; rfl)

/-- A deal action's are. -/
theorem deal_readable {a : DealAction} (hx : xs = Codec.dealAction.encodeFields a) (ha : InWords (.deal a)) :
    Readable a.tag xs (Holdable (.deal a)) where
  kind := by cases a <;> simp [lawKinds, DealAction.tag]
  fits h hQ := fits_deal h hx ha hQ
  fields := ⟨0, by decide, fun h => absurd h (by cases a <;> simp [DealAction.tag]), dealFields a, fielded_iff.2
    ⟨by rw [deal_letters, restText, ite_eq_right (by cases a <;> simp [DealAction.tag]), List.append_nil], deal_ok ha, hx.trans (deal_bytes ha)⟩⟩

/-! ### The entry -/

/-- What stands on the stack while the cells are read: the words of the fields are at `q`. -/
def asked (l n pos q : Nat) (ret E : U256) (s : List U256) : List U256 :=
  pos.toU256 :: q.toU256 :: (cellsAt l).toU256 :: n.toU256 :: Nat.toU256 132 :: Nat.toU256 128 :: ret :: E :: s

/-- **The words of a trade's fields** are at `q`, below `f`. -/
def TradeWords (k : Nat) (xs : Bytes) (M : Memory) (q f : Nat) : Prop :=
  k = 44 → ∃ fs, Fielded xs 0 (actionText 44) fs ∧ Listed M q fs ∧ M.wordAt q = fs.length.toU256 ∧ 640 ≤ q ∧ q + 32 + 32 * fs.length ≤ f

/-- They stay when memory does. -/
theorem TradeWords.same {M : Memory} (h : TradeWords k xs m q f) {f' : Nat} (hs : Same m M 640 (f - 640)) (hf : f ≤ f') : TradeWords k xs M q f' :=
  fun e => let ⟨fs, h1, h2, hl, h3, h4⟩ := h e; ⟨fs, h1, h2.same hs (by omega) (by omega), (hs.wordAt (by omega) (by omega)).trans hl, h3, by omega⟩

set_option maxRecDepth 8000 in
/-- **The fields are read**, once, and it is known whether everything fits. -/
theorem read_enter {p : Nat} {v : U256} (h : Question ctx k xs signer pos cs n room) (R : Readable k xs E) (hf : Free m p) (hp0 : 640 ≤ p) (hp : p + 2 ^ 14 < 2 ^ 64)
    (hQ : ∀ M f' q w, Grown m M p f' → f' ≤ p + 2 ^ 13 → TradeWords k xs M q f' → Enter prog ctx 2 ⟨w :: Nat.toU256 128 :: asked xs.length n pos q ret (yes (room ∧ E)) s, M⟩ Q) :
    Enter prog ctx 1 ⟨v :: yes False :: yes room :: Nat.toU256 128 :: pos.toU256 :: Nat.toU256 96 :: (cellsAt xs.length).toU256 :: n.toU256 :: Nat.toU256 132 ::
      Nat.toU256 128 :: ret :: yes room :: s, m⟩ Q := by
  have hk : k < 256 := by
    have := R.kind
    simp only [lawKinds, List.mem_cons, List.not_mem_nil, or_false] at this; omega
  have hs := h.short
  have h0 := hf.low
  have at1 {q : St} : Ends prog ctx t_02fe_c2 q Q ↔ Enter prog ctx 2 q Q := (code 2).symm
  have at7 {q : St} : Ends prog ctx t_0746_c10 q Q ↔ Enter prog ctx 10 q Q := (code 10).symm
  have at8 {q : St} : Ends prog ctx t_0756_c11 q Q ↔ Enter prog ctx 11 q Q := (code 11).symm
  have fields {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := string_enter (ctx := ctx) (m := M) (ret := r) (s := s')
    (Q := Q') (b := 132) (a := 164) (o := 256) hs h.fields (by omega) h.size h.inside
  obtain ⟨e, he, htag, fs, hfs⟩ := R.fields
  obtain ⟨len, inl⟩ : (actionText k ++ restText k e).length ≤ 32 ∧ ∀ c ∈ actionText k ++ restText k e, c ∈ letters := by
    have : ∀ k ∈ lawKinds, ∀ e < 7, (actionText k ++ restText k e).length ≤ 32 ∧ ∀ c ∈ actionText k ++ restText k e, c ∈ letters := by decide
    exact this k R.kind e he
  -- What follows once the letters stand in memory.
  have said {M : Memory} {p1 L : Nat} (g : Grown m M p p1) (hp1 : p1 ≤ p + 2 ^ 12) (T : Text M L (actionText k ++ restText k e)) (hL : 128 ≤ L)
      (hLp : L + 32 + (actionText k ++ restText k e).length ≤ p1) :
      Enter prog ctx 10 ⟨xs.length.toU256 :: L.toU256 :: Nat.toU256 420 :: yes room :: pos.toU256 :: Nat.toU256 164 ::
        (cellsAt xs.length).toU256 :: n.toU256 :: Nat.toU256 132 :: Nat.toU256 128 :: ret :: Nat.toU256 128 :: s, M⟩ Q := by
    steps_mem [code 10, asked]
    refine words_enter h.bytes g.free hL hLp (by omega) (by omega) T.len
      (fun i hi => (T.byte i hi).trans (List.getD_eq_getElem _ _ hi)) inl (fun hn => absurd ⟨fs, hfs⟩ hn) fun fs' hfs' M2 p2 g2 hp3 hp2 hl hw => ?_
    have G := g.trans hf g2
    have W : TradeWords k xs M2 p1 p2 := fun hk => by
      subst hk
      rw [show restText 44 e = [] from rfl, List.append_nil] at hfs' hfs len hp3
      have hn : tagless fs' = fs' := List.filter_eq_self.2 fun x hx => by
        have : x.letter ∈ actionText 44 := hfs'.1 ▸ List.mem_map_of_mem hx
        have all : ∀ c ∈ actionText 44, decide (c ≠ 0x74) = true := by decide
        exact all _ this
      have hlen : fs'.length = (actionText 44).length := by rw [← hfs'.1, List.length_map]
      exact ⟨fs', hfs', hn ▸ hl, hn ▸ hw, by have := g.le; omega, by omega⟩
    by_cases hr : room
    · steps_mem [yes_is hr, ↓at8, byte_enter h.kind (by decide) hk, fields]
      refine R.fits h.bytes ?_
      steps_mem [code 11, ↓at1]
      rw [yes_iff (show E ↔ room ∧ E from ⟨fun h => ⟨hr, h⟩, And.right⟩)]
      exact hQ _ _ _ _ G (by omega) W
    · steps_mem [yes_isnt hr, ↓at8, code 11, ↓at1]
      have := hQ M2 p2 p1 (Nat.toU256 0) G (by omega) W
      rw [yes_isnt (fun h : room ∧ E => hr h.1)] at this
      exact this
  steps_mem [code 1, yes_isnt (not_false : ¬ False), byte_enter h.kind (by decide) hk, Nat.toU256_add_toU256, Nat.reduceAdd, fields]
  refine actionText_enter hf (by omega) R.kind fun m1 p1 g1 hp1 hl1 T1 => ?_
  steps_mem []
  refine hasEffect_enter hk ?_
  by_cases hE : k = 28 ∨ k = 31
  · have he64 : e < 2 ^ 64 := by omega
    steps_mem [yes_is hE, readUint_at h.bytes (htag hE)]
    have hr : restText k e = effectText e := ite_eq_left hE
    have hne : 0 < (effectText e).length := by clear * - he; revert e; decide
    rw [hr] at said len
    have h1 := g1.le
    refine effectText_enter g1.free (by omega) he64 fun m2 p2 g2 hp2 hl2 T2 => ?_
    have h2 := g2.le
    rw [List.length_append] at len
    steps_mem [T2.len]
    rw [ite_eq_left (by rw [ite_eq_right (by omega)]; rfl)]
    have x2 := (Grown.refl g2.free).extend (a := p1) (n := 32)
    refine concat_enter x2.free (by omega) ((T1.same g2.same h0 hl1).same Same.extend h0 (by omega)) (T2.same Same.extend (by omega) hl2) h0 (by omega) (by omega) hl2 fun m3 p3 g3 hp3 hl3 T3 => ?_
    steps_mem [↓at7]
    exact said (((g1.trans hf g2).trans hf x2).trans hf g3) (by omega) T3 (by omega) (by rw [List.length_append]; omega)
  · steps_mem [yes_isnt hE, ↓at7]
    have hr : restText k e = [] := ite_eq_right hE
    rw [hr, List.append_nil] at said
    exact said g1 (by omega) T1 h0 hl1

set_option maxRecDepth 8000 in
/-- The rest of the sixteen places filled, and the action's fields read. -/
theorem fill_enter (h : Question ctx k xs signer pos cs n room) (hk : k < 256) (R : ¬ (k = 33 ∨ k = 34) → Readable k xs E) (hE : k = 33 ∨ k = 34 → E)
    (hQ : ∀ M f' q w, f' ≤ 640 + 2 ^ 13 → TradeWords k xs M q f' → Table M f' 128 (fun _ => 96) (fun _ => []) →
      Enter prog ctx 2 ⟨w :: Nat.toU256 128 :: asked xs.length n pos q ret (yes (room ∧ E)) s, M⟩ Q) :
    ∀ (r j : Nat) (M : Memory), r + j = 16 → Free M 640 → (∀ i < j, M.wordAt (128 + 32 * i) = Nat.toU256 96) →
      Enter prog ctx 301 ⟨(32 * j).toU256 :: Nat.toU256 512 :: yes room :: (cellsAt xs.length).toU256 :: n.toU256 :: Nat.toU256 132 :: pos.toU256 :: ret :: Nat.toU256 128 :: s, M⟩ Q := by
  intro r
  induction r with
  | zero =>
    intro j M hj hf hm
    obtain rfl : j = 16 := by omega
    have t : Table M 640 128 (fun _ => 96) (fun _ => []) := by
      refine ⟨hf, by decide, by decide, hm, fun i hi => ⟨⟨hf.zero, nofun⟩, by decide, by simp⟩, fun _ _ => .inl ⟨rfl, rfl⟩, fun _ _ _ _ _ => .inl rfl⟩
    have at1 {q : St} : Ends prog ctx t_02fe_c2 q Q ↔ Enter prog ctx 2 q Q := (code 2).symm
    have at2 {q : St} : Ends prog ctx t_02f7_c1 q Q ↔ Enter prog ctx 1 q Q := (code 1).symm
    have flag (v : U256) {p : Prop} [Decidable p] (hp : p → k = 33 ∨ k = 34) (hp' : ¬ p → ¬ (k = 33 ∨ k = 34)) : Enter prog ctx 1 ⟨v :: yes p :: yes room :: Nat.toU256 128 :: pos.toU256 ::
        Nat.toU256 96 :: (cellsAt xs.length).toU256 :: n.toU256 :: Nat.toU256 132 :: Nat.toU256 128 :: ret :: yes room :: s, M⟩ Q := by
      by_cases hs : p
      · steps_mem [code 1, yes_is hs, ↓at1]
        rw [yes_iff (show room ↔ room ∧ E from ⟨fun h => ⟨h, hE (hp hs)⟩, And.left⟩)]
        exact hQ _ _ _ _ (by omega) (fun e => by have := hp hs; omega) t
      · rw [yes_iff (show p ↔ False from ⟨hs, False.elim⟩)]
        exact read_enter h (R (hp' hs)) hf (by omega) (by omega) fun M' f' q w g hf' W => hQ M' f' q w hf' W (t.grown g)
    have e : k &&& 255 = k := by rw [Nat.and_two_pow_sub_one_eq_mod k 8]; exact Nat.mod_eq_of_lt hk
    steps_mem [code 301, byte_enter h.kind (by decide) hk, e, yes_eq (show k < 2 ^ 256 by omega) (show 33 < 2 ^ 256 by omega),
      yes_eq (show k < 2 ^ 256 by omega) (show 34 < 2 ^ 256 by omega), yes_not, yes_eq_zero, not_not, ↓at2]
    split
    · exact flag _ .inl (by omega)
    · exact flag _ .inr (by omega)
  | succ r ih =>
    intro j M hj hf hm
    have hlt : ¬ (Nat.toU256 (32 * j)).ltCheck (Nat.toU256 512) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have := ih (j + 1) (M.write (32 * j + 128) (Nat.toU256 96).toBytes) (by omega)
      ⟨(wordAt_other (by omega)).trans hf.ptr, hf.low, hf.top, (wordAt_other (by omega)).trans hf.zero⟩ (fun i hi => by
        by_cases e : i = j
        · subst e; exact wordAt_same (by omega)
        · rw [wordAt_other (by omega)]; exact hm i (by omega))
    refine (code 301).2 ?_
    steps [Nat.toU256_add_toU256, toNat_word (show 32 * j + 128 < 2 ^ 256 by omega)]
    rw [ite_eq_right hlt, show 32 + 32 * j = 32 * (j + 1) by omega]
    exact this

set_option maxRecDepth 8000 in
/-- **The entry**: the call is understood, sixteen empty values stand in memory, and it is known whether everything fits. -/
theorem entry_enter (h : Question ctx k xs signer pos cs n room) (hv : ctx.value = 0) (hk : k < 256)
    (R : ¬ (k = 33 ∨ k = 34) → Readable k xs E) (hE : k = 33 ∨ k = 34 → E)
    (hQ : ∀ M f' q w, f' ≤ 640 + 2 ^ 13 → TradeWords k xs M q f' → Table M f' 128 (fun _ => 96) (fun _ => []) →
      Enter prog ctx 2 ⟨w :: Nat.toU256 128 :: asked xs.length n pos q (Nat.toU256 180) (yes (room ∧ E)) [], M⟩ (Then prog ctx t_00b4_c0 Q)) :
    Enter prog ctx 0 ⟨[], .empty⟩ Q := by
  have hs := h.short
  have hc := h.places
  have hO : 452 ≤ cellsAt xs.length := by unfold cellsAt; omega
  have hin := h.inside
  have hi : 420 + (xs.length + 31) / 32 * 32 ≤ ctx.calldata.length := by unfold cellsAt at hc; omega
  have e1 : ~~~ Nat.toU256 3 + ctx.calldata.length.toU256 = (ctx.calldata.length - 4).toU256 := lit_sub' (by omega) (by omega)
  have e2 : ctx.calldata.length.toU256 - Nat.toU256 128 + ~~~ Nat.toU256 3 = (ctx.calldata.length - 132).toU256 := by
    refine eq_word ?_
    rw [U256.toNat_add, U256.toNat_sub, show (~~~ Nat.toU256 3).toNat = 2 ^ 256 - 4 by decide, toNat_word (by omega), toNat_word (by omega),
      Nat.lowBits_eq, Nat.lowBits_eq]; omega
  have e3 : (Nat.toU256 (4 + (cellsAt xs.length - 36))).toNat = cellsAt xs.length - 32 := by rw [toNat_word (by omega)]; omega
  have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 512) (ret := r) (s := s') (Q := Q') (p := 128) (by omega)
  steps [code 0, h.selector, hv, h.action, h.cells, h.fits, e1, e2, Nat.toU256_add_toU256, Nat.reduceAdd, e3, h.count,
    word_shl (show n * 2 ^ 5 < 2 ^ 256 by omega), h.index]
  rw [ite_eq_right (by rw [gt_zero (by omega) (by omega)]; omega),
    ite_eq_right (by decide), ite_eq_left (by trivial), ite_eq_left ((small_slt (by omega) (by omega)).2 (by omega)), ite_eq_left (by decide +kernel),
    ite_eq_left ((small_slt (by omega) (by omega)).2 (by omega)),
    ite_eq_left (by rw [gt_mask64, toNat_word (by omega)]; omega),
    ite_eq_left (by rw [U256.eqCheck_eq_zero_iff, ne_eq, small_slt (by omega) (by omega)]; omega),
    ite_eq_left (by rw [gt_mask64, toNat_word (by omega)]; omega),
    ite_eq_left (by rw [gt_zero (by omega) (by omega)]; omega),
    ite_eq_left (by by_cases hr : room <;> simp only [yes_is, yes_isnt, hr, not_false_eq_true] <;> decide +kernel)]
  have hz : Memory.empty.wordAt 96 = 0 := by decide +kernel
  have at295 {q : St} : Ends prog ctx t_02cf_c301 q Q ↔ Enter prog ctx 301 q Q := (code 301).symm
  have w1 : (Memory.empty.write 64 (Nat.toU256 128).toBytes).wordAt 64 = Nat.toU256 128 := wordAt_same rfl
  have w2 {M : Memory} {w : U256} : ((M.write 64 w.toBytes).wordAt 64) = w := wordAt_same rfl
  refine (code 194).2 ?_
  steps [w1, hr]
  have f0 : Free (((Memory.empty.write 64 (Nat.toU256 128).toBytes).extend 64 32).write 64 (Nat.toU256 (128 + (512 + 31) / 32 * 32)).toBytes) 640 :=
    ⟨wordAt_same rfl, by omega, by omega, by rw [wordAt_other (.inl (by omega)), wordAt_extend, wordAt_other (.inl (by omega)), hz]⟩
  rw [ite_eq_right (by decide +kernel), Nat.sub_add_cancel (by omega)]
  exact fill_enter h hk R hE hQ 15 1 _ rfl ⟨(wordAt_other (.inr (by decide +kernel))).trans f0.ptr, f0.low, f0.top, (wordAt_other (.inr (by decide +kernel))).trans f0.zero⟩
    fun i hi => by obtain rfl : i = 0 := (by omega); exact wordAt_same rfl

/-! ### The loop over the cells -/

/-- The sixteen values after the first `i` cells. -/
def valuesOf (cs : Nat → Raw × Bytes) : Nat → Nat → List UInt8
  | 0 => fun _ => []
  | i + 1 => if 15 ≤ (cs i).1.1.toNat then upd (valuesOf cs i) ((cs i).1.1.toNat - 15) (cs i).2 else valuesOf cs i

set_option maxRecDepth 8000 in
/-- **One turn of the loop**, from where a cell's kind is read. -/
theorem cell_enter {i f : Nat} {P : Nat → Nat} {ew : U256} (h : Question ctx k xs signer pos cs n room) (hi : i < n)
    {j : Nat} (hj : (cs i).1.1 = j.toU256) (hj' : j < 31) (hlen : (cs i).2.length < 2 ^ 25) (hff : f + 2 ^ 26 < 2 ^ 63)
    (t : Table m f 128 P (valuesOf cs i))
    (no : 15 ≤ j → j < 19 → ¬ Stored j (cs i).2 → ∀ z, Q (.reverted z))
    (hQ : (15 ≤ j → j < 19 → Stored j (cs i).2) → ∀ M f' P', f ≤ f' → f' ≤ f + 2 ^ 26 → Same m M 640 (f - 640) → Table M f' 128 P' (valuesOf cs (i + 1)) →
      Enter prog ctx 222 ⟨(i + 1).toU256 :: asked xs.length n pos q ret ew s, M⟩ Q) :
    Enter prog ctx 222 ⟨i.toU256 :: asked xs.length n pos q ret ew s, m⟩ Q := by
  have hs := h.short
  have hc := h.places
  have hin := h.high i hi
  have hO : cellsAt xs.length ≤ cellPlace xs.length cs n i := by unfold cellPlace; omega
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  have kind {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := byte_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
    ((h.cellKind i hi).trans hj) (by omega) (by omega)
  have at4 {q : St} : Ends prog ctx t_0677_c8 q Q ↔ Enter prog ctx 8 q Q := (code 8).symm
  have at5 {q : St} : Ends prog ctx t_06bd_c9 q Q ↔ Enter prog ctx 9 q Q := (code 9).symm
  have at207 {q : St} : Ends prog ctx t_0308_c222 q Q ↔ Enter prog ctx 222 q Q := (code 222).symm
  refine (code 222).2 ?_
  steps [asked]
  rw [ite_eq_right hlt]
  have e : j.toU256.and (Nat.toU256 255) = j.toU256 := kind_byte' (show j < 256 by omega)
  have e' : (Nat.toU256 255).and j.toU256 = j.toU256 := kind_byte (show j < 256 by omega)
  -- The cell is copied to its place.
  have copy {M : Memory} {f1 : Nat} {w : U256} (h15 : 15 ≤ j) (t1 : Table M f1 128 P (valuesOf cs i)) (hf0 : f ≤ f1) (hf1 : f1 ≤ f + 4096) (hs1 : Same m M 640 (f - 640))
      (hst : 15 ≤ j → j < 19 → Stored j (cs i).2) :
      Enter prog ctx 8 ⟨w :: i.toU256 :: j.toU256 :: asked xs.length n pos q ret ew s, M⟩ Q := by
    have high := t1.high
    have high' := t.high
    steps [code 8, asked, h.opened hi, Nat.toU256_add_toU256, h.string hi]
    rw [lit_sub' (show 14 < j by omega) (by omega), ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
    refine copy_enter t1.free (by omega) (by omega) (e := ctx.calldata.length) (by omega) (by omega) fun M2 g2 h2 => ?_
    rw [slice_bytes (h.held i hi) (by omega)] at h2
    have d8 : (j - (14 + 1)).toU256.and (Nat.toU256 255) = (j - 15).toU256 := kind_byte' (show j - 15 < 256 by omega)
    have d8' : (Nat.toU256 255).and (j - (14 + 1)).toU256 = (j - 15).toU256 := kind_byte (show j - 15 < 256 by omega)
    have slot {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      slot_enter (ctx := ctx) (m := M) (a := 128) (ret := r) (s := s') (Q := Q') (i := j - 15) (by omega)
    steps [d8, d8', slot]
    rw [Nat.toU256_add_toU256, toNat_word (by omega)]
    refine hQ hst _ (f1 + 32 + ((cs i).2.length + 31) / 32 * 32) (fun l => if l = j - 15 then f1 else P l) (by omega) (by omega)
      ((hs1.trans (g2.same.part (by omega) (by omega))).trans (by untouched)) ?_
    rw [valuesOf, ite_eq_left (by rw [hj, toNat_word (by omega)]; exact h15), hj, toNat_word (by omega)]
    exact t1.set (by omega) g2 h2 (.inl (Nat.le_refl _))
  steps [h.opened hi, kind, ↓at4, ↓at5, e]
  by_cases h15 : 15 ≤ j
  · rw [ite_eq_left ((lt_zero (by omega) (by omega)).2 h15)]
    by_cases h19 : j < 19
    · rw [ite_eq_right (by rw [lt_zero (by omega) (by omega)]; omega)]
      steps [Nat.toU256_add_toU256, h.string hi]
      refine cellWords_enter h15 (by omega) (h.held i hi) t.free (by omega) (no h15 h19) fun st M' p' g hp' _ => ?_
      steps [↓at4]
      exact copy h15 (t.grown g) g.le (by omega) (g.same.part (by omega) (by have := t.high; omega)) fun _ _ => st
    · rw [ite_eq_left ((lt_zero (by omega) (by omega)).2 (by omega))]
      exact copy h15 t (Nat.le_refl _) (by omega) Same.refl fun _ h => absurd h h19
  · rw [ite_eq_right (by rw [lt_zero (by omega) (by omega)]; exact h15)]
    refine (code 9).2 ?_
    steps [Nat.toU256_add_toU256]
    refine hQ (fun h => absurd h h15) _ f P (Nat.le_refl _) (by omega) Same.refl ?_
    rw [valuesOf, ite_eq_right (by rw [hj, toNat_word (by omega)]; exact h15)]
    exact t

/-- Where everything fits, the first turn is one like the others. -/
theorem first_enter {w : U256} {l : Nat} (h : Enter prog ctx 222 ⟨Nat.toU256 0 :: asked l n pos q ret (yes True) s, m⟩ Q) :
    Enter prog ctx 2 ⟨w :: Nat.toU256 128 :: asked l n pos q ret (yes True) s, m⟩ Q := by
  have e : t_0308_c2 = t_0308_c222 := rfl
  have at207 {q : St} : Ends prog ctx t_0308_c2 q Q ↔ Enter prog ctx 222 q Q := e ▸ (code 222).symm
  steps_mem [code 2, asked, ↓at207]
  rw [ite_eq_left (by decide +kernel)]
  exact h

/-- Where it does not, there is nothing to decide. -/
theorem unfit_enter {w : U256} {l : Nat} (hQ : Q (.returned ⟨Nat.toU256 128 :: yes False :: yes False :: s, m⟩)) :
    Enter prog ctx 2 ⟨w :: Nat.toU256 128 :: asked l n pos q ret (yes False) s, m⟩ Q := by
  have z : yes False = Nat.toU256 0 := yes_isnt id
  rw [z] at hQ ⊢
  steps_mem [code 2, asked]
  exact hQ

set_option maxRecDepth 8000 in
/-- **The loop**: each cell that a room owns is one, and the sixteen values are those of the cells. -/
theorem cells_enter {ew : U256} (h : Question ctx k xs signer pos cs n room) (hn : n ≤ 64)
    (hj : ∀ i < n, ∃ j < 31, (cs i).1.1 = j.toU256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (no : ∀ i < n, 15 ≤ (cs i).1.1.toNat → (cs i).1.1.toNat < 19 → ¬ Stored (cs i).1.1.toNat (cs i).2 → ∀ z, Q (.reverted z))
    (hQ : (∀ i < n, 15 ≤ (cs i).1.1.toNat → (cs i).1.1.toNat < 19 → Stored (cs i).1.1.toNat (cs i).2) → ∀ M f P, f ≤ 2 ^ 33 → TradeWords k xs M q f → Table M f 128 P (valuesOf cs n) →
      Enter prog ctx 222 ⟨n.toU256 :: asked xs.length n pos q ret ew s, M⟩ Q) :
    ∀ (r i f : Nat) (P : Nat → Nat) (M : Memory), r + i = n → f ≤ 2 ^ 14 + 2 ^ 26 * i → TradeWords k xs M q f → Table M f 128 P (valuesOf cs i) →
      (∀ l < i, 15 ≤ (cs l).1.1.toNat → (cs l).1.1.toNat < 19 → Stored (cs l).1.1.toNat (cs l).2) →
      Enter prog ctx 222 ⟨i.toU256 :: asked xs.length n pos q ret ew s, M⟩ Q := by
  intro r
  induction r with
  | zero =>
    intro i f P M hi hf W t hs
    obtain rfl : i = n := by omega
    exact hQ hs M f P (by omega) W t
  | succ r ih =>
    intro i f P M hi hf W t hs
    obtain ⟨j, hj1, hj3⟩ := hj i (by omega)
    have e : (cs i).1.1.toNat = j := by rw [hj3, toNat_word (by omega)]
    have no := no i (by omega)
    rw [e] at no
    refine cell_enter h (by omega) hj3 hj1 (hlen i (by omega)) (by omega) t no fun st M' f' P' hf0 hf' hs' t' => ?_
    refine ih (i + 1) f' P' M' (by omega) (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.le_trans hf' (Nat.add_le_add_right hf _)) (W.same hs' hf0) t' fun l hl => ?_
    by_cases el : l = i
    · subst el; rw [e]; exact st
    · exact hs l (by omega)

end Knomosis.StepLaws
