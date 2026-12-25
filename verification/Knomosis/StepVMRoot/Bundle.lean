-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.After
import LegalKernel.FaultProof.Terminate

/-!
Knomosis.StepVMRoot.Bundle: the cells opened in the call data, as the
specification's bundle (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding

variable {ctx : CallContext} {o : U256} {n : Nat} {tag : Nat → CellTag}

/-! ### Cells and their words -/

/-- A cell's kind and key, as the contract has them. -/
def rawOf (t : CellTag) : Raw := raw t.kindIndex t.keyParts.1 t.keyParts.2

/-- They name one cell. -/
theorem rawOf_inj {t u : CellTag} (ht : t.KeyBounded) (hu : u.KeyBounded) (h : rawOf t = rawOf u) : t = u := by
  simp only [rawOf, raw, Prod.mk.injEq] at h
  have kt := kindIndex_small t
  have ku := kindIndex_small u
  have w {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (e : a.toU256 = b.toU256) : a = b := by
    have := congrArg U256.toNat e
    rwa [toNat_word ha, toNat_word hb] at this
  obtain ⟨h1, h2, h3⟩ := h
  refine CellTag.flatKey_injective t u ?_
  simp only [CellTag.flatKey, Prod.mk.injEq]
  exact ⟨w (by omega) (by omega) h1, w ht.1 hu.1 h2, w ht.2 hu.2 h3⟩

/-- A word's bytes are the specification's. -/
theorem toBytes_word {k : Nat} (h : k < 2 ^ 256) : k.toU256.toBytes = (natToBytes32BE k).data.toList := by
  change _ = (natToBytesLE k 32).reverse
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < 32
  · rw [toBytes_getElem? _ hi, toNat_word h, List.getElem?_reverse (by rw [natToBytesLE_length]; exact hi),
      natToBytesLE_length]
    have := natToBytesLE_getD k 32 (32 - 1 - i) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [natToBytesLE_length]; omega)] at this
    rw [List.getElem?_eq_getElem (by rw [natToBytesLE_length]; omega)]
    rw [Option.getD_some] at this
    rw [this, show 8 * (32 - 1 - i) = 248 - 8 * i by omega]
  · rw [List.getElem?_eq_none (by rw [U256.length_toBytes]; omega),
      List.getElem?_eq_none (by rw [List.length_reverse, natToBytesLE_length]; omega)]

/-- **An opened cell with a cell's words is that cell.** -/
theorem named_of_is {i : Nat} {t : CellTag} (hb : t.KeyBounded)
    (h : Is ctx o (rawOf t).1 (rawOf t).2.1 (rawOf t).2.2 i) : Named ctx o i t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_⟩
  rw [h2, h3]
  simp only [rawOf, raw]
  rw [toBytes_word hb.1, toBytes_word hb.2]
  show _ = (cellKeyPreimageOf t.kindIndex t.keyParts.1 t.keyParts.2).data.toList
  rw [cellKeyPreimageOf, Nat.mod_eq_of_lt (kindIndex_small t)]
  simp [ByteArray.data_append]

/-! ### The frontier -/

/-- `keccak` gives 32 bytes. -/
theorem keccak_32 : Bridge.Hash32 keccak := fun _ => wordBytes_size _

section Order

variable {H : ByteArray → ByteArray}

/-- Every cell comes after the one before it. -/
def Rising (H : ByteArray → ByteArray) (l : List CellTag) : Prop :=
  l.Pairwise fun t u => pathLess (smtCellKey H t) (smtCellKey H u) = true

/-- The specification's test of the order. -/
theorem rising_of_sorted {l : List CellTag} (h : pathSorted H l = true) : Rising H l := by
  induction l with
  | nil => exact .nil
  | cons t l ih => exact .cons (fun u hu => pathSorted_head_lt t l u h hu) (ih (pathSorted_tail t l h))

/-- One order for the same cells. -/
theorem Rising.eq {l l' : List CellTag} (h : Rising H l) (h' : Rising H l') (hp : l.Perm l') : l = l' :=
  hp.eq_of_pairwise (fun a b _ _ h1 h2 => by
    have := pathLess_trans _ _ _ h1 h2
    rw [pathLess_irrefl] at this
    cases this) h h'

/-- Putting one more in its place. -/
theorem pathInsert_perm (t : CellTag) (l : List CellTag) : (pathInsert H t l).Perm (t :: l) := by
  induction l with
  | nil => exact .refl _
  | cons u l ih =>
    unfold pathInsert
    split
    · exact .refl _
    · exact (ih.cons u).trans (.swap ..)

/-- Sorting keeps the cells. -/
theorem pathSort_perm (l : List CellTag) : (pathSort H l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons t l ih => exact (pathInsert_perm t _).trans (ih.cons t)

/-- Different keys keep the order. -/
theorem Rising.insert (hH : Bridge.Hash32 H) {t : CellTag} {l : List CellTag} (h : Rising H l)
    (hne : ∀ u ∈ l, smtCellKey H t ≠ smtCellKey H u) : Rising H (pathInsert H t l) := by
  induction l with
  | nil => exact .cons (fun _ h => absurd h List.not_mem_nil) .nil
  | cons u l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold pathInsert
    split
    · next hlt =>
      refine .cons (fun v hv => ?_) h
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hlt
      · exact pathLess_trans _ _ _ hlt (h1 v hv)
    · next hlt =>
      refine .cons (fun v hv => ?_) (ih h2 fun v hv => hne v (List.mem_cons_of_mem _ hv))
      rcases List.mem_cons.1 ((pathInsert_perm t l).mem_iff.1 hv) with rfl | hv
      · exact pathLess_total _ _ (divBelow_ne_none_of_ne _ _ (smtCellKey_size hH v) (smtCellKey_size hH u)
          (hne u List.mem_cons_self)) (Bool.eq_false_iff.2 hlt)
      · exact h1 v hv

/-- Sorting puts different keys in order. -/
theorem rising_sort (hH : Bridge.Hash32 H) {l : List CellTag} (h : (l.map (smtCellKey H)).Nodup) :
    Rising H (pathSort H l) := by
  induction l with
  | nil => exact .nil
  | cons t l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := h
    exact (ih h2).insert hH fun u hu e => h1 (e ▸ List.mem_map_of_mem ((pathSort_perm l).mem_iff.1 hu))

end Order

/-- What the call data says opened cell `i` is. -/
def rawAt (ctx : CallContext) (o : U256) (i : Nat) : Raw := (kindAt ctx o i, keyAAt ctx o i, keyBAt ctx o i)

/-- The two ways to say it. -/
theorem is_iff {i : Nat} {c : Raw} : Is ctx o c.1 c.2.1 c.2.2 i ↔ rawAt ctx o i = c := by
  obtain ⟨k, x, y⟩ := c
  simp only [Is, rawAt, Prod.mk.injEq]

/-- **The opened cells are the frontier**, in some order, when the contract finds that they are the
action's. -/
theorem frontier_of_opens {derived : List CellTag} (h : Opens ctx o n (derived.map rawOf))
    (hb : ∀ t ∈ derived, t.KeyBounded) (hinj : KeyInjectiveOn keccak derived) :
    ∃ tag : Nat → CellTag, (∀ i < n, tag i ∈ derived ∧ rawAt ctx o i = rawOf (tag i)) ∧
      ((List.range n).map tag).Nodup ∧ pathSort keccak ((List.range n).map tag) = frontierOf keccak derived := by
  classical
  have hsub : (derived.map rawOf).toFinset ⊆ (Finset.range n).image (rawAt ctx o) := by
    intro c hc
    obtain ⟨i, hi, e⟩ := h.each c (List.mem_toFinset.1 hc)
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, is_iff.1 e⟩
  have hle : ((Finset.range n).image (rawAt ctx o)).card ≤ n := Finset.card_image_le.trans (by simp)
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h.count]; exact hle)
  have hinjr : Set.InjOn (rawAt ctx o) (Finset.range n) := Finset.card_image_iff.1 (by
    rw [← heq, h.count, Finset.card_range])
  have hex : ∀ i, ∃ t, i < n → t ∈ derived ∧ rawAt ctx o i = rawOf t := fun i => by
    by_cases hi : i < n
    · have : rawAt ctx o i ∈ (derived.map rawOf).toFinset := heq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
      obtain ⟨t, ht, e⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
      exact ⟨t, fun _ => ⟨ht, e.symm⟩⟩
    · exact ⟨.bridgeNextWdId, fun h => absurd h hi⟩
  choose tag htag using hex
  have hnd : ((List.range n).map tag).Nodup := by
    refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    have hi := List.mem_range.1 hi
    have hj := List.mem_range.1 hj
    refine hinjr (by simpa using hi) (by simpa using hj) ?_
    rw [(htag i hi).2, (htag j hj).2, e]
  have hmem : ∀ t, t ∈ (List.range n).map tag ↔ t ∈ derived := fun t => by
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      exact (htag i (List.mem_range.1 hi)).1
    · obtain ⟨i, hi, e⟩ := h.each _ (List.mem_map_of_mem ht)
      have e := (is_iff.1 e).symm.trans (htag i hi).2
      rw [rawOf_inj (hb _ ht) (hb _ (htag i hi).1) e]
      exact List.mem_map_of_mem (List.mem_range.2 hi)
  refine ⟨tag, htag, hnd, ?_⟩
  have hf := frontierOf_keys_nodup keccak_32 derived
  have hperm : ((List.range n).map tag).Perm (frontierOf keccak derived) :=
    (List.perm_ext_iff_of_nodup hnd hf.of_map).2 fun t =>
      (hmem t).trans ⟨mem_frontierOf_of_mem _ hinj t, mem_frontierOf _ t⟩
  exact (rising_sort keccak_32 ((hperm.map _).nodup_iff.2 hf)).eq (rising_of_sorted (pathSorted_frontierOf keccak_32 _))
    ((pathSort_perm _).trans hperm)

/-- **And the other way round**: the contract does not refuse the frontier's cells. -/
theorem opens_of_frontier {derived : List CellTag} (htag : ∀ i < n, rawAt ctx o i = rawOf (tag i))
    (hb : ∀ t ∈ derived, t.KeyBounded) (hinj : KeyInjectiveOn keccak derived)
    (h : pathSort keccak ((List.range n).map tag) = frontierOf keccak derived) : Opens ctx o n (derived.map rawOf) := by
  classical
  have hperm := (pathSort_perm ((List.range n).map tag)).symm.trans (.of_eq h)
  have hf := frontierOf_keys_nodup keccak_32 derived
  have hnd := hperm.nodup_iff.2 hf.of_map
  have hmem : ∀ t, t ∈ (List.range n).map tag ↔ t ∈ derived := fun t =>
    hperm.mem_iff.trans ⟨mem_frontierOf _ t, mem_frontierOf_of_mem _ hinj t⟩
  refine ⟨?_, fun c hc => ?_⟩
  · have e : (derived.map rawOf).toFinset = (((List.range n).map tag).map rawOf).toFinset := by
      ext c
      simp only [List.mem_toFinset, List.mem_map (f := rawOf), hmem]
    have hnd' : (((List.range n).map tag).map rawOf).Nodup := hnd.map_on fun t ht u hu e =>
      rawOf_inj (hb t ((hmem t).1 ht)) (hb u ((hmem u).1 hu)) e
    rw [e, List.toFinset_card_of_nodup hnd']
    simp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ((hmem t).2 ht)
    exact ⟨i, List.mem_range.1 hi, is_iff.2 (htag i (List.mem_range.1 hi))⟩

/-! ### The bundle -/

/-- Another order of a list's images is the images of another order. -/
theorem perm_map {α β : Type} {f : α → β} {l : List β} : ∀ {l' : List α}, l.Perm (l'.map f) →
    ∃ σ : List α, σ.Perm l' ∧ σ.map f = l := by
  intro l'
  generalize hk : l'.map f = k
  intro h
  induction h generalizing l' with
  | nil => exact ⟨[], by rw [List.map_eq_nil_iff.1 hk], rfl⟩
  | cons a _ ih =>
    obtain ⟨b, l', rfl, rfl, h⟩ := List.map_eq_cons_iff.1 hk
    obtain ⟨σ, h1, h2⟩ := ih h
    exact ⟨b :: σ, h1.cons b, by rw [List.map_cons, h2]⟩
  | swap a b l =>
    obtain ⟨c, l1, rfl, rfl, h1⟩ := List.map_eq_cons_iff.1 hk
    obtain ⟨d, l2, rfl, rfl, h2⟩ := List.map_eq_cons_iff.1 h1
    exact ⟨d :: c :: l2, .swap .., by rw [List.map_cons, List.map_cons, h2]⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨σ, h1, h2⟩ := ih2 hk
    obtain ⟨τ, h3, h4⟩ := ih1 h2
    exact ⟨τ, h3.trans h1, h4⟩

/-- **The bundle in the call data**: the opened cells, `tag i` being cell `i`, and the proof. -/
noncomputable def bundleOf (ctx : CallContext) (o pf : U256) (n : Nat) (tag : Nat → CellTag) : MultiBundle :=
  { cells := (List.range n).map fun i => (tag i, ⟨(valueAt ctx o i).toArray⟩), proof := proofAt ctx pf }

/-- The value it opens a cell with. -/
theorem bundle_value {pf : U256} (hnd : ((List.range n).map tag).Nodup) {i : Nat} (hi : i < n) :
    bundleValueAt (bundleOf ctx o pf n tag) (tag i) = some ⟨(valueAt ctx o i).toArray⟩ := by
  unfold bundleValueAt bundleOf
  rw [List.find?_map]
  have : (List.range n).find? ((fun c : CellTag × ByteArray => c.1 == tag i) ∘ fun i => (tag i, ⟨(valueAt ctx o i).toArray⟩)) =
      some i := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp, List.mem_range.2 hi, fun j hj => ?_⟩
    simp only [Function.comp, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne]
    intro e
    exact absurd (List.inj_on_of_nodup_map hnd (List.mem_range.2 (by omega)) (List.mem_range.2 hi) e) (by omega)
  rw [this]
  rfl

/-- A cell it does not open has none. -/
theorem bundle_none {pf : U256} {t : CellTag} (h : t ∉ (List.range n).map tag) :
    bundleValueAt (bundleOf ctx o pf n tag) t = none := by
  unfold bundleValueAt bundleOf
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro c hc e
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
  exact h (List.mem_map.2 ⟨i, hi, by simpa using e⟩)

/-- **The order of the opened cells does not matter to the walk.** -/
theorem root_perm {pf c : U256} {os os' : List Opened} (hcd : ctx.calldata.length < 2 ^ 63)
    (hpf : Nat.toU256 4 + wordOf ctx 132 = pf) (hm : InData ctx pf pf 0) (hs : InData ctx pf (sibsHead pf) 5)
    (hok : ∀ t ∈ os, t.Ok) (hp : os.Perm os') (h : (proofAt ctx pf).root keccak true (os.map (·.1)) = some (wordBytes c)) :
    (proofAt ctx pf).root keccak true (os'.map (·.1)) = some (wordBytes c) ∧
      (proofAt ctx pf).root keccak false (os'.map (·.2.1)) = (proofAt ctx pf).root keccak false (os.map (·.2.1)) := by
  obtain ⟨r, h1, h2, h3⟩ := (proof_root hcd hpf hm hs hok (.refl _)).2 _ h
  have a := (proof_root hcd hpf hm hs hok (.refl _)).1 r h1 h2
  have b := (proof_root (cs := (os ++ witsAt ctx pf).map (·.2.2)) hcd hpf hm hs (fun t ht => hok t (hp.mem_iff.2 ht))
    ((hp.append_right _).map _)).1 r h1 h2
  exact ⟨b.1.trans (h3 ▸ rfl), b.2.trans a.2.symm⟩

/-- A strict walk that succeeds is a walk that succeeds. -/
theorem walk_strict {H : ByteArray → ByteArray} : ∀ (d : Nat) (os : List OpenedCell) (sibs : List ByteArray) (r : ByteArray × List ByteArray),
    multiWalk H true d os sibs = some r → multiWalk H false d os sibs = some r
  | d, [], _, _, h => by simp [multiWalk] at h
  | 0, [o], sibs, r, h => by simpa [multiWalk] using h
  | 0, _ :: _ :: _, _, _, h => by simp [multiWalk] at h
  | d + 1, o :: os, sibs, r, h => by
    simp only [multiWalk] at h ⊢
    split at h
    · next hl =>
      rw [ite_eq_left hl]
      split at h
      · next r' s rest hw =>
        rw [walk_strict d _ _ _ hw]
        split at h
        · cases h
        · exact h
      · cases h
    · next hl =>
      rw [ite_eq_right hl]
      split at h
      · next hh =>
        rw [ite_eq_left hh]
        split at h
        · next r' s rest hw =>
          rw [walk_strict d _ _ _ hw]
          split at h
          · cases h
          · exact h
        · cases h
      · next hh =>
        rw [ite_eq_right hh]
        split at h
        · next l rest hw =>
          rw [walk_strict d _ _ _ hw]
          split at h
          · next r' rest' hw' =>
            simp only [walk_strict d _ _ _ hw']
            exact h
          · cases h
        · cases h

/-- So a proof of some values carries the same values to the same root. -/
theorem root_strict {H : ByteArray → ByteArray} {p : SmtMultiProof} {os : List OpenedCell} {r : ByteArray}
    (h : p.root H true os = some r) : p.root H false os = some r := by
  unfold SmtMultiProof.root at h ⊢
  dsimp only at h ⊢
  split at h
  · next hw =>
    rw [ite_eq_left hw]
    split at h
    · next r' he => rw [walk_strict _ _ _ _ he]; exact h
    · cases h
  · cases h

/-! ### The verdict -/

/-- The cells that the bundle in the call data has to open. -/
noncomputable abbrev frontierCells (ctx : CallContext) (o pf : U256) (n : Nat) (tag : Nat → CellTag) (st : Authority.LedgerAction) :
    List CellTag := verifierCells st (bundleNextWdId (bundleOf ctx o pf n tag))

/-- `mapM` of a list whose items all have an image. -/
theorem mapM_some {α β : Type} {f : α → Option β} {g : α → β} {l : List α} (h : ∀ a ∈ l, f a = some (g a)) :
    l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    rfl

/-- **The specification's test of the bundle** is the walk's, once the cells are the frontier. -/
theorem shape_ok {st : Authority.LedgerAction} {pf c : U256} {new : Nat → List UInt8} (hcd : ctx.calldata.length < 2 ^ 63)
    (hpf : Nat.toU256 4 + wordOf ctx 132 = pf) (hm : InData ctx pf pf 0) (hs : InData ctx pf (sibsHead pf) 5)
    (hnd : ((List.range n).map tag).Nodup)
    (hf : pathSort keccak ((List.range n).map tag) = frontierOf keccak (frontierCells ctx o pf n tag st))
    (hok : ∀ i < n, (openedOf ctx o tag new i).Ok) :
    bundleShapeOk keccak (wordBytes c) st (bundleOf ctx o pf n tag) = true ↔
      (proofAt ctx pf).root keccak true (((List.range n).map (openedOf ctx o tag new)).map (·.1)) = some (wordBytes c) := by
  obtain ⟨σ, h1, h2⟩ := perm_map ((pathSort_perm ((List.range n).map tag)).symm.trans (.of_eq hf)).symm
  have hsome : (frontierOf keccak (frontierCells ctx o pf n tag st)).mapM
      (fun t => (bundleValueAt (bundleOf ctx o pf n tag) t).map (openedAt keccak t)) =
      some ((σ.map (openedOf ctx o tag new)).map (·.1)) := by
    rw [← h2, List.mapM_map]
    refine (mapM_some fun i hi => ?_).trans (by rw [List.map_map])
    have hi := List.mem_range.1 (h1.mem_iff.1 hi)
    simp only [Function.comp, bundle_value hnd hi]
    rfl
  have hokr : ∀ {τ : List Nat}, τ.Perm (List.range n) → ∀ t ∈ τ.map (openedOf ctx o tag new), t.Ok := fun hτ t ht => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    exact hok i (List.mem_range.1 (hτ.mem_iff.1 hi))
  unfold bundleShapeOk
  dsimp only
  rw [hsome, frontierShapeOk_eq]
  have hc : (bundleOf ctx o pf n tag).cells.map Prod.fst = (List.range n).map tag := by
    simp [bundleOf]
  rw [hc, hf]
  simp only [BEq.rfl, Bool.true_and, beq_iff_eq]
  exact ⟨fun h => (root_perm hcd hpf hm hs (hokr h1) (h1.map _) h).1,
    fun h => (root_perm hcd hpf hm hs (hokr (.refl _)) (h1.symm.map _) h).1⟩

/-- **The specification's root after the step**, where it accepts the bundle: the contract's, if it has the same
new values. -/
theorem verifier_post {st : Authority.LedgerAction} {pf c : U256} {new : Nat → List UInt8} {position : Nat}
    (hcd : ctx.calldata.length < 2 ^ 63) (hadj : FaultProofAdjudicable st.action = true)
    (hpf : Nat.toU256 4 + wordOf ctx 132 = pf) (hm : InData ctx pf pf 0) (hs : InData ctx pf (sibsHead pf) 5)
    (hnd : ((List.range n).map tag).Nodup)
    (hf : pathSort keccak ((List.range n).map tag) = frontierOf keccak (frontierCells ctx o pf n tag st))
    (hok : ∀ i < n, (openedOf ctx o tag new i).Ok)
    (hroot : (proofAt ctx pf).root keccak true (((List.range n).map (openedOf ctx o tag new)).map (·.1)) = some (wordBytes c))
    (hgate : bundleWidthGate st (bundleOf ctx o pf n tag) = false → ∀ i < n, new i = valueAt ctx o i)
    (hnew : bundleWidthGate st (bundleOf ctx o pf n tag) = true → ∃ plan,
      plannedBalances (bundleBalanceReader (bundleOf ctx o pf n tag)) st.action st.signer = some plan ∧
      ∀ i < n, postCellValue (bundleValueAt (bundleOf ctx o pf n tag)) st position (bundleNextWdId (bundleOf ctx o pf n tag)) plan (tag i) =
        some ⟨(new i).toArray⟩) :
    verifierPostRootMultiWith keccak (wordBytes c) st position (bundleOf ctx o pf n tag) =
      (proofAt ctx pf).root keccak false (((List.range n).map (openedOf ctx o tag new)).map (·.2.1)) := by
  unfold verifierPostRootMultiWith
  rw [hadj, (shape_ok (st := st) (new := new) hcd hpf hm hs hnd hf hok).2 hroot]
  simp only [Bool.and_self, ite_true]
  cases hg : bundleWidthGate st (bundleOf ctx o pf n tag) with
  | false =>
    have e : ((List.range n).map (openedOf ctx o tag new)).map (·.2.1) = ((List.range n).map (openedOf ctx o tag new)).map (·.1) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      show openedAt _ _ _ = openedAt _ _ _
      rw [hgate hg i (List.mem_range.1 hi)]
    rw [e, root_strict hroot]
    rfl
  | true =>
    obtain ⟨plan, h1, h2⟩ := hnew hg
    obtain ⟨σ, h3, h4⟩ := perm_map ((pathSort_perm ((List.range n).map tag)).symm.trans (.of_eq hf)).symm
    have hsome : (multiFrontierOf keccak st (bundleNextWdId (bundleOf ctx o pf n tag))).mapM (fun t =>
        (postCellValue (bundleValueAt (bundleOf ctx o pf n tag)) st position (bundleNextWdId (bundleOf ctx o pf n tag)) plan t).map
          (openedAt keccak t)) = some ((σ.map (openedOf ctx o tag new)).map (·.2.1)) := by
      rw [multiFrontierOf, ← h4, List.mapM_map]
      refine (mapM_some fun i hi => ?_).trans (by rw [List.map_map])
      simp only [Function.comp, h2 i (List.mem_range.1 (h3.mem_iff.1 hi))]
      rfl
    have hokr : ∀ t ∈ (List.range n).map (openedOf ctx o tag new), t.Ok := fun t ht => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      exact hok i (List.mem_range.1 hi)
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, h1, hsome, Option.bind_eq_bind, Option.bind_some]
    exact (root_perm hcd hpf hm hs hokr (h3.symm.map _) hroot).2

end Knomosis.StepVMRoot
