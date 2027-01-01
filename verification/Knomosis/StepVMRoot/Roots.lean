-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Alloc
import Knomosis.StepVMRoot.Finish
import Knomosis.StepVMRoot.Root
import Knomosis.StepVMRoot.Sorted

/-!
Knomosis.StepVMRoot.Roots: `SmtMultiVerifier.roots` is `SmtMultiProof.root`,
from the deployed bytes (MV.1b).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof

variable {ctx : Env} {Q : Res → Prop} {pf c : U256} {s : List U256}

/-- Sums of words that are equal. -/
local macro "word_ring" : tactic => `(tactic| (
  refine U256.toNat_inj _ _ ?_
  simp (disch := omega) only [U256.toNat_add, toNat_word, Nat.lowBits_eq]
  omega))

/-- The walk's start, where the setup runs into it. -/
theorem at_cells {q : St} : Ends prog ctx t_05d5_c159 q Q ↔ Enter prog ctx cellLoop q Q :=
  (Enter.of (show prog[cellLoop]? = some t_05d5_c159 from rfl)).symm

/-- The proof's place, with the sum the other way round. -/
theorem offset_comm (hpf : Nat.toU256 4 + wordOf ctx 132 = pf) :
    Bytes.toU256 (ctx.calldata.sliceD 132 32 0) + Nat.toU256 4 = pf := by
  rw [← hpf]; exact U256.toNat_inj _ _ (by rw [U256.toNat_add, U256.toNat_add, Nat.add_comm])

/-- **From the sorted cells to the roots.** -/
theorem ready_enter {base n F top : Nat} {os : List Placed} {m₀ m : Memory} {T : List Placed}
    {lv : Nat} {ap wc wp x y z : U256} (hcd : ctx.calldata.length < 2 ^ 63)
    (hpf : Nat.toU256 4 + wordOf ctx 132 = pf) (hc : wordOf ctx 4 = c) (hb : base + 32 + 32 * n ≤ F) (hb0 : 96 ≤ base)
    (htop : top < 2 ^ 62) (hn : n ≤ 32) (hn0 : 0 < n) (hT : T.length = n) (hord : Ordered T)
    (hS : Sorting lv base n F os m₀ m top T)
    (hmask : ¬ InData ctx pf pf 0 → ∀ out, Q (.reverted out))
    (hsibs : ¬ InData ctx pf (sibsHead pf) 5 → ∀ out, Q (.reverted out))
    (hnone : ∀ hm : InData ctx pf pf 0,
      (¬ ∃ r, walkCells (gapOf (maskWord ctx pf) (sibling ctx pf)) 256 (T.map Prod.snd) 0 = some r ∧
        UsedUp ctx (readsAt hpf hm hcd) r.1 ∧ r.2.1 = c) → ∀ out, Q (.reverted out))
    (hsome : ∀ (hm : InData ctx pf pf 0) r, InData ctx pf (sibsHead pf) 5 →
      walkCells (gapOf (maskWord ctx pf) (sibling ctx pf)) 256 (T.map Prod.snd) 0 = some r →
      UsedUp ctx (readsAt hpf hm hcd) r.1 → r.2.1 = c → Q (.finished (r.2.2.toBytes ++ ap.toBytes))) :
    Ready ctx ⟨wc :: x :: wp :: y :: lv.toU256 :: ap :: base.toU256 :: z :: s, m⟩ Q := by
  have hge := hS.ge
  unfold Ready
  steps [toNat_word (show base < 2 ^ 256 by omega), hS.count]
  refine array_enter (p := top) (by rw [wordAt_extend]; exact hS.free) (by omega) (by omega)
    (by omega) fun m1 a1 a2 a3 => ?_
  steps []
  refine zero_enter (p := top + 32 + 128 * n) a1 (by omega) (by omega) fun m2 b1 b2 b3 => ?_
  steps [offset_comm hpf, bytes_enter]
  by_cases hm : InData ctx pf pf 0
  case neg => rw [ite_eq_right hm]; exact hmask hm _
  rw [ite_eq_left hm]
  steps [reverse_enter, ↓at_cells]
  let L : Layout := {
    cur := top + 32 + 128 * n
    pend := top
    n := n
    free := top + 32 + 128 * n + 96
    cur_ge := by omega
    pend_ge := by omega
    cur_le := by omega
    pend_le := by omega
    apart := by omega
    small := by omega }
  have l1 : L.cur = top + 32 + 128 * n := rfl
  have l2 : L.pend = top := rfl
  have l3 : L.n = n := rfl
  have l4 : L.free = top + 32 + 128 * n + 96 := rfl
  rw [Nat.toU256_add_toU256, toNat_word (show top + 32 + 128 * n + 64 < 2 ^ 256 by omega)]
  generalize hm3 : m2.write (top + 32 + 128 * n + 64) _ = m3
  -- what was there before the walk's own memory
  have hold : Same m m3 96 (top - 96) := by
    rw [← hm3]
    exact Same.extend.trans <| a3.trans <| (b3.part (by omega) (by omega)).trans
      (Same.word (by omega))
  have hpend : m3.wordAt top = n.toU256 := by
    rw [← hm3]; read_word
    exact (b3.wordAt (by omega) (by omega)).trans a2
  have hst : State L (maskWord ctx pf) m3 m3 0 (top + 32 + 128 * n + 96) [] := by
    refine ⟨?_, Nat.le_refl _, ?_, ?_, ?_, trivial, fun _ _ => rfl⟩
    · rw [← hm3]; read_word; exact b1
    · rw [← hm3]; show Memory.wordAt _ (top + 32 + 128 * n) = _; read_word; exact b2.1
    · rw [← hm3]; show Memory.wordAt _ (top + 32 + 128 * n + 32) = _; read_word; exact b2.2.1
    · rw [← hm3]; show Memory.wordAt _ (top + 32 + 128 * n + 64) = _
      rw [Memory.wordAt_write_self, maskWord, Nat.zero_div, Nat.mul_zero, show Nat.toU256 0 + dataOf ctx pf pf = dataOf ctx pf pf from by
        refine U256.toNat_inj _ _ ?_
        have := U256.toNat_lt (dataOf ctx pf pf)
        rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega]
  have hlen : (T.map Prod.snd).length = n := by rw [List.length_map, hT]
  have hcells : LeavesAt L m3 base (T.map Prod.snd) := by
    refine ⟨hlen, by omega, fun a h1 h2 => ?_, ?_, fun j hj => ?_⟩
    · exact ⟨by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩
    · exact (hold.wordAt (by omega) (by omega)).trans hS.count
    · rw [List.length_map] at hj
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hS.held _ (List.getElem_mem hj)
      refine ⟨T[j].1, h2, fun a h6 h7 => ⟨by omega, by omega, Or.inl (by omega),
        Or.inl (by omega)⟩, ?_, ?_⟩
      · have := hS.sorted j hj
        rw [Nat.zero_add] at this
        exact (hold.wordAt (by omega) (by omega)).trans this
      · rw [List.getElem_map]
        exact h4.same (hold.part (by omega) (by omega))
  have hne : ∀ j (h : j + 1 < (T.map Prod.snd).length), (T.map Prod.snd)[j].path ≠ (T.map Prod.snd)[j + 1].path := by
    intro j hj h
    rw [List.length_map] at hj
    have := List.pairwise_iff_getElem.1 hord j (j + 1) (by omega) hj (by omega)
    simp only [List.getElem_map] at h
    rw [h] at this
    exact Nat.lt_irrefl _ this
  have hbucket : Bucket 256 (T.map Prod.snd) := by
    refine List.pairwise_map.2 (hord.imp fun {a b} h => ⟨h, fun i hi => ?_⟩)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (U256.toNat_lt _) (Nat.pow_le_pow_right (by omega) hi)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (U256.toNat_lt _) (Nat.pow_le_pow_right (by omega) hi))]
  have hrun := run_eq_walk (gap := gapOf (maskWord ctx pf) (sibling ctx pf))
    (cs := T.map Prod.snd) (fun h => by rw [h] at hlen; simp at hlen; omega) hbucket
  refine cell_loop (L := L) (readsAt hpf hm hcd) hsibs hcells hpend (by omega) hne n 0 _ 0 [] m3
    (by omega) hst (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ?_ ?_
  · intro h
    rw [List.drop_zero, hrun, Option.map_eq_none_iff] at h
    exact hnone hm (by rw [h]; rintro ⟨r, h, -⟩; cases h)
  · intro g' P' h m4 top' hS4 ht4 hg4
    rw [List.drop_zero, hrun, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, he⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine finish_enter (L := L) (readsAt hpf hm hcd) hsibs hpend hc hn0 ht4 ?_ hS4 ?_ ?_
    · omega
    · exact fun h => hnone hm fun ⟨r', h1, h2⟩ => h (by rw [hr] at h1; cases h1; exact h2)
    · exact fun h1 h2 h3 => hsome hm r h1 hr h2 h3

/-- **What the deployed `roots` accepts**: a proof whose arrays are in the call data, at least one
opened cell and at most 32 cells in all, and the claimed root before. -/
def Accepts (ctx : CallContext) (pf c : U256) (os : List Opened) : Prop :=
  InData ctx pf pf 0 ∧ InData ctx pf (sibsHead pf) 5 ∧ InData ctx pf (witsHead pf) 6 ∧ os ≠ [] ∧
    os.length + (lenOf ctx pf (witsHead pf)).toNat ≤ 32 ∧
    (proofAt ctx pf).root keccak true (os.map (·.1)) = some (wordBytes c)

/-- The witnesses, as opened cells. -/
noncomputable def witsAt (ctx : CallContext) (pf : U256) : List Opened :=
  (List.range (lenOf ctx pf (witsHead pf)).toNat).map fun j =>
    let c := (witnessAt ctx (dataOf ctx pf (witsHead pf)).toNat 0 j).2
    let o := (wordBytes (wordOf ctx ((dataOf ctx pf (witsHead pf)).toNat + 64 * j)),
      some (wordBytes (wordOf ctx ((dataOf ctx pf (witsHead pf)).toNat + 64 * j + 32))))
    (o, o, c)

/-- **The code's walk is the proof's**, for its cells in any order. -/
theorem proof_root {os : List Opened} {cs : List Cell} (hcd : ctx.calldata.length < 2 ^ 63)
    (hpf : Nat.toU256 4 + wordOf ctx 132 = pf) (hm : InData ctx pf pf 0) (hs : InData ctx pf (sibsHead pf) 5) (hok : ∀ t ∈ os, t.Ok)
    (hcs : cs.Perm ((os ++ witsAt ctx pf).map (·.2.2))) :
    (∀ r, walkCells (gapOf (maskWord ctx pf) (sibling ctx pf)) 256 cs 0 = some r →
      UsedUp ctx (readsAt hpf hm hcd) r.1 →
      (proofAt ctx pf).root keccak true (os.map (·.1)) = some (wordBytes r.2.1) ∧
      (proofAt ctx pf).root keccak false (os.map (·.2.1)) = some (wordBytes r.2.2)) ∧
    (∀ x, (proofAt ctx pf).root keccak true (os.map (·.1)) = some x →
      ∃ r, walkCells (gapOf (maskWord ctx pf) (sibling ctx pf)) 256 cs 0 = some r ∧
        UsedUp ctx (readsAt hpf hm hcd) r.1 ∧ x = wordBytes r.2.1) := by
  refine root_eq (cd := ctx.calldata) (os := os) (wts := witsAt ctx pf) (fun j hj => ?_) (fun i hi => ?_)
    (fun w hw => ?_) (fun t ht => ?_) ?_ ?_ hcs
  · have hj : 32 * j < (lenOf ctx pf pf).toNat := hj
    rw [maskWord, hm.item (by omega) hcd (by omega)]
    rfl
  · have hi : i < (lenOf ctx pf (sibsHead pf)).toNat := hi
    rw [sibling, hs.item (by omega) hcd (by omega)]
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨bytesAt_size .., bytesAt_size ..⟩
  · rcases List.mem_append.1 ht with ht | ht
    · exact hok t ht
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
      exact ⟨agree_witness _ _, agree_witness _ _⟩
  all_goals
    simp only [SmtMultiProof.witnessCells, wireAt, witsAt, List.map_map, Function.comp_def,
      wordOf, wordBytes_slice]

/-- The part of the program that begins `roots`, once the cells are hashed. -/
def Roots (ctx : Env) (q : St) (Q : Res → Prop) : Prop := Ends prog ctx t_0533_c164 q Q

/-- The sort's start, where the setup runs into it. -/
theorem at_sort {q : St} : Ends prog ctx t_0594_c164 q Q ↔ Enter prog ctx sortLoop q Q :=
  (Enter.of (show prog[sortLoop]? = some t_0594_c164 from rfl)).symm

/-- **The deployed `roots` is `SmtMultiProof.root`.** -/
theorem roots_enter {F lv : Nat} {m : Memory} {pos : List (Nat × Opened)}
    {ap x0 x1 x2 x3 x4 x5 x6 : U256} (hcd : ctx.calldata.length < 2 ^ 63)
    (hpf : Nat.toU256 4 + wordOf ctx 132 = pf) (hc : wordOf ctx 4 = c)
    (h0 : 96 ≤ lv) (hlv : lv + 32 + 32 * pos.length ≤ F) (hF : F < 2 ^ 61)
    (h64 : m.wordAt 64 = F.toU256) (hcount : m.wordAt lv = pos.length.toU256)
    (hat : ∀ j (h : j < pos.length), m.wordAt (lv + 32 + 32 * j) = pos[j].1.toU256)
    (hheld : ∀ t ∈ pos, 96 ≤ t.1 ∧ t.1 + 96 ≤ F ∧
      Holds m t.1 t.2.2.2.path t.2.2.2.pre t.2.2.2.post)
    (hok : ∀ t ∈ pos, t.2.Ok)
    (hbad : ¬ Accepts ctx pf c (pos.map Prod.snd) → ∀ out, Q (.reverted out))
    (hgood : Accepts ctx pf c (pos.map Prod.snd) → ∀ r : U256,
      (proofAt ctx pf).root keccak false ((pos.map Prod.snd).map (·.2.1)) = some (wordBytes r) →
      Q (.finished (r.toBytes ++ ap.toBytes))) :
    Roots ctx ⟨x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: ap :: lv.toU256 :: s, m⟩ Q := by
  obtain ⟨l, hw0⟩ : ∃ l, wordOf ctx 132 = l := ⟨_, rfl⟩
  have hl := hpf
  rw [hw0] at hl
  have e1 : l + Nat.toU256 68 = witsHead pf := by
    rw [witsHead, ← hl]; word_ring
  have e2 (x : U256) : l + x + Nat.toU256 4 = pf + x := by rw [← hl]; word_ring
  have e3 (x : U256) : l + x + Nat.toU256 36 = Nat.toU256 32 + (pf + x) := by rw [← hl]; word_ring
  have e4 : Bytes.toU256 (ctx.calldata.sliceD
      (pf + Bytes.toU256 (ctx.calldata.sliceD (witsHead pf).toNat 32 0)).toNat 32 0) =
      lenOf ctx pf (witsHead pf) := rfl
  have e5 (x : U256) : ~~~ Nat.toU256 34 + (x - l) = x - pf + ~~~ Nat.toU256 30 := by
    rw [← hl, show ~~~ Nat.toU256 34 = Nat.toU256 (2 ^ 256 - 35) by decide +kernel,
      show ~~~ Nat.toU256 30 = Nat.toU256 (2 ^ 256 - 31) by decide +kernel]
    have := U256.toNat_lt l; have := U256.toNat_lt x
    refine U256.toNat_inj _ _ ?_
    simp (disch := omega) only [U256.toNat_add, U256.toNat_sub, toNat_word, Nat.lowBits_eq]
    omega
  unfold Roots
  steps [↓at_sort, hw0, e1, e2, e3, e4, e5]
  refine inData_checks.2 ?_
  by_cases hw : InData ctx pf (witsHead pf) 6
  case neg => rw [ite_eq_right hw]; exact hbad (fun h => hw h.2.2.1) _
  rw [ite_eq_left hw, toNat_word (show lv < 2 ^ 256 by omega), hcount]
  obtain ⟨k, hk⟩ : ∃ k, (lenOf ctx pf (witsHead pf)).toNat = k := ⟨_, rfl⟩
  have hk64 : k < 2 ^ 64 := hk ▸ hw.2.1
  have hkw : lenOf ctx pf (witsHead pf) = k.toU256 := hk ▸ eq_word rfl
  rw [hkw, Nat.toU256_add_toU256]
  by_cases hp0 : pos.length = 0
  · rw [ite_eq_right (by rw [hp0]; decide +kernel)]
    exact hbad (fun h => h.2.2.2.1 (by rw [List.length_eq_zero_iff.1 hp0]; rfl)) _
  rw [ite_eq_left (by
    rw [U256.eqCheck_eq_zero_iff]; intro h
    have := congrArg U256.toNat h
    rw [toNat_word (by omega)] at this
    exact hp0 this)]
  have hgt : (Nat.toU256 (pos.length + k)).gtCheck (Nat.toU256 32) = 0 ↔ pos.length + k ≤ 32 := by
    rw [U256.gtCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, toNat_word (by omega),
      toNat_word (by omega)]
    omega
  by_cases hn : pos.length + k ≤ 32
  case neg =>
    rw [ite_eq_right (fun h => hn (hgt.1 h))]
    exact hbad (fun h => hn (by have := h.2.2.2.2.1; rw [List.length_map, hk] at this; exact this)) _
  rw [ite_eq_left (hgt.2 hn)]
  refine array_enter (p := F) (by rw [wordAt_extend]; exact h64) (by omega) (by omega)
    (by omega) fun m1 a1 a2 a3 => ?_
  steps [↓at_sort]
  -- the opened cells and the witnesses, as the sort has them
  generalize hos : pos.map (fun t => ((t.1, t.2.2.2) : Placed)) = ps
  have hpl : ps.length = pos.length := by rw [← hos, List.length_map]
  have hnk : pos.length + k - ps.length = k := by omega
  have hwp : ps.length < pos.length + k →
      l + wordOf ctx (witsHead pf).toNat + Nat.toU256 36 =
        (dataOf ctx pf (witsHead pf)).toNat.toU256 ∧ (dataOf ctx pf (witsHead pf)).toNat < 2 ^ 64 := by
    intro h
    have := (hw.inside (by omega) hcd (fun e => by
      rw [e] at hk; have : (0 : U256).toNat = 0 := rfl; omega)).2
    exact ⟨(e3 _).trans (eq_word rfl), by omega⟩
  have hcells (T : List Placed) (hT : T.Perm (toSort ctx ps (dataOf ctx pf (witsHead pf)).toNat
      (F + 32 + 128 * (pos.length + k)) (pos.length + k - ps.length))) :
      (T.map Prod.snd).Perm ((pos.map Prod.snd ++ witsAt ctx pf).map (·.2.2)) := by
    refine (hT.map _).trans (.of_eq ?_)
    rw [toSort, hnk, witsAt, hk, ← hos]
    simp only [List.map_append, List.map_map]
    rfl
  have hsort := sort_loop (ctx := ctx) (Q := Q) (n := pos.length + k) (lv := lv) (base := F)
    (F := F + 32 + 128 * (pos.length + k)) (wat := (dataOf ctx pf (witsHead pf)).toNat) (os := ps)
    (m₀ := m1) (ap := ap) (wp := l + wordOf ctx (witsHead pf).toNat)
    (s := x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: ap :: lv.toU256 :: s) (by omega) (by omega) (by omega)
    (by omega) (by omega) h0 (by omega) (by
      rw [a3.wordAt h0 (by omega), wordAt_extend, hcount, hpl]) (by
      intro j hj
      rw [hpl] at hj
      rw [Nat.zero_add, a3.wordAt (by omega) (by omega), wordAt_extend, hat j hj]
      simp only [← hos, List.getElem_map]) (by
      intro t ht
      rw [← hos] at ht
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
      obtain ⟨c1, c2, c3⟩ := hheld t' ht'
      exact ⟨⟨⟨c1, by show t'.1 + 96 < _; omega, Or.inl c2⟩,
        c3.same (Same.extend.trans (a3.part c1 (by show t'.1 + _ ≤ _; omega)))⟩,
        by show t'.1 + 96 ≤ _; omega⟩) hwp
    (pos.length + k) 0 [] m1 (by omega) rfl ⟨a1.trans (congrArg _ (by omega)), by omega, a2, fun j hj => absurd hj (by simp),
      fun a ha => absurd ha (by simp), fun _ _ _ _ => rfl⟩
  rw [hnk, List.drop_zero] at hsort
  have hspec := sortCells_spec (toSort ctx ps (dataOf ctx pf (witsHead pf)).toNat
      (F + 32 + 128 * (pos.length + k)) k) [] List.Pairwise.nil
  rw [List.nil_append] at hspec
  rw [hnk] at hcells
  have hok' : ∀ t ∈ pos.map Prod.snd, t.Ok := fun t ht => by
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact hok t' ht'
  refine hsort ?_ ?_
  · -- two cells with one path
    intro h
    rw [h] at hspec
    refine hbad fun ha => ?_
    obtain ⟨r, hr, -⟩ := (proof_root hcd hpf ha.1 ha.2.1 hok' (hcells _ (.refl _))).2 _ ha.2.2.2.2.2
    rw [walkCells_dup 256 _ _ (by rw [List.map_map]; exact hspec)] at hr
    cases hr
  · intro T hT m2 top ht2 hS2
    rw [hT] at hspec
    have hct := hcells T hspec.2
    refine ready_enter hcd hpf hc (by omega) (by omega) (by omega) hn (by omega) ?_ hspec.1 hS2
      (fun h => hbad fun ha => h ha.1) (fun h => hbad fun ha => h ha.2.1) ?_ ?_
    · rw [hspec.2.length_eq, toSort, List.length_append, List.length_map, List.length_range, hpl]
    · intro hm h
      refine hbad fun ha => h ?_
      obtain ⟨r, h1, h2, h3⟩ := (proof_root hcd hpf hm ha.2.1 hok' hct).2 _ ha.2.2.2.2.2
      exact ⟨r, h1, h2, (wordBytes_inj.1 h3).symm⟩
    · intro hm r hs h1 h2 h3
      obtain ⟨h4, h5⟩ := (proof_root hcd hpf hm hs hok' hct).1 r h1 h2
      refine hgood ⟨hm, hs, hw, ?_, ?_, by rw [h4, h3]⟩ _ h5
      · exact fun h => hp0 (by rw [← List.length_map (f := Prod.snd), h]; rfl)
      · rw [List.length_map, hk]; exact hn

end Knomosis.StepVMRoot
