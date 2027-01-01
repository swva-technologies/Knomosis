-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Post
import Knomosis.StepVMRoot.After

/-!
Knomosis.StepVMRoot.Rest: the step contract from its plan to its answer: the
leaves of the opened cells, with the specification's new values, and the walk
to both roots (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

variable {ctx : Env} {Q : Res → Prop} {m M : Memory} {s : List U256} {n : Nat} {read : CellValueReader}
  {tag : Nat → CellTag} {st : LedgerAction}

/-- What opened cell `i` holds after the step: the derived value where the step writes the cell and every
new value fits, and otherwise what it held. -/
noncomputable def newOf (ctx : CallContext) (o : U256) (tag : Nat → CellTag) (read : CellValueReader) (st : LedgerAction)
    (id position : Nat) (plan : List ((ResourceId × ActorId) × Nat)) (fits : Nat) (i : Nat) : List UInt8 :=
  if fits ≠ 0 ∧ tag i ∈ verifierWriteCells st id then
    ((derivedCellValue read st position plan (tag i)).map fun v => v.data.toList).getD (valueAt ctx o i)
  else valueAt ctx o i

/-- A written cell's words are among the first cells of the merged list. -/
theorem written_iff {id : Nat} {t : CellTag} (ht : t.KeyBounded) (hb : ∀ u ∈ verifierCells st id, u.KeyBounded) :
    rawOf t ∈ ((verifierCells st id).map rawOf).take (verifierWriteCells st id).length ↔ t ∈ verifierWriteCells st id := by
  rw [← List.map_take, verifierCells, List.take_left, List.mem_map]
  exact ⟨fun ⟨u, hu, e⟩ => rawOf_inj (hb u (List.mem_append_left _ hu)) ht e ▸ hu, fun h => ⟨t, h, rfl⟩⟩

set_option maxRecDepth 4000 in
/-- **From the plan on.** -/
theorem verdict_enter {id position f0 p f q r fits applies len : Nat} {x act pre pf oo : U256} {bal : Nat → Nat} {rs : Nat → List UInt8}
    {plan : List ((ResourceId × ActorId) × Nat)}
    (hcd : ctx.calldata.length < 2 ^ 32) (hn : n < 2 ^ 20) (hf : f < 2 ^ 58)
    (hlen : wordOf ctx (Nat.toU256 4 + x).toNat = n.toU256)
    (hfit : fits < 2) (happ : applies < 2)
    (hc : ListAt m f0 q ((verifierCells st id).map rawOf)) (hbounded : ∀ t ∈ verifierCells st id, t.KeyBounded)
    (P : Planned m M f0 p f r bal fits applies (buyerOf st.action).toNat (budgetCreditTotal st.action)
      st.signer.toNat (st.terms.charge + budgetSold st.action) st.terms.poster.toNat st.terms.pay rs len n.toU256 oo)
    (O : Opening ctx (x + Nat.toU256 36) n tag read)
    (hr : (¬ ∀ i < n, Fine ctx (x + Nat.toU256 36) i) → ∀ z, Q (.reverted z))
    (hval : fits ≠ 0 → ∀ i < n, tag i ∈ verifierWriteCells st id →
      (∀ (Q' : Res → Prop) (M' : Memory) (f' : Nat) (ret : U256) (s' : List U256), f' < 2 ^ 60 →
        Planned m M' f0 p f' r bal fits applies (buyerOf st.action).toNat (budgetCreditTotal st.action)
          st.signer.toNat (st.terms.charge + budgetSold st.action) st.terms.poster.toNat st.terms.pay rs len n.toU256 oo →
        ListAt M' f' q ((verifierCells st id).map rawOf) →
        (∀ z, Q (.reverted z) → Q' (.reverted z)) →
        (∀ v, derivedCellValue read st position plan (tag i) = some v → NonceFits read st (tag i) → Gives Q' M' f' s' v.data.toList) →
        Enter prog ctx 178 ⟨i.toU256 :: q.toU256 :: (x + Nat.toU256 36) :: n.toU256 :: (Nat.toU256 4 + act) ::
          wordOf ctx 0x44 :: p.toU256 :: ret :: s', M'⟩ Q'))
    (hd : ∀ i < n, Distinct (tag i) (valueAt ctx (x + Nat.toU256 36) i) ∧
      Distinct (tag i) (newOf ctx (x + Nat.toU256 36) tag read st id position plan fits i))
    (hpf : Nat.toU256 4 + wordOf ctx 132 = pf)
    (hroot : wordOf ctx 4 = pre)
    (hbad : ¬ Accepts ctx pf pre ((List.range n).map (openedOf ctx (x + Nat.toU256 36) tag
      (newOf ctx (x + Nat.toU256 36) tag read st id position plan fits))) → ∀ out, Q (.reverted out))
    (hgood : (∀ i < n, Fine ctx (x + Nat.toU256 36) i ∧ (fits ≠ 0 → tag i ∈ verifierWriteCells st id →
        (∃ v, derivedCellValue read st position plan (tag i) = some v) ∧ NonceFits read st (tag i))) → Accepts ctx pf pre ((List.range n).map (openedOf ctx (x + Nat.toU256 36) tag
      (newOf ctx (x + Nat.toU256 36) tag read st id position plan fits))) → ∀ r : U256,
      (proofAt ctx pf).root keccak false (((List.range n).map (openedOf ctx (x + Nat.toU256 36) tag
        (newOf ctx (x + Nat.toU256 36) tag read st id position plan fits))).map (·.2.1)) =
        some (wordBytes r) → Q (.finished (r.toBytes ++ applies.toU256.toBytes))) :
    Ends prog ctx t_1258_c161 ⟨p.toU256 :: x :: act :: (verifierWriteCells st id).length.toU256 :: q.toU256 :: s, M⟩ Q := by
  have hfree := hc.free
  have c0 := hfree.low
  have c1 := P.high
  have c2 := P.low
  have c3 := P.base
  have hf2 := P.spilled.free
  have at_leaves {q : St} : Ends prog ctx t_1276_c161 q Q ↔ Enter prog ctx 182 q Q :=
    (Enter.of (show prog[182]? = some t_1276_c161 from rfl)).symm
  have hap : (Nat.toU256 (if applies = 0 then 1 else 0)).eqCheck 0 = applies.toU256 := by
    obtain rfl | rfl : applies = 0 ∨ applies = 1 := by omega
    all_goals decide +kernel
  have e1 : (Nat.toU256 128 + p.toU256).toNat = p + 128 := by rw [Nat.toU256_add_toU256, toNat_word (by omega)]; omega
  steps_mem [code 161, e1, P.plan.applies, hap, hlen]
  refine array_enter (p := f) (by rw [wordAt_extend]; exact hf2.ptr) (by omega) (by omega) (by omega) fun M1 h1 h2 h3 => ?_
  have g1 : Grown M M1 f (f + 32 + 128 * n) :=
    ⟨⟨h1, by omega, by omega, (h3.wordAt (by omega) (by omega)).trans (by rw [wordAt_extend]; exact hf2.zero)⟩, by omega,
      fun j hj hj' => (h3 j hj (by omega)).trans (Memory.byteAt_extend ..)⟩
  have hw : (verifierWriteCells st id).length ≤ ((verifierCells st id).map rawOf).length := by
    rw [List.length_map, verifierCells, List.length_append]; omega
  have e2 : p.toU256 + Nat.toU256 96 = (p + 96).toU256 := Nat.toU256_add_toU256 ..
  steps_mem [e2, ↓at_leaves]
  have hm : M.wordAt (p + 96) = fits.toU256 := P.plan.fits
  have hz : fits.toU256 ≠ 0 ↔ fits ≠ 0 := by
    obtain rfl | rfl : fits = 0 ∨ fits = 1 := by omega
    all_goals decide +kernel
  have hmem {i : Nat} (hi : i < n) : ((tag i).kindIndex.toU256, keyAAt ctx (x + Nat.toU256 36) i, keyBAt ctx (x + Nat.toU256 36) i) ∈
      ((verifierCells st id).map rawOf).take (verifierWriteCells st id).length ↔ tag i ∈ verifierWriteCells st id := by
    have e := O.raw i hi
    rw [← written_iff (O.bounded i hi) hbounded, ← e]
    have ek : kindAt ctx (x + Nat.toU256 36) i = (tag i).kindIndex.toU256 := congrArg Prod.fst e
    rw [← ek]; exact Iff.rfl
  refine leaves_loop (m₀ := M) (n := n) (tag := tag) (cells := (verifierCells st id).map rawOf) (pf := pf)
    (good := fun i => fits ≠ 0 → tag i ∈ verifierWriteCells st id →
        (∃ v, derivedCellValue read st position plan (tag i) = some v) ∧ NonceFits read st (tag i))
    (new := newOf ctx (x + Nat.toU256 36) tag read st id position plan fits)
    hcd hn (by omega) hlen (hc.spilled P.spilled) hw (by omega) (by omega) hr
    (fun i hi => named_of_is (O.bounded i hi) (is_iff.2 (O.raw i hi))) (fun i hi h4 h5 Q' M' f' ret s' g hf' hrev hg => ?_)
    (fun i hi h4 => ?_) hd hpf hroot hbad hgood n 0 (f + 32 + 128 * n) M1 [] (by omega) (fun j hj => absurd hj (by omega)) (by omega)
    ⟨g1, by omega, h2, rfl, fun j hj => absurd hj (by simp), fun t ht => absurd ht (by simp), rfl⟩
  · rw [hm, hz] at h4
    rw [hmem hi] at h5
    have hnew : newOf ctx (x + Nat.toU256 36) tag read st id position plan fits i =
        ((derivedCellValue read st position plan (tag i)).map fun v => v.data.toList).getD (valueAt ctx (x + Nat.toU256 36) i) := ite_eq_left ⟨h4, h5⟩
    refine hval h4 i hi h5 Q' M' f' ret s' hf' (P.grow g) ((hc.spilled P.spilled).grown g) hrev fun v hv hv' => ?_
    have hg := hg fun _ _ => ⟨⟨v, hv⟩, hv'⟩
    rw [hnew, hv] at hg
    exact hg
  · rw [hm, hz, hmem hi] at h4
    exact ⟨ite_eq_right h4, fun h h' => absurd ⟨h, h'⟩ h4⟩

end Knomosis.StepVMRoot
