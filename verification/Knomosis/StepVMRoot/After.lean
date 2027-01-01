-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Derive
import Knomosis.StepVMRoot.Roots

/-!
Knomosis.StepVMRoot.After: each opened cell's leaf before and after the step,
as `_leaves` makes them for the walk (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding

variable {ctx : Env} {Q : Res → Prop} {m m' M : Memory} {s : List U256}

/-- **Opened cell `i` is the cell `t`**: its kind, and the bytes its key is the digest of. -/
structure Named (ctx : CallContext) (o : U256) (i : Nat) (t : CellTag) : Prop where
  /-- Its kind. -/
  kind : kindAt ctx o i = t.kindIndex.toU256
  /-- What is hashed. -/
  key : UInt8.ofNat t.kindIndex :: ((keyAAt ctx o i).toBytes ++ (keyBAt ctx o i).toBytes) =
    (cellKeyPreimage t).data.toList

/-- The key of a cell. -/
abbrev keyOf (t : CellTag) : U256 := keccakBytes (cellKeyPreimage t).data.toList

/-- A kind is a byte. -/
theorem kindIndex_small (t : CellTag) : t.kindIndex < 256 := by cases t <;> simp [CellTag.kindIndex, LegalKernel.Authority.RecordKey.kind, LegalKernel.Authority.LawKey.kind]

/-- What is hashed for a cell's key, in memory. -/
theorem keyAt {f a k : Nat} {w x y : U256} {b : UInt8} {N : Memory} (hf : Free m f) (hf' : f + 160 < 2 ^ 64)
    (hw : w.toBytes.getD 0 0 = b)
    (hN : N = (((((m.extend a k).write (f + 32) w.toBytes).write (f + 33) x.toBytes).write (f + 65) y.toBytes).write f
      (Nat.toU256 65).toBytes).write 64 (f + 128).toU256.toBytes) :
    Grown m N f (f + 128) ∧ Held N (f + 128) f (b :: (x.toBytes ++ y.toBytes)) := by
  subst hN
  have h3 := hf.low
  refine ⟨⟨⟨Memory.wordAt_write_self .., by omega, by omega, ?_⟩, by omega, ?_⟩, ⟨?_, ?_⟩, by omega, ?_⟩
  · refine Eq.trans (Same.wordAt (a := 96) (n := 32) ?_ (Nat.le_refl _) (Nat.le_refl _)) hf.zero
    untouched
  · untouched
  · rw [List.length_cons, List.length_append, U256.length_toBytes, U256.length_toBytes]
    refine Wrote.wordAt ?_
    wrote
  · refine Wrote.append (xs := [b]) (ys := x.toBytes ++ y.toBytes) ?_ (Wrote.append ?_ ?_)
    · peel
      exact .cut (by simp) fun i hi => by
        obtain rfl : i = 0 := by simpa using hi
        exact hw
    · rw [List.length_singleton]
      wrote
    · rw [List.length_singleton, U256.length_toBytes]
      wrote
  · rw [List.length_cons, List.length_append, U256.length_toBytes, U256.length_toBytes]
    omega

/-- A kind, at the top of a word. -/
theorem top_byte : ∀ k < 256, (((Nat.toU256 k) <<< 248).and (Nat.toU256 255 <<< 248)).toBytes.getD 0 0 = UInt8.ofNat k := by
  decide +kernel

/-- The rest of a round, from the leaf's key on. -/
def Leaf (ctx : Env) (q : St) (Q : Res → Prop) : Prop := Ends prog ctx t_0a45_c164 q Q

/-- That part, by its name. -/
theorem at_leaf {q : St} : Ends prog ctx t_0a45_c164 q Q ↔ Leaf ctx q Q := Iff.rfl

/-- The start of a round: the key's bytes. -/
theorem key_enter {n f i : Nat} {t : CellTag} {x pl q pf W act ap lv  a0 a1 a2 c : U256} (hn : n < 2 ^ 64)
    (hlen : wordOf ctx (Nat.toU256 4 + x).toNat = n.toU256) (hi : i < n) (hf : Free m f) (hf' : f + 160 < 2 ^ 64)
    (hr : ¬ Fine ctx (x + Nat.toU256 36) i → ∀ z, Q (.reverted z)) (ht : Named ctx (x + Nat.toU256 36) i t)
    (h : ∀ N, Grown m N f (f + 128) → Held N (f + 128) f (cellKeyPreimage t).data.toList →
      Leaf ctx ⟨f.toU256 :: (f + 32).toU256 :: t.kindIndex.toU256 :: x :: q :: W :: i.toU256 :: pl :: act :: pf ::
        Nat.toU256 0xac1 :: t.kindIndex.toU256 :: x :: lv ::
        i.toU256 :: Nat.toU256 0xaeb :: i.toU256 :: Nat.toU256 1 :: pl :: q :: pf :: W :: x :: act :: a0 :: a1 :: a2 ::
        ap :: c :: lv :: s, N⟩ Q) :
    Enter prog ctx 164 ⟨i.toU256 :: lv :: pl :: q :: pf :: W :: x :: act :: a0 :: a1 :: a2 :: ap ::
        c :: lv :: s, m⟩ Q := by
  have hlt : ¬ i.toU256.ltCheck n.toU256 = 0 := U256.ltCheck_ne_zero_of_toNat_lt (by
    rw [toNat_word (by omega), toNat_word (by omega)]; exact hi)
  steps_mem [code 164, hlen, hlt]
  refine cell_enter hn hi (fun h z => hr h z) ?_
  steps_mem []
  refine kind_enter (fun h z => hr h z) fun _ => ?_
  steps_mem [hlen]
  refine cell_enter hn hi (fun h z => hr h z) ?_
  steps_mem [hlen]
  refine cell_enter hn hi (fun h z => hr h z) ?_
  steps_mem [hf.ptr]
  rw [room_enter (by omega), ht.kind, show f + (97 + 31) / 32 * 32 = f + 128 by omega]
  generalize hN : Memory.write _ 64 _ = N
  obtain ⟨g, hd⟩ := keyAt hf hf' (top_byte _ (kindIndex_small t)) hN.symm
  rw [ht.key] at hd
  steps [↓at_leaf]
  exact h N g hd

/-- **Cell `i`'s value before the step**, copied. -/
theorem value_copy {f i : Nat} {o ret : U256} (hcd : ctx.calldata.length < 2 ^ 32) (hf : Free m f)
    (hf' : f + 2 ^ 34 < 2 ^ 64) (hr : ¬ Fine ctx o i → ∀ z, Q (.reverted z))
    (hv : InData ctx (cellAt ctx o i) (valueHead ctx o i) 0)
    (h : (dataOf ctx (cellAt ctx o i) (valueHead ctx o i)).toNat + (lenOf ctx (cellAt ctx o i) (valueHead ctx o i)).toNat ≤
      ctx.calldata.length → Gives Q m f s (valueAt ctx o i)) :
    Enter prog ctx 161 ⟨dataOf ctx (cellAt ctx o i) (valueHead ctx o i) :: lenOf ctx (cellAt ctx o i) (valueHead ctx o i) ::
      ctx.calldata.length.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨hv1, hv2⟩ := hv.value_le hcd
  exact copy_enter_in hf hcd (by omega) hv1 hv2 (fun hc z => hr (fun hfine => hc hfine.inside) z)
    fun hin m1 p1 g1 hp1 hd1 => h hin _ _ _ g1 (by omega) hd1

/-- The rest of a round, from the cell's new value on. -/
def Store (ctx : Env) (q : St) (Q : Res → Prop) : Prop := Enter prog ctx 11 q Q

/-- What `_firstIndex` finds is a cell of the write set. -/
theorem firstAt_lt {cells : List Raw} {n : Nat} {c : Raw} (hn : n ≤ cells.length) :
    firstAt cells n c < n ↔ c ∈ cells.take n := by
  rw [← List.idxOf_lt_length_iff, firstAt, List.length_take, Nat.min_eq_left hn]

/-- `_firstIndex` stays in the write set. -/
theorem firstAt_le {cells : List Raw} {n : Nat} {c : Raw} : firstAt cells n c ≤ n :=
  Nat.le_trans List.idxOf_le_length (by rw [List.length_take]; omega)

/-- The middle of a round: the cell's new value. -/
theorem value_round {n f f0 i w p qc : Nat} {t : CellTag} {x act ap lv pf  a0 a1 a2 c : U256} {m0 : Memory} {cells : List Raw}
    {new : List UInt8} {good : Prop} {bs : Bytes} {pl : U256} (hcd : ctx.calldata.length < 2 ^ 32)
    (hn : n < 2 ^ 64) (hlen : wordOf ctx (Nat.toU256 4 + x).toNat = n.toU256) (hi : i < n) (g : Grown m0 m f0 f)
    (hf' : f + 2 ^ 34 < 2 ^ 64) (hc : ListAt m0 f0 qc cells) (hw : w ≤ cells.length) (hp : 96 ≤ p) (hp' : p + 32 ≤ f0)
    (hr : ¬ Fine ctx (x + Nat.toU256 36) i → ∀ z, Q (.reverted z)) (hb : Held m f pf.toNat bs)
    (h1 : m0.wordAt p ≠ 0 → (t.kindIndex.toU256, keyAAt ctx (x + Nat.toU256 36) i, keyBAt ctx (x + Nat.toU256 36) i) ∈ cells.take w →
      ∀ (Q' : Res → Prop) (M : Memory) (ret : U256) (s' : List U256), Grown m0 M f0 f → (∀ z, Q (.reverted z) → Q' (.reverted z)) →
        (good → Gives Q' M f s' new) → Enter prog ctx 160 ⟨i.toU256 :: qc.toU256 :: (x + Nat.toU256 36) :: n.toU256 :: (Nat.toU256 4 + act) ::
          wordOf ctx 0x44 :: pl :: ret :: s', M⟩ Q')
    (h2 : ¬ (m0.wordAt p ≠ 0 ∧ (t.kindIndex.toU256, keyAAt ctx (x + Nat.toU256 36) i, keyBAt ctx (x + Nat.toU256 36) i) ∈ cells.take w) →
      new = valueAt ctx (x + Nat.toU256 36) i ∧ good)
    (h : good → ∀ N f' v, Grown m N f f' → f' ≤ f + 2 ^ 34 → Held N f' v new →
      Store ctx ⟨keccakBytes bs :: v.toU256 :: Nat.toU256 0xac1 :: t.kindIndex.toU256 :: x :: lv ::
        i.toU256 :: Nat.toU256 0xaeb :: i.toU256 :: Nat.toU256 1 :: pl :: qc.toU256 :: p.toU256 :: w.toU256 :: x :: act :: a0 :: a1 :: a2 ::
        ap :: c :: lv :: s, N⟩ Q) :
    Leaf ctx ⟨pf :: (pf.toNat + 32).toU256 :: t.kindIndex.toU256 :: x :: qc.toU256 :: w.toU256 :: i.toU256 :: pl ::
        act :: p.toU256 :: Nat.toU256 0xac1 :: t.kindIndex.toU256 :: x :: lv ::
        i.toU256 :: Nat.toU256 0xaeb :: i.toU256 :: Nat.toU256 1 :: pl :: qc.toU256 :: p.toU256 :: w.toU256 :: x :: act :: a0 :: a1 :: a2 ::
        ap :: c :: lv :: s, m⟩ Q := by
  have b1 := hb.high
  have b2 := hc.free.top
  have hf := g.free
  have hf0 := hc.free
  have tail {M : Memory} (g' : Grown m M f f) (e : new = valueAt ctx (x + Nat.toU256 36) i ∧ good) :
      Ends prog ctx t_0af4_c10 ⟨pl :: act :: keccakBytes bs :: Nat.toU256 0xac1 :: t.kindIndex.toU256 :: x :: lv ::
        i.toU256 :: Nat.toU256 0xaeb :: i.toU256 :: Nat.toU256 1 :: pl :: qc.toU256 :: p.toU256 :: w.toU256 :: x :: act :: a0 :: a1 :: a2 ::
        ap :: c :: lv :: s, M⟩ Q := by
    steps_mem [hlen]
    refine cell_enter hn hi (fun h z => hr h z) ?_
    steps_mem []
    refine value_enter (fun h z => hr h z) fun hv => ?_
    steps_mem []
    refine value_copy hcd g'.free hf' (fun h z => hr h z) hv fun _ M' f' v g2 hle hd => ?_
    steps_mem []
    exact h e.2 _ _ _ (g'.trans hf g2) hle (e.1 ▸ hd)
  have ge (a k b l) : Grown m ((m.extend a k).extend b l) f f :=
    hf.extend.trans hf hf.extend.free.extend
  unfold Leaf
  steps_mem [hb.str.1, read_extend, hb.str.read, g.same.wordAt hp (by omega)]
  generalize m0.wordAt p = z at *
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left (by decide +kernel), ite_eq_right (by decide +kernel)]
    refine Iff.mp ?_ (tail (((hf.extend (a := pf.toNat) (n := 32)).extend (a := pf.toNat + 32) (n := bs.length)).extend
      (a := p) (n := 32)) (h2 fun h => h.1 rfl))
    steps_mem [hlen]
  · have hz1 : z.eqCheck 0 = 0 := U256.eqCheck_eq_zero_iff.mpr hz
    simp only [hz1, show ¬ (0 : U256).eqCheck 0 = 0 by decide +kernel, ite_false]
    generalize hN : Memory.extend _ p 32 = N
    have gN : Grown m N f f := hN ▸ ((hf.extend (a := pf.toNat) (n := 32)).extend (a := pf.toNat + 32) (n := bs.length)).extend
      (a := p) (n := 32)
    rw [show Bytes.toU256 (ctx.calldata.sliceD (Nat.toU256 4 + x).toNat 32 0) = n.toU256 from hlen]
    refine cell_enter hn hi (fun h z => hr h z) ?_
    steps_mem [hlen]
    refine cell_enter hn hi (fun h z => hr h z) ?_
    steps_mem []
    refine firstIndex_enter (c := (t.kindIndex.toU256, keyAAt ctx (x + Nat.toU256 36) i, keyBAt ctx (x + Nat.toU256 36) i))
      (hc.grown (g.trans hf0 gN)) hw
      (by show (t.kindIndex.toU256).toNat < 256; have := kindIndex_small t; rw [toNat_word (by omega)]; exact this)
      (Grown.refl gN.free) fun M gM => ?_
    have gM := gN.trans hf gM
    steps_mem []
    have hs := firstAt_lt (c := (t.kindIndex.toU256, keyAAt ctx (x + Nat.toU256 36) i, keyBAt ctx (x + Nat.toU256 36) i)) hw
    have hjw := firstAt_le (cells := cells) (n := w) (c := (t.kindIndex.toU256, keyAAt ctx (x + Nat.toU256 36) i, keyBAt ctx (x + Nat.toU256 36) i))
    have hcl := hc.array.high
    rw [List.length_map] at hcl
    generalize firstAt cells w _ = j at *
    by_cases hin : (t.kindIndex.toU256, keyAAt ctx (x + Nat.toU256 36) i, keyBAt ctx (x + Nat.toU256 36) i) ∈ cells.take w
    · have hj := hs.2 hin
      have e1 : (Nat.toU256 0).eqCheck (j.toU256.ltCheck w.toU256) = 0 := U256.eqCheck_eq_zero_iff.mpr
        (Ne.symm (U256.ltCheck_ne_zero_of_toNat_lt (by rw [toNat_word (by omega), toNat_word (by omega)]; exact hj)))
      steps [code 10, e1, hlen, ite_true]
      refine h1 hz hin _ _ _ _ (g.trans hf0 gM) (fun z hz => hz) fun hg M' f' v g2 hle hd => ?_
      refine Iff.mp ?_ (h hg _ _ _ (gM.trans hf g2) hle hd)
      unfold Store
      steps [code 11]
    · have hj : ¬ j < w := fun hj => hin (hs.1 hj)
      have e1 : j.toU256.ltCheck w.toU256 = 0 := U256.ltCheck_eq_zero_of_toNat_le (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega)
      refine Iff.mp ?_ (tail gM (h2 fun h => hin h.2))
      steps_mem [code 10, e1, hlen, show ¬ (0 : U256).eqCheck 0 = 0 by decide +kernel, ite_false]

/-- Room for three words. -/
theorem three_enter {f : Nat} {ret : U256} (hf : f + 96 < 2 ^ 64) :
    Enter prog ctx 125 ⟨f.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨s, m.write 64 (f + 96).toU256.toBytes⟩) := by
  have e1 : (f + 96).toU256.gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]; exact hf
  have e2 : (f + 96).toU256.ltCheck f.toU256 = 0 :=
    U256.ltCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  steps_mem [code 125, e1, e2, show (0 : U256).or 0 = 0 by decide +kernel, ite_true]

/-- A cell of the walk, written. -/
theorem holdsAt {f a k : Nat} {u v w : U256} {N : Memory} (hf : Free m f) (hf' : f + 96 < 2 ^ 64)
    (hN : N = ((((m.extend a k).write 64 (f + 96).toU256.toBytes).write f u.toBytes).write (f + 32) v.toBytes).write
      (f + 64) w.toBytes) : Grown m N f (f + 96) ∧ Holds N f u v w := by
  have h0 := hf.low
  subst hN
  refine ⟨⟨⟨?_, by omega, by omega, ?_⟩, by omega, ?_⟩, ?_, ?_, ?_⟩
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · simp (disch := omega) only [wordAt_other, wordAt_extend]; exact hf.zero
  · untouched
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · simp (disch := omega) only [wordAt_same]

/-- **The end of a round**: the leaves before and after, stored in the array. -/
theorem store_round {n f i lv v : Nat} {t : CellTag} {x act ap pf w qc pl  a0 a1 a2 c : U256}
    {new : List UInt8} (hcd : ctx.calldata.length < 2 ^ 32)
    (hn : n < 2 ^ 58) (hlen : wordOf ctx (Nat.toU256 4 + x).toNat = n.toU256) (hi : i < n) (hf : Free m f)
    (hf' : f + 2 ^ 35 < 2 ^ 64) (hlv : 128 ≤ lv) (hlv' : lv + 32 + 32 * n ≤ f) (hl : m.wordAt lv = n.toU256)
    (hr : ¬ Fine ctx (x + Nat.toU256 36) i → ∀ z, Q (.reverted z)) (hv : Held m f v new)
    (hk : (kindAt ctx (x + Nat.toU256 36) i).toNat < 256)
    (h : Fine ctx (x + Nat.toU256 36) i → ∀ M f' r, Free M f' → f + 96 ≤ f' → f' ≤ f + 2 ^ 35 → Same m M 96 (lv + 32 + 32 * i - 96) →
      Same m M (lv + 64 + 32 * i) (f - (lv + 64 + 32 * i)) → M.wordAt (lv + 32 + 32 * i) = Nat.toU256 r → f ≤ r → r + 96 ≤ f' →
      Holds M r (pathIndex (keyOf t)) (leafWord t (keyOf t) (valueAt ctx (x + Nat.toU256 36) i)) (leafWord t (keyOf t) new) →
      Enter prog ctx 164 ⟨(i + 1).toU256 :: lv.toU256 :: pl :: qc :: pf :: w :: x :: act :: a0 :: a1 :: a2 :: ap ::
        c :: lv.toU256 :: s, M⟩ Q) :
    Store ctx ⟨keyOf t :: v.toU256 :: Nat.toU256 0xac1 :: t.kindIndex.toU256 :: x :: lv.toU256 ::
        i.toU256 :: Nat.toU256 0xaeb :: i.toU256 :: Nat.toU256 1 :: pl :: qc :: pf :: w :: x :: act :: a0 :: a1 :: a2 ::
        ap :: c :: lv.toU256 :: s, m⟩ Q := by
  have h0 := hf.low
  unfold Store
  steps_mem [code 11, path_enter, hlen]
  refine cell_enter_at (by omega) hi (fun h z => hr h z) fun hplace => ?_
  steps_mem []
  refine value_enter (fun h z => hr h z) fun hd => ?_
  steps_mem []
  refine value_copy hcd hf (by omega) (fun h z => hr h z) hd fun hin M1 f1 p1 g1 hle1 hd1 => ?_
  steps_mem []
  refine leaf_enter t g1.free hd1 (by omega) fun M2 f2 g2 hle2 => ?_
  steps_mem []
  have g12 := g1.trans hf g2
  refine leaf_enter t g2.free (hv.grown g12) (by omega) fun M3 f3 g3 hle3 => ?_
  have g13 := g12.trans hf g3
  have hf3 := g3.free
  have hl3 : M3.wordAt lv = n.toU256 := (g13.same.wordAt (by omega) (by omega)).trans hl
  have := g13.le
  have := hf3.top
  steps_mem [hf3.ptr, three_enter]
  generalize hN : Memory.write _ (f3 + 64) _ = N
  obtain ⟨g4, hh⟩ := holdsAt hf3 (by omega) hN.symm
  have hl4 : N.wordAt lv = n.toU256 := (g4.same.wordAt (by omega) (by omega)).trans hl3
  rw [item_enter (by omega) hi hl4]
  steps_mem []
  rw [item_enter (by omega) hi (by
    simp (disch := omega) only [wordAt_other, wordAt_extend]
    exact hl4)]
  steps_mem []
  have low (b l) : Same N (((N.extend lv 32).write (lv + 32 + 32 * i) f3.toU256.toBytes).extend b l) 96 (lv + 32 + 32 * i - 96) := by
    untouched
  have high (b l k) : Same N (((N.extend lv 32).write (lv + 32 + 32 * i) f3.toU256.toBytes).extend b l) (lv + 64 + 32 * i) k := by
    untouched
  have g := g13.trans hf g4
  refine h ⟨hplace, hk, hd, hin⟩ _ (f3 + 96) f3 ⟨?_, by omega, by omega, ?_⟩ (by omega) (by omega) ?_ ?_ ?_ (by omega) (by omega) ?_
  · simp (disch := omega) only [wordAt_other, wordAt_extend]
    exact g4.free.ptr
  · simp (disch := omega) only [wordAt_other, wordAt_extend]
    exact g4.free.zero
  · exact (g.same.part (Nat.le_refl _) (by omega)).trans (low _ _)
  · exact (g.same.part (by omega) (by omega)).trans (high _ _ _)
  · simp (disch := omega) only [wordAt_same, wordAt_extend]
  · exact hh.same ((high _ _ (f3 + 96 - (lv + 64 + 32 * i))).part (by omega) (by omega))

/-! ### The loop -/

/-- Opened cell `i`, the cell `t`, with its value before and after the step. -/
noncomputable def openedOf (ctx : CallContext) (o : U256) (tag : Nat → CellTag) (new : Nat → List UInt8) (i : Nat) : Opened :=
  (openedAt keccak (tag i) ⟨(valueAt ctx o i).toArray⟩, openedAt keccak (tag i) ⟨(new i).toArray⟩,
    { path := pathIndex (keyOf (tag i)), pre := leafWord (tag i) (keyOf (tag i)) (valueAt ctx o i),
      post := leafWord (tag i) (keyOf (tag i)) (new i) })

/-- It is what the specification opens. -/
theorem openedOf_ok {o : U256} {tag : Nat → CellTag} {new : Nat → List UInt8} {i : Nat}
    (h1 : Distinct (tag i) (valueAt ctx o i)) (h2 : Distinct (tag i) (new i)) : (openedOf ctx o tag new i).Ok :=
  ⟨leafWord_agree h1, leafWord_agree h2⟩

/-- The leaves made so far, `pos` at their places in memory. -/
structure LeavesOf (ctx : CallContext) (m₀ m : Memory) (lv n f i : Nat) (o : U256) (tag : Nat → CellTag)
    (new : Nat → List UInt8) (pos : List (Nat × Opened)) : Prop where
  /-- What was in use before the array stays. -/
  grown : Grown m₀ m lv f
  /-- The array is in use. -/
  room : lv + 32 + 32 * n ≤ f
  /-- Its length. -/
  count : m.wordAt lv = n.toU256
  /-- One for each round. -/
  len : pos.length = i
  /-- Where each one is. -/
  place : ∀ j (h : j < pos.length), m.wordAt (lv + 32 + 32 * j) = pos[j].1.toU256
  /-- It is there. -/
  held : ∀ t ∈ pos, lv + 32 + 32 * n ≤ t.1 ∧ t.1 + 96 ≤ f ∧ Holds m t.1 t.2.2.2.path t.2.2.2.pre t.2.2.2.post
  /-- What it is. -/
  cells : pos.map Prod.snd = (List.range i).map (openedOf ctx o tag new)

/-- One more. -/
theorem LeavesOf.next {m₀ N : Memory} {lv n f f' f'' i r : Nat} {o : U256} {tag : Nat → CellTag} {new : Nat → List UInt8}
    {pos : List (Nat × Opened)} (L : LeavesOf ctx m₀ m lv n f i o tag new pos) (hi : i < n) (h0 : 96 ≤ lv) (g : Grown m N f f')
    (hM : Free M f'') (hle : f' + 96 ≤ f'') (h1 : Same N M 96 (lv + 32 + 32 * i - 96))
    (h2 : Same N M (lv + 64 + 32 * i) (f' - (lv + 64 + 32 * i))) (hw : M.wordAt (lv + 32 + 32 * i) = r.toU256)
    (hr : f' ≤ r) (hr' : r + 96 ≤ f'') (hh : Holds M r (pathIndex (keyOf (tag i)))
      (leafWord (tag i) (keyOf (tag i)) (valueAt ctx o i)) (leafWord (tag i) (keyOf (tag i)) (new i))) :
    LeavesOf ctx m₀ M lv n f'' (i + 1) o tag new (pos ++ [(r, openedOf ctx o tag new i)]) := by
  have a := L.room
  have b := g.le
  have e := L.grown.le
  have l := L.len
  refine ⟨⟨hM, by omega, ?_⟩, by omega, ?_, by rw [List.length_append, l]; rfl, ?_, ?_, ?_⟩
  · exact L.grown.same.trans ((g.same.part (Nat.le_refl _) (by omega)).trans (h1.part (Nat.le_refl _) (by omega)))
  · exact ((h1.wordAt (by omega) (by omega)).trans (g.same.wordAt (by omega) (by omega))).trans L.count
  · intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_append_right (by omega)]
      simpa [l] using hw
    · rw [List.getElem_append_left (by omega), ← L.place j (by omega)]
      exact (h1.wordAt (by omega) (by omega)).trans (g.same.wordAt (by omega) (by omega))
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨c1, c2, c3⟩ := L.held t ht
      exact ⟨c1, by omega, c3.same ((g.same.part (by omega) (by omega)).trans (h2.part (by omega) (by omega)))⟩
    · obtain rfl := List.mem_singleton.1 ht
      exact ⟨by show _ ≤ r; omega, hr', hh⟩
  · rw [List.map_append, L.cells, List.range_succ, List.map_append]
    rfl

/-- After the last round. -/
theorem at_roots {q : St} : Ends prog ctx t_0533_c164 q Q ↔ Roots ctx q Q := Iff.rfl

/-- **The loop of `_leaves`, and the walk after it.** -/
theorem leaves_loop {n lv w p qc : Nat} {x act ap c pl pf off z : U256} {m₀ : Memory} {cells : List Raw}
    {tag : Nat → CellTag} {new : Nat → List UInt8} {good : Nat → Prop} (hcd : ctx.calldata.length < 2 ^ 32)
    (hn : n < 2 ^ 20) (hlv : lv < 2 ^ 59) (hlen : wordOf ctx (Nat.toU256 4 + x).toNat = n.toU256)
    (hc : ListAt m₀ lv qc cells) (hw : w ≤ cells.length) (hp : 96 ≤ p) (hp' : p + 32 ≤ lv)
    (hr : (¬ ∀ i < n, Fine ctx (x + Nat.toU256 36) i) → ∀ z, Q (.reverted z))
    (ht : ∀ i < n, Named ctx (x + Nat.toU256 36) i (tag i))
    (h1 : ∀ i < n, m₀.wordAt p ≠ 0 →
      ((tag i).kindIndex.toU256, keyAAt ctx (x + Nat.toU256 36) i, keyBAt ctx (x + Nat.toU256 36) i) ∈ cells.take w →
      ∀ (Q' : Res → Prop) (M : Memory) (f : Nat) (ret : U256) (s' : List U256), Grown m₀ M lv f → f < 2 ^ 60 →
        (∀ z, Q (.reverted z) → Q' (.reverted z)) → (good i → Gives Q' M f s' (new i)) →
        Enter prog ctx 160 ⟨i.toU256 :: qc.toU256 :: (x + Nat.toU256 36) :: n.toU256 :: (Nat.toU256 4 + act) ::
          wordOf ctx 0x44 :: pl :: ret :: s', M⟩ Q')
    (h2 : ∀ i < n, ¬ (m₀.wordAt p ≠ 0 ∧
        ((tag i).kindIndex.toU256, keyAAt ctx (x + Nat.toU256 36) i, keyBAt ctx (x + Nat.toU256 36) i) ∈ cells.take w) →
      new i = valueAt ctx (x + Nat.toU256 36) i ∧ good i)
    (hd : ∀ i < n, Distinct (tag i) (valueAt ctx (x + Nat.toU256 36) i) ∧ Distinct (tag i) (new i))
    (hpf : Nat.toU256 4 + off = pf)
    (hbad : ¬ Accepts ctx pf c ((List.range n).map (openedOf ctx (x + Nat.toU256 36) tag new)) → ∀ out, Q (.reverted out))
    (hgood : (∀ i < n, Fine ctx (x + Nat.toU256 36) i ∧ good i) → Accepts ctx pf c ((List.range n).map (openedOf ctx (x + Nat.toU256 36) tag new)) → ∀ r : U256,
      (proofAt ctx pf).root keccak false (((List.range n).map (openedOf ctx (x + Nat.toU256 36) tag new)).map (·.2.1)) =
        some (wordBytes r) → Q (.finished (r.toBytes ++ ap.toBytes))) :
    ∀ (k i f : Nat) (m : Memory) (pos : List (Nat × Opened)), i + k = n → (∀ j < i, Fine ctx (x + Nat.toU256 36) j ∧ good j) → f ≤ lv + 32 + 128 * n + i * 2 ^ 36 →
      LeavesOf ctx m₀ m lv n f i (x + Nat.toU256 36) tag new pos →
      Enter prog ctx 164 ⟨i.toU256 :: lv.toU256 :: pl :: qc.toU256 :: p.toU256 :: w.toU256 :: x :: act ::
        (ctx.calldata.length.toU256 - off) :: pf :: off :: ap :: c :: lv.toU256 :: z :: s, m⟩ Q := by
  have h0 := hc.free.low
  intro k
  induction k with
  | zero =>
    intro i f m pos hi hsofar hf L
    obtain rfl : i = n := by omega
    have hlt : i.toU256.ltCheck i.toU256 = 0 := U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
    have a := L.room
    steps_mem [code 164, hlen, hlt, ↓at_roots]
    refine roots_enter (F := f) (pos := pos) (by omega) hpf (by omega) (by rw [L.len]; omega) (by omega) L.grown.free.ptr
      (by rw [L.count, L.len]) L.place (fun t ht => ?_) (fun t ht => ?_) (by rw [L.cells]; exact hbad) (by rw [L.cells]; exact hgood hsofar)
    · obtain ⟨c1, c2, c3⟩ := L.held t ht
      exact ⟨by omega, c2, c3⟩
    · have := List.mem_map_of_mem (f := Prod.snd) ht
      rw [L.cells] at this
      obtain ⟨j, hj, e⟩ := List.mem_map.1 this
      rw [← e]
      obtain ⟨d1, d2⟩ := hd j (List.mem_range.1 hj)
      exact openedOf_ok d1 d2
  | succ k ih =>
    intro i f m pos hi hsofar hf L
    have hin : i < n := by omega
    have a := L.room
    have hr' : ¬ Fine ctx (x + Nat.toU256 36) i → ∀ z, Q (.reverted z) := fun h z => hr (fun h' => h (h' i hin)) z
    refine key_enter (by omega) hlen hin L.grown.free (by omega) hr' (ht i hin) fun N g hN => ?_
    have gN := L.grown.trans hc.free g
    have ef : f.toU256.toNat = f := toNat_word (by omega)
    have := value_round (ctx := ctx) (Q := Q) (s := z :: s) (a0 := ctx.calldata.length.toU256 - off) (a1 := pf) (a2 := off) (c := c)
      (pf := f.toU256) (new := new i) (pl := pl) (act := act) (ap := ap)
      (lv := lv.toU256) (bs := (cellKeyPreimage (tag i)).data.toList) hcd (by omega) hlen hin gN (by omega) hc hw hp hp' hr'
      (by rw [ef]; exact hN) (fun h3 h4 Q' M ret s' g' h5 h6 => h1 i hin h3 h4 Q' M _ ret s' g' (by omega) h5 h6) (h2 i hin)
      fun hgi N' f' v g' hle hv => ?_
    · rw [ef] at this; exact this
    have g2 := g.trans L.grown.free g'
    refine store_round hcd (by omega) hlen hin g'.free (by omega) (by omega) (by have := g2.le; omega)
      ((g2.same.wordAt (by omega) (by omega)).trans L.count) hr' hv (by rw [(ht i hin).kind, toNat_word (by have := kindIndex_small (tag i); omega)]; exact kindIndex_small (tag i)) fun hfine M f'' r b1 b2 b3 b4 b5 b6 b7 b8 b9 => ?_
    refine ih (i + 1) f'' M _ (by omega) (fun j hj => ?_) (by omega) (L.next hin (by omega) g2 b1 b2 b4 b5 b6 b7 b8 b9)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact hsofar j hj
    · exact ⟨hfine, hgi⟩

end Knomosis.StepVMRoot
