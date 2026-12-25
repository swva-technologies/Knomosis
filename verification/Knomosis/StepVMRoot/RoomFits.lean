-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Texts

/-!
Knomosis.StepVMRoot.RoomFits: `StepPlan._writesFit` of a room action, from the
deployed bytes: what it writes always fits (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.Encoding

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256}
  {L p : Nat} {d ret o n : U256} {xs : List UInt8}

/-- The letters of a room action's fields, with the effect `e` of the two kinds that hold one. -/
def roomText (kind e : Nat) : List UInt8 :=
  actionText kind ++ if kind = 28 ∨ kind = 31 then effectText e else []

/-- They are few. -/
theorem roomText_length {kind e : Nat} (hk : 26 ≤ kind) (hk' : kind ≤ 31) (he : e < 3) :
    (roomText kind e).length ≤ 17 := by
  revert e; revert kind; decide

/-- An effect has fields. -/
theorem effectText_some {e : Nat} (he : e < 3) : ¬ (effectText e).length = 0 := by
  revert e; decide

set_option maxRecDepth 4000 in
/-- **What a room action writes fits**, once its fields are an encoding. -/
theorem fits_room {kind e : Nat} {fs : List Field} (hk : 26 ≤ kind) (hk' : kind ≤ 31) (he : e < 3)
    (h : BytesIn ctx d xs) (hf : Free m p) (ht : p + 4096 < 2 ^ 64)
    (hfs : fs.map Field.letter = roomText kind e) (hok : ∀ fld ∈ fs, fld.Ok)
    (hx : xs = fs.flatMap Field.bytes)
    (hxe : kind = 28 ∨ kind = 31 → Has xs 18 (Encodable.encode (T := Nat) e))
    (hQ : ∀ m' p', Grown m m' p p' → p' ≤ p + 2048 → Q (.returned ⟨Nat.toU256 1 :: s, m'⟩)) :
    Enter prog ctx 232 ⟨kind.toU256 :: d :: xs.length.toU256 :: o :: n :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hlen := roomText_length hk hk' he
  have hn : fs.length = (roomText kind e).length := by rw [← hfs, List.length_map]
  have eq {j : Nat} (hj : j < 256) : kind.toU256.eqCheck j.toU256 = yes (kind = j) :=
    yes_eq (by omega) (by omega)
  have eq' {j : Nat} (hj : j < 256) : j.toU256.eqCheck kind.toU256 = yes (j = kind) :=
    yes_eq (by omega) (by omega)
  -- The end: the fields are read, and no room action is a deposit.
  have last {M : Memory} {q L : Nat} (g : Grown m M p q) (hq : q ≤ p + 256)
      (hL : 128 ≤ L) (hLq : L + 32 + (roomText kind e).length ≤ q) (t : Text M L (roomText kind e)) :
      Enter prog ctx 65 ⟨xs.length.toU256 :: ret :: d :: kind.toU256 :: L.toU256 :: s, M⟩ Q := by
    refine roomWords_enter (fs := fs) h g.free hL (by omega) (by omega) (by rw [t.len, hn])
      (fun i hi => ?_) hok ?_ (by rw [hx]) fun m' p' g' hp' => ?_
    · rw [t.byte i (by omega), ← hfs, List.getD_eq_getElem _ _ (by rwa [List.length_map]),
        List.getElem_map]
    · rw [← hx]; exact List.take_length ..
    · steps_mem [code 63, eq', show ¬ 19 = kind by omega, yes_not, yes_eq_zero,
        not_false_eq_true]
      exact hQ m' p' (g.trans hf g') (by omega)
  steps_mem [code 232, kind_byte (show kind < 256 by omega), kind_byte' (show kind < 256 by omega), eq, eq',
    isRoom_enter (show kind < 256 by omega), hk, hk', show ¬ kind = 4 by omega, show ¬ kind = 14 by omega, show ¬ kind = 15 by omega, yes_eq_zero, not_true_eq_false, not_false_eq_true, and_self]
  refine actionText_enter hf (by omega) hk hk' fun m1 g1 t1 => ?_
  have at_words {q : St} : Ends prog ctx t_2ec6_c65 q Q ↔ Enter prog ctx 65 q Q :=
    (Enter.of (show prog[65]? = some t_2ec6_c65 from rfl)).symm
  by_cases hk2 : kind = 28 ∨ kind = 31
  · have hl : (roomText kind e).length = (actionText kind).length + (effectText e).length := by
      rw [roomText, ite_eq_left hk2, List.length_append]
    obtain ⟨h1, h2, h3⟩ := gather_uint h (hxe hk2) (by omega)
    obtain ⟨r1, r2, r3, _, r4⟩ := h.fitsAt h3
    have at_gather {q : St} : Ends prog ctx t_3268_c64 q Q ↔ Enter prog ctx 198 q Q :=
      (Enter.of (show prog[198]? = some t_3268_c64 from rfl)).symm
    simp only [Nat.reduceAdd] at r2 r4
    unfold wordOf at h1
    have fin {M : Memory} (g2 : Grown m1 M (p + 64) (p + 128)) (t2 : Text M (p + 64) (effectText e)) :
        Enter prog ctx 197 ⟨p.toU256 :: (p + 64).toU256 :: Nat.toU256 0x3299 ::
          ret :: d :: kind.toU256 :: xs.length.toU256 :: s, M⟩ (Then prog ctx t_3299_c64 Q) := by
      refine concat_enter (g1.trans hf g2).free (by omega)
        (t1.same g2.same h0 (by omega)) t2 h0 (by omega) (by omega) (by omega)
        fun M' q g3 hq hq' t3 => ?_
      steps [↓at_words]
      refine last ((g1.trans hf g2).trans hf g3) (by omega) (by omega) (by omega) ?_
      · rw [roomText, ite_eq_left hk2]; exact t3
    have read : Enter prog ctx 198 ⟨Bytes.toU256 (List.sliceD ctx.calldata (d.toNat + 18 + 1) 32 0) ::
        Nat.toU256 0 :: Nat.toU256 0 :: p.toU256 :: ret :: d :: kind.toU256 :: xs.length.toU256 :: s,
        m1⟩ Q := by
      refine (gather198 8 0 rfl).2 ?_
      rw [at_gather.symm]
      steps_mem [last_turn, h1]
      refine effectText_enter g1.free (by omega) he fun m2 g2 t2 => ?_
      have hne : ¬ (effectText e).length = 0 := effectText_some he
      steps_mem [t2.len, ite_eq_right hne]
      exact fin (g2.trans g1.free g2.free.extend) (t2.same (q := p + 128) Same.extend (by omega) (by omega))
    steps_mem [eq, eq', code 64, ↓at_words, yes_not, yes_eq_zero, r1, r2, r3, r4, h2, ↓at_gather]
    rcases hk2 with hk2 | hk2 <;> simp only [hk2, not_true_eq_false, not_false_eq_true, reduceIte,
      Nat.reduceEqDiff] <;> exact hk2 ▸ read
  · have h28 : ¬ kind = 28 := fun h => hk2 (.inl h)
    have h31 : ¬ kind = 31 := fun h => hk2 (.inr h)
    steps_mem [eq, eq', code 64, h28, h31, ↓at_words, yes_not, yes_eq_zero, not_true_eq_false,
      not_false_eq_true]
    have hr : roomText kind e = actionText kind := by rw [roomText, ite_eq_right hk2, List.append_nil]
    rw [hr] at last hlen
    exact last g1 (by omega) h0 (by omega) t1

end Knomosis.StepVMRoot
