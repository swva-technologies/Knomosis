-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.LawGate.Loop
import Knomosis.StepLaws.Answer
import Knomosis.StepLaws.Room

/-!
Knomosis.LawGate.Ending: what `KnomosisLawGate` does once it has read the
cells: one of its two rules runs, and its answer is written (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel.Encoding LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret : U256} {f W C : Nat}
  {k signer pos n q : Nat} {xs : Bytes} {cs : Nat → Raw × Bytes} {room : Prop} [Decidable room] {P : Nat → Nat} {v : Nat → Bytes}

set_option maxRecDepth 8000 in
/-- **After the last cell** the rule of the action's kind decides, and its verdict stands beside the flag that everything fitted. -/
theorem rule_enter (h : Question ctx k xs signer pos cs n room) (hk : k < 256) (hpos : pos < 2 ^ 64) (hs : signer < 2 ^ 64)
    (enact : k = 31 → Enter prog ctx 62 ⟨Nat.toU256 128 :: W.toU256 :: Nat.toU256 420 :: xs.length.toU256 :: (turnOf pos).toNat.toU256 ::
      Nat.toU256 806 :: Nat.toU256 128 :: ret :: Nat.toU256 1 :: s, m⟩ (Then prog ctx t_0326_c70 Q))
    (run : k ≠ 31 → Enter prog ctx 63 ⟨Nat.toU256 128 :: W.toU256 :: k.toU256 :: q.toU256 :: signer.toU256 :: (turnOf pos).toNat.toU256 ::
      (cellsAt xs.length).toU256 :: n.toU256 :: Nat.toU256 806 :: Nat.toU256 128 :: ret :: Nat.toU256 1 :: s, m⟩ (Then prog ctx t_0326_c70 Q)) :
    Enter prog ctx 70 ⟨n.toU256 :: asked xs.length n pos W q ret s, m⟩ Q := by
  have e : k.toU256.and (Nat.toU256 255) = k.toU256 := kind_byte' hk
  have e' : (Nat.toU256 255).and k.toU256 = k.toU256 := kind_byte hk
  have lt : (Nat.toU256 n).ltCheck (Nat.toU256 n) = 0 := by rw [U256.ltCheck_eq_zero_iff]; exact lt_irrefl _
  have t := turn_word hpos
  have sg : Bytes.toU256 (ctx.calldata.sliceD 196 32 0) = signer.toU256 := h.signer
  have tl : (turnOf pos).toNat < 2 ^ 64 := (turnOf pos).toNat_lt
  refine (code 70).2 ?_
  steps [asked, lt, byte_enter h.kind (by decide) hk]
  rw [ite_eq_left trivial]
  by_cases h31 : k = 31
  · subst h31
    steps [e, e', action_string h, t, low64 tl, low64' tl]
    rw [ite_eq_left (by decide +kernel)]
    exact enact rfl
  · steps [e, e', t, low64 tl, low64' tl, Nat.toU256_add_toU256, Nat.reduceAdd, toNat_word (show 196 < 2 ^ 256 by decide), sg, low64 hs, low64' hs]
    rw [ite_eq_right (by rw [sub_eq_zero_iff]; exact fun h => h31 ((word_inj (Nat.lt_trans hk (by decide)) (by decide)).1 h)), ite_eq_left ((sub_eq_zero_iff ..).2 rfl)]
    exact run h31

/-- The verdict is handed back with the place of the values. -/
theorem judged {w a : U256} (h : Q (.returned ⟨Nat.toU256 128 :: w :: a :: s, m⟩)) : Then prog ctx t_0326_c70 Q (.returned ⟨w :: Nat.toU256 128 :: ret :: a :: s, m⟩) := by
  steps []
  exact h

/-- **The answer.** -/
theorem answer_enter {E ok : Prop} [Decidable E] [Decidable ok] (t : Table m f C P v) (hf : f < 2 ^ 40) (hv : ∀ i < 16, (v i).length < 2 ^ 34)
    (hQ : (reply E ok v).length < 2 ^ 40 → Q (.finished (reply E ok v))) :
    Then prog ctx t_00b4_c0 Q (.returned ⟨C.toU256 :: yes ok :: yes E :: s, m⟩) := by
  have hlen : (reply E ok v).length < 2 ^ 40 := by
    have sum : ∀ i ≤ 16, (itemBytes (fun j => bytesArg (v j)) i).length ≤ 2 ^ 35 * i := by
      intro i hi
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have := hv i (by omega)
        have := ih (by omega)
        rw [itemBytes_succ, List.length_append, bytesArg_length]
        omega
    have := sum 16 (Nat.le_refl _)
    rw [reply_length]; omega
  replace hQ := hQ hlen
  have at54 {q : St} : Ends prog ctx t_00da_c0 q Q ↔ Enter prog ctx 54 q Q := (code 54).symm
  steps_mem [t.free.ptr, ↓at54, yes_not, not_not]
  have hi : (itemBytes (fun j => bytesArg (v j)) 0).length = 0 := rfl
  refine Iff.mpr as_laws (hand_enter hv hf t.ptr t.low t.high t.held hQ 16 0 0 _ rfl rfl (Nat.zero_le _) ?_ ⟨?_, nofun⟩)
  · have := t.low; have := t.high; untouched
  refine .append (by wrote) ?_
  rw [U256.length_toBytes]
  refine .append (by wrote) ?_
  rw [U256.length_toBytes]
  exact .append .put nofun

end Knomosis.LawGate
