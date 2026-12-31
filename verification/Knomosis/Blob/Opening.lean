-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Arrays

/-!
Knomosis.Blob.Opening: `CellOpening.verify` answers as `Opens` says (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {s : List U256} {m : Memory} {o : Bytes} {first cells at' len : ℕ} {code : ByteArray}
  {answers : U256 → Bytes → Option Bytes → Prop} {pre : Precompiles} {Q0 Q1 Q2 Q3 Q4 : Res → Prop}

/-- The precompiled contracts' answers: each is what `pre` says, none is too long, and a SHA-256 has 32 bytes. -/
def Precompiled (answers : U256 → Bytes → Option Bytes → Prop) (pre : Precompiles) : Prop :=
  ∀ t i o, answers t i (some o) → pre t i = some o ∧ o.length < 2 ^ 40 ∧ (t = Nat.toU256 2 → o.length = 32)

/-- **The opening's check**: it says yes to an opening, and only to one. -/
theorem verify_enter {content ret : U256} (hn : ctx.answer = none) (P : Placed im ctx code) (hA : Precompiled answers pre)
    (a4 : Asking (prog im) ctx answers Q4 Q3) (a3 : Asking (prog im) ctx answers Q3 Q2) (a2 : Asking (prog im) ctx answers Q2 Q1)
    (a1 : Asking (prog im) ctx answers Q1 Q0) (n1 : ∀ r, Q0 r → Q1 r) (n2 : ∀ r, Q1 r → Q2 r) (n3 : ∀ r, Q2 r → Q3 r) (n4 : ∀ r, Q3 r → Q4 r)
    (hf : m.wordAt 64 = Nat.toU256 384) (hz : m.wordAt 96 = 0) (hc : cells < 2 ^ 256) (hx : first < 2 ^ 256)
    (ho : o = ctx.calldata.sliceD at' len 0) (hd : at' + len ≤ ctx.calldata.length) (hs : ctx.calldata.length < 2 ^ 64)
    (hK : keccakBytes (commitmentX o) = keccakBytes (List.replicate 48 0) → commitmentX o = List.replicate 48 0)
    (good : Opens o first cells pre code content → ∀ M f', M.wordAt 64 = Nat.toU256 f' → f' < 2 ^ 63 → Q0 (.returned ⟨Nat.toU256 1 :: s, M⟩))
    (bad : ¬ Opens o first cells pre code content ∨ (∃ t i, answers t i none) → (∀ M, Q0 (.returned ⟨Nat.toU256 0 :: s, M⟩)) ∧ ∀ z, Q0 (.reverted z)) :
    Enter (prog im) ctx 22 ⟨(Nat.toU256 1 <<< 160 - Nat.toU256 1).and (im 0) :: content :: first.toU256 :: cells.toU256 :: at'.toU256 :: len.toU256 :: ret :: s, m⟩ Q4 := by
  have hl : o.length = len := by rw [ho, sliceD_eq_map, List.length_map, List.length_range]
  have n3' : ∀ r, Q0 r → Q3 r := fun r h => n3 r (n2 r (n1 r h))
  refine numbers_enter hc hx (by omega) (fun h M => n4 _ (n3' _ ((bad (.inl fun O => h ⟨O.some, O.data, hl ▸ O.length⟩)).1 M))) fun c1 c2 c3 M h1 B => ?_
  refine commitment_ends B ((h1.wordAt (by decide) (by decide)).trans hf) ho (by omega) hd hs hK fun M2 f h2 h3 h4 h5 h6 h7 => ?_
  have hz2 : M2.wordAt 96 = 0 := (h7.wordAt (by decide) (by decide)).trans ((h1.wordAt (by decide) (by decide)).trans hz)
  have B2 := B.same h7
  refine hash_ends hn a4 h4 h2 h3 h5 h6 ?_ (fun t i o h => ⟨(hA t i o h).1, (hA t i o h).2.2⟩)
    (fun h M => n3' _ ((bad (.inl fun O => h O.hash)).1 M)) (fun h z => n3' _ ((bad (.inr h)).2 z)) fun hh M3 h8 => ?_
  · have hX : (commitmentX o).length = 48 := by rw [commitmentX, sliceD_eq_map, List.length_map, List.length_range]
    rw [compressed, List.length_cons, List.length_tail, hX]
  refine seed_ends (B2.same (h8.part (by decide) (by omega))) ((h8.wordAt (by decide) (by omega)).trans h4) h2 h3 ho (by omega) c3 (by omega) fun M4 e1 e2 e3 B4 => ?_
  refine arrays_ends P B4 e1 e2 (by omega) (by omega) (by omega) (e3.trans ((h8.wordAt (by decide) (by omega)).trans hz2)) hs fun M5 H => ?_
  have hW : (Work.mk len at' cells ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and (im 0)) (f + len + 64)).stop = f + len + 64 + 13536 + 320 * cells := rfl
  refine cells_enter (W := ⟨len, at', cells, _, f + len + 64⟩) P ho c2 c3 (by show at' + len < _; omega) (fun h M => ?_) (fun h M6 f6 h9 H6 => ?_) cells 0 M5 _ (Nat.zero_add _)
    (fun j hj => absurd hj (Nat.not_lt_zero j)) (Nat.le_refl _) H
  · exact n3' _ ((bad (.inl fun O => h O.scalars)).1 M)
  refine sums_ends P ho c3 (by show at' + len < _; omega) H6 h9 (by omega) rfl a3 a2 a1 n1 n2 (fun t i o h => ⟨(hA t i o h).1, (hA t i o h).2.1⟩) (fun h' => ?_) fun h' => ?_
  · exact good ⟨c1, c2, hl.trans c3, hh, h, h'⟩
  · exact bad (h'.imp (fun h O => h O.pairing) id)

end Knomosis.Blob
