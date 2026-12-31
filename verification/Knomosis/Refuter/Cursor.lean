-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Refuter.Functions

/-!
Knomosis.Refuter.Cursor: how the refuter reads bytes in memory one after the
other (`SlotReader.Cursor`), and that it reads no more than there are (MV.2d).
-/

namespace Knomosis.Refuter

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisRefuter
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known reverse_enter next_enter item_enter

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256}

/-- **A cursor** at `c`, in the bytes `xs` that are in memory from `a` on: it stands at the `p`th. What is left to
read is `st`, or nothing was right before. -/
structure At (m : Memory) (f c a : ℕ) (xs : Bytes) (p : ℕ) (st : Option Bytes) : Prop where
  clow : 128 ≤ c
  ctop : c + 96 ≤ f
  alow : 128 ≤ a
  atop : a + xs.length + 32 ≤ f
  apart : c + 96 ≤ a ∨ a + xs.length + 32 ≤ c
  ftop : f < 2 ^ 64
  place : p ≤ xs.length
  left : ∀ r, st = some r → r = xs.drop p
  pos : m.wordAt c = (a + p).toU256
  last : m.wordAt (c + 32) = (a + xs.length).toU256
  bad : m.wordAt (c + 64) = if st.isNone then Nat.toU256 1 else Nat.toU256 0
  laid : Laid m a xs

variable {f c a p : ℕ} {xs : Bytes} {st : Option Bytes}

theorem At.same (A : At m f c a xs p st) (h : Same m m' c 96) (h' : Same m m' a xs.length) : At m' f c a xs p st :=
  { A with
    pos := (h.wordAt (by omega) (by omega)).trans A.pos
    last := (h.wordAt (by omega) (by omega)).trans A.last
    bad := (h.wordAt (by omega) (by omega)).trans A.bad
    laid := A.laid.same h' }

theorem At.extend {b k : ℕ} (A : At m f c a xs p st) : At (m.extend b k) f c a xs p st := A.same Same.extend Same.extend

/-- It moved on. -/
theorem At.took (A : At m f c a xs p st) {n : ℕ} (h : p + n ≤ xs.length) : At (m.write c (a + (p + n)).toU256.toBytes) f c a xs (p + n) (st.map (·.drop n)) := by
  have := A.apart; have := A.clow; have := A.ctop; have := A.ftop; have := A.atop
  refine { A with place := h, left := fun r hr => ?_, pos := wordAt_same rfl, last := ?_, bad := ?_, laid := ?_ }
  · obtain ⟨t, rfl, rfl⟩ := Option.map_eq_some_iff.1 hr
    rw [A.left t rfl, List.drop_drop]
  · rw [wordAt_other (by omega)]; exact A.last
  · rw [wordAt_other (by omega), Option.isNone_map]; exact A.bad
  · refine A.laid.same (Same.word (by omega))

/-- Something was not right. -/
theorem At.spoiled (A : At m f c a xs p st) : At (m.write (c + 64) (Nat.toU256 1).toBytes) f c a xs p none := by
  have := A.apart; have := A.clow; have := A.ctop; have := A.ftop; have := A.atop
  refine { A with left := nofun, pos := ?_, last := ?_, bad := wordAt_same rfl, laid := ?_ }
  · rw [wordAt_other (by omega)]; exact A.pos
  · rw [wordAt_other (by omega)]; exact A.last
  · refine A.laid.same (Same.word (by omega))

/-- What a reader made of `st`: the value `v`, with `st'` left. -/
def Out {β : Type} (R : Rd β) (st : Option Bytes) (v : β) : Option Bytes → Prop
  | some r => st.bind R = some (v, r)
  | none => st.bind R = none

/-- **`n` bytes on**, or a mark that there are not as many. -/
theorem At.takes (A : At m f c a xs p st) {n : ℕ} {P : Memory → Prop}
    (h : ∀ M p' st', Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (takeR n) st ((xs.drop p).take n) st' → P M) :
    (p + n ≤ xs.length → P (m.write c (a + (p + n)).toU256.toBytes)) ∧ (xs.length < p + n → P (m.write (c + 64) (Nat.toU256 1).toBytes)) := by
  have := A.place
  refine ⟨fun hn => h _ _ _ ((only_word (by omega)).2 .refl) (A.took hn) (Nat.le_add_right ..) ?_, fun hn => h _ _ _ ((only_word (by omega)).2 .refl) A.spoiled (Nat.le_refl _) ?_⟩
  · rcases st with _ | r
    · rfl
    · have := A.left r rfl
      subst this
      show takeR n _ = _
      rw [takeR, ite_eq_left (by rw [List.length_drop]; omega)]
  · rcases st with _ | r
    · rfl
    · have := A.left r rfl
      subst this
      show takeR n _ = _
      rw [takeR, ite_eq_right (by rw [List.length_drop]; omega)]

theorem skip_enter (A : At m f c a xs p st) {n : ℕ} (hn : n < 2 ^ 64)
    (h : ∀ M p' st', Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (takeR n) st ((xs.drop p).take n) st' → Q (.returned ⟨s, M⟩)) :
    Enter (prog im) ctx 148 ⟨c.toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  have := A.apart; have := A.clow; have := A.ctop; have := A.ftop; have := A.atop; have := A.place
  steps_in [fn 148 t_24d1_c148, t_24d1_c148, A.pos, A.last]
  rw [minus_enter (by omega) (by omega)]
  steps_in [t_24e2_c148, yes_not, yes_eq_zero, not_not, yes_gt (a := n) (b := a + xs.length - (a + p)) (by omega) (by omega)]
  have B := (A.extend (b := c + 32) (k := 32)).extend (b := c) (k := 32)
  have T := B.takes (n := n) h
  have T' := (B.extend (b := c) (k := 32)).takes (n := n) h
  split
  · next g => steps_in [t_24ea_c148]; exact T.2 (by omega)
  · next g => 
    steps_in [t_24f3_c148, A.pos]
    rw [sum_enter (by omega)]
    steps_in [t_24fe_c148]
    rw [Nat.add_assoc]; exact T'.1 (by omega)

/-- **`_skip`** of 32 bytes. -/
theorem skip32_enter (A : At m f c a xs p st)
    (h : ∀ M p' st', Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (takeR 32) st ((xs.drop p).take 32) st' → Q (.returned ⟨s, M⟩)) :
    Enter (prog im) ctx 144 ⟨c.toU256 :: ret :: s, m⟩ Q := by
  have := A.apart; have := A.clow; have := A.ctop; have := A.ftop; have := A.atop; have := A.place
  steps_in [fn 144 t_246d_c144, t_246d_c144, A.pos, A.last]
  rw [minus_enter (by omega) (by omega)]
  steps_in [t_247d_c144, yes_not, yes_eq_zero, not_not, yes_gt (a := 32) (b := a + xs.length - (a + p)) (by omega) (by omega)]
  have B := (A.extend (b := c + 32) (k := 32)).extend (b := c) (k := 32)
  have T := B.takes (n := 32) (P := fun M => Q (.returned ⟨s, M⟩)) h
  have T' := (B.extend (b := c) (k := 32)).takes (n := 32) (P := fun M => Q (.returned ⟨s, M⟩)) h
  split
  · next g => steps_in [t_2486_c144]; exact T.2 (by omega)
  · next g =>
    steps_in [t_248e_c144, A.pos, gt_zero (a := a + p) (b := a + p + 32) (by omega) (by omega), show a + p ≤ a + p + 32 by omega, t_249d_c144]
    rw [Nat.add_assoc]; exact T'.1 (by omega)

/-- **`_skip`** of 8 bytes. -/
theorem skip8_enter (A : At m f c a xs p st)
    (h : ∀ M p' st', Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (takeR 8) st ((xs.drop p).take 8) st' → Q (.returned ⟨s, M⟩)) :
    Enter (prog im) ctx 157 ⟨c.toU256 :: ret :: s, m⟩ Q := by
  have := A.apart; have := A.clow; have := A.ctop; have := A.ftop; have := A.atop; have := A.place
  steps_in [fn 157 t_249f_c157, t_249f_c157, A.pos, A.last]
  rw [minus_enter (by omega) (by omega)]
  steps_in [t_24af_c157, yes_not, yes_eq_zero, not_not, yes_gt (a := 8) (b := a + xs.length - (a + p)) (by omega) (by omega)]
  have B := (A.extend (b := c + 32) (k := 32)).extend (b := c) (k := 32)
  have T := B.takes (n := 8) (P := fun M => Q (.returned ⟨s, M⟩)) h
  have T' := (B.extend (b := c) (k := 32)).takes (n := 8) (P := fun M => Q (.returned ⟨s, M⟩)) h
  split
  · next g => steps_in [t_24b8_c157]; exact T.2 (by omega)
  · next g =>
    steps_in [t_24c0_c157, A.pos, gt_zero (a := a + p) (b := a + p + 8) (by omega) (by omega), show a + p ≤ a + p + 8 by omega, t_24cf_c157]
    rw [Nat.add_assoc]; exact T'.1 (by omega)

/-- The next byte, as the abstract reader has it. -/
theorem At.head (A : At m f c a xs p st) {st' : Option Bytes} (h : Out (takeR 1) st ((xs.drop p).take 1) st') :
    Out byteR st (m.byteAt (a + p)).toNat st' := by
  rcases st with _ | r
  · rcases st' with _ | r'
    · rfl
    · cases h
  have e := A.left r rfl
  subst e
  rcases hd : xs.drop p with _ | ⟨b, t⟩
  · rw [hd] at h
    rcases st' with _ | r'
    · rfl
    · cases h
  rw [hd] at h
  rcases st' with _ | r'
  · cases h
  cases h
  have hl : p < xs.length := by
    have := congrArg List.length hd
    rw [List.length_drop, List.length_cons] at this; omega
  have hb : m.byteAt (a + p) = b := by
    rw [A.laid _ hl, List.getD_eq_getElem?_getD, ← Nat.add_zero p, ← List.getElem?_drop, hd]; rfl
  rw [hb]; rfl

/-- **`_byte`**: the next byte. -/
theorem byte_enter (A : At m f c a xs p st)
    (h : ∀ M p' st' v, v < 256 → Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out byteR st v st' → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter (prog im) ctx 121 ⟨c.toU256 :: ret :: s, m⟩ Q := by
  have := A.apart; have := A.clow; have := A.ctop; have := A.ftop; have := A.atop; have := A.place
  have w : ∀ {M' M b k}, Only (Memory.extend M' b k) M c 96 → Only M' M c 96 := fun h => h
  have v0 : m.wordAt (a + p) >>> 248 = (m.byteAt (a + p)).toNat.toU256 := by
    refine eq_word ?_
    rw [U256.toNat_shiftRight, word_top, wordAt_getD _ _ (by omega), Nat.add_zero]
  have B := (((A.extend (b := c) (k := 32)).extend (b := a + p) (k := 32)).extend (b := c + 32) (k := 32)).extend (b := c) (k := 32)
  have K : ∀ M p' st', Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (takeR 1) st ((xs.drop p).take 1) st' →
      Q (.returned ⟨(m.byteAt (a + p)).toNat.toU256 :: s, M⟩) := fun M p' st' h1 h2 h3 h4 =>
    h M p' st' (m.byteAt (a + p)).toNat (UInt8.toNat_lt (m.byteAt (a + p))) h1 h2 h3 (A.head h4)
  have T := B.takes (n := 1) (P := fun M => Q (.returned ⟨(m.byteAt (a + p)).toNat.toU256 :: s, M⟩))
    fun M p' st' h1 => K M p' st' (w (w (w (w h1))))
  have T' := (B.extend (b := c) (k := 32)).takes (n := 1) (P := fun M => Q (.returned ⟨(m.byteAt (a + p)).toNat.toU256 :: s, M⟩))
    fun M p' st' h1 => K M p' st' (w (w (w (w (w h1)))))
  steps_in [fn 121 t_2502_c121, t_2502_c121, A.pos, A.last]
  rw [minus_enter (by omega) (by omega)]
  steps_in [t_251a_c121, yes_not, yes_eq_zero, not_not, yes_gt (a := 1) (b := a + xs.length - (a + p)) (by omega) (by omega), v0]
  split
  · next g => steps_in [t_2523_c121]; exact T.2 (by omega)
  · next g =>
    steps_in [t_252b_c121, A.pos, gt_zero (a := a + p) (b := a + p + 1) (by omega) (by omega), show a + p ≤ a + p + 1 by omega, t_253a_c121]
    rw [Nat.add_assoc]; exact T'.1 (by omega)

end Knomosis.Refuter
