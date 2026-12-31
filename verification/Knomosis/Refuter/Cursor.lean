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
  /-- The bytes. -/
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

/-- **`_skip`** of 32 bytes, at the end of `_amount`. -/
theorem skip32_ends (A : At m f c a xs p st) {x : U256}
    (h : ∀ M p' st', Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (takeR 32) st ((xs.drop p).take 32) st' → Q (.returned ⟨s, M⟩)) :
    Ends (prog im) ctx t_246d_c128 ⟨c.toU256 :: x :: ret :: s, m⟩ Q := by
  have := A.apart; have := A.clow; have := A.ctop; have := A.ftop; have := A.atop; have := A.place
  steps_in [t_246d_c128, A.pos, A.last]
  rw [minus_enter (by omega) (by omega)]
  steps_in [t_247d_c128, yes_not, yes_eq_zero, not_not, yes_gt (a := 32) (b := a + xs.length - (a + p)) (by omega) (by omega)]
  have B := (A.extend (b := c + 32) (k := 32)).extend (b := c) (k := 32)
  have T := B.takes (n := 32) (P := fun M => Q (.returned ⟨s, M⟩)) h
  have T' := (B.extend (b := c) (k := 32)).takes (n := 32) (P := fun M => Q (.returned ⟨s, M⟩)) h
  split
  · next g => steps_in [t_2486_c128, fn 163 t_239c_c163, t_239c_c163]; exact T.2 (by omega)
  · next g =>
    steps_in [t_248e_c128, A.pos, gt_zero (a := a + p) (b := a + p + 32) (by omega) (by omega), show a + p ≤ a + p + 32 by omega, t_249d_c128, fn 163 t_239c_c163, t_239c_c163]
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

theorem Out.bind {β γ : Type} {R : Rd β} {F : β → Rd γ} {v : β} {u : γ} {st st1 st2 : Option Bytes} (h : Out R st v st1) (h' : Out (F v) st1 u st2) :
    Out (R.bind F) st u st2 := by
  have e : st.bind (R.bind F) = (st.bind R).bind fun x => F x.1 x.2 := by cases st <;> rfl
  rcases st1 with _ | r1
  · rcases st2 with _ | r2
    · show _ = _
      rw [e, show st.bind R = none from h]; rfl
    · cases h'
  · rcases st2 with _ | r2
    · show _ = _
      rw [e, show st.bind R = _ from h]; exact h'
    · show _ = _
      rw [e, show st.bind R = _ from h]; exact h'

theorem Out.pure {β : Type} {v : β} : Out (Rd.pure v) st v st := by cases st <;> rfl

theorem Out.must {q : Prop} [Decidable q] (h : q) : Out (Rd.must q) st () st := by
  rcases st with _ | r
  · rfl
  · show Rd.must q r = _
    rw [Rd.must, ite_eq_left h]

theorem Out.mustn't {q : Prop} [Decidable q] (h : ¬ q) : Out (Rd.must q) st () none := by
  rcases st with _ | r
  · rfl
  · show Rd.must q r = _
    rw [Rd.must, ite_eq_right h]

/-- Nothing is read from nothing. -/
theorem Out.nothing {β : Type} {R : Rd β} {v : β} : Out R none v none := rfl

/-- The mask of the first `k` bytes of a word. -/
theorem testBit_top {k i : ℕ} (hk : k ≤ 32) (hi : i < 256) :
    (~~~(~~~(Nat.toU256 0) >>> (8 * k))).toNat.testBit i = decide (256 - 8 * k ≤ i) := by
  have h1 : (~~~(Nat.toU256 0)).toNat = 2 ^ 256 - 1 := by decide +kernel
  have h2 : (2 ^ 256 - 1) >>> (8 * k) = 2 ^ (256 - 8 * k) - 1 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    exact decide_eq_decide.2 (by omega)
  have h3 : 2 ^ 256 - 1 - (2 ^ (256 - 8 * k) - 1) = 2 ^ (256 - 8 * k) * (2 ^ (8 * k) - 1) := by
    rw [Nat.mul_sub, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have := Nat.two_pow_pos (256 - 8 * k)
    omega
  rw [U256.toNat_complement, U256.toNat_shiftRight, h1, h2, h3, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : 256 - 8 * k ≤ i
  · simp [h, show i - (256 - 8 * k) < 8 * k by omega]
  · simp [h]

/-- The first `k` bytes of a word, read as a number. -/
theorem kept (w : U256) {k : ℕ} (hk : k ≤ 32) :
    reverse ((~~~(~~~(Nat.toU256 0) >>> (8 * k))).and w) = (small (w.toBytes.take k)).toU256 := by
  refine eq_word (Nat.eq_of_testBit_eq fun j => ?_)
  have hw : w.toBytes.length = 32 := U256.length_toBytes w
  rw [small_testBit]
  by_cases hj : j < 256
  · rw [testBit_reverse _ _ hj, U256.toNat_and, Nat.testBit_and, testBit_top hk (by omega), List.getD_eq_getElem?_getD, List.getElem?_take]
    by_cases h : j / 8 < k
    · rw [ite_eq_left h, ← List.getD_eq_getElem?_getD, toBytes_getD _ (by omega), UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
        decide_eq_true (show 256 - 8 * k ≤ 8 * (31 - j / 8) + j % 8 by omega), decide_eq_true (show j % 8 < 8 by omega),
        show 248 - 8 * (j / 8) + j % 8 = 8 * (31 - j / 8) + j % 8 by omega]
    · rw [ite_eq_right h, decide_eq_false (show ¬ 256 - 8 * k ≤ 8 * (31 - j / 8) + j % 8 by omega)]
      simp
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))),
      List.getD_eq_default _ _ (by rw [List.length_take]; omega)]
    simp

/-- What the word at a cursor starts with. -/
theorem At.starts (A : At m f c a xs p st) {k : ℕ} (hk : k ≤ 32) (h : p + k ≤ xs.length) : (m.wordAt (a + p)).toBytes.take k = (xs.drop p).take k := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_take, List.getElem?_take]
  split
  · next hi =>
    have e := wordAt_getD m (a + p) (j := i) (by omega)
    rw [Nat.add_assoc, A.laid _ (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, toBytes_getElem? _ (by omega), List.getElem?_eq_getElem (by omega)] at e
    rw [toBytes_getElem? _ (by omega), List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
    exact congrArg some e
  · rfl

/-- What was read was there. -/
theorem At.room (A : At m f c a xs p st) {k : ℕ} {r : Bytes} (h : Out (takeR k) st ((xs.drop p).take k) (some r)) : p + k ≤ xs.length := by
  rcases st with _ | t
  · cases h
  · have e : takeR k t = _ := h
    rw [A.left t rfl, takeR] at e
    split at e
    · next g => rw [List.length_drop] at g; have := A.place; omega
    · cases e

/-- A number of `k` digits. -/
theorem At.digits (A : At m f c a xs p st) {k : ℕ} (hk : k ≤ 32) {st' : Option Bytes} (h : Out (takeR k) st ((xs.drop p).take k) st')
    (h' : 256 ^ (k - 1) ≤ small ((m.wordAt (a + p)).toBytes.take k)) : Out (digitsR k) st (small ((m.wordAt (a + p)).toBytes.take k)) st' := by
  refine h.bind ?_
  rcases st' with _ | r
  · exact .nothing
  · have hl := A.room h
    rw [A.starts hk hl] at h' ⊢
    exact (Out.must h').bind .pure

/-- One whose last digit is zero. -/
theorem At.digits_bad (A : At m f c a xs p st) {k : ℕ} (hk : k ≤ 32) {v : ℕ} (h : ¬ 256 ^ (k - 1) ≤ small ((m.wordAt (a + p)).toBytes.take k)) :
    Out (digitsR k) st v none := by
  rcases st with _ | t
  · rfl
  have := A.place
  by_cases hl : p + k ≤ xs.length
  · rw [A.starts hk hl] at h
    refine Out.bind (v := (xs.drop p).take k) (st1 := some ((xs.drop p).drop k)) ?_ ((Out.mustn't h).bind .nothing)
    show takeR k t = _
    rw [A.left t rfl, takeR, ite_eq_left (by rw [List.length_drop]; omega)]
  · refine Out.bind (v := []) (st1 := none) ?_ .nothing
    show takeR k t = _
    rw [A.left t rfl, takeR, ite_eq_right (by rw [List.length_drop]; omega)]

/-- A number with too many digits. -/
theorem bad_enter (A : At m f c a xs p st) {y : U256} (h : Q (.returned ⟨Nat.toU256 0 :: s, m.write (c + 64) (Nat.toU256 1).toBytes⟩)) :
    Enter (prog im) ctx 68 ⟨c.toU256 :: ret :: y :: s, m⟩ Q := by
  have := A.ctop; have := A.ftop
  steps_in [fn 68 t_23aa_c68, t_23aa_c68, Nat.add_comm 64 c]
  exact h

theorem no_enter {x y : U256} (h : Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter (prog im) ctx 69 ⟨x :: ret :: y :: s, m⟩ Q := by
  steps_in [fn 69 t_23b7_c69, t_23b7_c69]
  exact h

theorem small_kept_lt (w : U256) {k : ℕ} (hk : k ≤ 32) : small (w.toBytes.take k) < 256 ^ k := by
  have h := small_lt (w.toBytes.take k)
  rwa [List.length_take, U256.length_toBytes, Nat.min_eq_left hk] at h

/-- **The digits of a number**, how many being known. -/
theorem digits_ends (A : At m f c a xs p st) {k : ℕ} (h0 : 0 < k) (hk : k ≤ 32)
    (h : ∀ M p' st' v, v < 256 ^ k → Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (digitsR k) st v st' → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Ends (prog im) ctx t_2348_c122 ⟨c.toU256 :: ret :: k.toU256 :: s, m⟩ Q := by
  have := A.apart; have := A.clow; have := A.ctop; have := A.ftop; have := A.atop; have := A.place
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : ((k + 1).toU256 <<< 3).toNat = 8 * (k + 1) := by rw [word_shl (by omega), toNat_word (by omega), Nat.mul_comm]; omega
  have e2 : (k.toU256 <<< 3).toNat = 8 * k := by rw [word_shl (by omega), toNat_word (by omega)]; omega
  have hv := small_kept_lt (m.wordAt (a + p)) hk
  have hv' : 256 ^ (k + 1) ≤ 2 ^ 256 := by rw [show 256 = 2 ^ 8 by rfl, ← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hz : small ((m.wordAt (a + p)).toBytes.take (k + 1)) >>> (8 * k) = 0 ↔ ¬ 256 ^ (k + 1 - 1) ≤ small ((m.wordAt (a + p)).toBytes.take (k + 1)) := by
    have := Nat.pow_pos (n := k) (show 0 < 256 by omega)
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff, Nat.pow_mul, Nat.add_sub_cancel, show 2 ^ 8 = 256 by rfl]
    omega
  have B := (A.extend (b := c) (k := 32)).extend (b := a + p) (k := 32)
  steps_in [t_2348_c122, A.pos, t_0507_c122, t_235b_c122, fits (x := k + 1) (k := 253) (by omega) (by omega), e1, reverse_enter, kept _ hk,
    t_236c_c122, t_237a_c122, word_pred', gt_zero (a := k) (b := k + 1) (by omega) (by omega), show k ≤ k + 1 by omega, fits (x := k) (k := 253) (by omega) (by omega),
    t_238a_c122, e2, word_shr (Nat.lt_of_lt_of_le hv hv'), yes_zero (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (Nat.lt_of_lt_of_le hv hv')), yes_eq_zero, hz, not_not]
  split
  · next g =>
    steps_in [t_2398_c122]
    refine skip_enter B (by omega) fun M p' st' O2 A2 l2 h2 => ?_
    steps_in [t_239c_c122]
    exact h M p' st' _ hv O2 A2 l2 (A.digits hk h2 g)
  · next g =>
    steps_in [t_239e_c122, Nat.add_comm 64 c]
    have O3 : Only m (((m.extend c 32).extend (a + p) 32).write (c + 64) (Nat.toU256 1).toBytes) c 96 :=
      (only_word (by omega)).2 (only_extend.2 (only_extend.2 .refl))
    refine skip_enter B.spoiled (by omega) fun M p' st' O2 A2 l2 h2 => ?_
    steps_in [t_239c_c122]
    rcases st' with _ | r
    · exact h M p' none _ hv (O3.trans O2) A2 l2 (A.digits_bad hk g)
    · cases h2

/-- **`_short`** of at most 8 bytes. -/
theorem short8_enter (A : At m f c a xs p st)
    (h : ∀ M p' st' v, v < 256 ^ 8 → Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (shortR 8) st v st' → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter (prog im) ctx 122 ⟨c.toU256 :: ret :: s, m⟩ Q := by
  have := A.ctop; have := A.ftop
  steps_in [fn 122 t_232e_c122, t_232e_c122]
  refine byte_enter A fun M p1 st1 k hk O1 A1 l1 h1 => ?_
  steps_in [t_2338_c122, yes_not, yes_eq_zero, not_not]
  split
  swap
  · next h0 =>
    obtain rfl : k = 0 := by omega
    exact no_enter (h _ _ _ 0 (by omega) O1 A1 l1 (h1.bind .pure))
  next h0 =>
  steps_in [t_2340_c122, yes_not, yes_eq_zero, yes_gt (a := k) (b := 8) (by omega) (by omega)]
  split
  swap
  · next h2 =>
    refine bad_enter A1 (h _ _ _ 0 (by omega) (O1.trans ((only_word (by omega)).2 .refl)) A1.spoiled l1 (h1.bind ?_))
    rw [ite_eq_right h0]
    exact (Out.mustn't (by omega)).bind .nothing
  next h2 =>
  show Ends (prog im) ctx t_2348_c122 _ _
  refine digits_ends A1 (by omega) (by omega) fun M' p2 st2 v hv O2 A2 l2 h3 => ?_
  refine h M' p2 st2 v (hv.trans_le (Nat.pow_le_pow_right (by omega) (by omega))) (O1.trans O2) A2 (l1.trans l2) (h1.bind ?_)
  rw [ite_eq_right h0]
  exact (Out.must (by omega)).bind h3

/-- **`_short`** of at most 32 bytes. -/
theorem short32_enter (A : At m f c a xs p st)
    (h : ∀ M p' st' v, v < 256 ^ 32 → Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (shortR 32) st v st' → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter (prog im) ctx 146 ⟨c.toU256 :: ret :: s, m⟩ Q := by
  have := A.ctop; have := A.ftop
  steps_in [fn 146 t_23bd_c146, t_23bd_c146]
  refine byte_enter A fun M p1 st1 k hk O1 A1 l1 h1 => ?_
  steps_in [t_23c7_c146, yes_not, yes_eq_zero, not_not]
  split
  swap
  · next h0 =>
    obtain rfl : k = 0 := by omega
    exact no_enter (h _ _ _ 0 (by omega) O1 A1 l1 (h1.bind .pure))
  next h0 =>
  steps_in [t_23cf_c146, yes_not, yes_eq_zero, yes_gt (a := k) (b := 32) (by omega) (by omega)]
  split
  swap
  · next h2 =>
    refine bad_enter A1 (h _ _ _ 0 (by omega) (O1.trans ((only_word (by omega)).2 .refl)) A1.spoiled l1 (h1.bind ?_))
    rw [ite_eq_right h0]
    exact (Out.mustn't (by omega)).bind .nothing
  next h2 =>
  show Ends (prog im) ctx t_2348_c122 _ _
  refine digits_ends A1 (by omega) (by omega) fun M' p2 st2 v hv O2 A2 l2 h3 => ?_
  refine h M' p2 st2 v (hv.trans_le (Nat.pow_le_pow_right (by omega) (by omega))) (O1.trans O2) A2 (l1.trans l2) (h1.bind ?_)
  rw [ite_eq_right h0]
  exact (Out.must (by omega)).bind h3

/-- **`_short`** of at most `w` bytes. -/
theorem shortw_enter (A : At m f c a xs p st) {w : ℕ} (hw : w ≤ 32)
    (h : ∀ M p' st' v, v < 256 ^ w → Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (shortR w) st v st' → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter (prog im) ctx 147 ⟨c.toU256 :: w.toU256 :: ret :: s, m⟩ Q := by
  have := A.ctop; have := A.ftop
  steps_in [fn 147 t_23fb_c147, t_23fb_c147]
  refine byte_enter A fun M p1 st1 k hk O1 A1 l1 h1 => ?_
  steps_in [t_2407_c147, yes_not, yes_eq_zero, not_not]
  split
  swap
  · next h0 =>
    obtain rfl : k = 0 := by omega
    steps_in [t_2439_c147]
    exact h _ _ _ 0 (Nat.pow_pos (by omega)) O1 A1 l1 (h1.bind .pure)
  next h0 =>
  steps_in [t_240f_c147, yes_not, yes_eq_zero, yes_gt (a := k) (b := w) (by omega) (by omega)]
  split
  swap
  · next h2 =>
    refine bad_enter A1 (h _ _ _ 0 (Nat.pow_pos (by omega)) (O1.trans ((only_word (by omega)).2 .refl)) A1.spoiled l1 (h1.bind ?_))
    rw [ite_eq_right h0]
    exact (Out.mustn't (by omega)).bind .nothing
  next h2 =>
  show Ends (prog im) ctx t_2348_c122 _ _
  refine digits_ends A1 (by omega) (by omega) fun M' p2 st2 v hv O2 A2 l2 h3 => ?_
  refine h M' p2 st2 v (hv.trans_le (Nat.pow_le_pow_right (by omega) (by omega))) (O1.trans O2) A2 (l1.trans l2) (h1.bind ?_)
  rw [ite_eq_right h0]
  exact (Out.must (by omega)).bind h3

theorem At.num (A : At m f c a xs p st) {k : ℕ} (hk : k ≤ 32) {st' : Option Bytes} (h : Out (takeR k) st ((xs.drop p).take k) st') :
    Out (numR k) st (small ((m.wordAt (a + p)).toBytes.take k)) st' := by
  refine h.bind ?_
  rcases st' with _ | r
  · exact .nothing
  · rw [A.starts hk (A.room h)]
    exact .pure

/-- **`_item`** once its tag is read. -/
theorem num8_enter (A : At m f c a xs p st)
    (h : ∀ M p' st' v, v < 256 ^ 8 → Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (numR 8) st v st' → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter (prog im) ctx 85 ⟨ret :: c.toU256 :: s, m⟩ Q ∧ Ends (prog im) ctx t_2c1b_c130 ⟨ret :: c.toU256 :: s, m⟩ Q := by
  have := A.apart; have := A.clow; have := A.ctop; have := A.ftop; have := A.atop; have := A.place
  have B := (A.extend (b := c) (k := 32)).extend (b := a + p) (k := 32)
  have e : (Nat.toU256 1 <<< 64 - Nat.toU256 1) <<< 192 = ~~~(~~~(Nat.toU256 0) >>> (8 * 8)) := by decide +kernel
  constructor
  · steps_in [fn 85 t_2bdd_c85, t_2bdd_c85, A.pos, e, word_and_comm (m.wordAt (a + p)), reverse_enter, kept _ (show 8 ≤ 32 by omega), t_2bf7_c85]
    refine skip8_enter B fun M p' st' O2 A2 l2 h2 => ?_
    steps_in [t_239c_c85]
    exact h M p' st' _ (small_kept_lt _ (by omega)) O2 A2 l2 (A.num (by omega) h2)
  · steps_in [t_2c1b_c130, A.pos, e, word_and_comm (m.wordAt (a + p)), reverse_enter, kept _ (show 8 ≤ 32 by omega), t_2bf7_c130]
    refine skip8_enter B fun M p' st' O2 A2 l2 h2 => ?_
    steps_in [t_239c_c130]
    exact h M p' st' _ (small_kept_lt _ (by omega)) O2 A2 l2 (A.num (by omega) h2)

/-- **`_item`** of tag 0. -/
theorem item0_enter (A : At m f c a xs p st)
    (h : ∀ M p' st' v, v < 256 ^ 8 → Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (itemR 0 8) st v st' → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter (prog im) ctx 125 ⟨c.toU256 :: ret :: s, m⟩ Q := by
  have := A.ctop; have := A.ftop
  steps_in [fn 125 t_2bce_c125, t_2bce_c125]
  refine byte_enter A fun M p1 st1 k hk O1 A1 l1 h1 => ?_
  steps_in [t_2bd8_c125, fn 86 t_2bfd_c86, t_2bfd_c86, Nat.add_comm 64 c]
  split
  · next g =>
    refine (Enter.of (show (prog im)[85]? = some t_2bdd_c85 from rfl)).1 (num8_enter A1 fun M' p2 st2 v hv O2 A2 l2 h2 => ?_).1
    exact h _ _ _ v hv (O1.trans O2) A2 (l1.trans l2) (h1.bind ((Out.must g).bind h2))
  · next g =>
    refine (num8_enter A1.spoiled fun M' p2 st2 v hv O2 A2 l2 h2 => ?_).1
    exact h _ _ _ v hv ((O1.trans ((only_word (by omega)).2 .refl)).trans O2) A2 (l1.trans l2) (h1.bind ((Out.mustn't g).bind h2))

/-- **`_item`** of tag 4. -/
theorem item4_enter (A : At m f c a xs p st)
    (h : ∀ M p' st' v, v < 256 ^ 8 → Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (itemR 4 8) st v st' → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter (prog im) ctx 130 ⟨c.toU256 :: ret :: s, m⟩ Q := by
  have := A.ctop; have := A.ftop
  steps_in [fn 130 t_2c09_c130, t_2c09_c130]
  refine byte_enter A fun M p1 st1 k hk O1 A1 l1 h1 => ?_
  steps_in [t_2c15_c130, fn 86 t_2bfd_c86, t_2bfd_c86, Nat.add_comm 64 c]
  split
  · next g =>
    refine (num8_enter A1 fun M' p2 st2 v hv O2 A2 l2 h2 => ?_).2
    exact h _ _ _ v hv (O1.trans O2) A2 (l1.trans l2) (h1.bind ((Out.must g).bind h2))
  · next g =>
    refine (num8_enter A1.spoiled fun M' p2 st2 v hv O2 A2 l2 h2 => ?_).1
    exact h _ _ _ v hv ((O1.trans ((only_word (by omega)).2 .refl)).trans O2) A2 (l1.trans l2) (h1.bind ((Out.mustn't g).bind h2))

/-- Where a cursor stands after `k` bytes. -/
theorem At.after (A : At m f c a xs p st) {M : Memory} {k p' : ℕ} {st' : Option Bytes} (A' : At M f c a xs p' st') (h : Out (takeR k) st ((xs.drop p).take k) st')
    (hs : st'.isSome) : p' = p + k := by
  obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.1 hs
  have h1 := A.room h
  have h2 := congrArg List.length (A'.left r rfl)
  have h3 := A'.place
  rcases st with _ | t
  · cases h
  have e : takeR k t = _ := h
  rw [A.left t rfl, takeR, ite_eq_left (by rw [List.length_drop]; omega)] at e
  have h4 := congrArg List.length (congrArg Prod.snd (Option.some.inj e))
  dsimp only at h4
  rw [List.length_drop, List.length_drop] at h4
  rw [List.length_drop] at h2
  omega

/-- **`_amount`**. The caller finds its 32 bytes behind it. -/
theorem amount_enter (A : At m f c a xs p st)
    (h : ∀ M p' st' v, Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (itemR 6 32) st v st' →
      (st'.isSome → 32 ≤ p' ∧ v = small ((m.wordAt (a + (p' - 32))).toBytes.take 32)) → Q (.returned ⟨s, M⟩)) :
    Enter (prog im) ctx 128 ⟨c.toU256 :: ret :: s, m⟩ Q := by
  have := A.apart; have := A.clow; have := A.ctop; have := A.ftop; have := A.atop; have := A.place
  steps_in [fn 128 t_2d04_c128, t_2d04_c128]
  refine byte_enter A fun M p1 st1 k hk O1 A1 l1 h1 => ?_
  have := A1.place
  steps_in [t_2d13_c128]
  by_cases g : k = 6
  · rw [ite_eq_right (by rw [ite_eq_left g]; decide +kernel)]
    refine skip32_ends A1 fun M' p2 st2 O2 A2 l2 h2 => ?_
    refine h _ _ _ _ (O1.trans O2) A2 (l1.trans l2) (h1.bind ((Out.must g).bind (A1.num (Nat.le_refl _) h2))) fun hs => ?_
    have := A1.after A2 h2 hs
    have := A.alow; have := A1.room (Option.eq_some_of_isSome hs ▸ h2)
    exact ⟨by omega, by rw [show p2 - 32 = p1 by omega, O1.wordAt (b := a + p1) (by omega) (by omega)]⟩
  · rw [ite_eq_left (by rw [ite_eq_right g]; rfl)]
    steps_in [t_2d19_c128, Nat.add_comm 64 c]
    refine skip32_enter A1.spoiled fun M' p2 st2 O2 A2 l2 h2 => ?_
    steps_in [t_239c_c128]
    rcases st2 with _ | r
    · exact h _ _ _ 0 ((O1.trans ((only_word (by omega)).2 .refl)).trans O2) A2 (l1.trans l2) (h1.bind ((Out.mustn't g).bind .nothing)) nofun
    · cases h2

end Knomosis.Refuter
