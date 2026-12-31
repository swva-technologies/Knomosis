-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Refuter.Cursor
import Knomosis.Refuter.Room
import Knomosis.StepLaws.Letters

/-!
Knomosis.Refuter.Items: how the refuter reads a list of
fields through, which are in CBE already (MV.2d).
-/

namespace Knomosis.Refuter

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisRefuter
open Knomosis.StepVMRoot hiding prog code amount_enter
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known reverse_enter next_enter item_enter

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f c a p : ℕ} {xs : Bytes} {st : Option Bytes}

/-! ### The readers -/

/-- A string of `k` bytes with its head. -/
def stringR (k : ℕ) : Rd Bytes := (itemR 2 8).bind fun n => (Rd.must (n = k)).bind fun _ => takeR k

/-- An encoded field with this letter. -/
def fieldR (ℓ : UInt8) : Rd StepLaws.Field :=
  if ℓ = 0x6d then (itemR 6 32).bind fun v => Rd.pure (.amount v)
  else if ℓ = 0x6c then (itemR 6 32).bind fun v => (Rd.must (v < 2 ^ 112)).bind fun _ => Rd.pure (.small v)
  else if ℓ = 0x68 then (stringR 32).bind fun ys => Rd.pure (.hash ys)
  else if ℓ = 0x61 then (stringR 20).bind fun ys => Rd.pure (.address ys)
  else if ℓ = 0x62 then (itemR 0 8).bind fun v => (Rd.must (v < 2)).bind fun _ => Rd.pure (.flag v)
  else if ℓ = 0x63 then (itemR 0 8).bind fun v => (Rd.must (v < 3)).bind fun _ => Rd.pure (.third v)
  else if ℓ = 0x74 then (itemR 0 8).bind fun v => Rd.pure (.tag v)
  else (itemR 0 8).bind fun v => Rd.pure (.num v)

/-- Encoded fields with these letters. -/
def fieldsR : List UInt8 → Rd (List StepLaws.Field)
  | [] => Rd.pure []
  | ℓ :: ls => (fieldR ℓ).bind fun x => (fieldsR ls).bind fun r => Rd.pure (x :: r)

/-! ### The loop -/

/-- A letter as the first byte of a word. -/
theorem letter_word (ℓ : UInt8) : (ℓ.toU256 <<< 248).toNat = ℓ.toNat * 2 ^ 248 := by
  rw [U256.toNat_shiftLeft, UInt8.toNat_toU256, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right ℓ.toNat_lt (Nat.two_pow_pos 248)) (Nat.pow_add 2 8 248).symm

/-- Two of them are the same only for the same letter. -/
theorem letter_inj {ℓ y : UInt8} : ℓ.toU256 <<< 248 = y.toU256 <<< 248 ↔ ℓ = y := by
  refine ⟨fun h => UInt8.toNat_inj.1 ?_, fun h => h ▸ rfl⟩
  have h := congrArg U256.toNat h
  rw [letter_word, letter_word] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 248) h

/-- How the code tells one letter from another. -/
theorem letter_is (ℓ y : UInt8) {w : U256} (hw : w = y.toU256 <<< 248) :
    (ℓ.toU256 <<< 248 - w = 0 ↔ ℓ.toNat = y.toNat) ∧ (ℓ.toU256 <<< 248).eqCheck w = StepVMRoot.yes (ℓ.toNat = y.toNat) := by
  subst hw
  simp only [UInt8.toNat_inj]
  refine ⟨sub_eq_zero_iff.trans letter_inj, ?_⟩
  by_cases h : ℓ = y
  · subst h
    rw [U256.eqCheck, ite_eq_left rfl, StepVMRoot.yes, ite_eq_left rfl]; rfl
  · rw [U256.eqCheck, ite_eq_right (fun e => h (letter_inj.1 e)), StepVMRoot.yes, ite_eq_right h]; rfl

/-- The letters of the room actions' fields. -/
def roomLetters : List UInt8 := [0x75, 0x62, 0x63, 0x74, 0x6d, 0x6c, 0x68, 0x61]

/-- **A string of `n` bytes**: its head, and then the bytes. -/
theorem string_ends (A : At m f c a xs p st) {n i : ℕ} {l : U256} (hn : n < 2 ^ 64) (hi : i < 2 ^ 64)
    (h : ∀ M p' st' ys, Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (stringR n) st ys st' →
      Enter (prog im) ctx 156 ⟨(i + 1).toU256 :: l :: ret :: c.toU256 :: s, M⟩ Q) :
    Ends (prog im) ctx t_2b02_c79 ⟨n.toU256 :: Nat.toU256 10957 :: i.toU256 :: Nat.toU256 1 :: l :: ret :: c.toU256 :: s, m⟩ Q := by
  have := A.ctop; have := A.clow; have := A.ftop; have := A.alow; have := A.atop
  steps_in [t_2b02_c79]
  refine byte_enter A fun M1 p1 st1 k hk O1 A1 l1 h1 => ?_
  have tail {M : Memory} {st2 : Option Bytes} (O : Only m M c 96) (A2 : At M f c a xs p1 st2)
      (h2 : ∀ {v st3}, Out (numR 8) st2 v st3 → Out (itemR 2 8) st v st3) :
      Ends (prog im) ctx t_2b13_c80 ⟨n.toU256 :: Nat.toU256 10957 :: i.toU256 :: Nat.toU256 1 :: l :: ret :: c.toU256 :: s, M⟩ Q := by
    have := A2.place
    have B := (A2.extend (b := c) (k := 32)).extend (b := a + p1) (k := 32)
    have e : (Nat.toU256 1 <<< 64 - Nat.toU256 1) <<< 192 = ~~~(~~~(Nat.toU256 0) >>> (8 * 8)) := by decide +kernel
    steps_in [t_2b13_c80, A2.pos, e, word_and_comm (M.wordAt (a + p1)), reverse_enter, kept _ (show 8 ≤ 32 by omega), t_2b2b_c80]
    refine skip8_enter B fun M' p2 st3 O2 A3 l2 h3 => ?_
    have hv := small_kept_lt (M.wordAt (a + p1)) (show 8 ≤ 32 by omega)
    have h4 := h2 (A2.num (by omega) h3)
    steps_in [t_2b34_c80, word_sub_eq_zero]
    split
    · next g =>
      steps_in [fn 81 t_2b3a_c81, t_2b3a_c81]
      refine skip_enter A3 hn fun M'' p3 st4 O3 A4 l3 h5 => ?_
      steps_in [t_2acd_c77, t_2a8b_c76, fn 76 t_2a8b_c76]
      exact h M'' p3 st4 _ ((O.trans O2).trans O3) A4 (l1.trans (l2.trans l3)) (h4.bind ((Out.must g).bind h5))
    · next g =>
      steps_in [t_2b40_c80, fn 81 t_2b3a_c81, t_2b3a_c81]
      refine skip_enter A3.spoiled hn fun M'' p3 st4 O3 A4 l3 h5 => ?_
      steps_in [t_2acd_c77, t_2a8b_c76, fn 76 t_2a8b_c76]
      exact h M'' p3 st4 _ (((O.trans O2).trans ((only_word (by omega)).2 .refl)).trans O3) A4 (l1.trans (l2.trans l3)) (h4.bind ((Out.mustn't g).bind h5))
  steps_in [t_2b0d_c79, fn 80 t_2b13_c80, t_2b4b_c79]
  split
  · next g => exact tail O1 A1 fun h2 => h1.bind ((Out.must g).bind h2)
  · next g => exact tail (O1.trans ((only_word (by omega)).2 .refl)) A1.spoiled fun h2 => h1.bind ((Out.mustn't g).bind h2)

/-- A word reversed, as the number its bytes are. -/
theorem whole_word (w : U256) : reverse w = (small (w.toBytes.take 32)).toU256 := by
  rw [← kept w (Nat.le_refl 32)]
  congr 1
  refine U256.toNat_inj _ _ ?_
  rw [U256.toNat_and, show (~~~(~~~(Nat.toU256 0) >>> (8 * 32))).toNat = 2 ^ 256 - 1 by decide +kernel, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt w.toNat_lt]

/-- 32 less, as the compiler writes it. -/
theorem less_word {x : ℕ} (h : 32 ≤ x) (hx : x < 2 ^ 256) : x.toU256 + ~~~(Nat.toU256 31) = (x - 32).toU256 := by
  refine eq_word ?_
  rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add, toNat_word hx, toNat_word (by omega), Nat.lowBits_eq]
  omega

/-- **One field.** -/
theorem field_ends (A : At m f c a xs p st) {ℓ : UInt8} {i : ℕ} {l : U256} (hi : i < 2 ^ 64) (hs : ℓ ∈ roomLetters)
    (h : ∀ M p' st' x, Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (fieldR ℓ) st x st' →
      Enter (prog im) ctx 156 ⟨(i + 1).toU256 :: l :: ret :: c.toU256 :: s, M⟩ Q) :
    if ℓ.toU256 <<< 248 - Nat.toU256 109 <<< 248 = 0 then Ends (prog im) ctx t_2a7f_c133 ⟨ℓ.toU256 <<< 248 :: i.toU256 :: l :: ret :: c.toU256 :: s, m⟩ Q
    else Ends (prog im) ctx t_2a91_c133 ⟨ℓ.toU256 <<< 248 :: i.toU256 :: l :: ret :: c.toU256 :: s, m⟩ Q := by
  have := A.ctop; have := A.clow; have := A.ftop; have := A.alow; have := A.atop
  have t1 := letter_is ℓ 0x6d (w := Nat.toU256 109 <<< 248) (by decide +kernel)
  have t2 := letter_is ℓ 0x6c (w := Nat.toU256 0x1b <<< 250) (by decide +kernel)
  have t3 := letter_is ℓ 0x68 (w := Nat.toU256 0x0d <<< 251) (by decide +kernel)
  have t4 := letter_is ℓ 0x61 (w := Nat.toU256 0x61 <<< 248) (by decide +kernel)
  have t5 := letter_is ℓ 0x62 (w := Nat.toU256 0x31 <<< 249) (by decide +kernel)
  have t6 := letter_is ℓ 0x63 (w := Nat.toU256 0x63 <<< 248) (by decide +kernel)
  simp only [t1.1]
  simp only [roomLetters, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals steps_in [UInt8.reduceToNat, not_true_eq_false, not_false_eq_true, ite_true, ite_false, yes_true, yes_false, t_2a7f_c133, t_2a91_c133, t_2add_c133, t1.1, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t_2a9d_c133, t_2bbb_c133, t_2af1_c78, t_2af7_c78, t_2afd_c78, t_2b56_c78, t_2b60_c78, yes_not, yes_eq_zero, not_not]
  case inr.inr.inr.inr.inl =>
    refine amount_enter A fun M p' st' v O A' l' h' _ => ?_
    steps_in [t_2a8b_c76]
    exact h M p' st' (.amount v) O A' l' (by rw [show fieldR 109 = (itemR 6 32).bind fun v => Rd.pure (.amount v) from rfl]; exact h'.bind .pure)
  case inr.inr.inr.inr.inr.inl =>
    refine amount_enter A fun M p' st' v O A' l' h' hv => ?_
    have := A'.place; have := A.apart
    have hb := small_kept_lt (M.wordAt (a + p' - 32)) (Nat.le_refl 32)
    have hb' : 256 ^ 32 = 2 ^ 256 := by rw [show 256 = 2 ^ 8 by rfl, ← Nat.pow_mul]
    have e1 : Nat.toU256 1 <<< 112 = (2 ^ 112).toU256 := by decide +kernel
    steps_in [t_2aa6_c133, A'.pos, less_word (x := a + p') (by omega) (by omega), gt_zero (a := a + p' - 32) (b := a + p') (by omega) (by omega),
      show a + p' - 32 ≤ a + p' by omega, t_2ab6_c133, reverse_enter, whole_word, t_2ac6_c133, e1,
      yes_lt (a := small ((M.wordAt (a + p' - 32)).toBytes.take 32)) (b := 2 ^ 112) (by omega) (by omega), yes_not, yes_eq_zero, not_not]
    have hr {st2 : Option Bytes} (h2 : Out ((Rd.must (v < 2 ^ 112)).bind fun _ => Rd.pure (Field.small v)) st' (Field.small v) st2) : Out (fieldR 108) st (.small v) st2 := by
      rw [show fieldR 108 = (itemR 6 32).bind fun v => (Rd.must (v < 2 ^ 112)).bind fun _ => Rd.pure (.small v) from rfl]
      exact h'.bind h2
    have hv' : st'.isSome → v = small ((M.wordAt (a + p' - 32)).toBytes.take 32) := fun hs => by
      obtain ⟨h1, h2⟩ := hv hs
      rw [h2, O.wordAt (b := a + p' - 32) (by omega) (by omega), Nat.add_sub_assoc h1]
    have B := (A'.extend (b := c) (k := 32)).extend (b := a + p' - 32) (k := 32)
    split
    · next g =>
      steps_in [t_2acd_c77, t_2a8b_c76, fn 76 t_2a8b_c76]
      refine h _ p' st' (.small v) O B l' (hr ?_)
      rcases st' with _ | r
      · exact .nothing
      · exact (Out.must (by rw [hv' rfl]; exact g)).bind .pure
    · next g =>
      steps_in [t_2ad2_c133, t_2a8b_c76, fn 76 t_2a8b_c76]
      refine h _ p' none (.small v) (O.trans ((only_word (by omega)).2 .refl)) B.spoiled l' (hr ?_)
      rcases st' with _ | r
      · exact .nothing
      · exact (Out.mustn't (by rw [hv' rfl]; exact g)).bind .nothing
  case inr.inr.inr.inr.inr.inr.inl =>
    exact string_ends A (by omega) hi fun M p' st' ys O A' l' h' => h M p' st' (.hash ys) O A' l' (by rw [show fieldR 104 = (stringR 32).bind fun ys => Rd.pure (.hash ys) from rfl]; exact h'.bind .pure)
  case inr.inr.inr.inr.inr.inr.inr =>
    steps_in [fn 78 t_2af1_c78, t_2af1_c78, t_2af7_c78, t_2b56_c78, fn 79 t_2b02_c79]
    trace_state
    exact string_ends A (by omega) hi fun M p' st' ys O A' l' h' => h M p' st' (.address ys) O A' l' (by rw [show fieldR 97 = (stringR 20).bind fun ys => Rd.pure (.address ys) from rfl]; exact h'.bind .pure)
  all_goals
    steps_in [fn 78 t_2af1_c78, t_2af1_c78, t_2b60_c78]
    refine item0_enter A fun M p' st' v hv O A' l' h' => ?_
    steps_in [t_2b6b_c78, UInt8.reduceToNat, t5.1, t5.2, t6.1, t6.2, yes_true, yes_false, t_2b79_c82, t_2bb2_c78, fn 82 t_2b79_c82, fn 83 t_2b7e_c83, t_2b7e_c83, t_2b9c_c83,
      fn 84 t_2b8b_c84, t_2b8b_c84, fn 77 t_2acd_c77, t_2acd_c77, fn 76 t_2a8b_c76, t_2a8b_c76, t_2ba7_c82, t_2b92_c84]
    trace_state
    sorry

theorem fields_ends {ls : List UInt8} {l : ℕ} (hl : Held m f l ls) (A : At m f c a xs p st) (hc : l + 32 + ls.length ≤ c ∨ c + 96 ≤ l) {i : ℕ} (hi : i ≤ ls.length)
    (hs : ∀ ℓ ∈ ls, ℓ ∈ roomLetters)
    (h : ∀ M p' st' fs, Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (fieldsR (ls.drop i)) st fs st' → Q (.returned ⟨s, M⟩)) :
    Ends (prog im) ctx t_2a55_c133 ⟨i.toU256 :: l.toU256 :: ret :: c.toU256 :: s, m⟩ Q := by
  have := A.ctop; have := A.clow; have := A.ftop; have := hl.high; have := hl.low
  steps_in [t_2a55_c133, hl.str.1, yes_not, yes_eq_zero, yes_lt (a := i) (b := ls.length) (by omega) (by omega), not_not]
  split
  · next g =>
    steps_in [t_2a5f_c133, fn 140 t_253c_c140, t_253c_c140, hl.str.1, yes_not, yes_eq_zero, yes_lt (a := i) (b := ls.length) (by omega) (by omega), g, not_true_eq_false, not_false_eq_true, ite_true, t_2547_c140, t_2a71_c133,
      show 32 + (i + l) = l + 32 + i by omega, word_and_comm (m.wordAt _), first_byte, hl.str.2 i g]
    trace_state
    sorry
  · next g =>
    steps_in [t_2bc8_c133]
    trace_state
    sorry

end Knomosis.Refuter
