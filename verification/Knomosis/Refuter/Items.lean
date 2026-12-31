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

/-- A letter in the first byte of a word, compared with one that the compiler shifts by less. -/
theorem letter_is (ℓ : UInt8) {w : U256} (y : UInt8) (hw : w = y.toNat.toU256 <<< 248) :
    (ℓ.toU256 <<< 248 - w = 0 ↔ ℓ = y) ∧ (ℓ.toU256 <<< 248).eqCheck w = StepVMRoot.yes (ℓ = y) := by
  subst hw
  have h (x : UInt8) : x.toNat * 2 ^ 248 < 2 ^ 256 :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right x.toNat_lt (Nat.two_pow_pos 248)) (by rw [← Nat.pow_add])
  have e : ℓ.toU256 <<< 248 = (2 ^ 248 * ℓ.toNat).toU256 := word_shl (h ℓ)
  have i : 2 ^ 248 * ℓ.toNat = 2 ^ 248 * y.toNat ↔ ℓ = y :=
    (Nat.mul_right_inj (Nat.two_pow_pos 248).ne').trans UInt8.toNat_inj
  rw [e, word_shl (h y)]
  rw [Nat.mul_comm] at h
  sorry

/-- The letters of the room actions' fields. -/
def roomLetters : List UInt8 := [0x75, 0x62, 0x63, 0x74, 0x6d, 0x6c, 0x68, 0x61]

theorem fields_ends {ls : List UInt8} {l : ℕ} (hl : Held m f l ls) (A : At m f c a xs p st) (hc : l + 32 + ls.length ≤ c ∨ c + 96 ≤ l) {i : ℕ} (hi : i ≤ ls.length)
    (hs : ∀ ℓ ∈ ls, ℓ ∈ roomLetters)
    (h : ∀ M p' st' fs, Only m M c 96 → At M f c a xs p' st' → p ≤ p' → Out (fieldsR (ls.drop i)) st fs st' → Q (.returned ⟨s, M⟩)) :
    Ends (prog im) ctx t_2a55_c133 ⟨i.toU256 :: l.toU256 :: c.toU256 :: ret :: s, m⟩ Q := by
  have := A.ctop; have := A.clow; have := A.ftop; have := hl.high; have := hl.low
  steps_in [t_2a55_c133, hl.str.1, yes_not, yes_eq_zero, yes_lt (a := i) (b := ls.length) (by omega) (by omega), not_not]
  split
  · next g =>
    steps_in [t_2a5f_c133, fn 140 t_253c_c140, t_253c_c140, hl.str.1, yes_not, yes_eq_zero, yes_lt (a := i) (b := ls.length) (by omega) (by omega), g, not_true_eq_false, t_2547_c140, t_2a71_c133,
      show i + l + 32 = l + 32 + i by omega, first_byte]
    trace_state
    sorry
  · next g =>
    steps_in [t_2bc8_c133]
    trace_state
    sorry

end Knomosis.Refuter
