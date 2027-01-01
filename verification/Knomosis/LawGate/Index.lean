-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.LawGate.Loop

/-!
Knomosis.LawGate.Index: one of the words of a cell, in `KnomosisLawGate` (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel.Encoding
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret : U256} {a b q : Nat} {gs : List Field}

/-- The word at `k` of the array at `q`. -/
theorem Words.at_ {k n : Nat} {fld : Field} (w : Words m a b q gs) (h : gs[k]? = some fld) (hn : fld.value = some n) : m.wordAt (q + 32 + 32 * k) = n.toU256 :=
  w.listed k n (by rw [h]; exact hn)

/-- The same, where the compiler puts it. -/
theorem Words.word {k n x : Nat} {fld : Field} (w : Words m a b q gs) (h : gs[k]? = some fld) (hn : fld.value = some n) (hx : x = q + 32 + 32 * k) : m.wordAt x = n.toU256 :=
  hx ▸ w.at_ h hn

/-- Its length, as it is read. -/
theorem Words.count (w : Words m a b q gs) : m.wordAt q = gs.length.toU256 := w.size

/-- Where it ends. -/
theorem Words.end_ (w : Words m a b q gs) (ha : 128 ≤ b) : q + 32 + 32 * gs.length ≤ b := by
  rcases w.place with ⟨rfl, rfl⟩ | ⟨-, h⟩
  · simpa using ha
  · exact h

/-- The place of the word `k`. -/
theorem index_at {k l : Nat} (hk : k < l) (hl : q + 32 + 32 * l < 2 ^ 64) (h : m.wordAt q = l.toU256) :
    Enter prog ctx 78 ⟨q.toU256 :: k.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(q + 32 + 32 * k).toU256 :: s, m.extend q 32⟩) := by
  steps_mem [code 78, h, toNat_word (show q < 2 ^ 256 by omega), Nat.toU256_add_toU256]
  rw [yes_lt (by omega) (by omega), yes_is hk, ite_eq_left (by decide +kernel)]
  rw [show k.toU256 <<< 5 + q.toU256 + Nat.toU256 32 = (q + 32 + 32 * k).toU256 from eq_word (by
    have h1 : (k.toU256 <<< 5).toNat = 32 * k := by
      rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
    rw [U256.toNat_add, U256.toNat_add, h1, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq, Nat.lowBits_eq]; omega)]

/-- A difference that is not below zero. -/
theorem minus_enter {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 256) : Enter prog ctx 88 ⟨x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(x - y).toU256 :: s, m⟩) := by
  have e : x.toU256 - y.toU256 = (x - y).toU256 := StepLaws.word_sub h hx
  steps [code 88, e]
  rw [ite_eq_left ((gt_zero (by omega) hx).2 (by omega))]

/-- **The bytes of a word reversed.** -/
theorem reverse_bytes {x : U256} : Enter prog ctx 77 ⟨x :: ret :: s, m⟩ Q ↔ Q (.returned ⟨reverse x :: s, m⟩) := Iff.trans as_laws reverse_enter

/-- **A number's record**, made in free memory. -/
theorem made_enter {f v : Nat} (hf : Free m f) (hp : f + 128 < 2 ^ 64) (hv : v < 2 ^ 64)
    (hQ : ∀ M, Grown m M f (f + 64) → Held M (f + 64) f (num v) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 79 ⟨v.toU256 :: ret :: s, m⟩ Q := Iff.mpr as_laws (StepLaws.made_enter hf hp hv hQ)

/-- Memory that is only read keeps the values. -/
theorem table_extend {f C a n : Nat} {P : Nat → Nat} {v : Nat → Bytes} : Table (m.extend a n) f C P v ↔ Table m f C P v :=
  have e {i : Nat} : (m.extend a n).wordAt i = m.wordAt i := wordAt_extend ..
  ⟨fun h => ⟨⟨e.symm.trans h.free.ptr, h.free.low, h.free.top, e.symm.trans h.free.zero⟩, h.low, h.high, fun i hi => e.symm.trans (h.ptr i hi),
    fun i hi => ⟨(h.held i hi).str.same fun _ _ _ => (Memory.byteAt_extend ..).symm, (h.held i hi).low, (h.held i hi).high⟩, h.place, h.apart⟩, fun h => h.extend⟩

/-- **A number of a value replaced in place.** -/
theorem number_stored {f i k n x : Nat} {w : U256} {P : Nat → Nat} {v : Nat → Bytes} {A B : Bytes} (T : Table m f 128 P v) (hi : i < 16) (hk : k < 2 ^ 64)
    (hv : v i = A ++ (num n ++ B)) (hx : x = P i + A.length + 33) (hw : m.wordAt x = w) :
    Table (m.write x ((reverse k.toU256).or ((Nat.toU256 1 <<< 192 - Nat.toU256 1).and w)).toBytes) f 128 P (upd v i (A ++ (num k ++ B))) := by
  subst hx hw
  exact T.put hi hv (puts_write hk)

/-- A word's bytes reversed are those of its number. -/
theorem reverse_number {k : Nat} (hk : k < 2 ^ 256) : (reverse k.toU256).toBytes = natToBytesLE k 32 := by
  refine List.ext_getElem (by rw [U256.length_toBytes, natToBytesLE_length]) fun i h1 h2 => ?_
  rw [natToBytesLE_length] at h2
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, reverse_getD _ h2, natToBytesLE_getD _ _ _ h2, toNat_word hk]

/-- **An amount of a value replaced in place.** -/
theorem amount_stored {f i k n x : Nat} {P : Nat → Nat} {v : Nat → Bytes} {A B : Bytes} (T : Table m f 128 P v) (hi : i < 16) (hk : k < 2 ^ 256)
    (hv : v i = A ++ (natToBytesLE n 32 ++ B)) (hx : x = P i + 32 + A.length) :
    Table (m.write x (reverse k.toU256).toBytes) f 128 P (upd v i (A ++ (natToBytesLE k 32 ++ B))) := by
  rw [reverse_number hk]
  exact T.patch hi hv (by rw [natToBytesLE_length, natToBytesLE_length]) (by rw [natToBytesLE_length]; decide) hx

/-- The later of two values stays. -/
theorem upd_upd {v : Nat → Bytes} {i : Nat} {x y : Bytes} : upd (upd v i x) i y = upd v i y := by
  funext j; unfold upd; split <;> rfl

/-- Words that were only read. -/
theorem Words.extend (h : Words m a b q gs) {c n : Nat} : Words (m.extend c n) a b q gs :=
  ⟨fun t n e => (wordAt_extend ..).trans (h.listed t n e), (wordAt_extend ..).trans h.size, h.place⟩

/-- The same. -/
theorem words_extend {c n : Nat} : Words (m.extend c n) a b q gs ↔ Words m a b q gs :=
  ⟨fun h => ⟨fun t n e => (wordAt_extend ..).symm.trans (h.listed t n e), (wordAt_extend ..).symm.trans h.size, h.place⟩, fun h => h.extend⟩

/-- True, as a word. -/
theorem yes_true {h : Decidable True} : yes True = Nat.toU256 1 := yes_is trivial

/-- False, as a word. -/
theorem yes_false {h : Decidable False} : yes False = Nat.toU256 0 := yes_isnt not_false

/-- A step with the answers that are known now. -/
macro "answer" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| steps_mem [not_true_eq_false, not_false_eq_true, yes_true, yes_false, yes_not, yes_eq, yes_gt, yes_lt, zero_test, $ls,*])

end Knomosis.LawGate
