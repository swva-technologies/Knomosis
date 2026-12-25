-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Encoded

/-!
Knomosis.StepVMRoot.Texts: `RoomFields.actionFields`, `effectFields` and their
concatenation, from the deployed bytes: the letters of a room action's fields,
and with them that what a room action writes always fits (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.Encoding

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256}
  {L L' p : Nat} {d ret k : U256} {xs : List UInt8}

/-- The letters `cs` in memory at `L`, behind their number. -/
structure Text (m : Memory) (L : Nat) (cs : List UInt8) : Prop where
  /-- How many. -/
  len : m.wordAt L = cs.length.toU256
  /-- They. -/
  byte : ∀ t < cs.length, m.byteAt (32 + (t + L)) = cs.getD t 0

/-- It stays. -/
theorem Text.same {cs : List UInt8} {q : Nat} (h : Text m L cs) (hs : Same m m' 96 (q - 96))
    (hL : 128 ≤ L) (hq : L + 32 + cs.length ≤ q) : Text m' L cs :=
  ⟨(hs.wordAt (by omega) (by omega)).trans h.len,
    fun t ht => (hs _ (by omega) (by omega)).trans (h.byte t ht)⟩

/-- It is read. -/
theorem Text.read {cs : List UInt8} (h : Text m L cs) : (m.read (L + 32) cs.length).1 = cs := by
  rw [Memory.read_eq_map]
  refine List.ext_getElem (by simp) fun t h1 h2 => ?_
  have := h.byte t h2
  rw [List.getD_eq_getElem _ _ h2, show 32 + (t + L) = L + 32 + t by omega] at this
  simpa using this

/-- A short text, as the compiler writes it. -/
theorem Text.lit {cs : List UInt8} {n : Nat} {w : U256} (hf : Free m p) (hp : p + 64 < 2 ^ 64)
    (hn : cs.length = n) (h32 : n ≤ 32) (hw : ∀ t < n, w.toBytes.getD t 0 = cs.getD t 0) :
    Grown m ((((m.extend 64 32).write 64 (p + 64).toU256.toBytes).write p n.toU256.toBytes).write
      (p + 32) w.toBytes) p (p + 64) ∧
    Text ((((m.extend 64 32).write 64 (p + 64).toU256.toBytes).write p n.toU256.toBytes).write
      (p + 32) w.toBytes) p cs := by
  have h0 := hf.low
  subst hn
  refine ⟨hf.grow (by omega) (by omega) ?_ ?_, ?_, fun t ht => ?_⟩
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · same_mem
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · rw [← hw t ht, show 32 + (t + p) = p + 32 + t by omega, ← wordAt_getD _ _ (by omega)]
    rw [wordAt_same rfl]

/-- The letters of an action's fields, up to an effect. -/
def actionText : Nat → List UInt8
  | 26 => [0x75, 0x75, 0x75, 0x68, 0x61, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75,
      0x75, 0x75]
  | 27 => [0x75, 0x75, 0x62]
  | 29 => [0x75, 0x75, 0x63]
  | _ => [0x75, 0x75]

/-- The letters of an effect. -/
def effectText : Nat → List UInt8
  | 0 => [0x74, 0x68, 0x61, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75]
  | 1 => [0x74, 0x75, 0x75]
  | _ => [0x74, 0x75, 0x75, 0x6d]

/-- `actionFields`. -/
theorem actionText_enter {kind : Nat} (hf : Free m p) (hp : p + 128 < 2 ^ 64)
    (hk : 26 ≤ kind) (hk' : kind ≤ 31)
    (hQ : ∀ m', Grown m m' p (p + 64) → Text m' p (actionText kind) →
      Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx 252 ⟨kind.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  have lit {cs : List UInt8} {n : Nat} {w : U256} :=
    Text.lit (m := m) (p := p) (cs := cs) (n := n) (w := w) hf (by omega)
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
    kind = 26 ∨ kind = 27 ∨ kind = 28 ∨ kind = 29 ∨ kind = 30 ∨ kind = 31 := by omega
  all_goals
    steps_mem [code 252, kind_byte (show 26 < 256 by omega), kind_byte (show 27 < 256 by omega),
      kind_byte (show 28 < 256 by omega), kind_byte (show 29 < 256 by omega),
      kind_byte (show 30 < 256 by omega), kind_byte (show 31 < 256 by omega), hf.ptr, hroom]
    refine (fun gt => hQ _ gt.1 gt.2) (lit ?_ ?_ ?_)
    · rfl
    · decide
    · decide +kernel

/-- `effectFields`. -/
theorem effectText_enter {e : Nat} (hf : Free m p) (hp : p + 128 < 2 ^ 64) (he : e < 3)
    (hQ : ∀ m', Grown m m' p (p + 64) → Text m' p (effectText e) →
      Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx 196 ⟨e.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  have lit {cs : List UInt8} {n : Nat} {w : U256} :=
    Text.lit (m := m) (p := p) (cs := cs) (n := n) (w := w) hf (by omega)
  obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  all_goals
    steps_mem [code 196, low64' (show 0 < 2 ^ 64 by omega), low64' (show 1 < 2 ^ 64 by omega),
      low64' (show 2 < 2 ^ 64 by omega), hf.ptr, hroom]
    refine (fun gt => hQ _ gt.1 gt.2) (lit ?_ ?_ ?_)
    · rfl
    · decide
    · decide +kernel

/-- A word below what is written. -/
theorem wordAt_below {a b : Nat} {zs : Bytes} (h : b + 32 ≤ a) :
    (m.write a zs).wordAt b = m.wordAt b := Memory.wordAt_write_disjoint _ _ _ _ (.inr h)

/-- `bytes.concat`. -/
theorem concat_enter {a b : List UInt8} (hf : Free m p) (hp : p + (a.length + b.length) + 128 < 2 ^ 64)
    (ha : Text m L a) (hb : Text m L' b) (hL : 128 ≤ L) (hL' : 128 ≤ L') (hLa : L + 32 + a.length ≤ p)
    (hLb : L' + 32 + b.length ≤ p)
    (hQ : ∀ m' p', Grown m m' p p' → p' ≤ p + (a.length + b.length) + 63 →
      p + 32 + (a.length + b.length) ≤ p' → Text m' p (a ++ b) →
      Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx 197 ⟨L.toU256 :: L'.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 32 + (a.length + b.length)) (ret := r) (s := s') (Q := Q')
      (p := p) (by omega)
  have e1 : (p + a.length + b.length + 32).toU256 - p.toU256 = (32 + (a.length + b.length)).toU256 :=
    eq_word (by rw [U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]; omega)
  have e2 : (32 + (a.length + b.length)).toU256 + ~~~ Nat.toU256 31 = (a.length + b.length).toU256 :=
    eq_word (by
      rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add,
        toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]; omega)
  steps_mem [code 197, hf.ptr, ha.len, hb.len, wordAt_below, e1, e2, hroom]
  rw [(ha.same (q := p) ?_ hL hLa).read, (hb.same (q := p) ?_ hL' hLb).read]
  · refine hQ _ _ (hf.grow (p' := p + (32 + (a.length + b.length) + 31) / 32 * 32) (by omega) (by omega)
      ?_ ?_) (by omega) (by omega) ⟨?_, fun t ht => ?_⟩
    · simp (disch := omega) only [wordAt_same]
    · refine Same.trans ?_ (Same.word (by omega))
      refine Same.trans ?_ (Same.word (by omega))
      refine Same.trans ?_ (Same.word (by omega))
      refine Same.trans ?_ (Same.write (.inl (by omega)))
      refine Same.trans ?_ Same.extend
      refine Same.trans ?_ Same.extend
      refine Same.trans ?_ (Same.word (by omega))
      refine Same.trans ?_ (Same.write (.inl (by omega)))
      same_mem
    · rw [List.length_append]; simp (disch := omega) only [wordAt_other, wordAt_same]
    · rw [List.length_append] at ht
      rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
        Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
        Memory.byteAt_write_of_lt (by omega)]
      rcases Nat.lt_or_ge t a.length with h | h
      · rw [Memory.byteAt_write_of_lt (by omega), Memory.byteAt_extend, Memory.byteAt_extend,
          Memory.byteAt_write_of_lt (by omega), Memory.byteAt_write_in (by omega) (by omega),
          show 32 + (t + p) - (p + 32) = t by omega, List.getD_append _ _ _ _ h]
      · rw [Memory.byteAt_write_in (by omega) (by omega), List.getD_append_right _ _ _ _ h,
          show 32 + (t + p) - (p + a.length + 32) = t - a.length by omega]
  · refine Same.trans ?_ Same.extend
    refine Same.trans ?_ (Same.word (by omega))
    refine Same.trans ?_ (Same.write (.inl (by omega)))
    exact Same.extend.trans (Same.extend.trans Same.extend)
  · exact Same.extend.trans Same.extend

end Knomosis.StepVMRoot
