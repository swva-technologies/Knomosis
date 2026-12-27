-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.RoomLaw
import Knomosis.StepLaws.Functions

/-!
Knomosis.StepLaws.Amounts: amounts written in memory, and strings made of
several (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws
open Knomosis.StepVMRoot hiding prog code
open LegalKernel LegalKernel.Encoding

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f p : Nat}

/-- Twice turned round is as it was. -/
theorem reverse_reverse (w : U256) : reverse (reverse w) = w := by
  refine U256.toNat_inj _ _ (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < 256
  · rw [testBit_reverse _ i hi, testBit_reverse _ _ (by omega)]
    congr 1; omega
  · have hp : 2 ^ 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt _) hp), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt _) hp)]

/-- An amount's bytes made at `p`, as the compiler writes them. -/
theorem amount_made {v : Nat} (hf : Free m p) (hp : p + 96 < 2 ^ 64) (hv : v < 2 ^ 256) :
    ∃ M, M = ((((m.extend 64 32).write (p + 32) (Nat.toU256 3 <<< 249).toBytes).write (p + 33) (reverse v.toU256).toBytes).write p
      (Nat.toU256 33).toBytes).write 64 (p + 96).toU256.toBytes ∧ Grown m M p (p + 96) ∧ Held M (p + 96) p (encodeAmount v) := by
  have h := encoded (k := 32) (p' := p + 96) (t := Nat.toU256 3 <<< 249) (w := reverse v.toU256) (tag := 6) (xs := natToBytesLE v 32) (s := [])
    (Q := fun r => ∃ M, r = .returned ⟨[p.toU256], M⟩ ∧ Grown m M p (p + 96) ∧ Held M (p + 96) p (encodeAmount v))
    hf (natToBytesLE_length ..) (by omega) (by decide +kernel)
    (fun i hi => by rw [natToBytesLE_getD _ _ _ hi, ← getD_reverse _ hi, reverse_reverse, toNat_word hv]) (by omega) hp
    (fun M h1 h2 => ⟨M, rfl, h1, h2⟩)
  obtain ⟨M, h, h'⟩ := h
  injection h with h
  injection h with _ h
  exact ⟨M, h.symm, h'⟩

/-- **An amount's value**, made in free memory. -/
theorem amount_enter {v : Nat} (hf : Free m f) (hp : f + 128 < 2 ^ 64) (hv : v < 2 ^ 256)
    (hQ : ∀ M, Grown m M f (f + 96) → Held M (f + 96) f (encodeAmount v) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 286 ⟨v.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨M, e, g, h⟩ := amount_made hf (by omega) hv
  have r65 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 65) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [code 286, reverse_enter, hf.ptr, r65]
  exact e ▸ hQ M g h

/-- **A string made in free memory**: its length, its bytes, and the new start of free memory. -/
theorem string_there {M : Memory} {xs : List UInt8} {n : Nat} (hf : Free m f) (ht : f + n + 128 < 2 ^ 64) (hn : n = xs.length)
    (h1 : M.wordAt 64 = (f + (32 + n + 31) / 32 * 32).toU256) (h2 : Same m M 96 (f - 96)) (h3 : Laid M (f + 32) xs) (h4 : M.wordAt f = n.toU256) :
    ∃ f', Grown m M f f' ∧ f' ≤ f + n + 63 ∧ Held M f' f xs :=
  have := hf.low
  ⟨_, hf.grow (by omega) (by omega) h1 h2, by omega, h3.held (by rw [h4, hn]) (by omega) (by omega)⟩

/-- The same, for a function that returns it. -/
theorem string_made {M : Memory} {xs : List UInt8} {n : Nat} (hf : Free m f) (ht : f + n + 128 < 2 ^ 64) (hn : n = xs.length)
    (h1 : M.wordAt 64 = (f + (32 + n + 31) / 32 * 32).toU256) (h2 : Same m M 96 (f - 96)) (h3 : Laid M (f + 32) xs) (h4 : M.wordAt f = n.toU256)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + n + 63 → Held M f' f xs → Q (.returned ⟨f.toU256 :: s, M⟩)) : Q (.returned ⟨f.toU256 :: s, M⟩) :=
  have ⟨f', g, l, h⟩ := string_there hf ht hn h1 h2 h3 h4
  hQ M f' g l h

/-- What the compiler takes for them, and writes as their length. -/
theorem joined_length {n e : Nat} (he : e = f + 32 + n) (h : e < 2 ^ 64) : e.toU256 - f.toU256 = (32 + n).toU256 ∧
    (32 + n).toU256 + ~~~ Nat.toU256 31 = n.toU256 := by
  constructor
  · exact eq_word (by rw [U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]; omega)
  · refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add, toNat_word (by omega), toNat_word (by omega),
      Nat.lowBits_eq]; omega

/-- **Strings made one after the other** since memory was `m`: where each is, and its bytes. -/
structure Pieces (m M : Memory) (f f' : Nat) (ps : List (Nat × List UInt8)) : Prop where
  /-- Nothing else changed. -/
  grown : Grown m M f f'
  /-- They are there. -/
  held : ∀ x ∈ ps, Held M f' x.1 x.2

variable {M : Memory} {f' a k : Nat} {ps : List (Nat × List UInt8)}

/-- None yet. -/
theorem Pieces.start (hf : Free m f) : Pieces m m f f [] := ⟨⟨hf, Nat.le_refl _, .refl⟩, nofun⟩

/-- What was there stays. -/
theorem Pieces.same (P : Pieces m M f f' ps) (h1 : 96 ≤ a) (h2 : a + k ≤ f) : Same m M a k := P.grown.same.part h1 (by omega)

/-- One more. -/
theorem Pieces.next {M' : Memory} {f₂ v : Nat} {ys : List UInt8} (P : Pieces m M f f' ps) (hf : Free m f) (g : Grown M M' f' f₂)
    (h : Held M' f₂ v ys) : Pieces m M' f f₂ (ps ++ [(v, ys)]) := by
  refine ⟨P.grown.trans hf g, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact (P.held x hx).grown g
  · obtain rfl := List.mem_singleton.1 hx; exact h

/-- Reading changes nothing. -/
theorem Pieces.extend (P : Pieces m M f f' ps) (hf : Free m f) : Pieces m (M.extend a k) f f' ps :=
  have g := P.grown.free.extend
  ⟨P.grown.trans hf g, fun x hx => (P.held x hx).grown g⟩

/-- One more number. -/
theorem Pieces.number {v : Nat} (P : Pieces m M f f' ps) (hf : Free m f) (ht : f' + 128 < 2 ^ 64) (hv : v < 2 ^ 64)
    (hQ : ∀ M', Pieces m M' f (f' + 64) (ps ++ [(f', num v)]) → Q (.returned ⟨f'.toU256 :: s, M'⟩)) :
    Enter prog ctx 228 ⟨v.toU256 :: ret :: s, M.extend a k⟩ Q :=
  made_enter P.grown.free.extend.free ht hv fun _ g h => hQ _ ((P.extend hf).next hf g h)

/-- One more amount. -/
theorem Pieces.amount {v : Nat} (P : Pieces m M f f' ps) (hf : Free m f) (ht : f' + 128 < 2 ^ 64) (hv : v < 2 ^ 256)
    (hQ : ∀ M', Pieces m M' f (f' + 96) (ps ++ [(f', encodeAmount v)]) → Q (.returned ⟨f'.toU256 :: s, M'⟩)) :
    Enter prog ctx 286 ⟨v.toU256 :: ret :: s, M.extend a k⟩ Q :=
  amount_enter P.grown.free.extend.free ht hv fun _ g h => hQ _ ((P.extend hf).next hf g h)

end Knomosis.StepLaws
