-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Stored
import LegalKernel.Encoding.PostedAction

/-!
Knomosis.Refuter.Reader: readers that keep to one spelling of what they read (MV.2d).
-/

namespace Knomosis.Refuter

open Jaune Blanc.Lift Knomosis.Evm Knomosis.StepVMRoot Knomosis.StepLaws LegalKernel.Encoding

/-- A reader: what it reads from the front of some bytes, and the bytes after it. -/
abbrev Rd (β : Type) := Bytes → Option (β × Bytes)

namespace Rd

variable {β γ : Type}

/-- Read nothing. -/
def pure (v : β) : Rd β := fun s => some (v, s)

/-- Read one thing and then another. -/
def bind (R : Rd β) (S : β → Rd γ) : Rd γ := fun s => (R s).bind fun x => S x.1 x.2

/-- Read on only if `p` holds. -/
def must (p : Prop) [Decidable p] : Rd Unit := fun s => if p then some ((), s) else none

/-- What is read next, left where it is. -/
def peek (R : Rd β) : Rd β := fun s => (R s).map fun x => (x.1, s)

end Rd

/-- `R` reads exactly the bytes that `P` allows, and what they stand for. -/
def Spelt {β : Type} (R : Rd β) (P : β → Bytes → Prop) : Prop :=
  ∀ s v r, R s = some (v, r) ↔ ∃ w, s = w ++ r ∧ P v w

theorem Spelt.pure {β : Type} {v : β} : Spelt (Rd.pure v) fun u w => u = v ∧ w = [] := by
  intro s u r
  simp only [Rd.pure, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, rfl, rfl⟩
  · rintro ⟨w, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem Spelt.bind {β γ : Type} {R : Rd β} {S : β → Rd γ} {P : β → Bytes → Prop} {P' : β → γ → Bytes → Prop}
    (h : Spelt R P) (h' : ∀ v, Spelt (S v) (P' v)) : Spelt (R.bind S) fun u w => ∃ v w1 w2, w = w1 ++ w2 ∧ P v w1 ∧ P' v u w2 := by
  intro s u r
  constructor
  · intro e
    obtain ⟨⟨v, t⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨w1, rfl, p1⟩ := (h _ _ _).1 h1
    obtain ⟨w2, rfl, p2⟩ := (h' v _ _ _).1 h2
    exact ⟨w1 ++ w2, (List.append_assoc ..).symm, v, w1, w2, rfl, p1, p2⟩
  · rintro ⟨w, rfl, v, w1, w2, rfl, p1, p2⟩
    refine Option.bind_eq_some_iff.2 ⟨(v, w2 ++ r), (h _ _ _).2 ⟨w1, List.append_assoc .., p1⟩, ?_⟩
    exact (h' v _ _ _).2 ⟨w2, rfl, p2⟩

theorem Spelt.must {p : Prop} [Decidable p] : Spelt (Rd.must p) fun _ w => p ∧ w = [] := by
  intro s v r
  unfold Rd.must
  constructor
  · intro h
    split at h
    · cases h; exact ⟨[], rfl, by assumption, rfl⟩
    · cases h
  · rintro ⟨w, rfl, h, rfl⟩; rw [ite_eq_left h]; rfl

theorem Spelt.iff {β : Type} {R : Rd β} {P P' : β → Bytes → Prop} (h : Spelt R P) (e : ∀ v w, P v w ↔ P' v w) : Spelt R P' :=
  fun s v r => (h s v r).trans (exists_congr fun w => and_congr_right fun _ => e v w)

/-! ### Numbers -/

/-- The number that bytes spell, the lowest first. -/
def small : Bytes → ℕ
  | [] => 0
  | b :: r => b.toNat + 256 * small r

theorem small_lt : ∀ xs : Bytes, small xs < 256 ^ xs.length
  | [] => by decide
  | b :: r => by
    have := small_lt r; have := b.toNat_lt
    rw [small, List.length_cons, Nat.pow_succ]; omega

theorem small_natToBytesLE : ∀ (k n : ℕ), n < 256 ^ k → small (natToBytesLE n k) = n
  | 0, n, h => by have : n = 0 := by simpa using h
                  subst this; rfl
  | k + 1, n, h => by
    rw [natToBytesLE, small, small_natToBytesLE k _ (by rw [Nat.pow_succ] at h; omega)]
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega

theorem natToBytesLE_small : ∀ xs : Bytes, natToBytesLE (small xs) xs.length = xs
  | [] => rfl
  | b :: r => by
    have := b.toNat_lt
    rw [small, List.length_cons, natToBytesLE, show (b.toNat + 256 * small r) / 256 = small r by omega, natToBytesLE_small r]
    congr 1
    refine UInt8.toNat_inj.1 ?_
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega

/-- Its bits. -/
theorem small_testBit : ∀ (xs : Bytes) (j : ℕ), (small xs).testBit j = (xs.getD (j / 8) 0).toNat.testBit (j % 8)
  | [], j => by simp [small]
  | b :: r, j => by
    have hb := b.toNat_lt
    have e : b.toNat + 256 * small r = 2 ^ 8 * small r + b.toNat := by omega
    rw [small, e, Nat.testBit_two_pow_mul_add _ hb]
    split
    · next h => rw [show j / 8 = 0 by omega, show j % 8 = j by omega, List.getD_cons_zero]
    · next h => rw [small_testBit r (j - 8), show j / 8 = (j - 8) / 8 + 1 by omega, List.getD_cons_succ, show (j - 8) % 8 = j % 8 by omega]

/-- A word whose bytes, from its end, are those. -/
theorem small_of_bytes {x : U256} {xs : Bytes} (h : xs.length ≤ 32) (e : ∀ i < 32, x.toBytes.getD (31 - i) 0 = xs.getD i 0) : x.toNat = small xs := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [small_testBit]
  by_cases hj : j < 256
  · rw [← e _ (by omega), toBytes_getD _ (by omega), show 248 - 8 * (31 - j / 8) = 8 * (j / 8) by omega]
    simp only [UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show 8 * (j / 8) + j % 8 = j by omega, show j % 8 < 8 by omega, decide_true, Bool.true_and]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))),
      List.getD_eq_default _ _ (by omega)]
    simp

/-! ### The readers -/

/-- The next byte. -/
def byteR : Rd ℕ
  | [] => none
  | b :: r => some (b.toNat, r)

/-- Exactly `n` bytes. -/
def takeR (n : ℕ) : Rd Bytes := fun s => if n ≤ s.length then some (s.take n, s.drop n) else none

/-- A number of `k` bytes, the last of them not zero. -/
def digitsR (k : ℕ) : Rd ℕ := (takeR k).bind fun xs => (Rd.must (256 ^ (k - 1) ≤ small xs)).bind fun _ => Rd.pure (small xs)

/-- A number: how many bytes it has, at most `w`, and then those. -/
def shortR (w : ℕ) : Rd ℕ := byteR.bind fun k => if k = 0 then Rd.pure 0 else (Rd.must (k ≤ w)).bind fun _ => digitsR k

/-- A number of `k` bytes. -/
def numR (k : ℕ) : Rd ℕ := (takeR k).bind fun xs => Rd.pure (small xs)

/-- An item: its tag, and a number of `k` bytes. -/
def itemR (tag k : ℕ) : Rd ℕ := byteR.bind fun t => (Rd.must (t = tag)).bind fun _ => numR k

theorem byteR_spelt : Spelt byteR fun v w => v < 256 ∧ w = [UInt8.ofNat v] := by
  intro s v r
  constructor
  · intro h
    match s, h with
    | b :: r, h => cases h; exact ⟨[b], rfl, b.toNat_lt, by rw [UInt8.ofNat_toNat]⟩
  · rintro ⟨w, rfl, h, rfl⟩
    show some ((UInt8.ofNat v).toNat, r) = _
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem takeR_spelt {n : ℕ} : Spelt (takeR n) fun v w => w = v ∧ v.length = n := by
  intro s v r
  unfold takeR
  constructor
  · intro h
    split at h
    · cases h; exact ⟨_, (List.take_append_drop ..).symm, rfl, by rw [List.length_take]; omega⟩
    · cases h
  · rintro ⟨w, rfl, rfl, rfl⟩
    rw [ite_eq_left (by rw [List.length_append]; omega), List.take_left, List.drop_left]

theorem shortWidth_eq {n k : ℕ} (h : n < 256 ^ k) (h' : 256 ^ (k - 1) ≤ n) (hk : 0 < k) : shortWidth n = k := by
  refine Nat.le_antisymm (shortWidth_le n k h) ?_
  rcases Nat.lt_or_ge (shortWidth n) k with h1 | h1
  · have h2 := lt_pow_shortWidth n
    have h3 : 256 ^ shortWidth n ≤ 256 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · exact h1

theorem shortWidth_low {n : ℕ} (h : 0 < shortWidth n) : 256 ^ (shortWidth n - 1) ≤ n := by
  unfold shortWidth at h ⊢
  split at h
  · omega
  · next h0 =>
    rw [ite_eq_right h0, Nat.add_sub_cancel, show 256 = 2 ^ 8 by rfl, ← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.log2_self_le h0)

/-- **A number is read only as it is written.** -/
theorem shortR_spelt {w : ℕ} (hw : w < 256) : Spelt (shortR w) fun n s => n < 256 ^ w ∧ s = encodeShort n := by
  intro s n r
  constructor
  · intro h
    obtain ⟨⟨k, t⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, rfl, hk, rfl⟩ := (byteR_spelt _ _ _).1 h1
    dsimp only at h2
    split at h2
    · next h0 => subst h0; cases h2; exact ⟨[0], rfl, Nat.pow_pos (by omega), rfl⟩
    · next h0 =>
      obtain ⟨⟨_, t1⟩, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
      obtain ⟨_, rfl, h5, rfl⟩ := (Spelt.must _ _ _).1 h3
      obtain ⟨⟨xs, t2⟩, h6, h7⟩ := Option.bind_eq_some_iff.1 h4
      obtain ⟨_, h8, e, h9⟩ := (takeR_spelt _ _ _).1 h6
      obtain ⟨⟨_, t3⟩, h10, h11⟩ := Option.bind_eq_some_iff.1 h7
      obtain ⟨_, rfl, h12, rfl⟩ := (Spelt.must _ _ _).1 h10
      cases h11
      rw [e] at h8
      have hl := small_lt xs
      rw [h9] at hl
      have hs := shortWidth_eq hl h12 (by omega)
      refine ⟨[UInt8.ofNat k] ++ xs, by rw [List.append_assoc]; exact congrArg _ h8, hl.trans_le (Nat.pow_le_pow_right (by omega) h5), ?_⟩
      rw [encodeShort, hs, ← h9, natToBytesLE_small]; rfl
  · rintro ⟨_, rfl, h, rfl⟩
    have hk := shortWidth_le n w h
    rw [show encodeShort n ++ r = [UInt8.ofNat (shortWidth n)] ++ (natToBytesLE n (shortWidth n) ++ r) from rfl]
    rw [shortR, Rd.bind, Option.bind_eq_some_iff]
    refine ⟨(shortWidth n, natToBytesLE n (shortWidth n) ++ r), (byteR_spelt _ _ _).2 ⟨_, rfl, by omega, rfl⟩, ?_⟩
    dsimp only
    split
    · next h0 =>
      have := lt_pow_shortWidth n
      rw [h0] at this ⊢
      obtain rfl : n = 0 := by simpa using this
      rfl
    · next h0 =>
      have hs := small_natToBytesLE (shortWidth n) n (lt_pow_shortWidth n)
      refine Option.bind_eq_some_iff.2 ⟨((), _), (Spelt.must _ _ _).2 ⟨[], rfl, hk, rfl⟩, ?_⟩
      refine Option.bind_eq_some_iff.2 ⟨(natToBytesLE n (shortWidth n), r), (takeR_spelt _ _ _).2 ⟨_, rfl, rfl, natToBytesLE_length ..⟩, ?_⟩
      dsimp only
      rw [hs]
      exact Option.bind_eq_some_iff.2 ⟨((), r), (Spelt.must _ _ _).2 ⟨[], rfl, shortWidth_low (by omega), rfl⟩, rfl⟩

theorem numR_spelt {k : ℕ} : Spelt (numR k) fun n s => n < 256 ^ k ∧ s = natToBytesLE n k := by
  refine (takeR_spelt.bind fun _ => Spelt.pure).iff fun n s => ?_
  constructor
  · rintro ⟨xs, _, _, rfl, ⟨rfl, h⟩, rfl, rfl⟩
    exact ⟨h ▸ small_lt _, by rw [List.append_nil, ← h, natToBytesLE_small]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, _, _, (List.append_nil _).symm, ⟨rfl, natToBytesLE_length ..⟩, (small_natToBytesLE _ _ h).symm, rfl⟩

theorem itemR_spelt {tag k : ℕ} (ht : tag < 256) : Spelt (itemR tag k) fun n s => n < 256 ^ k ∧ s = UInt8.ofNat tag :: natToBytesLE n k := by
  refine (byteR_spelt.bind fun _ => Spelt.must.bind fun _ => numR_spelt).iff fun n s => ?_
  constructor
  · rintro ⟨_, _, _, rfl, ⟨_, rfl⟩, _, _, _, rfl, ⟨rfl, rfl⟩, h, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨tag, [UInt8.ofNat tag], _, rfl, ⟨ht, rfl⟩, (), [], _, rfl, ⟨rfl, rfl⟩, h, rfl⟩

end Knomosis.Refuter
