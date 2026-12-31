-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
Knomosis.Blob.Domain: the points at which a blob's elements are the values of
its polynomial, and the polynomials through the elements of one cell (MV.2b).

A blob is 4,096 scalars, the values of a polynomial at the 4,096th roots of
unity in bit-reversed order.  Cell `c` is 64 of them.  `coeff c y i` is
coefficient `i` of the polynomial of degree below 64 that has the values `y`
on the cell, and `coeff_values` says so.  `stage` is the transform that
`CellOpening._interpolate` runs, and `coeff_eq_stage` that it computes the
coefficients.
-/

namespace Knomosis.Blob

open Finset

/-- The order of the scalar field of BLS12-381. -/
def order : ℕ := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- A scalar. -/
abbrev Scalar : Type := ZMod order

/-- The 4,096th root of unity that EIP-4844 uses. -/
def rootNat : ℕ := 0x564c0a11a0f704f4fc3e8acfe0f8245f0ad1347b378fbf96e206da11a5d36306

/-- The same, as a scalar. -/
def root : Scalar := rootNat

/-- The number whose `k` lowest bits are those of `n` in reverse. -/
def rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => 2 * rev k (n % 2 ^ k) + n / 2 ^ k % 2

/-- The point of element `n`. -/
def point (n : ℕ) : Scalar := root ^ rev 12 n

/-- The step from one coefficient of cell `c` to the next: the inverse of the cell's first point. -/
def shift (c : ℕ) : Scalar := point (64 * c) ^ 4095

/-- Coefficient `i` of the polynomial of degree below 64 whose values on cell `c` are `y`. -/
def coeff (c : ℕ) (y : ℕ → Scalar) (i : ℕ) : Scalar :=
  (64 : Scalar)⁻¹ * ∑ m ∈ range 64, y m * (point (64 * c + m) ^ 4095) ^ i

/-! ### The roots of unity -/

theorem root_pow_2048 : root ^ 2048 = -1 := by
  have h : rootNat ^ 2048 % order = order - 1 := by decide +kernel
  have h' : ((rootNat ^ 2048 : ℕ) : Scalar) = ((order - 1 : ℕ) : Scalar) := by
    rw [ZMod.natCast_eq_natCast_iff]; exact h.trans (by decide +kernel)
  rw [Nat.cast_pow, Nat.cast_sub (by decide +kernel), ZMod.natCast_self, zero_sub, Nat.cast_one] at h'
  exact h'

theorem root_pow_4096 : root ^ 4096 = 1 := by
  rw [show 4096 = 2048 * 2 from rfl, pow_mul, root_pow_2048, neg_one_sq]

theorem point_mul_inv (n : ℕ) : point n * point n ^ 4095 = 1 := by
  rw [← pow_succ', point, ← pow_mul, mul_comm, pow_mul, root_pow_4096, one_pow]

/-- A cell's points are the coset of the 64th roots of unity. -/
theorem point_cell {c m : ℕ} (hc : c < 64) (hm : m < 64) :
    point (64 * c + m) = point (64 * c) * (root ^ 64) ^ rev 6 m := by
  have h : ∀ c < 64, ∀ m < 64, rev 12 (64 * c + m) = rev 12 (64 * c) + 64 * rev 6 m := by decide +kernel
  rw [point, h c hc m hm, pow_add, ← pow_mul]; rfl

/-! ### The transform -/

/-- The inverse of the 64th root of unity. -/
def twiddle : Scalar := root ^ 4032

/-- The root of unity of stage `s`, of order `2 ^ s`. -/
def stageRoot (s : ℕ) : Scalar := twiddle ^ 2 ^ (6 - s)

/-- Item `i` of block `b` after `s` stages, from the values `y`. -/
def stage (y : ℕ → Scalar) (s b i : ℕ) : Scalar :=
  ∑ m ∈ range (2 ^ s), y (b * 2 ^ s + m) * stageRoot s ^ (i * rev s m)

theorem stageRoot_sq {s : ℕ} (h : s < 6) : stageRoot (s + 1) ^ 2 = stageRoot s := by
  rw [stageRoot, stageRoot, ← pow_mul, ← pow_succ, show 6 - (s + 1) + 1 = 6 - s by omega]

theorem stageRoot_half {s : ℕ} (h : s < 6) : stageRoot (s + 1) ^ 2 ^ s = -1 := by
  rw [stageRoot, twiddle, ← pow_mul, ← pow_mul, ← pow_add, show 6 - (s + 1) + s = 5 by omega,
    show 4032 * 2 ^ 5 = 2048 * 63 from rfl, pow_mul, root_pow_2048]
  exact Odd.neg_one_pow (by decide)

theorem stageRoot_full {s : ℕ} (h : s ≤ 6) : stageRoot s ^ 2 ^ s = 1 := by
  rw [stageRoot, twiddle, ← pow_mul, ← pow_mul, ← pow_add, show 6 - s + s = 6 by omega,
    show 4032 * 2 ^ 6 = 4096 * 63 from rfl, pow_mul, root_pow_4096, one_pow]

theorem rev_low {s m : ℕ} (h : m < 2 ^ s) : rev (s + 1) m = 2 * rev s m := by
  rw [rev, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; rfl

theorem rev_high {s m : ℕ} (h : m < 2 ^ s) : rev (s + 1) (2 ^ s + m) = 2 * rev s m + 1 := by
  rw [rev, Nat.add_mod_left, Nat.mod_eq_of_lt h, Nat.add_div_left _ (Nat.two_pow_pos s), Nat.div_eq_of_lt h]

/-- Before the first stage, every value is a block. -/
theorem stage_zero (y : ℕ → Scalar) (b : ℕ) : stage y 0 b 0 = y b := by
  simp [stage]

/-- **One stage** makes one block of two. -/
theorem stage_succ (y : ℕ → Scalar) {s : ℕ} (h : s < 6) (b i : ℕ) :
    stage y (s + 1) b i = stage y s (2 * b) i + stageRoot (s + 1) ^ i * stage y s (2 * b + 1) i := by
  unfold stage
  rw [pow_succ, mul_two, sum_range_add, mul_sum]
  refine congrArg₂ _ (sum_congr rfl fun m hm => ?_) (sum_congr rfl fun m hm => ?_)
  · rw [rev_low (mem_range.1 hm), ← stageRoot_sq h, ← pow_mul]
    congr 2 <;> ring
  · rw [rev_high (mem_range.1 hm), ← stageRoot_sq h, ← pow_mul,
      show b * (2 ^ s + 2 ^ s) + (2 ^ s + m) = (2 * b + 1) * 2 ^ s + m by ring,
      show i * (2 * rev s m + 1) = i + 2 * (i * rev s m) by ring, pow_add]
    ring

/-- Items repeat after a block. -/
theorem stage_period (y : ℕ → Scalar) {s : ℕ} (h : s ≤ 6) (b i : ℕ) : stage y s b (2 ^ s + i) = stage y s b i := by
  refine sum_congr rfl fun m _ => ?_
  rw [add_mul, pow_add, pow_mul, stageRoot_full h, one_pow, one_mul]

/-- **The other half** of the block. -/
theorem stage_succ_half (y : ℕ → Scalar) {s : ℕ} (h : s < 6) (b i : ℕ) :
    stage y (s + 1) b (2 ^ s + i) = stage y s (2 * b) i - stageRoot (s + 1) ^ i * stage y s (2 * b + 1) i := by
  rw [stage_succ y h, stage_period y h.le, stage_period y h.le, pow_add, stageRoot_half h]
  ring

/-- Item `n` of the 64 in the middle of a stage, when `b` blocks are made and `j` items of each half of the
next. -/
def mid (y : ℕ → Scalar) (s b j n : ℕ) : Scalar :=
  if n / 2 ^ (s + 1) < b ∨ n / 2 ^ (s + 1) = b ∧ n % 2 ^ s < j then stage y (s + 1) (n / 2 ^ (s + 1)) (n % 2 ^ (s + 1))
  else stage y s (n / 2 ^ s) (n % 2 ^ s)

variable {y : ℕ → Scalar} {s b j n : ℕ}

theorem mid_start : mid y 0 0 0 n = y n := by
  rw [mid, ite_eq_right (by omega), pow_zero, Nat.div_one, Nat.mod_one, stage_zero]

/-- The two items that a step reads. -/
theorem mid_lower (h : s < 6) (hj : j < 2 ^ s) : mid y s b j (2 ^ (s + 1) * b + j) = stage y s (2 * b) j := by
  rw [mid, ite_eq_right]
  · congr 1 <;> interval_cases s <;> omega
  · interval_cases s <;> omega

theorem mid_upper (h : s < 6) (hj : j < 2 ^ s) : mid y s b j (2 ^ (s + 1) * b + j + 2 ^ s) = stage y s (2 * b + 1) j := by
  rw [mid, ite_eq_right]
  · congr 1 <;> interval_cases s <;> omega
  · interval_cases s <;> omega

/-- **A step** makes two items of the next stage, and leaves the others. -/
theorem mid_step_lower (h : s < 6) (hj : j < 2 ^ s) : mid y s b (j + 1) (2 ^ (s + 1) * b + j) =
    stage y s (2 * b) j + stageRoot (s + 1) ^ j * stage y s (2 * b + 1) j := by
  rw [← stage_succ y h, mid, ite_eq_left]
  · congr 1 <;> interval_cases s <;> omega
  · interval_cases s <;> omega

theorem mid_step_upper (h : s < 6) (hj : j < 2 ^ s) : mid y s b (j + 1) (2 ^ (s + 1) * b + j + 2 ^ s) =
    stage y s (2 * b) j - stageRoot (s + 1) ^ j * stage y s (2 * b + 1) j := by
  rw [← stage_succ_half y h, mid, ite_eq_left]
  · congr 1 <;> interval_cases s <;> omega
  · interval_cases s <;> omega

theorem mid_step (h : s < 6) (hj : j < 2 ^ s) (h1 : n ≠ 2 ^ (s + 1) * b + j) (h2 : n ≠ 2 ^ (s + 1) * b + j + 2 ^ s) :
    mid y s b (j + 1) n = mid y s b j n := by
  unfold mid
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  interval_cases s <;> omega

/-- When a block is made, the next begins. -/
theorem mid_block (h : s < 6) : mid y s b (2 ^ s) n = mid y s (b + 1) 0 n := by
  unfold mid
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  interval_cases s <;> omega

/-- When all are made, the next stage begins. -/
theorem mid_stage (h : s < 6) (hb : 2 ^ (s + 1) * b = 64) (hn : n < 64) : mid y s b 0 n = mid y (s + 1) 0 0 n := by
  unfold mid
  rw [ite_eq_left (by left; interval_cases s <;> omega), ite_eq_right (by simp)]

/-- After the last, the transform is done. -/
theorem mid_done (hn : n < 64) : mid y 6 0 0 n = stage y 6 0 n := by
  rw [mid, ite_eq_right (by simp), show 2 ^ 6 = 64 from rfl, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]

/-- The inverses of a cell's points. -/
theorem point_inv {c m : ℕ} (hc : c < 64) (hm : m < 64) :
    point (64 * c + m) ^ 4095 = shift c * twiddle ^ rev 6 m := by
  rw [point_cell hc hm, mul_pow, shift, twiddle, ← pow_mul, ← pow_mul, ← pow_mul,
    show 64 * (rev 6 m * 4095) = 4032 * rev 6 m + 4096 * (63 * rev 6 m) by ring, pow_add, pow_mul root 4096,
    root_pow_4096, one_pow, mul_one]

/-- **The transform computes the coefficients.** -/
theorem coeff_eq_stage {c : ℕ} (hc : c < 64) (y : ℕ → Scalar) (i : ℕ) :
    coeff c y i = (64 : Scalar)⁻¹ * shift c ^ i * stage y 6 0 i := by
  unfold coeff
  generalize (64 : Scalar)⁻¹ = z
  refine Eq.trans (congrArg (z * ·) ?_) (mul_assoc ..).symm
  refine Eq.trans ?_ (mul_sum ..).symm
  refine (sum_congr rfl fun m hm => ?_)
  rw [point_inv hc (mem_range.1 hm), stageRoot, Nat.sub_self, pow_zero, pow_one, mul_pow, ← pow_mul, zero_mul,
    zero_add, mul_comm (rev 6 m)]
  ring

/-! ### The coefficients are those of the cell's polynomial -/

theorem inv_64 : (64 : Scalar)⁻¹ * 64 = 1 := by
  rw [mul_comm]
  exact ZMod.coe_mul_inv_eq_one 64 (by decide +kernel)

/-- A root of unity other than one is one more than a unit. -/
theorem unit_sub_one {j : ℕ} (h0 : 0 < j) (h : j < 64) : IsUnit ((root ^ 64) ^ j - 1) := by
  have key : ∀ j < 64, 0 < j → Nat.Coprime ((rootNat ^ 64 % order) ^ j % order + (order - 1)) order := by decide +kernel
  have := (ZMod.isUnit_iff_coprime _ _).2 (key j h h0)
  rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub (by decide +kernel),
    ZMod.natCast_self, zero_sub, Nat.cast_one, ← sub_eq_add_neg] at this
  exact this

/-- **`coeff` gives the polynomial through the elements of a cell.** -/
theorem coeff_values {c m : ℕ} (hc : c < 64) (hm : m < 64) (y : ℕ → Scalar) :
    ∑ i ∈ range 64, coeff c y i * point (64 * c + m) ^ i = y m := by
  have hrev : ∀ m < 64, ∀ m' < 64, rev 6 m = rev 6 m' → m = m' := by decide +kernel
  have hlt : ∀ m < 64, rev 6 m < 64 := by decide +kernel
  -- The sum over the powers of a quotient of two points.
  have geom (n : ℕ) (hn : n < 64) :
      ∑ i ∈ range 64, (point (64 * c + n) ^ 4095) ^ i * point (64 * c + m) ^ i = if n = m then 64 else 0 := by
    simp only [← mul_pow]
    split
    · next h => subst h; simp [mul_comm _ (point _), point_mul_inv]
    · next h =>
      have hne : rev 6 m ≠ rev 6 n := fun e => h (hrev _ hn _ hm e.symm)
      have a := hlt m hm
      have b := hlt n hn
      set j := (rev 6 m + (64 - rev 6 n)) % 64 with hj
      have hx : point (64 * c + n) ^ 4095 * point (64 * c + m) = (root ^ 64) ^ j := by
        rw [point_inv hc hn, point_cell hc hm, shift, twiddle,
          show ∀ a b c d : Scalar, a * b * (c * d) = c * a * (b * d) by intros; ring, point_mul_inv, one_mul,
          ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        have e : 4032 * rev 6 n + 64 * rev 6 m = 64 * j + 4096 * ((4032 * rev 6 n + 64 * rev 6 m) / 4096) := by
          omega
        rw [e, pow_add, pow_mul root 4096, root_pow_4096, one_pow, mul_one]
      rw [hx]
      have hu := unit_sub_one (j := j) (by omega) (by omega)
      refine hu.mul_left_cancel ?_
      rw [mul_comm, geom_sum_mul, mul_zero, ← pow_mul, ← pow_mul, show 64 * (j * 64) = 4096 * j by ring, pow_mul,
        root_pow_4096, one_pow, sub_self]
  simp only [coeff, mul_sum, sum_mul]
  rw [sum_comm]
  rw [sum_eq_single_of_mem m (mem_range.2 hm)]
  · have := geom m hm
    rw [ite_eq_left rfl] at this
    calc _ = (64 : Scalar)⁻¹ * y m * ∑ i ∈ range 64, (point (64 * c + m) ^ 4095) ^ i * point (64 * c + m) ^ i := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = y m := by rw [this, mul_right_comm, inv_64, one_mul]
  · intro n hn hne
    have := geom n (mem_range.1 hn)
    rw [ite_eq_right hne] at this
    calc _ = (64 : Scalar)⁻¹ * y n * ∑ i ∈ range 64, (point (64 * c + n) ^ 4095) ^ i * point (64 * c + m) ^ i := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [this, mul_zero]

end Knomosis.Blob
