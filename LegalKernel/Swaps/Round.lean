-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Kernel

/-!
# LegalKernel.Swaps.Round — the one price of a swap round

Genesis Plan §8.12; design `docs/planning/swap_rounds_design.md`.

A round starts from the pool's reserves `x` (ETH) and `y` (BOLD).  Its
orders pay in `tx` and `ty`.  All of them get the price `num / den`, in
BOLD for one ETH, which is the price the pool stands at after the round.
The fee stays in the pool, and every payment rounds down.

This module is arithmetic only:

* `outY_add_le`: paying orders one by one costs no more than paying them
  together;
* `outY_le`: a round never owes more than the pool has;
* `leastY_le_outY`: inside the band an order gets at least what its worst
  price gives;
* `product_le`: the product of the reserves does not fall.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Swaps

/-- What a round has collected, over the reserves it started from. -/
structure Round where
  /-- The pool's ETH when the round started. -/
  x : Amount
  /-- The pool's BOLD when the round started. -/
  y : Amount
  /-- The ETH its orders paid in. -/
  tx : Amount
  /-- The BOLD its orders paid in. -/
  ty : Amount
  deriving Repr, DecidableEq

/-- A round of nothing, which owes nothing. -/
def Round.zero : Round := ⟨0, 0, 0, 0⟩

/-- The part of 10,000 that an order is paid: the fee is 0.30%. -/
def paidBps : Nat := 9970

/-- The whole that `paidBps` is a part of. -/
def bpsDenominator : Nat := 10000

/-- A pool with less than this of either asset takes no orders. -/
def minimumLiquidity : Nat := 1000

/-- `num` and `den` of a round stay below this, so the L1 can compute every
    product here in 256 bits. -/
def sizeLimit : Nat := 2 ^ 112

/-- The price is `num / den`, in BOLD for one ETH. -/
def Round.num (r : Round) : Nat := r.y + 2 * r.ty

/-- The price is `num / den`, in BOLD for one ETH. -/
def Round.den (r : Round) : Nat := r.x + 2 * r.tx

/-- The BOLD that `q` ETH is paid. -/
def Round.outY (r : Round) (q : Amount) : Amount :=
  q * r.num * paidBps / (r.den * bpsDenominator)

/-- The ETH that `q` BOLD is paid. -/
def Round.outX (r : Round) (q : Amount) : Amount :=
  q * r.den * paidBps / (r.num * bpsDenominator)

/-- The price is within 2% of the one the round started at. -/
def Round.inBand (r : Round) : Prop :=
  98 * r.y * r.den ≤ 100 * r.num * r.x ∧ 100 * r.num * r.x ≤ 102 * r.y * r.den

/-- `Round.inBand` is decidable. -/
instance (r : Round) : Decidable r.inBand := by unfold Round.inBand; infer_instance

/-- The least BOLD that `q` ETH can be paid while the price is in the
    band. -/
def Round.leastY (r : Round) (q : Amount) : Amount :=
  q * (98 * r.y) * paidBps / (100 * r.x * bpsDenominator)

/-- The least ETH that `q` BOLD can be paid while the price is in the
    band. -/
def Round.leastX (r : Round) (q : Amount) : Amount :=
  q * (100 * r.x) * paidBps / (102 * r.y * bpsDenominator)

/-- A round the ledger lets orders into: enough on both sides, small enough
    to compute with, and its price in the band. -/
def Round.sound (r : Round) : Prop :=
  minimumLiquidity ≤ r.x ∧ minimumLiquidity ≤ r.y ∧
    r.num < sizeLimit ∧ r.den < sizeLimit ∧ r.inBand

/-- `Round.sound` is decidable. -/
instance (r : Round) : Decidable r.sound := by unfold Round.sound; infer_instance

/-! ## Either way

An order names the resource it pays in: 0 for ETH, 1 for BOLD.  It is paid
in the other one. -/

/-- The resource an order that pays in `fromResource` is paid in. -/
def paidIn (fromResource : ResourceId) : ResourceId := if fromResource = 0 then 1 else 0

/-- What an order of `q` is paid. -/
def Round.out (r : Round) (fromResource : ResourceId) (q : Amount) : Amount :=
  if fromResource = 0 then r.outY q else r.outX q

/-- The least an order of `q` can be paid while the price is in the band. -/
def Round.least (r : Round) (fromResource : ResourceId) (q : Amount) : Amount :=
  if fromResource = 0 then r.leastY q else r.leastX q

/-- The round after an order has paid in `q`. -/
def Round.payIn (r : Round) (fromResource : ResourceId) (q : Amount) : Round :=
  if fromResource = 0 then { r with tx := r.tx + q } else { r with ty := r.ty + q }

/-! ## Arithmetic -/

/-- Rounding down twice gives no more than rounding down once. -/
private theorem div_add_div_le (a b d : Nat) : a / d + b / d ≤ (a + b) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le hd, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)

/-- Paying two orders costs no more than paying one of both amounts. -/
theorem Round.outY_add_le (r : Round) (p q : Amount) : r.outY p + r.outY q ≤ r.outY (p + q) := by
  unfold Round.outY
  rw [Nat.add_mul, Nat.add_mul]
  exact div_add_div_le _ _ _

/-- Paying two orders costs no more than paying one of both amounts. -/
theorem Round.outX_add_le (r : Round) (p q : Amount) : r.outX p + r.outX q ≤ r.outX (p + q) := by
  unfold Round.outX
  rw [Nat.add_mul, Nat.add_mul]
  exact div_add_div_le _ _ _

/-- A larger order is paid no less. -/
theorem Round.outY_mono (r : Round) {p q : Amount} (h : p ≤ q) : r.outY p ≤ r.outY q :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

/-- A larger order is paid no less. -/
theorem Round.outX_mono (r : Round) {p q : Amount} (h : p ≤ q) : r.outX p ≤ r.outX q :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

/-- An order is paid at most its amount at the round's price. -/
private theorem out_mul_le (q n d : Nat) : q * n * paidBps / (d * bpsDenominator) * d ≤ q * n := by
  have h := Nat.div_mul_le_self (q * n * paidBps) (d * bpsDenominator)
  have h2 : q * n * paidBps ≤ q * n * bpsDenominator := Nat.mul_le_mul_left _ (by decide)
  rw [← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h h2) (by decide : 0 < bpsDenominator)

/-- `tx` at the round's price is no more than the BOLD the pool has. -/
private theorem side_le (x y tx ty : Nat) : tx * (y + 2 * ty) ≤ (y + ty) * (x + 2 * tx) := by
  have h1 : tx * (y + 2 * ty) = tx * y + 2 * (tx * ty) := by grind
  have h2 : (y + ty) * (x + 2 * tx) = y * x + ty * x + 2 * (tx * y) + 2 * (tx * ty) := by grind
  omega

/-- **A round owes no more BOLD than the pool has.** -/
theorem Round.outY_le (r : Round) : r.outY r.tx ≤ r.y + r.ty := by
  rcases Nat.eq_zero_or_pos r.den with h | h
  · simp [Round.outY, h]
  · exact Nat.le_of_mul_le_mul_right
      (Nat.le_trans (out_mul_le r.tx r.num r.den) (side_le r.x r.y r.tx r.ty)) h

/-- **A round owes no more ETH than the pool has.** -/
theorem Round.outX_le (r : Round) : r.outX r.ty ≤ r.x + r.tx := by
  rcases Nat.eq_zero_or_pos r.num with h | h
  · simp [Round.outX, h]
  · exact Nat.le_of_mul_le_mul_right
      (Nat.le_trans (out_mul_le r.ty r.den r.num) (side_le r.y r.x r.ty r.tx)) h

/-- A quotient at a better price is no smaller. -/
private theorem div_le_div_of_cross {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [Nat.le_div_iff_mul_le hd]
  refine Nat.le_of_mul_le_mul_right (c := b) ?_ hb
  calc a / b * d * b = a / b * b * d := by grind
    _ ≤ a * d := Nat.mul_le_mul_right _ (Nat.div_mul_le_self a b)
    _ ≤ c * b := h

/-- **Inside the band an order is paid at least what its worst price
    gives.** -/
theorem Round.leastY_le_outY (r : Round) (hx : 0 < r.x) (h : r.inBand) (q : Amount) :
    r.leastY q ≤ r.outY q := by
  have hd : 0 < r.den := Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)
  refine div_le_div_of_cross (Nat.mul_pos (Nat.mul_pos (by decide) hx) (by decide))
    (Nat.mul_pos hd (by decide)) ?_
  have := Nat.mul_le_mul_left (q * paidBps * bpsDenominator) h.1
  calc _ = q * paidBps * bpsDenominator * (98 * r.y * r.den) := by grind
    _ ≤ _ := this
    _ = _ := by grind

/-- **Inside the band an order is paid at least what its worst price
    gives.** -/
theorem Round.leastX_le_outX (r : Round) (hy : 0 < r.y) (h : r.inBand) (q : Amount) :
    r.leastX q ≤ r.outX q := by
  have hn : 0 < r.num := Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _)
  refine div_le_div_of_cross (Nat.mul_pos (Nat.mul_pos (by decide) hy) (by decide))
    (Nat.mul_pos hn (by decide)) ?_
  have := Nat.mul_le_mul_left (q * paidBps * bpsDenominator) h.2
  calc _ = q * paidBps * bpsDenominator * (100 * r.num * r.x) := by grind
    _ ≤ _ := this
    _ = _ := by grind

/-- Four times a product is at most the square of the sum. -/
private theorem four_mul_le_sq (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (a + (a + c)) * (a + (a + c)) = 4 * (a * (a + c)) + c * c := by grind
    omega
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (b + c + b) * (b + c + b) = 4 * ((b + c) * b) + c * c := by grind
    omega

/-- The arithmetic of `Round.product_le`: `u` and `v` are what the round pays.
    Strategy: with `S = xy + x·ty + tx·y`, what the pool keeps on each side is
    at least `S / num` and `S / den`, and `S² ≥ xy · num · den`. -/
private theorem kept_product_le (x y tx ty u v : Nat) (hx : 0 < x) (hy : 0 < y)
    (hu : u * (y + 2 * ty) ≤ ty * (x + 2 * tx)) (hv : v * (x + 2 * tx) ≤ tx * (y + 2 * ty)) :
    x * y ≤ (x + tx - u) * (y + ty - v) := by
  obtain ⟨S, hS₀⟩ : ∃ S, S = x * y + x * ty + tx * y := ⟨_, rfl⟩
  have kx : S ≤ (x + tx - u) * (y + 2 * ty) := by
    rw [Nat.sub_mul]
    have e : (x + tx) * (y + 2 * ty) = S + ty * (x + 2 * tx) := by rw [hS₀]; grind
    omega
  have ky : S ≤ (y + ty - v) * (x + 2 * tx) := by
    rw [Nat.sub_mul]
    have e : (y + ty) * (x + 2 * tx) = S + tx * (y + 2 * ty) := by rw [hS₀]; grind
    omega
  have hS : x * y * ((y + 2 * ty) * (x + 2 * tx)) ≤ S * S := by
    have h4 := four_mul_le_sq (x * ty) (tx * y)
    have e1 : x * y * ((y + 2 * ty) * (x + 2 * tx)) =
        x * y * (x * y) + 2 * (x * y * (x * ty)) + 2 * (x * y * (tx * y))
          + 4 * (x * ty * (tx * y)) := by grind
    have e2 : S * S = x * y * (x * y) + 2 * (x * y * (x * ty)) + 2 * (x * y * (tx * y))
          + (x * ty + tx * y) * (x * ty + tx * y) := by rw [hS₀]; grind
    omega
  have hpos : 0 < (y + 2 * ty) * (x + 2 * tx) := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_right (Nat.le_trans hS ?_) hpos
  calc S * S ≤ (x + tx - u) * (y + 2 * ty) * ((y + ty - v) * (x + 2 * tx)) := Nat.mul_le_mul kx ky
    _ = _ := by grind

/-- **The product of the reserves does not fall across a round**, whatever
    its orders were. -/
theorem Round.product_le (r : Round) :
    r.x * r.y ≤ (r.x + r.tx - r.outX r.ty) * (r.y + r.ty - r.outY r.tx) := by
  rcases Nat.eq_zero_or_pos r.x with hx | hx
  · simp [hx]
  rcases Nat.eq_zero_or_pos r.y with hy | hy
  · simp [hy]
  exact kept_product_le _ _ _ _ _ _ hx hy (out_mul_le r.ty r.den r.num) (out_mul_le r.tx r.num r.den)

/-! ## The same, either way -/

/-- Paying two orders costs no more than paying one of both amounts. -/
theorem Round.out_add_le (R : Round) (r : ResourceId) (p q : Amount) :
    R.out r p + R.out r q ≤ R.out r (p + q) := by
  unfold Round.out; split
  · exact R.outY_add_le p q
  · exact R.outX_add_le p q

/-- A larger order is paid no less. -/
theorem Round.out_mono (R : Round) (r : ResourceId) {p q : Amount} (h : p ≤ q) :
    R.out r p ≤ R.out r q := by
  unfold Round.out; split
  · exact R.outY_mono h
  · exact R.outX_mono h

/-- The band promises one order at least what it promises its parts. -/
theorem Round.least_add_le (R : Round) (r : ResourceId) (p q : Amount) :
    R.least r p + R.least r q ≤ R.least r (p + q) := by
  unfold Round.least Round.leastY Round.leastX
  split <;> · rw [Nat.add_mul, Nat.add_mul]; exact div_add_div_le _ _ _

/-- The band promises a larger order no less. -/
theorem Round.least_mono (R : Round) (r : ResourceId) {p q : Amount} (h : p ≤ q) :
    R.least r p ≤ R.least r q := by
  unfold Round.least; split <;>
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

/-- **A round that takes orders pays each at least what the band promises.** -/
theorem Round.least_le_out (R : Round) (h : R.sound) (r : ResourceId) (q : Amount) :
    R.least r q ≤ R.out r q := by
  obtain ⟨hx, hy, _, _, hband⟩ := h
  have pos {a : Nat} (ha : minimumLiquidity ≤ a) : 0 < a := Nat.lt_of_lt_of_le (by decide) ha
  unfold Round.least Round.out; split
  · exact R.leastY_le_outY (pos hx) hband q
  · exact R.leastX_le_outX (pos hy) hband q

/-- An order does not change what the band promises. -/
theorem Round.least_payIn (R : Round) (r r' : ResourceId) (p q : Amount) :
    (R.payIn r p).least r' q = R.least r' q := by
  unfold Round.payIn; split <;> rfl

end Swaps
end LegalKernel
