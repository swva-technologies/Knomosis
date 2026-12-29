-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Credits

/-!
Knomosis.StepVMRoot.Balances: `StepPlan.planBalances3`, from the deployed
bytes: the balances after the step (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence LegalKernel.Encoding

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256}

/-- What a transfer leaves: whether it applies, and the two balances. -/
def moved (same : Prop) [Decidable same] (x y amt : Nat) : Nat × Nat × Nat :=
  if 0 < amt ∧ amt ≤ x then
    if same then (1, x, x) else if y + amt < 2 ^ 256 then (1, x - amt, y + amt) else (0, x, y)
  else (0, x, y)

/-- The other answer, asked the other way round. -/
theorem yes_not' {p : Prop} [Decidable p] : (Nat.toU256 0).eqCheck (yes p) = yes (¬ p) := by
  by_cases h : p <;> simp only [yes, h, ↓reduceIte, not_true_eq_false, not_false_eq_true] <;>
    decide +kernel

/-- A sum that wraps is less than what it adds to. -/
theorem yes_wraps {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (x + y).toU256.ltCheck x.toU256 = yes (¬ x + y < 2 ^ 256) := by
  simp only [yes, U256.ltCheck, U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256, toNat_word hx,
    Nat.lowBits_eq]
  simp only [show ((x + y) % 2 ^ 256 < x) ↔ ¬ x + y < 2 ^ 256 by omega]
  split <;> decide +kernel

/-- The same, of the two words. -/
theorem yes_wraps' {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (x.toU256 + y.toU256).ltCheck x.toU256 = yes (¬ x + y < 2 ^ 256) := by
  rw [← yes_wraps hx hy, Nat.toU256_add_toU256]

theorem yes_true : yes True = Nat.toU256 1 := rfl
theorem yes_false : yes False = Nat.toU256 0 := rfl

/-- What a transfer does, one test after another. -/
theorem moved_cases {same : Prop} [Decidable same] {x y amt : Nat} (hx : x < 2 ^ 256) :
    (if amt = 0 then
      if amt = 0 then Q (.returned ⟨y.toU256 :: x.toU256 :: Nat.toU256 0 :: s, m⟩) else
        if ¬ same then
          if ¬ y + amt < 2 ^ 256 then Q (.returned ⟨y.toU256 :: x.toU256 :: Nat.toU256 0 :: s, m⟩)
          else Enter prog ctx 223 ⟨x.toU256 :: amt.toU256 :: Nat.toU256 0x5633 :: amt.toU256 ::
            Nat.toU256 0x5639 :: ret :: y.toU256 :: s, m⟩ (Then prog ctx t_5633_c112 Q)
        else Q (.returned ⟨x.toU256 :: x.toU256 :: Nat.toU256 1 :: s, m⟩)
    else
      if x < amt then Q (.returned ⟨y.toU256 :: x.toU256 :: Nat.toU256 0 :: s, m⟩) else
        if ¬ same then
          if ¬ y + amt < 2 ^ 256 then Q (.returned ⟨y.toU256 :: x.toU256 :: Nat.toU256 0 :: s, m⟩)
          else Enter prog ctx 223 ⟨x.toU256 :: amt.toU256 :: Nat.toU256 0x5633 :: amt.toU256 ::
            Nat.toU256 0x5639 :: ret :: y.toU256 :: s, m⟩ (Then prog ctx t_5633_c112 Q)
        else Q (.returned ⟨x.toU256 :: x.toU256 :: Nat.toU256 1 :: s, m⟩)) ↔
      Q (.returned ⟨(moved same x y amt).2.2.toU256 :: (moved same x y amt).2.1.toU256 ::
        (moved same x y amt).1.toU256 :: s, m⟩) := by
  unfold moved
  by_cases h0 : amt = 0
  · simp only [h0, Nat.lt_irrefl, false_and, ↓reduceIte]
  · by_cases h1 : x < amt
    · simp only [h0, h1, Nat.pos_of_ne_zero h0, Nat.not_le.mpr h1, and_false, ↓reduceIte]
    · simp only [h0, h1, Nat.pos_of_ne_zero h0, Nat.not_lt.mp h1, and_true, ↓reduceIte]
      by_cases h2 : same
      · simp only [h2, not_true_eq_false, ↓reduceIte]
      · by_cases h3 : y + amt < 2 ^ 256
        · simp only [h2, h3, not_true_eq_false, not_false_eq_true, ↓reduceIte]
          rw [less_enter (by omega) hx]
          steps_mem [sum_enter h3]
        · simp only [h2, h3, not_false_eq_true, ↓reduceIte]

/-- **A transfer** between two accounts. -/
theorem move_enter {x y amt a b : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : amt < 2 ^ 256)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Enter prog ctx 234 ⟨x.toU256 :: y.toU256 :: a.toU256 :: b.toU256 :: amt.toU256 :: ret :: s,
    m⟩ Q ↔
      Q (.returned ⟨(moved (a = b) x y amt).2.2.toU256 :: (moved (a = b) x y amt).2.1.toU256 ::
        (moved (a = b) x y amt).1.toU256 :: s, m⟩) := by
  steps_mem [code 234, code 115, code 116, code 113, code 112, code 111, yes_zero, yes_not,
    yes_eq_zero, low64 ha, low64' ha, low64 hb,
    low64' hb, yes_eq, yes_gt, yes_lt, not_not, yes_wraps]
  exact moved_cases hx

/-- **A transfer** with the gas pool. -/
theorem move_enter1 {x y amt a : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : amt < 2 ^ 256)
    (ha : a < 2 ^ 64) :
    Enter prog ctx 237 ⟨x.toU256 :: y.toU256 :: a.toU256 :: amt.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (1 = a) x y amt).2.2.toU256 :: (moved (1 = a) x y amt).2.1.toU256 ::
        (moved (1 = a) x y amt).1.toU256 :: s, m⟩) := by
  steps_mem [code 237, code 110, code 113, code 112, code 111, yes_zero, yes_not, yes_eq_zero,
    low64 ha, low64' ha, yes_eq, yes_gt, yes_lt, not_not, yes_wraps]
  exact moved_cases hx

/-- **A transfer** with the reserve. -/
theorem move_enter3 {x y amt a : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : amt < 2 ^ 256)
    (ha : a < 2 ^ 64) :
    Enter prog ctx 236 ⟨x.toU256 :: y.toU256 :: a.toU256 :: amt.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (3 = a) x y amt).2.2.toU256 :: (moved (3 = a) x y amt).2.1.toU256 ::
        (moved (3 = a) x y amt).1.toU256 :: s, m⟩) := by
  steps_mem [code 236, code 114, code 113, code 112, code 111, yes_zero, yes_not, yes_eq_zero,
    low64 ha, low64' ha, yes_eq, yes_gt, yes_lt, not_not, yes_wraps]
  exact moved_cases hx

/-- What a credit leaves. -/
def credited (y amt : Nat) : Nat × Nat :=
  if 0 < amt ∧ y + amt < 2 ^ 256 then (1, y + amt) else (0, y)

/-- What a debit leaves. -/
def debited (x amt : Nat) : Nat × Nat :=
  if 0 < amt ∧ amt ≤ x then (1, x - amt) else (0, x)

/-- What a deposit leaves. -/
def deposited (y amt : Nat) : Nat × Nat :=
  if y + amt < 2 ^ 256 then (1, y + amt) else (0, y)

section Kinds

variable {d : U256} {xs : List UInt8} {signer x y amt a b : Nat}

/-- **A transfer action.** -/
theorem planned_transfer (h : BytesIn ctx d xs) (h1 : Has xs 8 (uint64BE a).data.toList)
    (h2 : Has xs 16 (uint64BE b).data.toList) (h3 : Has xs 24 (uint256BE amt).data.toList)
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : amt < 2 ^ 256) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Enter prog ctx 275 ⟨Nat.toU256 0 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (a = b) x y amt).2.2.toU256 :: (moved (a = b) x y amt).2.1.toU256 ::
        (moved (a = b) x y amt).1.toU256 :: s, m⟩) := by
  steps_lit [code 275, field8_8 h h1 ha, field8_16 h h2 hb, low64 ha, low64' ha, low64 hb,
    low64' hb,
    field32_24 h h3 hz, move_enter hx hy hz ha hb]

/-- **A credit**: `mint` and `reward`. -/
theorem planned_credit {k : Nat} (hk : k = 1 ∨ k = 5) (h : BytesIn ctx d xs)
    (h3 : Has xs 16 (uint256BE amt).data.toList)
    (hx : x < 2 ^ 256) (hz : amt < 2 ^ 256) :
    Enter prog ctx 275 ⟨k.toU256 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨y.toU256 :: (credited x amt).2.toU256 ::
        (credited x amt).1.toU256 :: s, m⟩) := by
  rcases hk with rfl | rfl <;>
  steps_lit [code 275, code 104, code 105, code 106, code 108, field32_16 h h3 hz, yes_zero hz,
    yes_not, yes_not',
    yes_eq_zero, yes_wraps' hx hz, yes_gt hz hx, not_not]
  all_goals
    unfold credited
    by_cases h0 : amt = 0
    · simp only [h0, Nat.lt_irrefl, false_and, ↓reduceIte, not_true_eq_false,
        yes_false]
    · by_cases h1 : x + amt < 2 ^ 256
      · simp only [h0, h1, Nat.pos_of_ne_zero h0, and_true, ↓reduceIte, yes_true]
        steps_mem [sum_enter h1]
      · simp only [h0, h1, Nat.pos_of_ne_zero h0, and_false, ↓reduceIte, yes_false]

/-- **A debit**: `burn` and `withdraw`. -/
theorem planned_debit {k : Nat} (hk : k = 2 ∨ k = 14) (h : BytesIn ctx d xs)
    (h3 : Has xs 16 (uint256BE amt).data.toList)
    (hx : x < 2 ^ 256) (hz : amt < 2 ^ 256) :
    Enter prog ctx 275 ⟨k.toU256 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨y.toU256 :: (debited x amt).2.toU256 ::
        (debited x amt).1.toU256 :: s, m⟩) := by
  rcases hk with rfl | rfl <;>
  steps_lit [code 275, code 104, code 105, code 106, code 107, field32_16 h h3 hz, yes_zero hz,
    yes_not, yes_not',
    yes_eq_zero, yes_wraps' hx hz, yes_gt hz hx, not_not, Nat.not_lt]
  all_goals
    unfold debited
    by_cases h0 : amt = 0
    · simp only [h0, Nat.lt_irrefl, false_and, ↓reduceIte, not_true_eq_false,
        yes_false]
    · by_cases h1 : amt ≤ x
      · simp only [h0, h1, Nat.pos_of_ne_zero h0, and_true, ↓reduceIte, yes_true]
        steps_mem [less_enter h1 hx]
      · simp only [h0, h1, Nat.pos_of_ne_zero h0, and_false, ↓reduceIte, yes_false]

/-- **A deposit.** -/
theorem planned_deposit (h : BytesIn ctx d xs)
    (h3 : Has xs 16 (uint256BE amt).data.toList)
    (hx : x < 2 ^ 256) (hz : amt < 2 ^ 256) :
    Enter prog ctx 275 ⟨Nat.toU256 13 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨y.toU256 :: (deposited x amt).2.toU256 ::
        (deposited x amt).1.toU256 :: s, m⟩) := by
  steps_lit [code 275, code 104, code 105, code 106, field32_16 h h3 hz, yes_zero hz, yes_not,
    yes_not',
    yes_eq_zero, yes_wraps' hx hz, yes_gt hz hx, not_not]
  unfold deposited
  by_cases h1 : x + amt < 2 ^ 256
  · simp only [h1, ↓reduceIte, yes_true]
    steps_mem [sum_enter h1]
  · simp only [h1, ↓reduceIte, yes_false]

/-- The wei of a number of budget units. -/
theorem wei_word {units : Nat} (hu : units < 2 ^ 64) :
    Nat.toU256 1000000000 * units.toU256 = (1000000000 * units).toU256 ∧
      (1000000000 * units).toU256 / Nat.toU256 1000000000 - units.toU256 = 0 := by
  refine ⟨eq_word ?_, ?_⟩
  · rw [U256.toNat_mul, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]; omega
  · have e : (1000000000 * units).toU256 / Nat.toU256 1000000000 = units.toU256 := eq_word (by
      rw [U256.toNat_div (by decide +kernel), toNat_word (by omega), toNat_word (by omega)]; omega)
    rw [e]
    exact U256.toNat_inj _ _ (by
      rw [U256.toNat_sub, Nat.lowBits_eq, toNat_word (by omega),
      show (0 : U256).toNat = 0 from rfl]; omega)

/-- **A top-up**: the signer pays the pool. -/
theorem planned_topUp {units : Nat} (h : BytesIn ctx d xs) (h1 : Has xs 8 (uint64BE units).data.toList)
    (hu : units < 2 ^ 64) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hs : signer < 2 ^ 64) :
    Enter prog ctx 275 ⟨Nat.toU256 20 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (1 = signer) x y (1000000000 * units)).2.2.toU256 ::
        (moved (1 = signer) x y (1000000000 * units)).2.1.toU256 ::
        (moved (1 = signer) x y (1000000000 * units)).1.toU256 :: s, m⟩) := by
  steps_lit [code 275, code 104, code 105, field8_8 h h1 hu, wei_word hu, ite_true,
    move_enter1 hx hy (show 1000000000 * units < 2 ^ 256 by omega) hs]

/-- **A sale of budget**: the pool pays the signer. -/
theorem planned_sell {units : Nat} (h : BytesIn ctx d xs) (h1 : Has xs 0 (uint64BE units).data.toList)
    (hu : units < 2 ^ 64) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hs : signer < 2 ^ 64) :
    Enter prog ctx 275 ⟨Nat.toU256 32 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (1 = signer) x y (1000000000 * units)).2.2.toU256 ::
        (moved (1 = signer) x y (1000000000 * units)).2.1.toU256 ::
        (moved (1 = signer) x y (1000000000 * units)).1.toU256 :: s, m⟩) := by
  steps_lit [code 275, code 104, code 105, field8_0 h h1 hu, wei_word hu, ite_true,
    move_enter1 hx hy (show 1000000000 * units < 2 ^ 256 by omega) hs]

/-- **An order**: the signer pays the reserve. -/
theorem planned_order (h : BytesIn ctx d xs) (h1 : Has xs 16 (uint256BE amt).data.toList)
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : amt < 2 ^ 256) (hs : signer < 2 ^ 64) :
    Enter prog ctx 275 ⟨Nat.toU256 33 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (3 = signer) x y amt).2.2.toU256 ::
        (moved (3 = signer) x y amt).2.1.toU256 :: (moved (3 = signer) x y amt).1.toU256 :: s,
        m⟩) := by
  steps_lit [code 275, code 104, code 105, field32_16 h h1 hz, move_enter3 hx hy hz hs]

/-- **A settlement**: the reserve pays the account. -/
theorem planned_settle (h : BytesIn ctx d xs) (h1 : Has xs 16 (uint64BE a).data.toList)
    (h2 : Has xs 24 (uint256BE amt).data.toList)
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : amt < 2 ^ 256) (ha : a < 2 ^ 64) :
    Enter prog ctx 275 ⟨Nat.toU256 34 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (3 = a) x y amt).2.2.toU256 ::
        (moved (3 = a) x y amt).2.1.toU256 :: (moved (3 = a) x y amt).1.toU256 :: s, m⟩) := by
  steps_lit [code 275, code 104, code 105, field8_16 h h1 ha, field32_24 h h2 hz, low64 ha, low64' ha,
    move_enter3 hx hy hz ha]

/-- **A payment** out of a room's treasury. -/
theorem planned_payout {room r acc : Nat} (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h2 : Has xs 18 (Encodable.encode (T := Nat) 2))
    (h3 : Has xs 27 (Encodable.encode (T := Nat) r)) (b3 : r < 2 ^ 64)
    (h4 : Has xs 36 (Encodable.encode (T := Nat) acc)) (b4 : acc < 2 ^ 64)
    (h5 : Has xs 45 (encodeAmount amt)) (hz : amt < 2 ^ 256)
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    Enter prog ctx 275 ⟨Nat.toU256 31 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (0x8000000000000000 ||| room = acc) x y amt).2.2.toU256 ::
        (moved (0x8000000000000000 ||| room = acc) x y amt).2.1.toU256 ::
        (moved (0x8000000000000000 ||| room = acc) x y amt).1.toU256 :: s, m⟩) := by
  have hb : 0x8000000000000000 ||| room < 2 ^ 64 := Nat.or_lt_two_pow (by omega) b0
  steps_lit [code 275, code 104, code 105, isPayment_enter h h2 (by omega),
    payout_enter h h2 h3 b3 h4 b4 h5 hz, show 2 ≤ 2 by omega, ite_true,
    readFirst_enter h h0 b0, treasury_top b0, move_enter hx hy hz hb b4]

/-- **The price of a deal** that a room opens, out of its treasury. -/
theorem planned_opening {room res amount minPay : Nat} (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h2 : Has xs 18 (Encodable.encode (T := Nat) 3))
    (h3 : Has xs 68 (Encodable.encode (T := Nat) res)) (b3 : res < 2 ^ 64)
    (h4 : Has xs 113 (encodeAmount amount)) (b4 : amount < LegalKernel.Swaps.sizeLimit)
    (h5 : Has xs 188 (encodeAmount minPay)) (b5 : minPay < LegalKernel.Swaps.sizeLimit)
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    Enter prog ctx 275 ⟨Nat.toU256 31 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (0x8000000000000000 ||| room = 2) x y (amount + 3 * max minPay (amount / 30))).2.2.toU256 ::
        (moved (0x8000000000000000 ||| room = 2) x y (amount + 3 * max minPay (amount / 30))).2.1.toU256 ::
        (moved (0x8000000000000000 ||| room = 2) x y (amount + 3 * max minPay (amount / 30))).1.toU256 :: s, m⟩) := by
  have hb : 0x8000000000000000 ||| room < 2 ^ 64 := Nat.or_lt_two_pow (by omega) b0
  have hz : amount + 3 * max minPay (amount / 30) < 2 ^ 256 := by
    unfold LegalKernel.Swaps.sizeLimit at b4 b5; omega
  steps_lit [code 275, code 104, code 105, isPayment_enter h h2 (by omega),
    dealPayment_enter h h2 h3 b3 h4 b4 h5 b5, show 2 ≤ 3 by omega, ite_true,
    readFirst_enter h h0 b0, treasury_top b0, move_enter hx hy hz hb (show 2 < 2 ^ 64 by omega)]

/-- An action that has no rule of its own. -/
theorem kind_not {k j : Nat} (hk : k < 256) (hj : j < 256) (h : k ≠ j) :
    k.toU256.eqCheck j.toU256 = 0 := by
  rw [yes_eq (by omega) (by omega), yes, ite_eq_right h]; rfl

/-- **An action that moves no balance.** -/
theorem planned_none {k : Nat} (hk : k < 256)
    (hn : k ∉ [0, 1, 2, 5, 13, 14, 20, 31, 32, 33, 34]) :
    Enter prog ctx 275 ⟨k.toU256 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨y.toU256 :: x.toU256 :: Nat.toU256 1 :: s, m⟩) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨n0, n1, n2, n5, n13, n14, n20, n31, n32, n33, n34⟩ := hn
  have e {j : Nat} (hj : j < 256) (h : k ≠ j) := kind_not hk hj h
  have e34 : (Nat.toU256 34).eqCheck k.toU256 = 0 := kind_not (by omega) hk (Ne.symm n34)
  have e0 : k.toU256.eqCheck 0 = 0 := e (j := 0) (by omega) n0
  have z1 : (0 : U256).eqCheck 0 = Nat.toU256 1 := by decide +kernel
  have z2 : ¬ Nat.toU256 1 = 0 := by decide +kernel
  have z3 : ¬ k.toU256 - Nat.toU256 31 = 0 := by
    have h : k.toU256.toNat = k := toNat_word (by omega)
    intro h0
    have h1 := congrArg U256.toNat h0
    rw [U256.toNat_sub, h, toNat_word (by omega), Nat.lowBits_eq,
    show (0 : U256).toNat = 0 from rfl] at h1
    omega
  steps [code 275, code 104, code 105, code 231, kind_byte' hk, ite_true, ite_false, e0,
    e (j := 1) (by omega) n1, e (j := 2) (by omega) n2, e (j := 5) (by omega) n5,
    e (j := 13) (by omega) n13, e (j := 14) (by omega) n14, e (j := 20) (by omega) n20,
    e (j := 32) (by omega) n32, e (j := 33) (by omega) n33, e34, z1, z2, z3,
    show Nat.toU256 0 = (0 : U256) from rfl]

/-- **An enactment that pays nobody.** -/
theorem planned_enact {e : Nat} (h : BytesIn ctx d xs)
    (h2 : Has xs 18 (Encodable.encode (T := Nat) e)) (he : e < 2) :
    Enter prog ctx 275 ⟨Nat.toU256 31 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨y.toU256 :: x.toU256 :: Nat.toU256 1 :: s, m⟩) := by
  steps_lit [code 275, code 104, code 105, isPayment_enter h h2 (by omega), show ¬2 ≤ e by omega, ite_false]

/-- What a deposit with a fee leaves: whether it applies, and the balances of the
    recipient, the pool and the reserve. -/
def shared (acc x y z user pool seed : Nat) : Nat × Nat × Nat × Nat :=
  let ny := (if acc = 1 then x + user else y) + (pool - seed)
  let nz := (if acc = 3 then x + user else z) + seed
  if x + user < 2 ^ 256 ∧ seed ≤ pool ∧ ny < 2 ^ 256 ∧ nz < 2 ^ 256 then
    (1, if acc = 3 then nz else if acc = 1 then ny else x + user, ny, nz)
  else (0, x, y, z)

/-- **`deriveDepositWithFeeBalances`.** -/
theorem shared_enter {acc z user pool seed : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (hz : z < 2 ^ 256) (hu : user < 2 ^ 256) (hp : pool < 2 ^ 256) (hs : seed < 2 ^ 256)
    (ha : acc < 2 ^ 64) :
    Enter prog ctx 279 ⟨x.toU256 :: y.toU256 :: z.toU256 :: acc.toU256 :: user.toU256 ::
        pool.toU256 :: seed.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(shared acc x y z user pool seed).2.2.2.toU256 ::
        (shared acc x y z user pool seed).2.2.1.toU256 ::
        (shared acc x y z user pool seed).2.1.toU256 ::
        (shared acc x y z user pool seed).1.toU256 :: s, m⟩) := by
  steps_lit [code 279, code 99, yes_wraps' hx hu, yes_not, yes_eq_zero, yes_gt hs hp, not_not]
  by_cases h1 : x + user < 2 ^ 256
  swap
  · simp only [shared, h1, false_and, not_false_eq_true, ↓reduceIte]
  by_cases h2 : pool < seed
  · simp only [shared, h1, h2, Nat.not_le.mpr h2, and_false, false_and, not_true_eq_false,
    ↓reduceIte]
  have hd : pool - seed < 2 ^ 256 := by omega
  simp only [h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte]
  steps_lit [less_enter (Nat.not_lt.mp h2) hp, sum_enter h1, low64 ha,
    yes_eq (show acc < 2 ^ 256 by omega)
    (show 1 < 2 ^ 256 by omega), yes_not, yes_eq_zero, not_not]
  have h2' : seed ≤ pool := Nat.not_lt.mp h2
  have h1' : x + user < 2 ^ 256 := h1
  simp only [shared, h1', h2', true_and]
  have b3 : acc.toU256.eqCheck (Nat.toU256 3) = yes (acc = 3) := yes_eq (by omega) (by omega)
  generalize pool - seed = net at hd ⊢
  generalize x + user = nx at h1 ⊢
  have one_three : ¬ 1 = 3 := by omega
  have three_one : ¬ 3 = 1 := by omega
  by_cases a1 : acc = 1
  · subst a1
    simp only [↓reduceIte, one_three]
    by_cases h3 : nx + net < 2 ^ 256
    swap
    · steps_lit [code 100, yes_wraps' h1 hd, h3, yes_eq_zero, false_and,
        not_not, ite_false]
    by_cases h4 : z + seed < 2 ^ 256
    · steps_lit [code 100, code 101, code 102, code 103, yes_wraps' h1 hd, h3, sum_enter h3, b3,
        yes_wraps' hz hs, h4, sum_enter h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]
    · steps_lit [code 100, code 101, code 102, code 103, yes_wraps' h1 hd, h3, sum_enter h3, b3,
        yes_wraps' hz hs, h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]
  by_cases a3 : acc = 3
  · subst a3
    simp only [↓reduceIte, three_one]
    by_cases h3 : y + net < 2 ^ 256
    swap
    · steps_lit [code 100, yes_wraps' hy hd, h3, yes_eq_zero, false_and,
        not_not, ite_false]
    by_cases h4 : nx + seed < 2 ^ 256
    · steps_lit [code 100, code 101, code 102, code 103, yes_wraps' hy hd, h3, sum_enter h3, b3,
        yes_wraps' h1 hs, h4, sum_enter h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]
    · steps_lit [code 100, code 101, code 102, code 103, yes_wraps' hy hd, h3, sum_enter h3, b3,
        yes_wraps' h1 hs, h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]
  · simp only [↓reduceIte, a1, a3] at b3 ⊢
    by_cases h3 : y + net < 2 ^ 256
    swap
    · steps_lit [code 100, yes_wraps' hy hd, h3, yes_eq_zero, false_and,
        not_not, ite_false]
    by_cases h4 : z + seed < 2 ^ 256
    · steps_lit [code 100, code 101, code 102, code 103, yes_wraps' hy hd, h3, sum_enter h3, b3,
        yes_wraps' hz hs, h4, sum_enter h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]
    · steps_lit [code 100, code 101, code 102, code 103, yes_wraps' hy hd, h3, sum_enter h3, b3,
        yes_wraps' hz hs, h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]

/-- **A deposit with a fee** shares its money among three accounts. -/
theorem planned_fee {acc z user pool seed : Nat} (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (uint64BE acc).data.toList) (ha : acc < 2 ^ 64)
    (h1 : Has xs 8 (uint256BE user).data.toList) (hu : user < 2 ^ 256)
    (h2 : Has xs 40 (uint256BE pool).data.toList) (hp : pool < 2 ^ 256)
    (h3 : Has xs 80 (uint256BE seed).data.toList) (hs : seed < 2 ^ 256)
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : z < 2 ^ 256) :
    Enter prog ctx 206 ⟨Nat.toU256 19 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: z.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(shared acc x y z user pool seed).2.2.2.toU256 ::
        (shared acc x y z user pool seed).2.2.1.toU256 ::
        (shared acc x y z user pool seed).2.1.toU256 ::
        (shared acc x y z user pool seed).1.toU256 :: s, m⟩) := by
  steps_lit [code 206, field8_0 h h0 ha, field32_8 h h1 hu, field32_40 h h2 hp, field32_80 h h3 hs,
    low64 ha, low64' ha, shared_enter hx hy hz hu hp hs ha]

/-- **Every other action** moves at most two balances. -/
theorem planned_two {k z : Nat} (hk : k < 256) (hn : k ≠ 19) :
    Enter prog ctx 206 ⟨k.toU256 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: z.toU256 :: ret :: s, m⟩ Q ↔
      Enter prog ctx 275 ⟨k.toU256 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: Nat.toU256 0x32aa :: z.toU256 :: ret :: s,
        m⟩ (Then prog ctx t_32aa_c206 Q) := by
  steps_lit [code 206, kind_byte hk, kind_byte' hk, kind_not hk (show 19 < 256 by omega) hn,
    ite_true]

/-- What such an action hands back. -/
theorem two_back {a b c z : U256} :
    Then prog ctx t_32aa_c206 Q (.returned ⟨b :: a :: c :: z :: ret :: s, m⟩) ↔
      Q (.returned ⟨z :: b :: a :: c :: s, m⟩) := by
  steps_lit []

end Kinds

end Knomosis.StepVMRoot
