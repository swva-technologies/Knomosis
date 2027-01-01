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
          else Enter prog ctx 213 ⟨x.toU256 :: amt.toU256 :: Nat.toU256 0x4cbb :: amt.toU256 ::
            Nat.toU256 0x4cc1 :: ret :: y.toU256 :: s, m⟩ (Then prog ctx t_4cbb_c106 Q)
        else Q (.returned ⟨x.toU256 :: x.toU256 :: Nat.toU256 1 :: s, m⟩)
    else
      if x < amt then Q (.returned ⟨y.toU256 :: x.toU256 :: Nat.toU256 0 :: s, m⟩) else
        if ¬ same then
          if ¬ y + amt < 2 ^ 256 then Q (.returned ⟨y.toU256 :: x.toU256 :: Nat.toU256 0 :: s, m⟩)
          else Enter prog ctx 213 ⟨x.toU256 :: amt.toU256 :: Nat.toU256 0x4cbb :: amt.toU256 ::
            Nat.toU256 0x4cc1 :: ret :: y.toU256 :: s, m⟩ (Then prog ctx t_4cbb_c106 Q)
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
    Enter prog ctx 276 ⟨x.toU256 :: y.toU256 :: a.toU256 :: b.toU256 :: amt.toU256 :: ret :: s,
    m⟩ Q ↔
      Q (.returned ⟨(moved (a = b) x y amt).2.2.toU256 :: (moved (a = b) x y amt).2.1.toU256 ::
        (moved (a = b) x y amt).1.toU256 :: s, m⟩) := by
  steps_mem [code 276, code 109, code 110, code 107, code 106, code 105, yes_zero, yes_not, yes_eq_zero, low64 ha, low64' ha, low64 hb,
    low64' hb, yes_eq, yes_gt, yes_lt, not_not, yes_wraps]
  exact moved_cases hx

/-- **A transfer** with the gas pool. -/
theorem move_enter1 {x y amt a : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : amt < 2 ^ 256)
    (ha : a < 2 ^ 64) :
    Enter prog ctx 279 ⟨x.toU256 :: y.toU256 :: a.toU256 :: amt.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (1 = a) x y amt).2.2.toU256 :: (moved (1 = a) x y amt).2.1.toU256 ::
        (moved (1 = a) x y amt).1.toU256 :: s, m⟩) := by
  steps_mem [code 279, code 104, code 107, code 106, code 105, yes_zero, yes_not, yes_eq_zero,
    low64 ha, low64' ha, yes_eq, yes_gt, yes_lt, not_not, yes_wraps]
  exact moved_cases hx

/-- **A transfer** with the reserve. -/
theorem move_enter3 {x y amt a : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : amt < 2 ^ 256)
    (ha : a < 2 ^ 64) :
    Enter prog ctx 278 ⟨x.toU256 :: y.toU256 :: a.toU256 :: amt.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (3 = a) x y amt).2.2.toU256 :: (moved (3 = a) x y amt).2.1.toU256 ::
        (moved (3 = a) x y amt).1.toU256 :: s, m⟩) := by
  steps_mem [code 278, code 108, code 107, code 106, code 105, yes_zero, yes_not, yes_eq_zero,
    low64 ha, low64' ha, yes_eq, yes_gt, yes_lt, not_not, yes_wraps]
  exact moved_cases hx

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
    Enter prog ctx 256 ⟨Nat.toU256 0 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (a = b) x y amt).2.2.toU256 :: (moved (a = b) x y amt).2.1.toU256 ::
        (moved (a = b) x y amt).1.toU256 :: s, m⟩) := by
  steps_lit [code 256, field8_8 h h1 ha, field8_16 h h2 hb, low64 ha, low64' ha, low64 hb,
    low64' hb,
    field32_24 h h3 hz, move_enter hx hy hz ha hb]

/-- **A debit**: `withdraw`. -/
theorem planned_debit (h : BytesIn ctx d xs)
    (h3 : Has xs 16 (uint256BE amt).data.toList)
    (hx : x < 2 ^ 256) (hz : amt < 2 ^ 256) :
    Enter prog ctx 256 ⟨Nat.toU256 14 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨y.toU256 :: (debited x amt).2.toU256 ::
        (debited x amt).1.toU256 :: s, m⟩) := by
  steps_lit [code 256, code 98, code 99, field32_16 h h3 hz, yes_zero hz,
    yes_not, yes_not',
    yes_eq_zero, yes_wraps' hx hz, yes_gt hz hx, not_not, Nat.not_lt]
  · unfold debited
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
    Enter prog ctx 256 ⟨Nat.toU256 13 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨y.toU256 :: (deposited x amt).2.toU256 ::
        (deposited x amt).1.toU256 :: s, m⟩) := by
  steps_lit [code 256, code 98, field32_16 h h3 hz, yes_zero hz, yes_not,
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
    Enter prog ctx 256 ⟨Nat.toU256 20 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (1 = signer) x y (1000000000 * units)).2.2.toU256 ::
        (moved (1 = signer) x y (1000000000 * units)).2.1.toU256 ::
        (moved (1 = signer) x y (1000000000 * units)).1.toU256 :: s, m⟩) := by
  steps_lit [code 256, field8_8 h h1 hu, wei_word hu, ite_true,
    move_enter1 hx hy (show 1000000000 * units < 2 ^ 256 by omega) hs]

/-- **A sale of budget**: the pool pays the signer. -/
theorem planned_sell {units : Nat} (h : BytesIn ctx d xs) (h1 : Has xs 0 (uint64BE units).data.toList)
    (hu : units < 2 ^ 64) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hs : signer < 2 ^ 64) :
    Enter prog ctx 256 ⟨Nat.toU256 32 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (1 = signer) x y (1000000000 * units)).2.2.toU256 ::
        (moved (1 = signer) x y (1000000000 * units)).2.1.toU256 ::
        (moved (1 = signer) x y (1000000000 * units)).1.toU256 :: s, m⟩) := by
  steps_lit [code 256, field8_0 h h1 hu, wei_word hu, ite_true,
    move_enter1 hx hy (show 1000000000 * units < 2 ^ 256 by omega) hs]

/-- **An order**: the signer pays the reserve. -/
theorem planned_order (h : BytesIn ctx d xs) (h1 : Has xs 16 (uint256BE amt).data.toList)
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : amt < 2 ^ 256) (hs : signer < 2 ^ 64) :
    Enter prog ctx 256 ⟨Nat.toU256 33 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (3 = signer) x y amt).2.2.toU256 ::
        (moved (3 = signer) x y amt).2.1.toU256 :: (moved (3 = signer) x y amt).1.toU256 :: s,
        m⟩) := by
  steps_lit [code 256, field32_16 h h1 hz, move_enter3 hx hy hz hs]

/-- **A settlement**: the reserve pays the account. -/
theorem planned_settle (h : BytesIn ctx d xs) (h1 : Has xs 16 (uint64BE a).data.toList)
    (h2 : Has xs 24 (uint256BE amt).data.toList)
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : amt < 2 ^ 256) (ha : a < 2 ^ 64) :
    Enter prog ctx 256 ⟨Nat.toU256 34 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (3 = a) x y amt).2.2.toU256 ::
        (moved (3 = a) x y amt).2.1.toU256 :: (moved (3 = a) x y amt).1.toU256 :: s, m⟩) := by
  steps_lit [code 256, field8_16 h h1 ha, field32_24 h h2 hz, low64 ha, low64' ha,
    move_enter3 hx hy hz ha]

/-- **What a payment does**: who pays whom how much, as the contract reads it. -/
structure PaysAs (ctx : Env) (k : Nat) (d : U256) (len payer payee amt : Nat) : Prop where
  /-- It pays. -/
  pays : ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
    Enter prog ctx 220 ⟨k.toU256 :: d :: len.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 1 :: s, m⟩)
  /-- Who pays whom. -/
  parties : ∃ r : U256, ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
    Enter prog ctx 183 ⟨k.toU256 :: d :: len.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨payee.toU256 :: payer.toU256 :: r :: s, m⟩)
  /-- How much. -/
  amount : ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
    Enter prog ctx 275 ⟨k.toU256 :: d :: len.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨amt.toU256 :: s, m⟩)
  /-- An account. -/
  payer_lt : payer < 2 ^ 64
  /-- An account. -/
  payee_lt : payee < 2 ^ 64
  /-- A word. -/
  amount_lt : amt < 2 ^ 256

/-- **A payment** out of an account of a room. -/
theorem planned_payment {k payer payee : Nat} (hk : k ∈ [31, 43, 44, 46, 47]) (h : PaysAs ctx k d xs.length payer payee amt)
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    Enter prog ctx 256 ⟨k.toU256 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(moved (payer = payee) x y amt).2.2.toU256 :: (moved (payer = payee) x y amt).2.1.toU256 ::
        (moved (payer = payee) x y amt).1.toU256 :: s, m⟩) := by
  obtain ⟨r, hr⟩ := h.parties
  have h1 {Q m ret s} := @PaysAs.pays _ _ _ _ _ _ _ h Q m ret s
  have h2 {Q m ret s} := @PaysAs.amount _ _ _ _ _ _ _ h Q m ret s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    steps_lit [code 256, h1, hr, h2, move_enter hx hy h.amount_lt h.payer_lt h.payee_lt]

/-- An enactment that pays. -/
theorem enact_pays {e : Nat} (h : BytesIn ctx d xs) (h2 : Has xs 18 (Encodable.encode (T := Nat) e)) (he : e = 2 ∨ e = 3 ∨ e = 6) :
    Enter prog ctx 220 ⟨Nat.toU256 31 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 1 :: s, m⟩) := by
  rw [isPayment_enter h h2 (by omega), ite_eq_left he]

/-- The account of a room, with its two top bits. -/
theorem account_lt {top room : Nat} (ht : top < 2 ^ 64) (b0 : room < 2 ^ 64) : top ||| room < 2 ^ 64 := Nat.or_lt_two_pow ht b0

section Paid

/-- The word that holds `each * count`, if one does. -/
theorem product_word {each count : Nat} (b4 : each < 2 ^ 256) (b5 : count < 2 ^ 64) (h0 : count ≠ 0) :
    (((each * count).toU256 / count.toU256).eqCheck each.toU256 = yes (each * count < 2 ^ 256)) := by
  have e1 : (each * count).toU256 = (each * count % 2 ^ 256).toU256 := eq_word (by
    rw [U256.toNat_toU256, Nat.lowBits_eq])
  have hm : each * count % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hd := Nat.lt_of_le_of_lt (Nat.div_le_self (each * count % 2 ^ 256) count) hm
  rw [e1, word_div hm (by omega) h0, yes_eq hd b4]
  refine yes_congr ⟨fun hq => ?_, fun hq => ?_⟩
  · have := Nat.div_mul_le_self (each * count % 2 ^ 256) count
    rw [hq] at this; exact Nat.lt_of_le_of_lt this hm
  · rw [Nat.mod_eq_of_lt hq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h0)]

variable {room r acc : Nat} (h : BytesIn ctx d xs) (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
  (hz : amt < 2 ^ 256)
include h h0 b0 hz

/-- **A payout** of the treasury's. -/
theorem pays_payout (h2 : Has xs 18 (Encodable.encode (T := Nat) 2))
    (h3 : Has xs 27 (Encodable.encode (T := Nat) r)) (b3 : r < 2 ^ 64)
    (h4 : Has xs 36 (Encodable.encode (T := Nat) acc)) (b4 : acc < 2 ^ 64)
    (h5 : Has xs 45 (encodeAmount amt)) : PaysAs ctx 31 d xs.length (0x8000000000000000 ||| room) acc amt := by
  refine ⟨fun {Q m ret s} => enact_pays h h2 (by omega), ⟨_, fun {Q m ret s} => payout_enter h h0 b0 h2 h3 b3 h4 b4⟩,
    fun {Q m ret s} => ?_, account_lt (by omega) b0, b4, hz⟩
  obtain ⟨g2, t2, l2⟩ := gather_amount h h5 hz
  obtain ⟨q1, q2, q3, q4⟩ := h.amountAt l2
  simp only [Nat.reduceAdd] at q2 q4
  have z6 : Nat.toU256 6 - Nat.toU256 6 = 0 := by decide +kernel
  have hlt : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have loop {q : St} : Ends prog ctx t_4df5_c275 q Q ↔ Enter prog ctx 280 q Q :=
    (Enter.of (show prog[280]? = some t_4df5_c275 from rfl)).symm
  steps_lit [code 275, readUint18 h h2 (by omega), low64 (show 2 < 2 ^ 64 by omega), q1, q2, q3, q4, t2, z6, ↓loop]
  refine (gather280 32 0 rfl).trans ?_
  steps [code 280, hlt, ↓reduceIte, g2]

/-- **The price of a deal** that a room opens. -/
theorem pays_deal {res amount minPay : Nat} (h2 : Has xs 18 (Encodable.encode (T := Nat) 3))
    (h3 : Has xs 68 (Encodable.encode (T := Nat) res)) (b3 : res < 2 ^ 64)
    (h4 : Has xs 113 (encodeAmount amount)) (b4 : amount < LegalKernel.Swaps.sizeLimit)
    (h5 : Has xs 188 (encodeAmount minPay)) (b5 : minPay < LegalKernel.Swaps.sizeLimit)
    (he : amt = amount + 3 * max minPay (amount / 30)) :
    PaysAs ctx 31 d xs.length (0x8000000000000000 ||| room) 2 amt := by
  refine ⟨fun {Q m ret s} => enact_pays h h2 (by omega), ⟨_, fun {Q m ret s} => dealPayment_enter h h0 b0 h2 h3 b3 h4 b4 h5 b5⟩,
    fun {Q m ret s} => ?_, account_lt (by omega) b0, by omega, hz⟩
  have hl : 27 ≤ xs.length := by have := (gather_amount h h5 (Nat.lt_trans b5 (by decide))).2.2; omega
  obtain ⟨hg, hsub, hd⟩ := h.terms hl
  have ho {ret' : U256} {s' : List U256} {Q' : Res → Prop} :=
    opening_enter (ctx := ctx) (m := m) (ret := ret') (s := s') (Q := Q')
      (h.drop (o := 27) hl) (Has.drop (o := 27) h3) b3
      (Has.drop (o := 27) h4) b4 (Has.drop (o := 27) h5) b5
  steps_lit [code 275, readUint18 h h2 (by omega), low64 (show 3 < 2 ^ 64 by omega), hg, hsub, hd, ho, he]

set_option maxRecDepth 4000 in
/-- **A payment to all members**: the treasury pays what is set aside, or nothing where a word does not
hold the sum. -/
theorem pays_shares {each count : Nat} (h2 : Has xs 18 (Encodable.encode (T := Nat) 6))
    (h3 : Has xs 27 (Encodable.encode (T := Nat) r)) (b3 : r < 2 ^ 64)
    (h4 : Has xs 36 (encodeAmount each)) (b4 : each < 2 ^ 256)
    (h5 : Has xs 69 (Encodable.encode (T := Nat) count)) (b5 : count < 2 ^ 64)
    (he : amt = if each * count < 2 ^ 256 then each * count else 0) :
    PaysAs ctx 31 d xs.length (0x8000000000000000 ||| room) (0xC000000000000000 ||| room) amt := by
  refine ⟨fun {Q m ret s} => enact_pays h h2 (by omega), ⟨_, fun {Q m ret s} => shares_enter h h0 b0 h2 h3 b3⟩,
    fun {Q m ret s} => ?_, account_lt (by omega) b0, account_lt (by omega) b0, hz⟩
  obtain ⟨g2, t2, l2⟩ := gather_amount h h4 b4
  obtain ⟨q1, q2, q3, q4⟩ := h.amountAt l2
  obtain ⟨g1, t1, l1⟩ := gather_uint h h5 b5
  obtain ⟨p1, p2, p3, p4, p5⟩ := h.fitsAt l1
  simp only [Nat.reduceAdd] at q2 q4 p2 p4 p5
  have z6 : Nat.toU256 6 - Nat.toU256 6 = 0 := by decide +kernel
  have hlt : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have loop1 {q : St} : Ends prog ctx t_4e4d_c275 q Q ↔ Enter prog ctx 282 q Q :=
    (Enter.of (show prog[282]? = some t_4e4d_c275 from rfl)).symm
  have loop2 {q : St} : Ends prog ctx t_4e86_c282 q Q ↔ Enter prog ctx 281 q Q :=
    (Enter.of (show prog[281]? = some t_4e86_c282 from rfl)).symm
  steps_lit [code 275, readUint18 h h2 (by omega), low64 (show 6 < 2 ^ 64 by omega), q1, q2, q3, q4, t2, z6, ↓loop1]
  refine (gather282 32 0 rfl).trans ?_
  rw [code 282]
  steps_lit [hlt, p1, p2, p3, p4, p5, t1, ↓loop2, g2]
  refine (gather281 8 0 rfl).trans ?_
  rw [code 281]
  steps_lit [code 111, last_turn, g1, yes_zero (show count < 2 ^ 256 by omega), yes_not, yes_eq_zero, not_not]
  rw [Nat.toU256_mul_toU256]
  by_cases h0 : count = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left rfl, he, Nat.mul_zero, ite_eq_left (by decide)]
  rw [ite_eq_right h0, ite_eq_left h0]
  rw [product_word b4 b5 h0, yes_not, he]
  simp only [yes_eq_zero, not_not]
  split <;> rfl

/-- **What an agent pays** for its room. -/
theorem pays_agent (h1 : Has xs 18 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64)
    (h2 : Has xs 27 (Encodable.encode (T := Nat) acc)) (b2 : acc < 2 ^ 64) (h3 : Has xs 36 (encodeAmount amt)) :
    PaysAs ctx 43 d xs.length (0x8000000000000000 ||| room) acc amt :=
  ⟨isPayment_agent (by omega), ⟨_, fun {Q m ret s} => pay_enter h h0 b0 h1 b1 h2 b2⟩,
    fun {Q m ret s} => by steps_lit [code 275, readAmount_enter h h3 hz], account_lt (by omega) b0, b2, hz⟩

/-- **What an agent's order puts in.** -/
theorem pays_trade (h1 : Has xs 18 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64) (h3 : Has xs 27 (encodeAmount amt)) :
    PaysAs ctx 44 d xs.length (0x8000000000000000 ||| room) 3 amt :=
  ⟨isPayment_agent (by omega), ⟨_, fun {Q m ret s} => trade_enter h h0 b0 h1 b1⟩,
    fun {Q m ret s} => by steps_lit [code 275, code 209, readAmount_enter h h3 hz], account_lt (by omega) b0, by omega, hz⟩

/-- **A member's share.** -/
theorem pays_claim (h1 : Has xs 18 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64)
    (h2 : Has xs 9 (Encodable.encode (T := Nat) acc)) (b2 : acc < 2 ^ 64) (h3 : Has xs 27 (encodeAmount amt)) :
    PaysAs ctx 46 d xs.length (0xC000000000000000 ||| room) acc amt :=
  ⟨isPayment_agent (by omega), ⟨_, fun {Q m ret s} => claim_enter h h0 b0 h1 b1 h2 b2⟩,
    fun {Q m ret s} => by steps_lit [code 275, code 209, readAmount_enter h h3 hz], account_lt (by omega) b0, b2, hz⟩

/-- **What nobody claimed** goes back to the treasury. -/
theorem pays_back (h1 : Has xs 9 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64) (h3 : Has xs 18 (encodeAmount amt)) :
    PaysAs ctx 47 d xs.length (0xC000000000000000 ||| room) (0x8000000000000000 ||| room) amt :=
  ⟨isPayment_agent (by omega), ⟨_, fun {Q m ret s} => return_enter h h0 b0 h1 b1⟩,
    fun {Q m ret s} => by steps_lit [code 275, code 209, readAmount_enter h h3 hz], account_lt (by omega) b0,
    account_lt (by omega) b0, hz⟩

end Paid

/-- An action that has no rule of its own. -/
theorem kind_not {k j : Nat} (hk : k < 256) (hj : j < 256) (h : k ≠ j) :
    k.toU256.eqCheck j.toU256 = 0 := by
  rw [yes_eq (by omega) (by omega), yes, ite_eq_right h]; rfl

/-- No payment. -/
theorem isPayment_none {k : Nat} {b c : U256} (hk : k < 256) (h : k ≠ 31 ∧ (k < 43 ∨ k = 45 ∨ 47 < k)) :
    Enter prog ctx 220 ⟨k.toU256 :: b :: c :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩) := by
  have z3 : ¬ k.toU256 - Nat.toU256 31 = 0 := by rw [lit_sub (by omega) (by omega)]; exact h.1
  have hw : k < 2 ^ 256 := by omega
  rcases h.2 with h | rfl | h
  · have h1 : yes (k < 43) = Nat.toU256 1 := by rw [yes, ite_eq_left h]
    steps_lit [code 220, code 182, kind_byte hk, kind_byte' hk, z3, yes_lt hw (show 43 < 2 ^ 256 by omega), h1]
  · steps_lit [code 220, code 182]
  · have h1 : yes (k < 43) = Nat.toU256 0 := by rw [yes, ite_eq_right (by omega)]
    have h2 : yes (47 < k) = Nat.toU256 1 := by rw [yes, ite_eq_left h]
    steps_lit [code 220, code 182, kind_byte hk, kind_byte' hk, z3, yes_lt hw (show 43 < 2 ^ 256 by omega),
      yes_gt hw (show 47 < 2 ^ 256 by omega), h1, h2]

/-- **An action that moves no balance.** -/
theorem planned_none {k : Nat} (hk : k < 256)
    (hn : k ∉ [0, 13, 14, 20, 31, 32, 33, 34, 43, 44, 46, 47]) :
    Enter prog ctx 256 ⟨k.toU256 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨y.toU256 :: x.toU256 :: Nat.toU256 1 :: s, m⟩) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨n0, n13, n14, n20, n31, n32, n33, n34, n43, n44, n46, n47⟩ := hn
  have e {j : Nat} (hj : j < 256) (h : k ≠ j) := kind_not hk hj h
  have e34 : (Nat.toU256 34).eqCheck k.toU256 = 0 := kind_not (by omega) hk (Ne.symm n34)
  have e0 : k.toU256.eqCheck 0 = 0 := e (j := 0) (by omega) n0
  have z1 : (0 : U256).eqCheck 0 = Nat.toU256 1 := by decide +kernel
  have z2 : ¬ Nat.toU256 1 = 0 := by decide +kernel
  have z3 : ¬ k.toU256 - Nat.toU256 31 = 0 := by rw [lit_sub (by omega) (by omega)]; exact n31
  have p0 {Q : Res → Prop} {ret : U256} {s : List U256} := isPayment_none (ctx := ctx) (m := m) (Q := Q) (ret := ret) (s := s) (b := d) (c := xs.length.toU256) hk (by omega)
  steps [code 256, p0, kind_byte hk, kind_byte' hk, ite_true, ite_false, e0,
    e (j := 13) (by omega) n13, e (j := 14) (by omega) n14, e (j := 20) (by omega) n20,
    e (j := 32) (by omega) n32, e (j := 33) (by omega) n33, e34, z1, z2, z3,
    show Nat.toU256 0 = (0 : U256) from rfl]

/-- **An enactment that pays nobody.** -/
theorem planned_enact {e : Nat} (h : BytesIn ctx d xs)
    (h2 : Has xs 18 (Encodable.encode (T := Nat) e)) (he : e < 7) (hn : ¬ (e = 2 ∨ e = 3 ∨ e = 6)) :
    Enter prog ctx 256 ⟨Nat.toU256 31 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨y.toU256 :: x.toU256 :: Nat.toU256 1 :: s, m⟩) := by
  steps_lit [code 256, isPayment_enter h h2 (by omega), hn, ite_false]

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
    Enter prog ctx 258 ⟨x.toU256 :: y.toU256 :: z.toU256 :: acc.toU256 :: user.toU256 ::
        pool.toU256 :: seed.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(shared acc x y z user pool seed).2.2.2.toU256 ::
        (shared acc x y z user pool seed).2.2.1.toU256 ::
        (shared acc x y z user pool seed).2.1.toU256 ::
        (shared acc x y z user pool seed).1.toU256 :: s, m⟩) := by
  steps_lit [code 258, code 93, yes_wraps' hx hu, yes_not, yes_eq_zero, yes_gt hs hp, not_not]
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
    · steps_lit [code 94, yes_wraps' h1 hd, h3, yes_eq_zero, false_and,
        not_not, ite_false]
    by_cases h4 : z + seed < 2 ^ 256
    · steps_lit [code 94, code 95, code 96, code 97, yes_wraps' h1 hd, h3, sum_enter h3, b3,
        yes_wraps' hz hs, h4, sum_enter h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]
    · steps_lit [code 94, code 95, code 96, code 97, yes_wraps' h1 hd, h3, sum_enter h3, b3,
        yes_wraps' hz hs, h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]
  by_cases a3 : acc = 3
  · subst a3
    simp only [↓reduceIte, three_one]
    by_cases h3 : y + net < 2 ^ 256
    swap
    · steps_lit [code 94, yes_wraps' hy hd, h3, yes_eq_zero, false_and,
        not_not, ite_false]
    by_cases h4 : nx + seed < 2 ^ 256
    · steps_lit [code 94, code 95, code 96, code 97, yes_wraps' hy hd, h3, sum_enter h3, b3,
        yes_wraps' h1 hs, h4, sum_enter h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]
    · steps_lit [code 94, code 95, code 96, code 97, yes_wraps' hy hd, h3, sum_enter h3, b3,
        yes_wraps' h1 hs, h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]
  · simp only [↓reduceIte, a1, a3] at b3 ⊢
    by_cases h3 : y + net < 2 ^ 256
    swap
    · steps_lit [code 94, yes_wraps' hy hd, h3, yes_eq_zero, false_and,
        not_not, ite_false]
    by_cases h4 : z + seed < 2 ^ 256
    · steps_lit [code 94, code 95, code 96, code 97, yes_wraps' hy hd, h3, sum_enter h3, b3,
        yes_wraps' hz hs, h4, sum_enter h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]
    · steps_lit [code 94, code 95, code 96, code 97, yes_wraps' hy hd, h3, sum_enter h3, b3,
        yes_wraps' hz hs, h4, yes_eq_zero, yes_not, true_and, one_three,
        not_not, ite_true, ite_false, yes_true, yes_false, and_false, and_true]

/-- **A deposit with a fee** shares its money among three accounts. -/
theorem planned_fee {acc z user pool seed : Nat} (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (uint64BE acc).data.toList) (ha : acc < 2 ^ 64)
    (h1 : Has xs 8 (uint256BE user).data.toList) (hu : user < 2 ^ 256)
    (h2 : Has xs 40 (uint256BE pool).data.toList) (hp : pool < 2 ^ 256)
    (h3 : Has xs 80 (uint256BE seed).data.toList) (hs : seed < 2 ^ 256)
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : z < 2 ^ 256) :
    Enter prog ctx 188 ⟨Nat.toU256 19 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: z.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(shared acc x y z user pool seed).2.2.2.toU256 ::
        (shared acc x y z user pool seed).2.2.1.toU256 ::
        (shared acc x y z user pool seed).2.1.toU256 ::
        (shared acc x y z user pool seed).1.toU256 :: s, m⟩) := by
  steps_lit [code 188, field8_0 h h0 ha, field32_8 h h1 hu, field32_40 h h2 hp, field32_80 h h3 hs,
    low64 ha, low64' ha, shared_enter hx hy hz hu hp hs ha]

/-- **Every other action** moves at most two balances. -/
theorem planned_two {k z : Nat} (hk : k < 256) (hn : k ≠ 19) :
    Enter prog ctx 188 ⟨k.toU256 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 ::
        y.toU256 :: z.toU256 :: ret :: s, m⟩ Q ↔
      Enter prog ctx 256 ⟨k.toU256 :: d :: xs.length.toU256 :: signer.toU256 :: x.toU256 :: y.toU256 :: Nat.toU256 0x2959 :: z.toU256 :: ret :: s,
        m⟩ (Then prog ctx t_2959_c188 Q) := by
  steps_lit [code 188, kind_byte hk, kind_byte' hk, kind_not hk (show 19 < 256 by omega) hn,
    ite_true]

/-- What such an action hands back. -/
theorem two_back {a b c z : U256} :
    Then prog ctx t_2959_c188 Q (.returned ⟨b :: a :: c :: z :: ret :: s, m⟩) ↔
      Q (.returned ⟨z :: b :: a :: c :: s, m⟩) := by
  steps_lit []

end Kinds

end Knomosis.StepVMRoot
