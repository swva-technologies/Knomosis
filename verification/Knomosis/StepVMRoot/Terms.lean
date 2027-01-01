-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Encoding.DealTerms
import Knomosis.StepVMRoot.Leaves
import Knomosis.StepVMRoot.Reads

/-!
Knomosis.StepVMRoot.Terms: what a deal's terms say its payer pays into the
court, and the payment of a room's action, from the deployed bytes.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot
open LegalKernel LegalKernel.Encoding LegalKernel.Deals

variable {e0 e1 : U256}

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-- The end of bytes that stand in the call data stands there too. -/
theorem BytesIn.drop {d : U256} {xs : List UInt8} (h : BytesIn ctx d xs) {o : Nat}
    (ho : o ≤ xs.length) : BytesIn ctx (d + o.toU256) (xs.drop o) := by
  have h1 := h.high
  have h2 := h.short
  have e : (d + o.toU256).toNat = d.toNat + o := by
    rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  refine ⟨by rw [e, List.length_drop]; omega, h2, fun i hi => ?_⟩
  rw [List.length_drop] at hi
  rw [e, Nat.add_assoc, h.bytes _ (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_drop]

/-- A field after the place where the bytes are cut. -/
theorem Has.drop {xs mid : List UInt8} {o k : Nat} (h : Has xs (o + k) mid) : Has (xs.drop o) k mid := by
  unfold Has at h ⊢
  rw [List.drop_drop]; exact h

/-- What a 32-byte amount is, once the loop has read it. -/
theorem gather_amount {d : U256} {xs : List UInt8} {o n : Nat} (h : BytesIn ctx d xs)
    (hx : Has xs o (encodeAmount n)) (hn : n < 2 ^ 256) :
    gather (wordOf ctx (d.toNat + o + 1)) 32 = n.toU256 ∧
      wordOf ctx (d.toNat + o) >>> 248 = Nat.toU256 6 ∧ o + 33 ≤ xs.length := by
  have hxl : (encodeAmount n).length = 33 := rfl
  have hl := hx.length (fun e => by rw [e] at hxl; cases hxl)
  rw [hxl] at hl
  have hg := gather_eq (w := wordOf ctx (d.toNat + o + 1)) (n := n) (by omega) (fun i hi => by
    rw [wordOf_getD (by omega), show d.toNat + o + 1 + i = d.toNat + (o + (i + 1)) by omega,
      h.bytes _ (by omega), hx.getD (by omega), ← natToBytesLE_getD n 32 i hi]
    rfl) 32 (Nat.le_refl _)
  rw [Nat.mod_eq_of_lt (by simpa using hn)] at hg
  refine ⟨eq_word hg, U256.toNat_inj _ _ ?_, hl⟩
  rw [U256.toNat_shiftRight, word_top, wordOf_getD (by omega), Nat.add_assoc,
    h.bytes _ (by omega), hx.getD (by omega)]
  rfl

/-- The compiler's checks before it reads `k` bytes after a tag at a fixed place. -/
theorem BytesIn.amountAt {d : U256} {xs : List UInt8} (h : BytesIn ctx d xs) {o : Nat}
    (hl : o + 33 ≤ xs.length) :
    ((Nat.toU256 o).ltCheck xs.length.toU256).eqCheck 0 = 0 ∧
      (Nat.toU256 (o + 33)).gtCheck xs.length.toU256 = 0 ∧
      (d + Nat.toU256 o).toNat = d.toNat + o ∧ (d + Nat.toU256 (o + 1)).toNat = d.toNat + o + 1 := by
  have hh := h.high
  have hs := h.short
  obtain ⟨r1, -, -, r2, r3, -, -⟩ := h.fits (o := o) (k := 32) hl
  refine ⟨r1, r2, r3, ?_⟩
  rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega

/-- Two small numbers make one word only where they are equal. -/
theorem word_inj {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : a.toU256 = b.toU256 ↔ a = b :=
  ⟨fun h => by simpa only [toNat_word ha, toNat_word hb] using congrArg U256.toNat h, congrArg _⟩

/-- A quotient. -/
theorem word_div {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h0 : b ≠ 0) : a.toU256 / b.toU256 = (a / b).toU256 := by
  have : b.toU256 ≠ 0 := fun h => h0 ((word_inj hb (by omega)).1 (h.trans word_zero.symm))
  have hd := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  refine eq_word ?_
  rw [U256.toNat_div this, toNat_word ha, toNat_word hb]

/-- A product by a literal, as the compiler writes and checks it. -/
theorem lit_mul {c a : Nat} (hc : c ≠ 0) (h : c * a < 2 ^ 256) : c.toU256 * a.toU256 = (c * a).toU256 ∧
    (c * a).toU256 / c.toU256 = a.toU256 := by
  have : c ≤ c * a ∨ a = 0 := (Nat.eq_zero_or_pos a).symm.imp_left (Nat.le_mul_of_pos_right c)
  refine ⟨Nat.toU256_mul_toU256 .., ?_⟩
  rcases this with h1 | rfl
  · rw [word_div h (by omega) hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hc)]
  · have : (c * 0).toU256 = (0 : U256) := by rw [Nat.mul_zero]; rfl
    refine eq_word ?_
    rw [this]
    by_cases h0 : c.toU256 = 0
    · rw [h0]; rfl
    · rw [U256.toNat_div h0]; exact Nat.zero_div _

/-- Checked addition, of words whose sum is one. -/
theorem sum_enter {a b : Nat} {ret : U256} (h : a + b < 2 ^ 256) :
    Enter prog ctx 136 ⟨a.toU256 :: b.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(a + b).toU256 :: s, m⟩) := by
  have h1 : a.toU256.gtCheck (a + b).toU256 = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word h]; omega)
  steps [code 136, Nat.toU256_add_toU256, h1, ite_true]

/-- **`DealSteps.opening`**: what the payer of these terms pays in, and of which resource. -/
theorem opening_enter {d ret : U256} {xs : List UInt8} {res amount minPay : Nat} (h : BytesIn ctx d xs)
    (h1 : Has xs 41 (Encodable.encode (T := Nat) res)) (b1 : res < 2 ^ 64)
    (h2 : Has xs 86 (encodeAmount amount)) (b2 : amount < Swaps.sizeLimit)
    (h3 : Has xs 161 (encodeAmount minPay)) (b3 : minPay < Swaps.sizeLimit) :
    Enter prog ctx 206 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(amount + 3 * max minPay (amount / 30)).toU256 :: res.toU256 :: s, m⟩) := by
  have b2' : amount < 2 ^ 112 := b2
  have b3' : minPay < 2 ^ 112 := b3
  obtain ⟨g1, t1, l1⟩ := gather_uint h h1 b1
  obtain ⟨g2, t2, l2⟩ := gather_amount h h2 (by omega)
  obtain ⟨g3, t3, l3⟩ := gather_amount h h3 (by omega)
  obtain ⟨p1, p2, p3, -, p4⟩ := h.fitsAt l1
  obtain ⟨q1, q2, q3, q4⟩ := h.amountAt l2
  obtain ⟨r1, r2, r3, r4⟩ := h.amountAt l3
  have z6 : Nat.toU256 6 - Nat.toU256 6 = 0 := by decide +kernel
  have hlt : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have loop1 {q : St} : Ends prog ctx t_4806_c206 q Q ↔ Enter prog ctx 271 q Q :=
    (Enter.of (show prog[271]? = some t_4806_c206 from rfl)).symm
  have loop2 {q : St} : Ends prog ctx t_4840_c271 q Q ↔ Enter prog ctx 270 q Q :=
    (Enter.of (show prog[270]? = some t_4840_c271 from rfl)).symm
  have loop3 {q : St} : Ends prog ctx t_4888_c270 q Q ↔ Enter prog ctx 269 q Q :=
    (Enter.of (show prog[269]? = some t_4888_c270 from rfl)).symm
  simp only [Nat.reduceAdd] at p2 p4 q2 q4 r2 r4
  steps [code 206, p1, q1, q2, q3, q4, t2, z6, ↓loop1, ite_true]
  refine (gather271 32 0 rfl).trans ?_
  steps [code 271, hlt, ↓reduceIte, p1, p2, p3, p4, t1, ↓loop2]
  refine (gather270 8 0 rfl).trans ?_
  steps [code 270, last_turn, ↓reduceIte, r1, r2, r3, r4, t3, z6, ↓loop3]
  refine (gather269 32 0 rfl).trans ?_
  steps [code 269, hlt, ↓reduceIte, g1, g2, g3]
  have sub {a : Nat} (ha : a < 2 ^ 112) :
      Nat.toU256 3 * a.toU256 / Nat.toU256 3 - a.toU256 = 0 := by
    obtain ⟨e1, e2⟩ := lit_mul (c := 3) (a := a) (by decide) (by omega)
    rw [e1, e2]
    exact eq_word (by rw [U256.toNat_sub]; simp [Nat.lowBits_eq])
  rw [word_div (by omega) (by omega) (by decide)]
  have hgt : (minPay.toU256.gtCheck (amount / 30).toU256).eqCheck 0 = 0 ↔ amount / 30 < minPay := by
    rw [U256.eqCheck_eq_zero_iff, ne_eq, U256.gtCheck_eq_zero_iff, not_not, U256.lt_iff_toNat_lt_toNat,
      toNat_word (by omega), toNat_word (by omega)]
  by_cases hm : amount / 30 < minPay
  · rw [ite_eq_left (hgt.2 hm), ite_eq_left (sub b3'), Nat.max_eq_left (by omega)]
    rw [(lit_mul (c := 3) (a := minPay) (by decide) (by omega)).1, sum_enter (by omega)]
    steps []
  · rw [ite_eq_right (fun h => hm (hgt.1 h)), Nat.max_eq_right (by omega)]
    have b4 : amount / 30 < 2 ^ 112 := by omega
    have e4 := sub b4
    rw [(lit_mul (c := 3) (a := amount / 30) (by decide) (by omega)).1] at e4
    steps [code 100, e4, ↓reduceIte, (lit_mul (c := 3) (a := amount / 30) (by decide) (by omega)).1,
      sum_enter (show amount + 3 * (amount / 30) < 2 ^ 256 by omega)]
/-- The treasury's account: the room's number with the top bit set. -/
theorem treasury_top {room : Nat} (b0 : room < 2 ^ 64) :
    (Nat.toU256 1 <<< 63).or room.toU256 = (0x8000000000000000 ||| room).toU256 := by
  rw [show Nat.toU256 1 <<< 63 = Nat.toU256 0x8000000000000000 by decide +kernel]
  exact eq_word (by rw [U256.toNat_or, toNat_word (by omega), toNat_word (by omega)])

/-- The account of what a room has set aside: its number with the two top bits set. -/
theorem aside_top {room : Nat} (b0 : room < 2 ^ 64) :
    room.toU256.or (Nat.toU256 3 <<< 62) = (0xC000000000000000 ||| room).toU256 := by
  rw [show Nat.toU256 3 <<< 62 = Nat.toU256 0xC000000000000000 by decide +kernel, Nat.or_comm]
  exact eq_word (by rw [U256.toNat_or, toNat_word (by omega), toNat_word (by omega)])

/-- **`isPayment`** of an enactment looks at the effect's tag. -/
theorem isPayment_enter {d ret : U256} {xs : List UInt8} {e : Nat} (h : BytesIn ctx d xs)
    (hx : Has xs 18 (Encodable.encode (T := Nat) e)) (he : e < 7) :
    Enter prog ctx 220 ⟨Nat.toU256 31 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(if e = 2 ∨ e = 3 ∨ e = 6 then 1 else 0).toU256 :: s, m⟩) := by
  steps_lit [code 220, code 103, readUint18 h hx (by omega), low64 (show e < 2 ^ 64 by omega)]
  have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> steps_lit [code 103] <;> exact Iff.rfl

/-- **`isPayment`** of the agent's actions: all but taking a payout back. -/
theorem isPayment_agent {k : Nat} {b c ret : U256} (hk : k = 43 ∨ k = 44 ∨ k = 46 ∨ k = 47) :
    Enter prog ctx 220 ⟨k.toU256 :: b :: c :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 1 :: s, m⟩) := by
  rcases hk with rfl | rfl | rfl | rfl <;> steps_lit [code 220, code 182] <;> exact Iff.rfl

section Parties

variable {d ret : U256} {xs : List UInt8} {room r acc : Nat}

/-- **`parties`** of a payout: the treasury pays the account the effect names. -/
theorem payout_enter (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (hx : Has xs 18 (Encodable.encode (T := Nat) 2))
    (h1 : Has xs 27 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64)
    (h2 : Has xs 36 (Encodable.encode (T := Nat) acc)) (b2 : acc < 2 ^ 64) :
    Enter prog ctx 183 ⟨Nat.toU256 31 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨acc.toU256 :: (0x8000000000000000 ||| room).toU256 :: r.toU256 :: s, m⟩) := by
  obtain ⟨g1, g2, g3⟩ := gather_uint h h2 b2
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.fitsAt g3
  have at_loop {q : St} : Ends prog ctx t_4bcc_c101 q Q ↔ Enter prog ctx 222 q Q :=
    (Enter.of (show prog[222]? = some t_4bcc_c101 from rfl)).symm
  simp only [Nat.reduceAdd] at r2 r4 r5
  steps_lit [code 183, readFirst_enter h h0 b0, treasury_top b0, code 101,
    readUint18 h hx (by omega), low64 (show 2 < 2 ^ 64 by omega), readUint27 h h1 b1,
    r1, r2, r3, r4, r5, g2, ↓at_loop]
  refine (gather222 8 0 rfl).trans ?_
  steps [code 222, last_turn, ↓reduceIte, g1]

/-- **`parties`** of shares: the treasury pays the account set aside for the members. -/
theorem shares_enter (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (hx : Has xs 18 (Encodable.encode (T := Nat) 6))
    (h1 : Has xs 27 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64) :
    Enter prog ctx 183 ⟨Nat.toU256 31 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(0xC000000000000000 ||| room).toU256 :: (0x8000000000000000 ||| room).toU256 ::
        r.toU256 :: s, m⟩) := by
  steps_lit [code 183, readFirst_enter h h0 b0, treasury_top b0, aside_top b0, code 101,
    readUint18 h hx (by omega), low64 (show 6 < 2 ^ 64 by omega), readUint27 h h1 b1]

/-- The terms of a deal are the fields after the first 27 bytes. -/
theorem BytesIn.terms (h : BytesIn ctx d xs) (hl : 27 ≤ xs.length) : (Nat.toU256 27).gtCheck xs.length.toU256 = 0 ∧
    ~~~ Nat.toU256 26 + xs.length.toU256 = (xs.drop 27).length.toU256 ∧ Nat.toU256 27 + d = d + Nat.toU256 27 := by
  have hs := h.short
  have hh := h.high
  exact ⟨U256.gtCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega), eq_word (by
    rw [show ~~~ Nat.toU256 26 = Nat.toU256 (2 ^ 256 - 27) by decide +kernel, U256.toNat_add,
      toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq, List.length_drop]; omega),
    U256.toNat_inj _ _ (by rw [U256.toNat_add, U256.toNat_add, Nat.add_comm])⟩

/-- **`parties`** of a deal's opening: the treasury pays the court. -/
theorem dealPayment_enter {amount minPay : Nat} (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (hx : Has xs 18 (Encodable.encode (T := Nat) 3))
    (h1 : Has xs 68 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64)
    (h2 : Has xs 113 (encodeAmount amount)) (b2 : amount < Swaps.sizeLimit)
    (h3 : Has xs 188 (encodeAmount minPay)) (b3 : minPay < Swaps.sizeLimit) :
    Enter prog ctx 183 ⟨Nat.toU256 31 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 2 :: (0x8000000000000000 ||| room).toU256 :: r.toU256 :: s, m⟩) := by
  obtain ⟨hg, hsub, hd⟩ := h.terms (by have := (gather_amount h h3 (Nat.lt_trans b3 (by decide))).2.2; omega)
  have ho {ret' : U256} {s' : List U256} {Q' : Res → Prop} :=
    opening_enter (ctx := ctx) (m := m) (ret := ret') (s := s') (Q := Q')
      (h.drop (o := 27) (by have := (gather_amount h h3 (Nat.lt_trans b3 (by decide))).2.2; omega)) (Has.drop (o := 27) h1) b1
      (Has.drop (o := 27) h2) b2 (Has.drop (o := 27) h3) b3
  steps_lit [code 183, readFirst_enter h h0 b0, treasury_top b0, code 101,
    readUint18 h hx (by omega), low64 (show 3 < 2 ^ 64 by omega), hg, hsub, hd, ho]

/-- **`parties`** of an agent's payment: the treasury pays the account named. -/
theorem pay_enter (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 18 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64)
    (h2 : Has xs 27 (Encodable.encode (T := Nat) acc)) (b2 : acc < 2 ^ 64) :
    Enter prog ctx 183 ⟨Nat.toU256 43 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨acc.toU256 :: (0x8000000000000000 ||| room).toU256 :: r.toU256 :: s, m⟩) := by
  steps_lit [code 183, readFirst_enter h h0 b0, treasury_top b0, code 101, code 102,
    readUint_enter h h1 b1, readUint27 h h2 b2]

/-- **`parties`** of an agent's trade: the treasury pays the pool's reserve. -/
theorem trade_enter (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 18 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64) :
    Enter prog ctx 183 ⟨Nat.toU256 44 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 3 :: (0x8000000000000000 ||| room).toU256 :: r.toU256 :: s, m⟩) := by
  steps_lit [code 183, readFirst_enter h h0 b0, treasury_top b0, code 101, code 102,
    readUint_enter h h1 b1]

/-- **`parties`** of a claimed share: what is set aside pays the member. -/
theorem claim_enter (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 18 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64)
    (h2 : Has xs 9 (Encodable.encode (T := Nat) acc)) (b2 : acc < 2 ^ 64) :
    Enter prog ctx 183 ⟨Nat.toU256 46 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨acc.toU256 :: (0xC000000000000000 ||| room).toU256 :: r.toU256 :: s, m⟩) := by
  steps_lit [code 183, readFirst_enter h h0 b0, aside_top b0, code 102,
    readUint_enter h h1 b1, readUint9 h h2 b2]

/-- **`parties`** of a round's return: what is set aside pays the treasury. -/
theorem return_enter (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) r)) (b1 : r < 2 ^ 64) :
    Enter prog ctx 183 ⟨Nat.toU256 47 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(0x8000000000000000 ||| room).toU256 :: (0xC000000000000000 ||| room).toU256 ::
        r.toU256 :: s, m⟩) := by
  steps_lit [code 183, readFirst_enter h h0 b0, treasury_top b0, aside_top b0, code 102,
    readUint_enter h h1 b1]

end Parties

end Knomosis.StepVMRoot
