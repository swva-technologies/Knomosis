-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Rooms
import Knomosis.StepVMRoot.Shape

/-!
Knomosis.StepVMRoot.Plan: `StepPlan.planStep`, from the deployed bytes: what
the step does to budgets and balances (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence

variable {ctx : CallContext} {Q : Res → Prop} {m m' m₀ : Memory} {s : List U256}
  {f p q : Nat} {cells : List Raw}

/-- **The address of the laws' contract**: the first that this one created. -/
def lawsWord (ctx : CallContext) : U256 :=
  (Nat.toU256 1 <<< 160 - Nat.toU256 1).and
    (keccakBytes ([(0xd6 : UInt8), 0x94] ++ (ctx.recipient.toU256 <<< 96).toBytes.take 20 ++ [1]))

/-- The bytes that three overlapping writes leave. -/
theorem laws_bytes {M : Memory} {a b c : U256} {x y z : UInt8} (ha : a.toBytes.take 2 = [x, y])
    (hc : c.toBytes.take 1 = [z]) :
    ((((M.write (p + 32) a.toBytes).write (p + 34) b.toBytes).write (p + 54) c.toBytes).read
      (p + 32) 23).1 = [x, y] ++ b.toBytes.take 20 ++ [z] := by
  have la := U256.length_toBytes a
  have lb := U256.length_toBytes b
  have lc := U256.length_toBytes c
  rw [← ha, ← hc, Memory.read_eq_map]
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, List.getElem?_append, List.length_append, List.length_take, la, lb,
    lc, List.getElem?_take, Memory.byteAt_write]
  have g {w : U256} {j : Nat} (hj : j < 32) : w.toBytes[j]? = some (w.toBytes.getD j 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [U256.length_toBytes]; exact hj)]
    rfl
  by_cases hi : i < 23
  · rw [List.getElem?_range hi, Option.map_some]
    rcases Nat.lt_or_ge i 2 with h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h, g (by omega),
        Nat.add_sub_cancel_left]
    rcases Nat.lt_or_ge i 22 with h' | h'
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), g (by omega)]
      congr 2; omega
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), g (by omega)]
      congr 2; omega
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), Option.map_none,
      ite_eq_right (by omega), ite_eq_right (by omega)]

/-- It computes it. -/
theorem laws_enter {ret : U256} (hf : Free m f) (ht : f + 96 < 2 ^ 64)
    (hQ : ∀ m', Grown m m' f (f + 64) → Q (.returned ⟨lawsWord ctx :: s, m'⟩)) :
    Enter prog ctx 125 ⟨ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 55) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps [code 125, hf.ptr, hroom, Nat.toU256_add_toU256, toNat_word (show f < 2 ^ 256 by omega),
    toNat_word (show f + 32 < 2 ^ 256 by omega), toNat_word (show f + 34 < 2 ^ 256 by omega),
    toNat_word (show f + 54 < 2 ^ 256 by omega), show f + (55 + 31) / 32 * 32 = f + 64 from rfl]
  generalize hw : Memory.wordAt _ f = w
  have hw : w = Nat.toU256 23 := by rw [← hw]; read_word
  subst hw
  rw [read_extend, toNat_word (by omega), Memory.read_eq_of_agreeOn (m₂ := ((((m.extend 64 32).write
      (f + 32) (Nat.toU256 13733 <<< 242).toBytes).write (f + 34)
      (ctx.recipient.toU256 <<< 96).toBytes).write (f + 54) (Nat.toU256 1 <<< 248).toBytes))
      (fun j h1 h2 => by
        rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
          Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega)]),
    laws_bytes (x := 0xd6) (y := 0x94) (z := 1) (by decide +kernel) (by decide +kernel)]
  refine hQ _ ((Free.grow hf (by omega) (by omega) (by read_word) ?_))
  same_mem

/-! ### Budgets -/

variable {d : U256} {xs : List UInt8}

/-- One number less another, as the compiler does. -/
theorem less_enter {x y : Nat} {ret : U256} (h : y ≤ x) (hx : x < 2 ^ 256) :
    Enter prog ctx 214 ⟨x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(x - y).toU256 :: s, m⟩) := by
  have e : x.toU256 - y.toU256 = (x - y).toU256 := eq_word (by
    rw [U256.toNat_sub, toNat_word hx, toNat_word (by omega), Nat.lowBits_eq]
    omega)
  have hg : (x - y).toU256.gtCheck x.toU256 = 0 := U256.gtCheck_eq_zero_of_toNat_le (by
    rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  steps [code 214, e, hg, ite_true]

/-- **What the action buys**: a deposit with a fee buys for its recipient what its fee pays for. -/
theorem credit_deposit {acc pool seed : Nat} {ret : U256} (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (uint64BE acc).data.toList) (b0 : acc < 2 ^ 64)
    (h1 : Has xs 40 (uint256BE pool).data.toList) (b1 : pool < 2 ^ 256)
    (h2 : Has xs 80 (uint256BE seed).data.toList) (b2 : seed < 2 ^ 256) :
    Enter prog ctx 231 ⟨Nat.toU256 19 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨((pool - seed) / 1000000000).toU256 :: acc.toU256 :: s, m⟩) := by
  steps_lit [lit_sub, code 231, field32_40 h h1 b1, field32_80 h h2 b2, code 62, field8_0 h h0 b0,
    low64 b0]
  split
  · next hz =>
    have hle : pool ≤ seed := by
      have := U256.ltCheck_eq_zero_iff.1 hz
      rw [U256.lt_iff_toNat_lt_toNat, toNat_word b1, toNat_word b2] at this
      omega
    rw [show (pool - seed) / 1000000000 = 0 by omega]
  · next hz =>
    have hle : seed ≤ pool := by
      by_contra hc
      exact hz (U256.ltCheck_eq_zero_of_toNat_le (by rw [toNat_word b1, toNat_word b2]; omega))
    steps [less_enter hle b1, code 62, field8_0 h h0 b0, low64 b0]
    rw [show (pool - seed).toU256 / Nat.toU256 1000000000 = ((pool - seed) / 1000000000).toU256 from eq_word (by
      rw [U256.toNat_div (by decide +kernel), toNat_word (by omega), toNat_word (by omega)])]

/-- A purchase buys what it names. -/
theorem credit_topUp {acc units : Nat} {ret : U256} (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (uint64BE acc).data.toList) (b0 : acc < 2 ^ 64)
    (h1 : Has xs 8 (uint64BE units).data.toList) (b1 : units < 2 ^ 64) :
    Enter prog ctx 231 ⟨Nat.toU256 20 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨units.toU256 :: acc.toU256 :: s, m⟩) := by
  steps_lit [lit_sub, code 231, field8_0 h h0 b0, field8_8 h h1 b1, low64 b0, low64 b1]

/-- No other action buys. -/
theorem credit_none {k : Nat} {ret l : U256} (hk : k < 256) (h1 : k ≠ 19) (h2 : k ≠ 20) :
    Enter prog ctx 231 ⟨k.toU256 :: d :: l :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 0 :: Nat.toU256 0 :: s, m⟩) := by
  have e : (Nat.toU256 255).and k.toU256 = k.toU256 := by
    rw [word_and_comm]; exact kind_word (by rwa [toNat_word (by omega)])
  have e1 : ¬ k.toU256 - Nat.toU256 19 = 0 := by rw [lit_sub (by omega) (by omega)]; exact h1
  have e2 : ¬ Nat.toU256 20 - k.toU256 = 0 := by rw [lit_sub (by omega) (by omega)]; exact h2.symm
  steps [code 231, e, e1, e2, ↓reduceIte]

/-! ### A new plan -/

/-- The compiler's room for a structure of `n` words. -/
theorem room_ok {f n : Nat} (h : f + n < 2 ^ 64) :
    ((Nat.toU256 (f + n)).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1)).or
      ((Nat.toU256 (f + n)).ltCheck f.toU256) = 0 := by
  have h1 : (Nat.toU256 (f + n)).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]
    exact h
  rw [h1, lt_len (by omega) (by omega) (Nat.le_add_right _ _)]
  decide +kernel

/-- A word elsewhere. -/
theorem wordAt_other {a b : Nat} {w : U256} (h : a + 32 ≤ b ∨ b + 32 ≤ a) :
    (m.write a w.toBytes).wordAt b = m.wordAt b :=
  Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)

/-- The word written. -/
theorem wordAt_same {a b : Nat} {w : U256} (h : a = b) : (m.write a w.toBytes).wordAt b = w := by
  subst h; exact Memory.wordAt_write_self ..

/-- `steps`, reading back from memory: `omega` settles which write a word comes from. -/
macro "steps_mem" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := omega) only [evm_step, lit_lt, lit_zero, lit_and, lit_sub, lit_eqCheck, lit_isZero,
    Nat.reduceLT, Nat.reduceAnd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceEqDiff, ↓reduceIte, one_ne_zero, zero_ne_one,
    OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, Nat.toU256_add_toU256, Nat.reduceAdd, toNat_word, wordAt_extend, wordAt_other,
    wordAt_same, $ls,*])

/-- **The action in the call data at `a`**, with what L1 says of its posting. -/
structure ActionIn (ctx : CallContext) (a : U256) (k : Nat) (d : U256) (xs : List UInt8)
    (signer charge poster pay : Nat) : Prop where
  /-- Its kind. -/
  kind : wordOf ctx a.toNat = k.toU256
  /-- One byte. -/
  small : k < 256
  /-- Its fields are an array of bytes. -/
  inside : InData ctx a (a + Nat.toU256 32) 0
  /-- How many. -/
  len : lenOf ctx a (a + Nat.toU256 32) = xs.length.toU256
  /-- Where. -/
  data : dataOf ctx a (a + Nat.toU256 32) = d
  /-- They. -/
  fields : BytesIn ctx d xs
  /-- Its signer. -/
  signerAt : wordOf ctx (a + Nat.toU256 64).toNat = signer.toU256
  /-- An account. -/
  signer_lt : signer < 2 ^ 64
  /-- What the signer pays. -/
  chargeAt : wordOf ctx (a + Nat.toU256 128).toNat = charge.toU256
  /-- Who posted it. -/
  posterAt : wordOf ctx (a + Nat.toU256 160).toNat = poster.toU256
  /-- An account. -/
  poster_lt : poster < 2 ^ 64
  /-- What the poster gets. -/
  payAt : wordOf ctx (a + Nat.toU256 192).toNat = pay.toU256
  /-- A number. -/
  pay_lt : pay < 2 ^ 256
  /-- A number. -/
  charge_lt : charge < 2 ^ 256

section Action

variable {a : U256} {k signer charge poster pay : Nat} (h : ActionIn ctx a k d xs signer charge poster pay)
include h

/-- The kind. -/
theorem ActionIn.kind_enter {ret : U256} :
    Enter prog ctx 112 ⟨a :: ret :: s, m⟩ Q ↔ Q (.returned ⟨k.toU256 :: s, m⟩) := by
  have h1 := h.small
  have hb : k.toU256.and (Nat.toU256 255) = k.toU256 := kind_word (by rwa [toNat_word (by omega)])
  have hz : k.toU256 - k.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 112, h.kind, hb, hz, ite_true]

/-- The fields. -/
theorem ActionIn.fields_enter {ret : U256} :
    Enter prog ctx 113 ⟨a :: (a + Nat.toU256 32) :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨xs.length.toU256 :: d :: s, m⟩) := by
  rw [bytes_enter, ite_eq_left h.inside, h.len, h.data]

/-- The signer. -/
theorem ActionIn.signer_enter {ret : U256} :
    Enter prog ctx 114 ⟨(a + Nat.toU256 64) :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨signer.toU256 :: s, m⟩) := by
  have hs := h.signer_lt
  have hz : signer.toU256 - signer.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 114, h.signerAt, low64 hs, low64' hs, hz, ite_true]

/-- The poster. -/
theorem ActionIn.poster_enter {ret : U256} :
    Enter prog ctx 114 ⟨(a + Nat.toU256 160) :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨poster.toU256 :: s, m⟩) := by
  have hs := h.poster_lt
  have hz : poster.toU256 - poster.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 114, h.posterAt, low64 hs, low64' hs, hz, ite_true]

end Action

/-- The action buys `units` for `acc`. -/
def Buys (ctx : CallContext) (k : Nat) (d : U256) (len acc units : Nat) : Prop :=
  ∀ {Q : Res → Prop} {M : Memory} {ret : U256} {s : List U256},
    Enter prog ctx 231 ⟨k.toU256 :: d :: len.toU256 :: ret :: s, M⟩ Q ↔
      Q (.returned ⟨units.toU256 :: acc.toU256 :: s, M⟩)

/-- The action sells `sold` units. -/
def Sells (ctx : CallContext) (k : Nat) (d : U256) (len sold : Nat) : Prop :=
  (k ≠ 32 ∧ sold = 0) ∨ (k = 32 ∧ sold < 2 ^ 64 ∧
    ∀ {Q : Res → Prop} {M : Memory} {ret : U256} {s : List U256},
      Enter prog ctx 116 ⟨d :: len.toU256 :: ret :: s, M⟩ Q ↔ Q (.returned ⟨sold.toU256 :: s, M⟩))

/-- **What a step moves between budgets**, at `b`. -/
structure MovesAt (m : Memory) (b recipient units signer charge poster pay : Nat) : Prop where
  /-- Who buys. -/
  recipient : m.wordAt b = recipient.toU256
  /-- How much. -/
  units : m.wordAt (b + 32) = units.toU256
  /-- Who pays. -/
  signer : m.wordAt (b + 64) = signer.toU256
  /-- How much, with what it sells. -/
  charge : m.wordAt (b + 96) = charge.toU256
  /-- Who posted it. -/
  poster : m.wordAt (b + 128) = poster.toU256
  /-- What it gets. -/
  pay : m.wordAt (b + 160) = pay.toU256

/-- **A step's plan** at `f`, its budget moves at `b`, its records at `r`. -/
structure PlanAt (m : Memory) (f b r bal0 bal1 bal2 fits applies : Nat) : Prop where
  /-- A new balance. -/
  bal0 : m.wordAt f = bal0.toU256
  /-- A new balance. -/
  bal1 : m.wordAt (f + 32) = bal1.toU256
  /-- A new balance. -/
  bal2 : m.wordAt (f + 64) = bal2.toU256
  /-- Where the budget moves are. -/
  budget : m.wordAt (f + 96) = b.toU256
  /-- Where the records are. -/
  records : m.wordAt (f + 128) = r.toU256
  /-- Whether every new value fits its cell. -/
  fits : m.wordAt (f + 160) = fits.toU256
  /-- Whether the action applies. -/
  applies : m.wordAt (f + 192) = applies.toU256

set_option maxRecDepth 4000 in
/-- **A new plan** at `f`, up to the question whether what the action writes fits. -/
theorem plan_new {laws a pos o n ret : U256} {k signer charge poster pay acc units sold : Nat}
    (hf : Free m f) (ht : f + 1024 < 2 ^ 64) (hA : ActionIn ctx a k d xs signer charge poster pay)
    (hb : Buys ctx k d xs.length acc units) (hacc : acc < 2 ^ 64)
    (hsold : Sells ctx k d xs.length sold) (hsum : charge + sold < 2 ^ 256)
    (hQ : ∀ m', Grown m m' f (f + 832) → PlanAt m' f (f + 640) (f + 416) 0 0 0 0 0 →
      (∀ i < 7, m'.wordAt (f + 416 + 32 * i) = Nat.toU256 96) →
      MovesAt m' (f + 640) acc units signer (charge + sold) poster pay →
      Enter prog ctx 232 ⟨k.toU256 :: d :: xs.length.toU256 :: o :: n :: Nat.toU256 0x2741 ::
        units.toU256 :: o :: n :: acc.toU256 :: f.toU256 :: q.toU256 :: d :: xs.length.toU256 ::
        k.toU256 :: laws :: Nat.toU256 224 :: pos :: n :: o :: a :: ret :: f.toU256 :: s, m'⟩ (Then prog ctx t_2741_c158 Q)) :
    Enter prog ctx 158 ⟨laws :: a :: pos :: q.toU256 :: o :: n :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  have hs := hA.signer_lt
  have hp := hA.poster_lt
  have hsm := hA.small
  have hc := hA.charge_lt
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 224) (ret := r) (s := s') (Q := Q') (p := f + 416)
      (by omega)
  have at_loop {q : St} : Ends prog ctx t_2673_c158 q Q ↔ Enter prog ctx 234 q Q :=
    (Enter.of (show prog[234]? = some t_2673_c158 from rfl)).symm
  have hb' {Q : Res → Prop} {M : Memory} {r : U256} {s : List U256} :=
    @hb Q M r s
  have hand : k &&& 255 = k := by
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  steps_mem [code 158, hf.ptr, hroom, room_ok, code 230, ↓at_loop]
  rcases hsold with h | h
  case' inl =>
    obtain ⟨hk, rfl⟩ := h
    have hne : ¬ Nat.toU256 32 - k.toU256 = 0 := by
      rw [sub_eq_zero_iff]
      intro h
      have h := congrArg U256.toNat h
      rw [toNat_word (by omega), toNat_word (by omega)] at h; omega
    steps_mem [code 234, code 233, code 230, hand, hne, room_ok, hA.kind_enter, hA.fields_enter, hA.signer_enter, hA.poster_enter,
      hb', hA.chargeAt, hA.payAt, sum_enter]
  case' inr =>
    obtain ⟨rfl, hsl, hso⟩ := h
    steps_mem [code 234, code 233, code 230, hso, room_ok, hA.kind_enter, hA.fields_enter, hA.signer_enter, hA.poster_enter,
      hb', hA.chargeAt, hA.payAt, sum_enter]
  all_goals
    refine hQ _ (hf.grow (by omega) (by omega) ?_ ?_) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_2 =>
      same_mem
    case refine_10 =>
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> steps_mem []
    all_goals
      simp (disch := omega) only [wordAt_other, wordAt_extend, low64 hs, low64 hp, low64 hacc, wordAt_same]

end Knomosis.StepVMRoot
