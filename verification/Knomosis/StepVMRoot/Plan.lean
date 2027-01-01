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

variable {ctx : Env} {Q : Res → Prop} {m m' m₀ : Memory} {s : List U256}
  {f p q : Nat} {cells : List Raw}

/-! ### Budgets -/

variable {d : U256} {xs : List UInt8}

/-- One number less another, as the compiler does. -/
theorem less_enter {x y : Nat} {ret : U256} (h : y ≤ x) (hx : x < 2 ^ 256) :
    Enter prog ctx 213 ⟨x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(x - y).toU256 :: s, m⟩) := by
  have e : x.toU256 - y.toU256 = (x - y).toU256 := eq_word (by
    rw [U256.toNat_sub, toNat_word hx, toNat_word (by omega), Nat.lowBits_eq]
    omega)
  have hg : (x - y).toU256.gtCheck x.toU256 = 0 := U256.gtCheck_eq_zero_of_toNat_le (by
    rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  steps [code 213, e, hg, ite_true]

/-- **What the action buys**: a deposit with a fee buys for its recipient what its fee pays for. -/
theorem credit_deposit {acc pool seed : Nat} {ret : U256} (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (uint64BE acc).data.toList) (b0 : acc < 2 ^ 64)
    (h1 : Has xs 40 (uint256BE pool).data.toList) (b1 : pool < 2 ^ 256)
    (h2 : Has xs 80 (uint256BE seed).data.toList) (b2 : seed < 2 ^ 256) :
    Enter prog ctx 232 ⟨Nat.toU256 19 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨((pool - seed) / 1000000000).toU256 :: acc.toU256 :: s, m⟩) := by
  steps_lit [code 232, field32_40 h h1 b1, field32_80 h h2 b2, code 58, field8_0 h h0 b0,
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
    steps [less_enter hle b1, code 58, field8_0 h h0 b0, low64 b0]
    rw [show (pool - seed).toU256 / Nat.toU256 1000000000 = ((pool - seed) / 1000000000).toU256 from eq_word (by
      rw [U256.toNat_div (by decide +kernel), toNat_word (by omega), toNat_word (by omega)])]

/-- A purchase buys what it names. -/
theorem credit_topUp {acc units : Nat} {ret : U256} (h : BytesIn ctx d xs)
    (h0 : Has xs 0 (uint64BE acc).data.toList) (b0 : acc < 2 ^ 64)
    (h1 : Has xs 8 (uint64BE units).data.toList) (b1 : units < 2 ^ 64) :
    Enter prog ctx 232 ⟨Nat.toU256 20 :: d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨units.toU256 :: acc.toU256 :: s, m⟩) := by
  steps_lit [code 232, field8_0 h h0 b0, field8_8 h h1 b1, low64 b0, low64 b1]

/-- No other action buys. -/
theorem credit_none {k : Nat} {ret l : U256} (hk : k < 256) (h1 : k ≠ 19) (h2 : k ≠ 20) :
    Enter prog ctx 232 ⟨k.toU256 :: d :: l :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 0 :: Nat.toU256 0 :: s, m⟩) := by
  have e : (Nat.toU256 255).and k.toU256 = k.toU256 := by
    rw [word_and_comm]; exact low_byte (by rwa [toNat_word (by omega)])
  have e1 : ¬ k.toU256 - Nat.toU256 19 = 0 := by rw [lit_sub (by omega) (by omega)]; exact h1
  have e2 : ¬ Nat.toU256 20 - k.toU256 = 0 := by rw [lit_sub (by omega) (by omega)]; exact h2.symm
  steps [code 232, e, e1, e2, ↓reduceIte]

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
    Enter prog ctx 119 ⟨a :: ret :: s, m⟩ Q ↔ Q (.returned ⟨k.toU256 :: s, m⟩) := by
  have h1 := h.small
  have hb : k.toU256.and (Nat.toU256 255) = k.toU256 := low_byte (by rwa [toNat_word (by omega)])
  have hz : k.toU256 - k.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 119, h.kind, hb, hz, ite_true]

/-- The fields. -/
theorem ActionIn.fields_enter {ret : U256} :
    Enter prog ctx 120 ⟨a :: (a + Nat.toU256 32) :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨xs.length.toU256 :: d :: s, m⟩) := by
  rw [bytes_enter, ite_eq_left h.inside, h.len, h.data]

/-- The signer. -/
theorem ActionIn.signer_enter {ret : U256} :
    Enter prog ctx 121 ⟨(a + Nat.toU256 64) :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨signer.toU256 :: s, m⟩) := by
  have hs := h.signer_lt
  have hz : signer.toU256 - signer.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 121, h.signerAt, low64 hs, low64' hs, hz, ite_true]

/-- The poster. -/
theorem ActionIn.poster_enter {ret : U256} :
    Enter prog ctx 121 ⟨(a + Nat.toU256 160) :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨poster.toU256 :: s, m⟩) := by
  have hs := h.poster_lt
  have hz : poster.toU256 - poster.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 121, h.posterAt, low64 hs, low64' hs, hz, ite_true]

end Action

/-- The action buys `units` for `acc`. -/
def Buys (ctx : Env) (k : Nat) (d : U256) (len acc units : Nat) : Prop :=
  ∀ {Q : Res → Prop} {M : Memory} {ret : U256} {s : List U256},
    Enter prog ctx 232 ⟨k.toU256 :: d :: len.toU256 :: ret :: s, M⟩ Q ↔
      Q (.returned ⟨units.toU256 :: acc.toU256 :: s, M⟩)

/-- The action sells `sold` units. -/
def Sells (ctx : Env) (k : Nat) (d : U256) (len sold : Nat) : Prop :=
  (k ≠ 32 ∧ sold = 0) ∨ (k = 32 ∧ sold < 2 ^ 64 ∧
    ∀ {Q : Res → Prop} {M : Memory} {ret : U256} {s : List U256},
      Enter prog ctx 123 ⟨d :: len.toU256 :: ret :: s, M⟩ Q ↔ Q (.returned ⟨sold.toU256 :: s, M⟩))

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

/-- What a function leaves that also writes the word that the compiler sets aside, at 128. -/
structure Spilled (m m' : Memory) (f f' : Nat) : Prop where
  /-- Where free memory begins now. -/
  free : Free m' f'
  /-- No less is in use. -/
  le : f ≤ f'
  /-- What was in use past that word is the same. -/
  same : Same m m' 160 (f - 160)

/-- It stays where only the first words of memory change. -/
theorem ListAt.spilled {m m' : Memory} {f f' q : Nat} {cells : List Raw} (h : ListAt m f q cells) (g : Spilled m m' f f') : ListAt m' f' q cells := by
  obtain ⟨h1, h2, h3, h4⟩ := h.array
  have hg := g.same
  refine ⟨g.free, ⟨(hg.wordAt (by omega) (by omega)).trans h1, h2, Nat.le_trans h3 g.le, fun i hi c hc => ?_⟩, h.small⟩
  obtain ⟨c0, a, b, d, e⟩ := h4 i hi c hc
  exact ⟨c0, (hg.wordAt (by omega) (by omega)).trans a, b, Nat.le_trans d g.le, e.same (hg.part (by omega) (by omega))⟩

/-- An array of four numbers in memory at `a`. -/
def Four (m : Memory) (a : Nat) (v : Nat → Nat) : Prop := ∀ i < 4, m.wordAt (a + 32 * i) = (v i).toU256

/-- **A step's plan** at `p`, its balances at `g`, its budget moves at `b`, its records at `r`. -/
structure PlanAt (m : Memory) (p g b r : Nat) (bal : Nat → Nat) (fits applies : Nat) : Prop where
  /-- Where the balances are. -/
  balances : m.wordAt p = g.toU256
  /-- The new balances. -/
  bal : Four m g bal
  /-- Where the budget moves are. -/
  budget : m.wordAt (p + 32) = b.toU256
  /-- Where the records are. -/
  records : m.wordAt (p + 64) = r.toU256
  /-- Whether every new value fits its cell. -/
  fits : m.wordAt (p + 96) = fits.toU256
  /-- Whether the action applies. -/
  applies : m.wordAt (p + 128) = applies.toU256

set_option maxRecDepth 4000 in
/-- The records are the empty ones, from place `i` on. -/
theorem fill_records {r : Nat} {ret z : U256} (hr : r + 512 < 2 ^ 64) :
    ∀ (k i : Nat) (m : Memory), i + k = 16 → (∀ j < i, m.wordAt (r + 32 * j) = Nat.toU256 96) →
      (∀ m', (∀ j < 16, m'.wordAt (r + 32 * j) = Nat.toU256 96) → (∀ a n, a + n ≤ r → Same m m' a n) →
        Q (.returned ⟨z :: s, m'⟩)) →
      Enter prog ctx 267 ⟨(32 * i).toU256 :: r.toU256 :: Nat.toU256 512 :: ret :: z :: s, m⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro i m hi h hQ
    obtain rfl : i = 16 := by omega
    rw [code 267]
    steps_lit []
    exact hQ m h fun _ _ _ => fun _ _ _ => rfl
  | succ k ih =>
    intro i m hi h hQ
    have hlt : ¬ (32 * i).toU256.ltCheck (Nat.toU256 512) = 0 := U256.ltCheck_ne_zero_of_toNat_lt (by
      rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    rw [code 267]
    steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, toNat_word (show 32 * i + r < 2 ^ 256 by omega),
      show 32 + 32 * i = 32 * (i + 1) by omega]
    refine ih (i + 1) _ (by omega) (fun j hj => ?_) fun m' h1 h2 => hQ m' h1 fun a n ha => ?_
    · by_cases e : j = i
      · subst e; exact wordAt_same (Nat.add_comm _ _)
      · rw [wordAt_other (by omega)]; exact h j (by omega)
    · exact (Same.word (by omega)).trans (h2 a n ha)

set_option maxRecDepth 4000 in
/-- **Sixteen empty records**, at the end of memory. -/
theorem sixteen_enter {r : Nat} {ret : U256} (hw : m.wordAt 64 = r.toU256) (h0 : 96 ≤ r) (hr : r + 543 < 2 ^ 64)
    (hQ : ∀ m', m'.wordAt 64 = (r + 512).toU256 → (∀ j < 16, m'.wordAt (r + 32 * j) = Nat.toU256 96) →
      (∀ a n, 96 ≤ a → a + n ≤ r → Same m m' a n) → Q (.returned ⟨r.toU256 :: s, m'⟩)) :
    Enter prog ctx 196 ⟨ret :: s, m⟩ Q := by
  have hroom {M : Memory} {r' : U256} {s' : List U256} {Q' : Res → Prop} {n p : Nat} (h : p + n + 31 < 2 ^ 64) :=
    room_enter (ctx := ctx) (m := M) (n := n) (ret := r') (s := s') (Q := Q') (p := p) h
  steps_mem [code 196, hw, hroom]
  refine fill_records (i := 1) (by omega) 15 _ rfl (fun j hj => ?_) fun m' h1 h2 => hQ m' ?_ h1 fun a n h h' => ?_
  · obtain rfl : j = 0 := by omega
    exact wordAt_same (Nat.zero_add _)
  · rw [(h2 64 32 (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)]
    simp (disch := omega) only [wordAt_other, wordAt_extend, wordAt_same]
  · exact Same.trans (by same_mem) (h2 a n h')

set_option maxRecDepth 4000 in
/-- **A new plan** at `f`, up to the question whether what the action writes fits. -/
theorem plan_new {laws gate a pos ret o n : U256} {k signer charge poster pay acc units sold : Nat}
    (hf : Free m f) (h0 : 160 ≤ f) (ht : f + 1184 < 2 ^ 64) (hA : ActionIn ctx a k d xs signer charge poster pay)
    (hb : Buys ctx k d xs.length acc units) (hacc : acc < 2 ^ 64)
    (hsold : Sells ctx k d xs.length sold) (hsum : charge + sold < 2 ^ 256) (hl : ctx.calldata.length < 2 ^ 256)
    (hQ : ∀ m', Spilled m m' f (f + 1184) →
      PlanAt m' f (f + 160) (f + 992) (f + 480) (fun _ => 0) 0 0 →
      (∀ i < 16, m'.wordAt (f + 480 + 32 * i) = Nat.toU256 96) →
      MovesAt m' (f + 992) acc units signer (charge + sold) poster pay →
      Enter prog ctx 233 ⟨k.toU256 :: d :: xs.length.toU256 :: o :: n :: Nat.toU256 0x21e6 :: units.toU256 ::
        (a + Nat.toU256 160) :: pay.toU256 :: o :: n :: acc.toU256 :: pos :: gate :: f.toU256 :: d :: q.toU256 ::
        k.toU256 :: xs.length.toU256 :: Nat.toU256 128 :: n :: o :: laws :: a :: ret :: f.toU256 :: s, m'⟩
        (Then prog ctx t_21e6_c143 Q)) :
    Enter prog ctx 143 ⟨laws :: gate :: a :: pos :: q.toU256 :: o :: n :: ret :: s, m⟩ Q := by
  have hs := hA.signer_lt
  have hp := hA.poster_lt
  have hsm := hA.small
  have hc := hA.charge_lt
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} {n p : Nat} (h : p + n + 31 < 2 ^ 64) :=
    room_enter (ctx := ctx) (m := M) (n := n) (ret := r) (s := s') (Q := Q') (p := p) h
  have hb' {Q : Res → Prop} {M : Memory} {r : U256} {s : List U256} :=
    @hb Q M r s
  have hcharge : wordOf ctx (Nat.toU256 128 + a).toNat = charge.toU256 := by
    rw [show Nat.toU256 128 + a = a + Nat.toU256 128 from U256.add_comm]; exact hA.chargeAt
  have hpay : wordOf ctx (Nat.toU256 192 + a).toNat = pay.toU256 := by
    rw [show Nat.toU256 192 + a = a + Nat.toU256 192 from U256.add_comm]; exact hA.payAt
  have hand : k &&& 255 = k := by
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  steps_mem [code 143, hf.ptr, hroom, room_ok, code 231, wordAt_copied]
  refine sixteen_enter (r := f + 480) ?_ (by omega) (by omega) fun m1 w64 h1 h2 => ?_
  · simp (disch := omega) only [wordAt_other, wordAt_extend, wordAt_same]
  have hsame : Same m m1 160 (f - 160) := by
    refine Same.trans ?_ (h2 _ _ (by omega) (by omega))
    same_mem
  have p0 := (h2 f 32 (by omega) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)
  have pz := (h2 96 32 (by omega) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)
  have pb (i : Nat) (hi : i < 4) : m1.wordAt (f + 160 + 32 * i) = 0 := by
    rw [(h2 (f + 160 + 32 * i) 32 (by omega) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)]
    simp (disch := omega) only [wordAt_other, wordAt_extend, wordAt_zeroed]
  simp (disch := omega) only [wordAt_other, wordAt_extend, wordAt_same, wordAt_copied, hf.zero] at p0 pz
  generalize Memory.write _ f _ = M at *
  rcases hsold with h | h
  case' inl =>
    obtain ⟨hk, rfl⟩ := h
    have hne : ¬ Nat.toU256 32 - k.toU256 = 0 := by rw [lit_sub (by omega) (by omega)]; exact Ne.symm hk
    steps_mem [w64, hand, hne, room_ok, code 231, code 234, hA.kind_enter, hA.fields_enter, hA.signer_enter, hA.poster_enter,
      hb', hcharge, hpay, sum_enter]
  case' inr =>
    obtain ⟨rfl, hsl, hso⟩ := h
    steps_mem [w64, hso, room_ok, code 231, code 234, hA.kind_enter, hA.fields_enter, hA.signer_enter, hA.poster_enter,
      hb', hcharge, hpay, sum_enter]
  all_goals
    refine hQ _ ⟨⟨?_, by omega, by omega, ?_⟩, by omega, hsame.trans ?_⟩ ⟨?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
      (fun i hi => ?_) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_3 =>
      same_mem
    case refine_5 =>
      simp (disch := omega) only [wordAt_other, wordAt_extend, pb i hi]
      rfl
    case refine_10 =>
      simp (disch := omega) only [wordAt_other, wordAt_extend]
      exact h1 i hi
    all_goals
      simp (disch := omega) only [wordAt_other, wordAt_extend, low64 hs, low64 hp, low64 hacc, low64' hs, low64' hp, low64' hacc, wordAt_same, pz, p0]

end Knomosis.StepVMRoot
