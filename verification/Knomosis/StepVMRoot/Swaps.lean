-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Kinds

/-!
Knomosis.StepVMRoot.Swaps: the write set of an action that names no account,
of a swap order and of a round's settlement (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence

variable {ctx : Env} {Q : Res → Prop} {m m' m₀ : Memory} {s : List U256}
  {f f₀ p : Nat} {cs : List (Option Raw)}

/-- **Places 1 and 2 written**, with two new cells where free memory began. -/
theorem Making.put_two {k q1 q2 : Nat} (h : Making m₀ f₀ m f p cs) (c1 c2 : Raw)
    (hi : 2 < cs.length) (ht : f + 192 < 2 ^ 64) (h1 : f ≤ q1 ∧ q1 ≤ f + 96)
    (h2 : f ≤ q2 ∧ q2 ≤ f + 96) (h64 : m'.wordAt 64 = (f + 192).toU256)
    (hc1 : Holds m' q1 c1.1 c1.2.1 c1.2.2) (hc2 : Holds m' q2 c2.1 c2.2.1 c2.2.2)
    (hw1 : m'.wordAt (p + 64) = q1.toU256) (hw2 : m'.wordAt (p + 96) = q2.toU256)
    (hs : Same m m' 96 (p + 64 - 96)) (hs' : Same m m' (p + 128) (f - (p + 128)))
    (hP : ∀ m', Making m₀ f₀ m' (f + 192) p ((cs.set 1 (some c1)).set 2 (some c2)) →
      Enter prog ctx k ⟨s, m'⟩ Q) : Enter prog ctx k ⟨s, m'⟩ Q := by
  have b1 := h.cells.low
  have b2 := h.cells.high
  have b3 := h.base
  have hl : ((cs.set 1 (some c1)).set 2 (some c2)).length = cs.length := by
    rw [List.length_set, List.length_set]
  have hf := h.grown.free
  have hlo := h.grown.le
  refine hP _ ⟨⟨⟨h64, by omega, ht, (hs.wordAt (by omega) (by omega)).trans hf.zero⟩, by omega,
    h.grown.same.trans (hs.part (Nat.le_refl _) (by omega))⟩, ⟨?_, b1, by rw [hl]; omega, ?_⟩, b3⟩
  · rw [hl]; exact (hs.wordAt (by omega) (by omega)).trans h.cells.len
  · intro j hj d hd
    rw [hl] at hj ⊢
    by_cases e2 : j = 2
    · subst e2
      rw [List.getElem?_set_self (by rw [List.length_set]; exact hi)] at hd
      obtain rfl : c2 = d := by simpa using hd
      exact ⟨q2, hw2, by omega, by omega, hc2⟩
    · rw [List.getElem?_set_ne (Ne.symm e2)] at hd
      by_cases e1 : j = 1
      · subst e1
        rw [List.getElem?_set_self (by omega)] at hd
        obtain rfl : c1 = d := by simpa using hd
        exact ⟨q1, hw1, by omega, by omega, hc1⟩
      · rw [List.getElem?_set_ne (Ne.symm e1)] at hd
        obtain ⟨q, a, b, e, g⟩ := h.cells.cells j hj d hd
        refine ⟨q, ?_, b, by omega, ?_⟩
        swap
        · rcases b.2 with b | b
          · exact g.same (hs'.part (by omega) (by omega))
          · exact g.same (hs.part (by omega) (by omega))
        rcases Nat.lt_or_ge j 1 with hlt | hge
        · exact (hs.wordAt (by omega) (by omega)).trans a
        · exact (hs'.wordAt (by omega) (by omega)).trans a

variable {d nextWd : U256} {xs : List UInt8} {signer poster : Nat}

/-- A difference of small literals is zero only for equal ones. -/
theorem lit_sub {x y : Nat} (hx : x < 1000000) (hy : y < 1000000) :
    (Nat.toU256 x - Nat.toU256 y = 0) = (x = y) := by
  refine propext ⟨fun e => ?_, fun e => by subst e; exact eq_word (by rw [U256.toNat_sub]; simp [Nat.lowBits_eq])⟩
  have e := congrArg U256.toNat e
  rw [U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq] at e
  change _ = 0 at e
  omega

/-- The number of a round over the account's place: the first word of an order's cell. -/
theorem pair_word {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ((x.toU256 <<< 64).and (Nat.toU256 0xffffffffffffffff <<< 64)).or y.toU256 =
      (x <<< 64 ||| y).toU256 := by
  have hs : ∀ z < 2 ^ 64, ((z.toU256 <<< 64 : U256)).toNat = z <<< 64 := fun z hz => by
    have : z <<< 64 < 2 ^ 256 := by rw [Nat.shiftLeft_eq]; omega
    rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.mod_eq_of_lt this]
  have hm : x <<< 64 &&& 0xffffffffffffffff <<< 64 = x <<< 64 := by
    rw [← Nat.shiftLeft_and_distrib, show 0xffffffffffffffff = 2 ^ 64 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  have hb : x <<< 64 ||| y < 2 ^ 256 :=
    Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega)
  exact eq_word (by
    rw [U256.toNat_or, U256.toNat_and, hs x hx, hs _ (by omega), hm, toNat_word (show y < 2 ^ 256 by omega)])

/-- The same number, where the compiler leaves out the mask. -/
theorem pair_word' {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (x.toU256 <<< 64).or y.toU256 = (x <<< 64 ||| y).toU256 := by
  have h1 : x <<< 64 < 2 ^ 256 := by rw [Nat.shiftLeft_eq]; omega
  have h2 : x <<< 64 ||| y < 2 ^ 256 := Nat.or_lt_two_pow h1 (by omega)
  exact eq_word (by
    rw [U256.toNat_or, U256.toNat_shiftLeft, toNat_word (show x < 2 ^ 256 by omega),
      toNat_word (show y < 2 ^ 256 by omega), Nat.mod_eq_of_lt h1])

/-- The code that makes two cells at `F` and puts them into places 1 and 2. -/
macro "two_cells" h:term "," F:term "," q1:term "," c1:term "," q2:term "," c2:term ","
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" "=>" h':ident : tactic => `(tactic| (
  have hb1 := ($h).cells.low
  have hb2 := ($h).cells.high
  have hb3 : _ = _ := ($h).nat (by omega) 0 (by omega)
  simp only [List.length_replicate] at hb2
  have ha {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    alloc_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
      (show $F + 96 + 96 < 2 ^ 64 by omega)
  steps_lit [wordAt_extend, ($h).grown.free.ptr, ($h).alloc (by omega), Nat.toU256_add_toU256, hb3,
    ($h).nat (by omega) 32 (by omega), ($h).nat (by omega) 64 (by omega), $ls,*]
  rw [show Memory.wordAt _ 64 = ($F + 96).toU256 from by read_word]
  steps_lit [ha, Nat.toU256_add_toU256, toNat_word (show $F + 96 < 2 ^ 256 by omega),
    toNat_word (show $F + 96 + 32 < 2 ^ 256 by omega),
    toNat_word (show $F + 96 + 64 < 2 ^ 256 by omega), code 32, $ls,*]
  rw [index2 (by read_word; exact ($h).cells.len) $h (by simp)]
  steps [($h).at 2 (by simp)]
  rw [index1 (by read_word; exact ($h).cells.len) $h (by simp)]
  steps [($h).at 1 (by simp)]
  refine Making.put_two (q1 := $q1) (q2 := $q2) $h $c1 $c2 (by simp) (by omega) (by omega) (by omega)
    ?_ (And.intro ?_ (And.intro ?_ ?_)) (And.intro ?_ (And.intro ?_ ?_)) ?_ ?_ ?_ ?_ fun _ $h' => ?_
  iterate 9
    · read_word; try rfl
  · same_mem
  · same_mem))

/-- An order's records in places 3 to 5: the pool, the round and the order. -/
abbrev withRecords (cs : List (Option Raw)) (rnd fr acc : Nat) : List (Option Raw) :=
  ((cs.set 3 (some (raw 19 0 0))).set 4 (some (raw 20 rnd 0))).set 5
    (some (raw 21 (rnd <<< 64 ||| fr) acc))

/-- **`_swapRecords`**: the records that an order writes, and a settlement. -/
theorem records_enter {rnd fr acc : Nat} {ret : U256} (hf : Free m₀ f₀)
    (h : Making m₀ f₀ m f p cs) (hl : 5 < cs.length) (b0 : rnd < 2 ^ 64) (b1 : fr < 2 ^ 64)
    (b2 : acc < 2 ^ 64) (ht : f + 288 < 2 ^ 64)
    (hQ : ∀ m', Making m₀ f₀ m' (f + 288) p (withRecords cs rnd fr acc) → Q (.returned ⟨s, m'⟩)) :
    Enter prog ctx 178 ⟨p.toU256 :: rnd.toU256 :: fr.toU256 :: acc.toU256 :: ret :: s, m⟩ Q := by
  steps [code 178]
  have e0 := toNat_word (show f < 2 ^ 256 by omega)
  cell_into h, 3, index3, (raw 19 0 0), [e0] => k3
  cell_into k3, 4, index4, (raw 20 rnd 0), [] => k4
  cell_into k4, 5, index5, (raw 21 (rnd <<< 64 ||| fr) acc), [low64 b1, low64 b2,
    pair_word' b0 b1] => k5
  exact hQ _ (k5.extend hf)

/-- A swap order: the signer pays into the reserve. -/
theorem order_writes {rnd fr : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (uint64BE rnd).data.toList) (b0 : rnd < 2 ^ 64)
    (h1 : Has xs 8 (uint64BE fr).data.toList) (b1 : fr < 2 ^ 64) (hl : 80 ≤ xs.length) :
    Writes ctx m f d xs.length signer poster nextWd 33
      [none, some (raw 0 fr signer), some (raw 0 fr 3), some (raw 19 0 0), some (raw 20 rnd 0),
        some (raw 21 (rnd <<< 64 ||| fr) signer), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [lit_sub, code 28, code 29, code 30, code 31, h.enough hl]
  refine array8 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps [field8_8 h.fields h1 b1]
  two_zeros k0, hf => k1
  steps []
  two_cells k1, (f + 32 + 128 * 8 + 192), (f + 32 + 128 * 8 + 192), (raw 0 fr signer), (f + 32 + 128 * 8 + 192 + 96), (raw 0 fr 3),
    [low64 b1, low64' b1, low64 h.signer, low64' h.signer] => k2
  steps [field8_0 h.fields h0 b0, low64 b0, low64' b0]
  refine records_enter hf k2 (by simp) b0 b1 h.signer (by omega) fun _ k5 => ?_
  steps []
  cell_into k5, 6, item6, (raw 1 signer 0), [low64 h.signer, low64' h.signer] => k6
  cell_into k6, 7, item7, (raw 13 signer 0), [low64 h.signer, low64' h.signer] => k7
  exact hQ _ _ _ (k7.extend hf) (by omega)

/-- `_paidIn`. -/
theorem paidIn_enter {fr : Nat} {ret : U256} (hr : fr < 2 ^ 64) :
    Enter prog ctx 135 ⟨fr.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(if fr = 0 then 1 else 0).toU256 :: s, m⟩) := by
  have h0 : fr.toU256 = 0 ↔ fr = 0 :=
    ⟨fun e => (toNat_word (by omega)).symm.trans (congrArg U256.toNat e),
      fun e => by subst e; rfl⟩
  have hm := low64' hr
  by_cases h : fr = 0
  · subst h; steps [code 135, hm, h0, ite_true]
  · steps [code 135, hm, h0, h, ite_false]

/-- The settlement of an order: the reserve pays the account. -/
theorem settle_writes {rnd fr acc : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (uint64BE rnd).data.toList) (b0 : rnd < 2 ^ 64)
    (h1 : Has xs 8 (uint64BE fr).data.toList) (b1 : fr < 2 ^ 64)
    (h2 : Has xs 16 (uint64BE acc).data.toList) (b2 : acc < 2 ^ 64) (hl : 56 ≤ xs.length) :
    Writes ctx m f d xs.length signer poster nextWd 34
      [none, some (raw 0 (if fr = 0 then 1 else 0) 3), some (raw 0 (if fr = 0 then 1 else 0) acc),
        some (raw 19 0 0), some (raw 20 rnd 0), some (raw 21 (rnd <<< 64 ||| fr) acc),
        some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  have b3 : (if fr = 0 then 1 else 0) < 2 ^ 64 := by split <;> omega
  steps_lit [lit_sub, code 28, code 29, code 30, code 31, h.enough hl]
  refine array8 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps_lit [field8_8 h.fields h1 b1, field8_16 h.fields h2 b2, code 31, paidIn_enter b1]
  generalize (if fr = 0 then 1 else 0) = to' at *
  two_zeros k0, hf => k1
  steps []
  two_cells k1, (f + 32 + 128 * 8 + 192), (f + 32 + 128 * 8 + 192), (raw 0 to' 3),
    (f + 32 + 128 * 8 + 192 + 96), (raw 0 to' acc), [low64 b2, low64' b2, low64 b3, low64' b3] => k2
  steps [field8_0 h.fields h0 b0, low64 b0, low64' b0]
  refine records_enter hf k2 (by simp) b0 b1 b2 (by omega) fun _ k5 => ?_
  steps []
  cell_into k5, 6, item6, (raw 1 signer 0), [low64 h.signer, low64' h.signer] => k6
  cell_into k6, 7, item7, (raw 13 signer 0), [low64 h.signer, low64' h.signer] => k7
  exact hQ _ _ _ (k7.extend hf) (by omega)

/-- `withdraw`: the last cell is the one of the next number. -/
theorem withdraw_writes {r acc n : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (uint64BE r).data.toList) (b0 : r < 2 ^ 64)
    (h1 : Has xs 8 (uint64BE acc).data.toList) (b1 : acc < 2 ^ 64) (hl : 100 ≤ xs.length) :
    Writes ctx m f d xs.length signer poster n.toU256 14
      [none, some (raw 0 r acc), some (raw 1 signer 0), some (raw 13 signer 0), some (raw 6 0 0),
        some (raw 5 n 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [code 28, h.enough hl]
  refine array6 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps [field8_0 h.fields h0 b0, field8_8 h.fields h1 b1]
  cell_into k0, 1, index1, (raw 0 r acc), [low64 b0, low64' b0, low64 b1, low64' b1] => k1
  refine uniform2_enter hf (k1.extend hf) (by simp) h.signer (by omega) fun _ k2 => ?_
  steps []
  cell_into k2, 4, index4, (raw 6 0 0), [] => k3
  cell_into k3, 5, index5, (raw 5 n 0), [] => k4
  exact hQ _ _ _ (k4.extend hf) (by omega)

end Knomosis.StepVMRoot
