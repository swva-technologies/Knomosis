-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Reads
import Knomosis.StepLaws.Opened
import Knomosis.StepLaws.Fields

/-!
Knomosis.StepLaws.Rounds: the stored values of the pool, a round and an
order, as the places `KnomosisStepLaws` reads them from (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm LegalKernel LegalKernel.Encoding LegalKernel.Swaps
open Knomosis.StepVMRoot hiding prog code

variable {xs : List UInt8} {o : Nat}

/-- A value that begins with some bytes and is as long as they are is those bytes. -/
theorem has_all {ys : List UInt8} : xs = ys ↔ Has xs 0 ys ∧ ys.length = xs.length := by
  refine ⟨fun h => h ▸ ⟨by simp [Has], rfl⟩, fun ⟨h, hl⟩ => ?_⟩
  rw [← h, List.drop_zero, List.take_of_length_le (by omega)]

/-- Bytes one after the other. -/
theorem has_both {a b : List UInt8} : Has xs o (a ++ b) ↔ Has xs o a ∧ Has xs (o + a.length) b :=
  ⟨fun h => ⟨h.left, h.right⟩, fun h => has_append h.1 h.2⟩

/-- An amount's length. -/
theorem amount_length (n : Nat) : (encodeAmount n).length = 33 := by
  simp [encodeAmount, cborAmountHeadEncode, natToBytesLE_length]

/-- A number's length. -/
theorem number_length (n : UInt64) : (Encodable.encode n).length = 9 := by
  simp [Encodable.encode, cborHeadEncode, natToBytesLE_length]

/-- A round's length. -/
theorem round_length (r : Round) : (Encodable.encode r).length = 132 := by
  change (encodeAmount r.x ++ (encodeAmount r.y ++ (encodeAmount r.tx ++ encodeAmount r.ty))).length = 132
  simp only [List.length_append, amount_length]

/-- An amount of a round, by its bytes. -/
theorem small_iff {n : Nat} : Small xs o n ↔ n < sizeLimit ∧ Has xs o (encodeAmount n) :=
  ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Nat.lt_trans h.1 (by decide), h.2⟩, h.1⟩⟩

/-- A round's four amounts in their places. -/
theorem round_at {r : Round} : Small xs o r.x ∧ Small xs (o + 33) r.y ∧ Small xs (o + 66) r.tx ∧ Small xs (o + 99) r.ty ↔
    Round.fieldsBounded r ∧ Has xs o (Encodable.encode r) := by
  have e : Encodable.encode r = encodeAmount r.x ++ (encodeAmount r.y ++ (encodeAmount r.tx ++ encodeAmount r.ty)) := rfl
  rw [e]
  simp only [small_iff, has_both, amount_length, Round.fieldsBounded, Nat.add_assoc, Nat.reduceAdd]
  tauto

/-- The pool's fields in their places. -/
theorem pool_at {p : Pool} : Tagged xs 0 0 8 p.number.toNat ∧ (Small xs 9 p.round.x ∧ Small xs (9 + 33) p.round.y ∧ Small xs (9 + 66) p.round.tx ∧
    Small xs (9 + 99) p.round.ty) ∧ Tagged xs 141 6 32 p.owedX ∧ Tagged xs 174 6 32 p.owedY ∧ 207 = xs.length ↔
      Pool.fieldsBounded p ∧ xs = Encodable.encode p := by
  have e : Encodable.encode p = Encodable.encode p.number ++ (Encodable.encode p.round ++ (encodeAmount p.owedX ++ encodeAmount p.owedY)) := rfl
  have t (n : UInt64) : Tagged xs 0 0 8 n.toNat ↔ Has xs 0 (Encodable.encode n) := ⟨fun h => h.2, fun h => ⟨n.toNat_lt, h⟩⟩
  have a (o n : Nat) : Tagged xs o 6 32 n ↔ n < 256 ^ 32 ∧ Has xs o (encodeAmount n) := Iff.rfl
  rw [round_at, has_all, e]
  simp only [t, a, has_both, amount_length, number_length, round_length, List.length_append, Nat.zero_add, Nat.reduceAdd, Pool.fieldsBounded]
  tauto

/-- A round's record. -/
theorem record_at {r : RoundRecord} : (Small xs 0 r.round.x ∧ Small xs (0 + 33) r.round.y ∧ Small xs (0 + 66) r.round.tx ∧
    Small xs (0 + 99) r.round.ty) ∧ Tagged xs 132 0 8 r.orders.toNat ∧ 141 = xs.length ↔
      Round.fieldsBounded r.round ∧ xs = Encodable.encode r := by
  have e : Encodable.encode r = Encodable.encode r.round ++ Encodable.encode r.orders := rfl
  have t (n : UInt64) : Tagged xs 132 0 8 n.toNat ↔ Has xs 132 (Encodable.encode n) := ⟨fun h => h.2, fun h => ⟨n.toNat_lt, h⟩⟩
  rw [round_at, has_all, e]
  simp only [t, has_both, number_length, round_length, List.length_append, Nat.zero_add, Nat.reduceAdd]
  tauto

/-- An order. -/
theorem order_at {a : Order} : Small xs 0 a.amount ∧ 33 = xs.length ↔ a.amount < sizeLimit ∧ xs = Encodable.encode a := by
  have e : Encodable.encode a = encodeAmount a.amount := rfl
  rw [small_iff, has_all, e, amount_length]
  tauto

/-- A number read from eight bytes is a `UInt64`. -/
theorem uint64_of {n : Nat} (h : n < 2 ^ 64) : ∃ u : UInt64, u.toNat = n := ⟨.ofNat n, UInt64.toNat_ofNat_of_lt' h⟩

end Knomosis.StepLaws
