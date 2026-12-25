-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Encoding.Governance
import LegalKernel.Swaps.Action

/-!
LegalKernel.Encoding.Swaps — the bytes of a swap round and its orders.

`docs/GENESIS_PLAN.md` §8.12.  Each record is its fields in declaration
order.  Every amount takes the 33-byte head.  What a round and an order
hold stays below `Swaps.sizeLimit`, and other bytes encode neither, so
that the L1 can compute with any round it is shown.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Encoding

open LegalKernel.Swaps
open LegalKernel.Governance (pairCmp)

/-- Read an amount that a round or an order holds. -/
def decodeSmallAmount (s : Stream) : Except DecodeError (Amount × Stream) := do
  let (a, s) ← decodeAmount s
  if a < sizeLimit then .ok (a, s) else .error (.invalidLength "no round holds this much")

/-- Such an amount reads back. -/
theorem smallAmount_roundtrip (a : Amount) (rest : Stream) (h : a < sizeLimit) :
    decodeSmallAmount (encodeAmount a ++ rest) = .ok (a, rest) := by
  have h' : a < 256 ^ 32 := Nat.lt_trans h (by decide)
  simp [decodeSmallAmount, amount_roundtrip _ _ h', bind, Except.bind, h]

/-- What a round must satisfy to be stored. -/
def Round.fieldsBounded (r : Round) : Prop :=
  r.x < sizeLimit ∧ r.y < sizeLimit ∧ r.tx < sizeLimit ∧ r.ty < sizeLimit

/-- `Round.fieldsBounded` is decidable. -/
instance (r : Round) : Decidable (Round.fieldsBounded r) := by
  unfold Round.fieldsBounded; infer_instance

/-- An empty round can be stored. -/
theorem Round.zero_fieldsBounded : Round.fieldsBounded .zero := by decide

/-- What the pool must satisfy to be stored. -/
def Pool.fieldsBounded (p : Pool) : Prop :=
  Round.fieldsBounded p.round ∧ p.owedX < 256 ^ 32 ∧ p.owedY < 256 ^ 32

/-! ## Codecs -/

instance instEncodableRound : Encodable Round where
  encode r := encodeAmount r.x ++ (encodeAmount r.y ++ (encodeAmount r.tx ++ encodeAmount r.ty))
  decode s := do
    let (x, s) ← decodeSmallAmount s
    let (y, s) ← decodeSmallAmount s
    let (tx, s) ← decodeSmallAmount s
    let (ty, s) ← decodeSmallAmount s
    .ok ({ x, y, tx, ty }, s)

instance instEncodablePool : Encodable Pool where
  encode p := Encodable.encode p.number ++ (Encodable.encode p.round ++
    (encodeAmount p.owedX ++ encodeAmount p.owedY))
  decode s := do
    let (number, s) ← Encodable.decode s
    let (round, s) ← Encodable.decode s
    let (owedX, s) ← decodeAmount s
    let (owedY, s) ← decodeAmount s
    .ok ({ number, round, owedX, owedY }, s)

instance instEncodableRoundRecord : Encodable RoundRecord where
  encode r := Encodable.encode r.round ++ Encodable.encode r.orders
  decode s := do
    let (round, s) ← Encodable.decode s
    let (orders, s) ← Encodable.decode s
    .ok ({ round, orders }, s)

instance instEncodableOrder : Encodable Order where
  encode o := encodeAmount o.amount
  decode s := do
    let (amount, s) ← decodeSmallAmount s
    .ok ({ amount }, s)

/-- The pool as a list of at most one entry, then the two maps. -/
instance instEncodableSwapState : Encodable SwapState where
  encode w := Encodable.encode w.pool.toList ++ encodeSortedPairs w.rounds.toList ++
    encodeSortedPairs w.orders.toList
  decode s := do
    let (pool, s) ← Encodable.decode (T := List Pool) s
    let (rounds, s) ← decodeMap s
    let (orders, s) ← decodeMap s (pairCmp (pairCmp compare compare) compare)
    if pool.length ≤ 1 then
      .ok ({ pool := pool.head?, rounds := .ofList rounds _, orders := .ofList orders _ }, s)
    else .error (.invalidLength "there is one pool")

/-! ## Round trips -/

/-- A round reads back. -/
theorem round_roundtrip (r : Round) (rest : Stream) (h : Round.fieldsBounded r) :
    Encodable.decode (Encodable.encode r ++ rest) = .ok (r, rest) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodableRound, smallAmount_roundtrip _ _ h1, smallAmount_roundtrip _ _ h2,
    smallAmount_roundtrip _ _ h3, smallAmount_roundtrip _ _ h4, bind, Except.bind]

/-- The pool reads back. -/
theorem pool_roundtrip (p : Pool) (rest : Stream) (h : Pool.fieldsBounded p) :
    Encodable.decode (Encodable.encode p ++ rest) = .ok (p, rest) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodablePool, uInt64_roundtrip, round_roundtrip _ _ h1, amount_roundtrip _ _ h2,
    amount_roundtrip _ _ h3, bind, Except.bind]

/-- A round's record reads back. -/
theorem roundRecord_roundtrip (r : RoundRecord) (rest : Stream)
    (h : Round.fieldsBounded r.round) :
    Encodable.decode (Encodable.encode r ++ rest) = .ok (r, rest) := by
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodableRoundRecord, uInt64_roundtrip, round_roundtrip _ _ h, bind, Except.bind]

/-- An order reads back. -/
theorem order_roundtrip (o : Order) (rest : Stream) (h : o.amount < sizeLimit) :
    Encodable.decode (Encodable.encode o ++ rest) = .ok (o, rest) := by
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodableOrder, smallAmount_roundtrip _ _ h, bind, Except.bind]

/-! ## Swap actions

The kind is written by the two action codecs, as for a room action. -/

/-- What a swap action must satisfy to be encoded. -/
def SwapAction.fieldsBounded : SwapAction → Prop
  | .order _ _ amount minOut => amount < 256 ^ 32 ∧ minOut < 256 ^ 32
  | .settle _ _ _ out => out < 256 ^ 32

instance (a : SwapAction) : Decidable (SwapAction.fieldsBounded a) := by
  cases a <;> unfold SwapAction.fieldsBounded <;> infer_instance

/-- A swap action's fields, in order. -/
def SwapAction.encodeFields : SwapAction → Stream
  | .order number fromResource amount minOut =>
    Encodable.encode number ++ (Encodable.encode fromResource ++
      (encodeAmount amount ++ encodeAmount minOut))
  | .settle number fromResource account out =>
    Encodable.encode number ++ (Encodable.encode fromResource ++
      (Encodable.encode account ++ encodeAmount out))

/-- Read the fields of an order. -/
def SwapAction.decodeOrder (s : Stream) : Except DecodeError (SwapAction × Stream) := do
  let (number, s) ← Encodable.decode s
  let (fromResource, s) ← Encodable.decode s
  let (amount, s) ← decodeAmount s
  let (minOut, s) ← decodeAmount s
  return (.order number fromResource amount minOut, s)

/-- Read the fields of a settlement. -/
def SwapAction.decodeSettle (s : Stream) : Except DecodeError (SwapAction × Stream) := do
  let (number, s) ← Encodable.decode s
  let (fromResource, s) ← Encodable.decode s
  let (account, s) ← Encodable.decode s
  let (out, s) ← decodeAmount s
  return (.settle number fromResource account out, s)

/-- An order's fields read back. -/
theorem order_fields_roundtrip (number : RoundId) (r : ResourceId) (q m : Amount)
    (rest : Stream) (hq : q < 256 ^ 32) (hm : m < 256 ^ 32) :
    SwapAction.decodeOrder (SwapAction.encodeFields (.order number r q m) ++ rest) =
      .ok (.order number r q m, rest) := by
  simp [SwapAction.decodeOrder, SwapAction.encodeFields, uInt64_roundtrip,
    amount_roundtrip _ _ hq, amount_roundtrip _ _ hm, bind, Except.bind, pure, Except.pure]

/-- A settlement's fields read back. -/
theorem settle_fields_roundtrip (number : RoundId) (r : ResourceId) (a : ActorId) (out : Amount)
    (rest : Stream) (h : out < 256 ^ 32) :
    SwapAction.decodeSettle (SwapAction.encodeFields (.settle number r a out) ++ rest) =
      .ok (.settle number r a out, rest) := by
  simp [SwapAction.decodeSettle, SwapAction.encodeFields, uInt64_roundtrip,
    amount_roundtrip _ _ h, bind, Except.bind, pure, Except.pure]

/-- An order takes 84 bytes. -/
theorem swapAction_length_le (a : SwapAction) : (SwapAction.encodeFields a).length ≤ 84 := by
  have id (n : UInt64) : (Encodable.encode n).length = 9 := cborHeadEncode_length _ _
  have amount (n : Nat) : (encodeAmount n).length = 33 := cborAmountHeadEncode_length n
  cases a <;> simp [SwapAction.encodeFields, id, amount]

end Encoding
end LegalKernel
