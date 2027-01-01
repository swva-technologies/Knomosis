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

open scoped Codec

/-! ## Codecs -/

/-- The four amounts of a round. -/
def Codec.round : Codec Round :=
  .record (smallAmount ⊹ smallAmount ⊹ smallAmount ⊹ smallAmount)
    (fun r => (r.x, r.y, r.tx, r.ty)) (fun (x, y, tx, ty) => { x, y, tx, ty })
    Round.fieldsBounded (fun _ => rfl) (fun _ => rfl) fun _ => Iff.rfl

/-- The pool. -/
def Codec.pool : Codec Pool :=
  .record (word ⊹ round ⊹ amount ⊹ amount)
    (fun p => (p.number, p.round, p.owedX, p.owedY))
    (fun (number, round, owedX, owedY) => { number, round, owedX, owedY })
    Pool.fieldsBounded (fun _ => rfl) (fun _ => rfl) fun _ => ⟨fun h => ⟨⟨⟩, h⟩, (·.2)⟩

/-- A round's record. -/
def Codec.roundRecord : Codec RoundRecord :=
  .record (round ⊹ word) (fun r => (r.round, r.orders)) (fun (round, orders) => { round, orders })
    (Round.fieldsBounded ·.round) (fun _ => rfl) (fun _ => rfl) fun _ => ⟨fun h => ⟨h, ⟨⟩⟩, (·.1)⟩

/-- An order. -/
def Codec.order : Codec Order :=
  .record smallAmount (·.amount) (⟨·⟩) (·.amount < sizeLimit) (fun _ => rfl) (fun _ => rfl) fun _ => Iff.rfl


instance instEncodableRound : Encodable Round := Codec.round.toEncodable
instance instEncodablePool : Encodable Pool := Codec.pool.toEncodable
instance instEncodableRoundRecord : Encodable RoundRecord := Codec.roundRecord.toEncodable
instance instEncodableOrder : Encodable Order := Codec.order.toEncodable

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

/-! ## Swap actions

The kind is written by the two action codecs, as for a room action. -/

/-- What a swap action must satisfy to be encoded. -/
def SwapAction.fieldsBounded : SwapAction → Prop
  | .order _ _ amount minOut => amount < 256 ^ 32 ∧ minOut < 256 ^ 32
  | .settle _ _ _ out => out < 256 ^ 32

instance (a : SwapAction) : Decidable (SwapAction.fieldsBounded a) := by
  cases a <;> unfold SwapAction.fieldsBounded <;> infer_instance

open scoped Layout in
/-- The two swap actions. -/
def Codec.swapAction : Kinds SwapAction where
  tag := SwapAction.tag
  table := [
    .mk 33 "SwapOrder" _ (.id "round" ⊕ .id "fromResource" ⊕ .amount "amount" ⊕ .amount "minAmountOut")
      (fun | .order n r q m => some (n, r, q, m) | _ => none)
      (fun (n, r, q, m) => .order n r q m),
    .mk 34 "SwapSettle" _ (.id "round" ⊕ .id "fromResource" ⊕ .id "account" ⊕ .amount "amountOut")
      (fun | .settle n r x o => some (n, r, x, o) | _ => none)
      (fun (n, r, x, o) => .settle n r x o)]

/-- The table holds the actions whose fields are bounded. -/
theorem SwapAction.fits_iff (a : SwapAction) : Codec.swapAction.Fits a ↔ SwapAction.fieldsBounded a := by
  cases a <;> simp [Kinds.Fits, Kinds.on, Kinds.find, Codec.swapAction, fieldsBounded, SwapAction.tag]

end Encoding
end LegalKernel
