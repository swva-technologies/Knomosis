-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Deals.Terms
import LegalKernel.Encoding.Encodable
import LegalKernel.Meta.Attributes
import LegalKernel.Swaps.Round

/-!
LegalKernel.Encoding.DealTerms — the bytes of a deal's terms.

`docs/GENESIS_PLAN.md` §8.13.  The fields in declaration order.  The
agreement's hash is 32 bytes, and every amount is below
`Swaps.sizeLimit`, so that the L1 can compute with any terms it is shown.
Other bytes encode no terms.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Encoding

open LegalKernel.Deals
open LegalKernel.Swaps (sizeLimit)

/-- A 32-byte hash, and nothing longer or shorter. -/
def decodeHash (s : Stream) : Except DecodeError (ByteArray × Stream) := do
  let (bs, s) ← Encodable.decode (T := ByteArray) s
  if bs.size = 32 then .ok (bs, s) else .error (.invalidLength "a hash is 32 bytes")

/-- A hash reads back. -/
theorem hash_roundtrip (h : ByteArray) (rest : Stream) (hs : h.size = 32) :
    decodeHash (Encodable.encode h ++ rest) = .ok (h, rest) := by
  unfold decodeHash
  rw [byteArray_roundtrip _ _ (by rw [hs]; decide)]
  simp [bind, Except.bind, hs]

/-- Read an amount that a swap round or a deal holds. -/
def decodeSmallAmount (s : Stream) : Except DecodeError (Amount × Stream) := do
  let (a, s) ← decodeAmount s
  if a < sizeLimit then .ok (a, s) else .error (.invalidLength "no round or deal holds this much")

/-- Such an amount reads back. -/
theorem smallAmount_roundtrip (a : Amount) (rest : Stream) (h : a < sizeLimit) :
    decodeSmallAmount (encodeAmount a ++ rest) = .ok (a, rest) := by
  have h' : a < 256 ^ 32 := Nat.lt_trans h (by decide)
  simp [decodeSmallAmount, amount_roundtrip _ _ h', bind, Except.bind, h]

/-- What terms must satisfy to be stored. -/
def DealTerms.fieldsBounded (t : DealTerms) : Prop :=
  t.text.size = 32 ∧ t.amount < sizeLimit ∧ t.fallback < sizeLimit ∧ t.minPay < sizeLimit

/-- `DealTerms.fieldsBounded` is decidable. -/
instance DealTerms.decidableFieldsBounded (t : DealTerms) : Decidable (DealTerms.fieldsBounded t) := by
  unfold DealTerms.fieldsBounded; infer_instance

instance instEncodableDealTerms : Encodable DealTerms where
  encode t := Encodable.encode t.text ++ (Encodable.encode t.resource ++
    (Encodable.encode t.payer ++ (Encodable.encode t.agent ++ (Encodable.encode t.payee ++
      (Encodable.encode t.pool ++ (encodeAmount t.amount ++ (encodeAmount t.fallback ++
        (Encodable.encode t.last ++ encodeAmount t.minPay))))))))
  decode s := do
    let (text, s) ← decodeHash s
    let (resource, s) ← Encodable.decode s
    let (payer, s) ← Encodable.decode s
    let (agent, s) ← Encodable.decode s
    let (payee, s) ← Encodable.decode s
    let (pool, s) ← Encodable.decode s
    let (amount, s) ← decodeSmallAmount s
    let (fallback, s) ← decodeSmallAmount s
    let (last, s) ← Encodable.decode s
    let (minPay, s) ← decodeSmallAmount s
    .ok ({ text, resource, payer, agent, payee, pool, amount, fallback, last, minPay }, s)

/-- Terms read back. -/
theorem dealTerms_roundtrip (t : DealTerms) (rest : Stream) (h : DealTerms.fieldsBounded t) :
    Encodable.decode (Encodable.encode t ++ rest) = .ok (t, rest) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodableDealTerms, uInt64_roundtrip, hash_roundtrip _ _ h1,
    smallAmount_roundtrip _ _ h2, smallAmount_roundtrip _ _ h3, smallAmount_roundtrip _ _ h4,
    bind, Except.bind]

/-- Terms take 194 bytes. -/
theorem dealTerms_length (t : DealTerms) (h : DealTerms.fieldsBounded t) :
    (Encodable.encode t).length = 194 := by
  have id (n : UInt64) : (Encodable.encode n).length = 9 := cborHeadEncode_length _ _
  have amount (n : Nat) : (encodeAmount n).length = 33 := cborAmountHeadEncode_length n
  have text : (Encodable.encode t.text).length = 41 := by
    show (cborHeadEncode _ _ ++ t.text.data.toList).length = _
    rw [List.length_append, cborHeadEncode_length]
    show 9 + t.text.size = 41
    rw [h.1]
  rw [Encodable.encode]
  simp [instEncodableDealTerms, id, amount, text]

end Encoding
end LegalKernel
