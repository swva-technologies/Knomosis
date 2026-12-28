-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Deals.Terms
import LegalKernel.Encoding.Codec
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

/-- An amount that a swap round or a deal holds. -/
def Codec.smallAmount : Codec Amount :=
  .only .amount (· < sizeLimit) "no round or deal holds this much"
    fun _ h => Nat.lt_trans h (by decide)

/-- What terms must satisfy to be stored. -/
def DealTerms.fieldsBounded (t : DealTerms) : Prop :=
  t.text.size = 32 ∧ t.amount < sizeLimit ∧ t.fallback < sizeLimit ∧ t.minPay < sizeLimit

/-- `DealTerms.fieldsBounded` is decidable. -/
instance DealTerms.decidableFieldsBounded (t : DealTerms) : Decidable (DealTerms.fieldsBounded t) := by
  unfold DealTerms.fieldsBounded; infer_instance

open scoped Codec in
/-- Terms, field by field. -/
def Codec.dealTerms : Codec DealTerms :=
  .record (hash ⊹ word ⊹ word ⊹ word ⊹ word ⊹ word ⊹ smallAmount ⊹ smallAmount ⊹ word ⊹ smallAmount)
    (fun t => (t.text, t.resource, t.payer, t.agent, t.payee, t.pool, t.amount, t.fallback, t.last, t.minPay))
    (fun (text, resource, payer, agent, payee, pool, amount, fallback, last, minPay) =>
      { text, resource, payer, agent, payee, pool, amount, fallback, last, minPay })
    DealTerms.fieldsBounded (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, h2, h3, ⟨⟩, h4⟩,
      fun ⟨h1, _, _, _, _, _, h2, h3, _, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

instance instEncodableDealTerms : Encodable DealTerms := Codec.dealTerms.toEncodable

/-! ## For the codecs still written by hand (`Encoding/Swaps.lean`, `Encoding/Deals.lean`) -/

/-- A hash reads back. -/
theorem hash_roundtrip (h : ByteArray) (rest : Stream) (hs : h.size = 32) :
    Codec.hash.decode (Encodable.encode h ++ rest) = .ok (h, rest) := Codec.hash.roundtrip h rest hs

/-- A small amount reads back. -/
theorem smallAmount_roundtrip (a : Amount) (rest : Stream) (h : a < sizeLimit) :
    Codec.smallAmount.decode (encodeAmount a ++ rest) = .ok (a, rest) :=
  Codec.smallAmount.roundtrip a rest h

/-- Terms read back. -/
theorem dealTerms_roundtrip (t : DealTerms) (rest : Stream) (h : DealTerms.fieldsBounded t) :
    Encodable.decode (Encodable.encode t ++ rest) = .ok (t, rest) := Codec.dealTerms.roundtrip t rest h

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
  simp [Encodable.encode, Codec.dealTerms, Codec.record, Codec.seq, Codec.word, Codec.hash,
    Codec.smallAmount, Codec.only, Codec.amount] at id amount text ⊢
  simp [id, amount, text]

end Encoding
end LegalKernel
