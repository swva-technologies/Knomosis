-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Deals.Terms
import LegalKernel.Encoding.Layout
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

/-- An amount that a swap round or a deal holds, by its name. -/
def Layout.smallAmount (name : String) : Layout Amount :=
  (Layout.amount name).only (· < sizeLimit) "no round or deal holds this much"
    fun _ h => Nat.lt_trans h (by decide)

@[simp, api] theorem Layout.smallAmount_fits (n : String) (x : Amount) :
    (smallAmount n).long.Fits x ↔ x < sizeLimit := Iff.rfl

open scoped Layout in
/-- Terms, field by field. -/
def Layout.dealTerms : Layout DealTerms :=
  .record (hash "agreement" ⊕ id "resource" ⊕ id "payer" ⊕ id "agent" ⊕ id "payee" ⊕ id "pool" ⊕
      smallAmount "amount" ⊕ smallAmount "fallbackShare" ⊕ id "contestBefore" ⊕ smallAmount "minJurorPay")
    (fun t => (t.text, t.resource, t.payer, t.agent, t.payee, t.pool, t.amount, t.fallback, t.last, t.minPay))
    (fun (text, resource, payer, agent, payee, pool, amount, fallback, last, minPay) =>
      { text, resource, payer, agent, payee, pool, amount, fallback, last, minPay })
    DealTerms.fieldsBounded (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, h2, h3, ⟨⟩, h4⟩,
      fun ⟨h1, _, _, _, _, _, h2, h3, _, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[simp, api] theorem Layout.dealTerms_fits (t : DealTerms) :
    dealTerms.long.Fits t ↔ DealTerms.fieldsBounded t := Iff.rfl

/-- Terms in the long form. -/
abbrev Codec.dealTerms : Codec DealTerms := Layout.dealTerms.long

instance instEncodableDealTerms : Encodable DealTerms := Codec.dealTerms.toEncodable

end Encoding
end LegalKernel
