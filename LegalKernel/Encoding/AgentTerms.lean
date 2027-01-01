-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Agents.Terms
import LegalKernel.Encoding.Layout
import LegalKernel.Meta.Attributes

/-!
LegalKernel.Encoding.AgentTerms — the bytes of an agent's limits.

`docs/GENESIS_PLAN.md` §8.14.  A module of its own, as `Agents/Terms.lean`
is.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Encoding

open LegalKernel.Agents

/-- What limits must satisfy to be encoded: their amounts are amounts. -/
def TradeLimits.fieldsBounded (l : TradeLimits) : Prop :=
  l.mostEth < 256 ^ 32 ∧ l.mostBold < 256 ^ 32 ∧ l.keepEth < 256 ^ 32 ∧ l.keepBold < 256 ^ 32

instance TradeLimits.decidableFieldsBounded (l : TradeLimits) : Decidable (TradeLimits.fieldsBounded l) := by
  unfold TradeLimits.fieldsBounded; infer_instance

/-- What a budget's terms must satisfy. -/
def AllowanceTerms.fieldsBounded (t : AllowanceTerms) : Prop :=
  t.perPayment < 256 ^ 32 ∧ t.perPeriod < 256 ^ 32

instance AllowanceTerms.decidableFieldsBounded (t : AllowanceTerms) : Decidable (AllowanceTerms.fieldsBounded t) := by
  unfold AllowanceTerms.fieldsBounded; infer_instance

open scoped Layout

/-- The limits of a trade. -/
def Layout.tradeLimits : Layout TradeLimits :=
  .record (amount "mostEth" ⊕ amount "mostBold" ⊕ amount "keepEth" ⊕ amount "keepBold" ⊕ id "interval")
    (fun l => (l.mostEth, l.mostBold, l.keepEth, l.keepBold, l.interval))
    (fun (mostEth, mostBold, keepEth, keepBold, interval) =>
      { mostEth, mostBold, keepEth, keepBold, interval })
    TradeLimits.fieldsBounded (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄, ⟨⟩⟩, fun ⟨h₁, h₂, h₃, h₄, _⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

@[simp, api] theorem Layout.tradeLimits_fits (l : TradeLimits) :
    tradeLimits.long.Fits l ↔ TradeLimits.fieldsBounded l := Iff.rfl

/-- The terms of a budget. -/
def Layout.allowanceTerms : Layout AllowanceTerms :=
  .record (id "resource" ⊕ id "recipient" ⊕ amount "perPayment" ⊕ amount "perPeriod" ⊕ id "period" ⊕
      id "last")
    (fun t => (t.resource, t.recipient, t.perPayment, t.perPeriod, t.period, t.last))
    (fun (resource, recipient, perPayment, perPeriod, period, last) =>
      { resource, recipient, perPayment, perPeriod, period, last })
    AllowanceTerms.fieldsBounded (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun ⟨h₁, h₂⟩ => ⟨⟨⟩, ⟨⟩, h₁, h₂, ⟨⟩, ⟨⟩⟩, fun ⟨_, _, h₁, h₂, _⟩ => ⟨h₁, h₂⟩⟩

@[simp, api] theorem Layout.allowanceTerms_fits (t : AllowanceTerms) :
    allowanceTerms.long.Fits t ↔ AllowanceTerms.fieldsBounded t := Iff.rfl

end Encoding
end LegalKernel
