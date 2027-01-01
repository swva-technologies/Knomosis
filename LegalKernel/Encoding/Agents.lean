-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.LawRecords
import LegalKernel.Agents.Action
import LegalKernel.Encoding.Governance

/-!
LegalKernel.Encoding.Agents — the bytes of an agent, its budgets and a
payment to all members.

`docs/GENESIS_PLAN.md` §8.14.  Each record is its fields in declaration
order.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Encoding

open LegalKernel.Agents
open LegalKernel.Authority (LawKey LawRecords)

/-! ## Records -/

namespace Codec
open scoped Codec

/-- A room's agent. -/
def agent : Codec Agent :=
  .record (word ⊹ bool ⊹ Layout.tradeLimits.long ⊹ word)
    (fun g => (g.account, g.paused, g.trades, g.traded))
    (fun (account, paused, trades, traded) => { account, paused, trades, traded })
    (TradeLimits.fieldsBounded ·.trades) (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun h => ⟨⟨⟩, ⟨⟩, h, ⟨⟩⟩, (·.2.2.1)⟩

/-- A budget. -/
def allowance : Codec Allowance :=
  .record (Layout.allowanceTerms.long ⊹ word ⊹ word ⊹ amount)
    (fun a => (a.terms, a.since, a.number, a.spent))
    (fun (terms, since, number, spent) => { terms, since, number, spent })
    (fun a => AllowanceTerms.fieldsBounded a.terms ∧ a.spent < 256 ^ 32) (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun h => ⟨h.1, ⟨⟩, ⟨⟩, h.2⟩, fun h => ⟨h.1, h.2.2.2⟩⟩

/-- A payment to all members. -/
def shares : Codec Shares :=
  .record (word ⊹ word ⊹ amount ⊹ word ⊹ word ⊹ word)
    (fun p => (p.number, p.resource, p.each, p.opened, p.left, p.last))
    (fun (number, resource, each, opened, left, last) => { number, resource, each, opened, left, last })
    (·.each < 256 ^ 32) (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun h => ⟨⟨⟩, ⟨⟩, h, ⟨⟩, ⟨⟩, ⟨⟩⟩, (·.2.2.1)⟩

end Codec

/-- How a record is written. -/
def _root_.LegalKernel.Authority.LawKey.codec : (k : LawKey) → Codec k.Value
  | .agent _       => .agent
  | .allowance _ _ => .allowance
  | .shares _      => .shares
  | .lastShare _ _ => .word

instance LawKey.decidableFits (k : LawKey) (v : k.Value) : Decidable (k.codec.Fits v) := by
  cases k
  case agent => exact inferInstanceAs (Decidable (TradeLimits.fieldsBounded v.trades))
  case allowance => exact inferInstanceAs (Decidable (AllowanceTerms.fieldsBounded v.terms ∧ v.spent < 256 ^ 32))
  case shares => exact inferInstanceAs (Decidable (v.each < 256 ^ 32))
  case lastShare => exact .isTrue trivial

/-! ## Actions -/

/-- What an action must satisfy to be encoded. -/
def AgentAction.fieldsBounded : AgentAction → Prop
  | .spend _ _ _ _ amount | .payShare _ _ _ amount | .returnShares _ _ amount => amount < 256 ^ 32
  | .trade _ _ _ amount minOut => amount < 256 ^ 32 ∧ minOut < 256 ^ 32
  | .pauseAgent .. => True

instance AgentAction.decidableFieldsBounded (a : AgentAction) : Decidable (AgentAction.fieldsBounded a) := by
  cases a <;> unfold AgentAction.fieldsBounded <;> infer_instance

open scoped Layout in
/-- The five actions. -/
def Codec.agentAction : Kinds AgentAction where
  tag := AgentAction.tag
  table := [
    .mk 43 "Spend" _ (.id "room" ⊕ .id "allowance" ⊕ .id "resource" ⊕ .id "recipient" ⊕ .amount "amount")
      (fun | .spend k n r x a => some (k, n, r, x, a) | _ => none)
      (fun (k, n, r, x, a) => .spend k n r x a),
    .mk 44 "Trade" _ (.id "room" ⊕ .id "round" ⊕ .id "fromResource" ⊕ .amount "amount" ⊕
        .amount "minAmountOut")
      (fun | .trade k n r q m => some (k, n, r, q, m) | _ => none)
      (fun (k, n, r, q, m) => .trade k n r q m),
    .mk 45 "PauseAgent" _ (.id "room" ⊕ .bool "paused")
      (fun | .pauseAgent k p => some (k, p) | _ => none)
      (fun (k, p) => .pauseAgent k p),
    .mk 46 "PayShare" _ (.id "room" ⊕ .id "member" ⊕ .id "resource" ⊕ .amount "amount")
      (fun | .payShare k x r a => some (k, x, r, a) | _ => none)
      (fun (k, x, r, a) => .payShare k x r a),
    .mk 47 "ReturnShares" _ (.id "room" ⊕ .id "resource" ⊕ .amount "amount")
      (fun | .returnShares k r a => some (k, r, a) | _ => none)
      (fun (k, r, a) => .returnShares k r a)]

/-- The table holds the actions whose fields are bounded. -/
theorem AgentAction.fits_iff (a : AgentAction) :
    Codec.agentAction.Fits a ↔ AgentAction.fieldsBounded a := by
  cases a <;> simp [Kinds.Fits, Kinds.on, Kinds.find, Codec.agentAction, fieldsBounded, AgentAction.tag]

/-! ## All records of the newer laws, for a snapshot -/

/-- A key: its kind, the room, and the other number. -/
instance instEncodableLawKey : Encodable LawKey where
  encode k :=
    let (room, n) : UInt64 × UInt64 := match k with
      | .agent r | .shares r => (r, 0)
      | .allowance r n | .lastShare r n => (r, n)
    Encodable.encode k.kind ++ Encodable.encode room ++ Encodable.encode n
  decode s := do
    let (kind, s) ← Encodable.decode (T := Nat) s
    let (room, s) ← Encodable.decode (T := UInt64) s
    let (n, s) ← Encodable.decode (T := UInt64) s
    match kind with
    | 27 => .ok (.agent room, s)
    | 28 => .ok (.allowance room n, s)
    | 29 => .ok (.shares room, s)
    | 30 => .ok (.lastShare room n, s)
    | _  => .error (.invalidConstructorIndex kind)

/-- The records by their keys, each as a byte string. -/
instance instEncodableLawRecords : Encodable LawRecords where
  encode w := encodeSortedPairs (w.toList.map fun ⟨k, v⟩ => (k, ByteArray.mk (k.codec.encode v).toArray))
  decode s := do
    let (pairs, s) ← decodeMap (K := LawKey) (V := ByteArray) s LawKey.order
    let records ← pairs.foldlM (init := (∅ : LawRecords)) fun w (k, bytes) => do
      match k.codec.decode bytes.data.toList with
      | .ok (v, []) => .ok (w.insert k v)
      | .ok _       => .error (.invalidLength "a record ends before its bytes do")
      | .error e    => .error e
    .ok (records, s)

end Encoding
end LegalKernel
