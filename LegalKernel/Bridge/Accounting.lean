-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.State
import LegalKernel.Authority.SignedAction

/-!
LegalKernel.Bridge.Accounting: what the bridge ledger adds up to
(Genesis Plan §7.6.1).

`totalWithdrawn` sums the bridge's `pending` map at one resource, and
`ledgerSum_insert_absent` gives the effect of one new entry on it.
`Action.credited` is what an action brings from L1.
`Bridge/ChainAccounting.lean` turns both into one delta per bridge action,
and `Bridge/RuntimeAccounting.lean` carries
`totalWithdrawn + TotalSupply = deposited` along the runtime trace.

This module is **not** part of the trusted computing base.
-/

open Std

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority

/-- The amount a withdrawal took out of resource `r`. -/
@[inline] def PendingWithdrawal.amountAt (wd : PendingWithdrawal)
    (r : ResourceId) : Nat :=
  if wd.resource = r then wd.amount else 0

/-- What an action credits of resource `r` that L1 took in: all of a deposit,
    its fee included. -/
def _root_.LegalKernel.Authority.Action.credited (action : Action) (r : ResourceId) : Nat :=
  match action with
  | .deposit r₀ _ amount _ => if r₀ = r then amount else 0
  | .depositWithFee _ userAmount poolAmount _ _ => if 0 = r then userAmount + poolAmount else 0
  | _ => 0

/-- What a list of actions credits of it. -/
def credited (log : List LedgerAction) (r : ResourceId) : Nat :=
  (log.map (·.action.credited r)).sum

/-- Total amount withdrawn at resource `r`: every withdrawal ever
    recorded, redeemed on L1 or not, because `pending` only grows. -/
def totalWithdrawn (es : ExtendedState) (r : ResourceId) : Nat :=
  es.bridge.pending.foldl
    (fun acc _ wd => acc + PendingWithdrawal.amountAt wd r) 0

/-! ## One new ledger entry -/

/-- A summing fold over a ledger map is the sum of its value column. -/
theorem ledgerSum_eq_listSum {V : Type} (f : V → Nat)
    (m : TreeMap Nat V compare) :
    m.foldl (fun acc _ v => acc + f v) 0 = (m.toList.map (fun p => f p.2)).sum := by
  rw [TreeMap.foldl_eq_foldl_toList, List.sum_eq_foldl_nat, List.foldl_map]

/-- Inserting at a key the ledger does not hold adds exactly the new
    entry's value.  Strategy: `toList` of the insert is a permutation of
    the new entry in front of the old list, and a sum does not see the
    order. -/
theorem ledgerSum_insert_absent {V : Type} (f : V → Nat)
    (m : TreeMap Nat V compare) (k : Nat) (v : V) (h : ¬ k ∈ m) :
    (m.insert k v).foldl (fun acc _ w => acc + f w) 0 =
    m.foldl (fun acc _ w => acc + f w) 0 + f v := by
  rw [ledgerSum_eq_listSum f (m.insert k v), ledgerSum_eq_listSum f m]
  have hperm :
      (m.insert k v).toList.Perm
        (⟨k, v⟩ :: m.toList.filter (fun x => decide ¬(k == x.fst) = true)) :=
    TreeMap.toList_insert_perm
  have hfilter :
      m.toList.filter (fun x => decide ¬(k == x.fst) = true) = m.toList := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp only [decide_eq_true_eq]
    intro hbeq
    apply h
    rcases p with ⟨pk, pv⟩
    have hk : k = pk := LawfulBEq.eq_of_beq hbeq
    rw [hk, TreeMap.mem_iff_isSome_getElem?,
        TreeMap.mem_toList_iff_getElem?_eq_some.mp hp]
    rfl
  rw [hfilter] at hperm
  rw [(hperm.map (fun p => f p.2)).sum_nat]
  simp only [List.map_cons, List.sum_cons]
  omega

/-! ## The escrow behind a resource -/

/-- The L1 escrow behind a resource of which `deposited` came in: what has not
    left. -/
def bridgeEscrowBalance (deposited : Nat) (es : ExtendedState) (r : ResourceId) : Nat :=
  deposited - totalWithdrawn es r

/-- **§7.6.4 accounting equation.**  While no more has left than came
    in, deposits equal withdrawals plus escrow.  Every runtime trace
    satisfies the hypothesis (`chain_solvent`). -/
theorem bridge_accounting_equation {deposited : Nat} (es : ExtendedState) (r : ResourceId)
    (h : totalWithdrawn es r ≤ deposited) :
    deposited = totalWithdrawn es r + bridgeEscrowBalance deposited es r := by
  unfold bridgeEscrowBalance
  omega

end Bridge
end LegalKernel
