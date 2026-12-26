-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
# LegalKernel.Bridge.ChainAccounting — per-step bridge ledger deltas

GENESIS_PLAN §7.6.4 / §7.6.5 (chain-level bridge accounting; audit
finding m-16).

For each of the three bridge actions this module proves how one step
moves total supply (`*_step_supply`), recorded withdrawals
(`*_step_withdrawn`) and recorded deposits (`*_step_deposited`), and
composes them: `bridgeConserves_step_at` keeps
`totalWithdrawn + TotalSupply = totalDeposited` at a resource, and
`withdrawalsMonotonic_step` keeps withdrawal ids below `nextWdId`.
`Bridge/RuntimeAccounting.lean` lifts both along the runtime trace,
over every action.

This module is **not** part of the kernel TCB.
-/

import LegalKernel.Bridge.Reachable
import LegalKernel.Bridge.Accounting
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority
open Std

/-- The base-state advance of a `deposit` bridge step reduces to the
    kernel `step_impl` of the `deposit` law: the bridge override leaves
    `.base` untouched, and `toTransition` of a non-signer-aware action
    is its `toTransition`, which for `deposit` is `Laws.deposit`. -/
theorem deposit_step_base
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {r₀ : ResourceId} {recip : ActorId} {amt : Amount} {dpid : DepositId}
    (haction : st.action = Action.deposit r₀ recip amt dpid)
    (h : BridgeAdmissibleWith verify P dep es st) :
    (apply_bridge_admissible_with verify P dep es st idx h).base
      = step_impl es.base (Laws.deposit r₀ recip amt dpid) := by
  rw [apply_bridge_admissible_with_base, haction]
  rfl

/-- The per-resource L2 supply delta of a `deposit` bridge step: supply
    at `r` rises by `amt` if the deposit is for `r`, else is unchanged.
    Folds the existing `totalSupply_after_deposit` (at the deposit's
    resource) and `deposit_conserves_other_resource` (elsewhere) through
    `deposit_step_base`. -/
theorem deposit_step_supply
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {r₀ : ResourceId} {recip : ActorId} {amt : Amount} {dpid : DepositId}
    (haction : st.action = Action.deposit r₀ recip amt dpid)
    (h : BridgeAdmissibleWith verify P dep es st)
    (r : ResourceId) :
    TotalSupply (apply_bridge_admissible_with verify P dep es st idx h).base r
      = TotalSupply es.base r + (if r₀ = r then amt else 0) := by
  rw [deposit_step_base haction h]
  -- The law's precondition comes from admissibility rather than from a
  -- new hypothesis: `AdmissibleWith` already carries it, which is what
  -- keeps this step hypothesis-free now that `deposit.pre` is
  -- the C-3 ceiling instead of `True`.  Were it not carried, an
  -- over-ceiling deposit would no-op the credit while
  -- `applyActionToBridgeState` still recorded the ledger entry, and
  -- `totalWithdrawn + TotalSupply = totalDeposited` would break.
  have hpre : (Laws.deposit r₀ recip amt dpid).pre es.base := by
    have hp := h.1.2.2.1
    rw [haction] at hp
    exact hp
  by_cases hr : r₀ = r
  · subst hr
    rw [ite_eq_left rfl]
    exact Laws.totalSupply_after_deposit r₀ recip amt dpid es.base hpre
  · rw [ite_eq_right hr]
    exact Laws.deposit_conserves_other_resource r₀ r recip amt dpid es.base hr

/-- The base-state advance of a `withdraw` bridge step reduces to the
    kernel `step_impl` of the `withdraw` law. -/
theorem withdraw_step_base
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {r₀ : ResourceId} {sender : ActorId} {amt : Amount} {rcp : EthAddress}
    {maxFee : Amount}
    (haction : st.action = Action.withdraw r₀ sender amt rcp maxFee)
    (h : BridgeAdmissibleWith verify P dep es st) :
    (apply_bridge_admissible_with verify P dep es st idx h).base
      = step_impl es.base (Laws.withdraw r₀ sender amt rcp) := by
  rw [apply_bridge_admissible_with_base, haction]
  rfl

/-- The per-resource L2 supply delta of a `withdraw` bridge step: supply
    at `r` falls by `amt` if the withdrawal is for `r`, else is
    unchanged.  Stated additively (`supply' + burned = supply`) to avoid
    `Nat` truncation.  The burn is *exact* because admissibility forces
    the withdraw precondition `getBalance ≥ amt` (conjunct 5). -/
theorem withdraw_step_supply
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {r₀ : ResourceId} {sender : ActorId} {amt : Amount} {rcp : EthAddress}
    {maxFee : Amount}
    (haction : st.action = Action.withdraw r₀ sender amt rcp maxFee)
    (h : BridgeAdmissibleWith verify P dep es st)
    (r : ResourceId) :
    TotalSupply (apply_bridge_admissible_with verify P dep es st idx h).base r
        + (if r₀ = r then amt else 0)
      = TotalSupply es.base r := by
  rw [withdraw_step_base haction h]
  by_cases hr : r₀ = r
  · subst hr
    rw [ite_eq_left rfl]
    have hpre : (Laws.withdraw r₀ sender amt rcp).pre es.base := by
      have hp := h.1.2.2.1
      rw [haction] at hp
      exact hp
    exact Laws.totalSupply_after_withdraw r₀ sender amt rcp es.base hpre
  · rw [ite_eq_right hr, Nat.add_zero]
    exact Laws.withdraw_conserves_other_resource r₀ r sender amt rcp es.base hr

/-- §8.1 master-lemma fold over three successive same-resource credits:
    total supply at `r` rises by the sum of the three increments.  The
    values are abstract `Nat`s so the lemma is usable for any
    three-write credit chain (the `depositWithFee` three-leg split
    instantiates `v₂ := poolAmount − seedAmount`). -/
private theorem totalSupply_three_credits
    (s : State) (r : ResourceId) (a₁ a₂ a₃ : ActorId) (v₁ v₂ v₃ : Nat) :
    TotalSupply (setBalance (setBalance (setBalance s r a₁
        (getBalance s r a₁ + v₁)) r a₂
        (getBalance (setBalance s r a₁ (getBalance s r a₁ + v₁)) r a₂ + v₂)) r a₃
        (getBalance (setBalance (setBalance s r a₁ (getBalance s r a₁ + v₁)) r a₂
          (getBalance (setBalance s r a₁ (getBalance s r a₁ + v₁)) r a₂ + v₂)) r a₃
          + v₃)) r
      = TotalSupply s r + (v₁ + v₂ + v₃) := by
  have h1 := totalSupply_setBalance s r a₁ (getBalance s r a₁ + v₁)
  have h2 := totalSupply_setBalance
      (setBalance s r a₁ (getBalance s r a₁ + v₁)) r a₂
      (getBalance (setBalance s r a₁ (getBalance s r a₁ + v₁)) r a₂ + v₂)
  have h3 := totalSupply_setBalance
      (setBalance (setBalance s r a₁ (getBalance s r a₁ + v₁)) r a₂
        (getBalance (setBalance s r a₁ (getBalance s r a₁ + v₁)) r a₂ + v₂)) r a₃
      (getBalance (setBalance (setBalance s r a₁ (getBalance s r a₁ + v₁)) r a₂
        (getBalance (setBalance s r a₁ (getBalance s r a₁ + v₁)) r a₂ + v₂)) r a₃
        + v₃)
  omega

/-- At-resource L2 supply delta of the `depositWithFee` law: total
    supply at the deposit's resource rises by `userAmount + poolAmount`
    (the three mints to `recipient`, `poolActor`, and `reserveActor` —
    the Workstream SB three-leg split — sum to
    `ua + (pa − sa) + sa = ua + pa` under the law's
    `seedAmount ≤ poolAmount` conjunct).  Mirrors the
    `totalSupply_after_deposit` law lemma; derived by applying the §8.1
    master lemma `totalSupply_setBalance` once per mint. -/
private theorem totalSupply_after_depositWithFee
    (r : ResourceId) (recipient poolActor : ActorId)
    (userAmount poolAmount seedAmount : Amount) (reserveActor : ActorId)
    (s : State)
    (hpre : (Laws.depositWithFee r recipient poolActor userAmount poolAmount seedAmount
      reserveActor).pre s) :
    TotalSupply (step_impl s (Laws.depositWithFee r recipient poolActor userAmount poolAmount seedAmount
      reserveActor)) r
      = TotalSupply s r + (userAmount + poolAmount) := by
  have hseed : seedAmount ≤ poolAmount := hpre.2.2.1
  rw [step_impl, ite_eq_left hpre]
  calc TotalSupply ((Laws.depositWithFee r recipient poolActor userAmount poolAmount seedAmount
      reserveActor).apply_impl s) r
      = TotalSupply s r
          + (userAmount + (poolAmount - seedAmount) + seedAmount) :=
        totalSupply_three_credits s r recipient poolActor reserveActor
          userAmount (poolAmount - seedAmount) seedAmount
    _ = TotalSupply s r + (userAmount + poolAmount) := by
        rw [Nat.add_assoc, Nat.sub_add_cancel hseed]

/-- The base-state advance of a `depositWithFee` bridge step reduces to
    the kernel `step_impl` of the `depositWithFee` law. -/
theorem depositWithFee_step_base
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {recip : ActorId} {ua pa : Amount} {dpid : DepositId} {sa : Amount}
    (haction : st.action = Action.depositWithFee recip ua pa dpid sa)
    (h : BridgeAdmissibleWith verify P dep es st) :
    (apply_bridge_admissible_with verify P dep es st idx h).base
      = step_impl es.base (Laws.depositWithFee 0 recip gasPoolActor ua pa sa
          ammReserveActor) := by
  rw [apply_bridge_admissible_with_base, haction]
  rfl

/-- The per-resource L2 supply delta of a `depositWithFee` bridge step:
    supply at `r` rises by `ua + pa` if the deposit is for `r`, else is
    unchanged. -/
theorem depositWithFee_step_supply
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {recip : ActorId} {ua pa : Amount} {dpid : DepositId} {sa : Amount}
    (haction : st.action = Action.depositWithFee recip ua pa dpid sa)
    (h : BridgeAdmissibleWith verify P dep es st)
    (r : ResourceId) :
    TotalSupply (apply_bridge_admissible_with verify P dep es st idx h).base r
      = TotalSupply es.base r + (if 0 = r then ua + pa else 0) := by
  rw [depositWithFee_step_base haction h]
  have hpre : (Laws.depositWithFee 0 recip gasPoolActor ua pa sa
      ammReserveActor).pre es.base := by
    have hp := h.1.2.2.1
    rw [haction] at hp
    exact hp
  by_cases hr : (0 : ResourceId) = r
  · subst hr
    rw [ite_eq_left rfl]
    exact totalSupply_after_depositWithFee 0 recip gasPoolActor ua pa sa
      ammReserveActor es.base hpre
  · rw [ite_eq_right hr, Nat.add_zero]
    unfold TotalSupply
    rw [Laws.depositWithFee_other_resource_untouched 0 r recip gasPoolActor ua pa
          sa ammReserveActor es.base hr]

/-! ## Withdrawal-ledger deltas

The `withdraw` step appends a `PendingWithdrawal` at the fresh key
`bs.nextWdId` (the monotonic counter), so its effect on the
`totalWithdrawn` fold is a `pending.insert` at an absent key.  The
freshness of `nextWdId` is the reachability invariant
`WithdrawalsMonotonic` below (it is *not* an admissibility fact). -/

/-- Withdrawal ids are assigned monotonically: every id present in
    `pending` is strictly below `nextWdId`, the next id to assign.  This
    is the well-formedness invariant that makes each `appendWithdrawal`
    a fresh insert; it holds at genesis (empty `pending`) and is
    preserved by every bridge transition (`withdrawalsMonotonic_step`). -/
def WithdrawalsMonotonic (es : ExtendedState) : Prop :=
  ∀ k : WithdrawalId, k ∈ es.bridge.pending → k < es.bridge.nextWdId

/-- Under `WithdrawalsMonotonic`, the next withdrawal id is absent from
    `pending` (a present id would be strictly below itself). -/
theorem nextWdId_not_mem_of_monotonic {es : ExtendedState}
    (hmono : WithdrawalsMonotonic es) :
    ¬ es.bridge.nextWdId ∈ es.bridge.pending :=
  fun hmem => Nat.lt_irrefl _ (hmono _ hmem)

/-- Withdrawal-ledger delta of a `withdraw` bridge step: `totalWithdrawn`
    at `r` rises by `amt` if the withdrawal is for `r`, else is
    unchanged.  Uses the `WithdrawalsMonotonic` invariant to discharge
    the fresh-insert side condition. -/
theorem withdraw_step_withdrawn
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {r₀ : ResourceId} {sender : ActorId} {amt : Amount} {rcp : EthAddress}
    {maxFee : Amount}
    (haction : st.action = Action.withdraw r₀ sender amt rcp maxFee)
    (h : BridgeAdmissibleWith verify P dep es st)
    (hmono : WithdrawalsMonotonic es)
    (r : ResourceId) :
    totalWithdrawn (apply_bridge_admissible_with verify P dep es st idx h) r
      = totalWithdrawn es r + (if r₀ = r then amt else 0) := by
  have hbridge : (apply_bridge_admissible_with verify P dep es st idx h).bridge
      = es.bridge.appendWithdrawal
          { resource := r₀, recipient := rcp, amount := amt, maxFee := maxFee, position := idx,
            wdId := es.bridge.nextWdId } := by
    show applyActionToBridgeState es.bridge st.action idx = _
    rw [haction]
    rfl
  unfold totalWithdrawn
  rw [hbridge]
  exact ledgerSum_insert_absent (fun wd => PendingWithdrawal.amountAt wd r)
    es.bridge.pending es.bridge.nextWdId
    { resource := r₀, recipient := rcp, amount := amt, maxFee := maxFee, position := idx,
            wdId := es.bridge.nextWdId }
    (nextWdId_not_mem_of_monotonic hmono)

/-- Withdrawal-ledger delta of a `deposit` bridge step: `totalWithdrawn`
    is unchanged (`markConsumed` leaves `pending` untouched). -/
theorem deposit_step_withdrawn
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {r₀ : ResourceId} {recip : ActorId} {amt : Amount} {dpid : DepositId}
    (haction : st.action = Action.deposit r₀ recip amt dpid)
    (h : BridgeAdmissibleWith verify P dep es st)
    (r : ResourceId) :
    totalWithdrawn (apply_bridge_admissible_with verify P dep es st idx h) r
      = totalWithdrawn es r := by
  have hpending : (apply_bridge_admissible_with verify P dep es st idx h).bridge.pending
      = es.bridge.pending := by
    show (applyActionToBridgeState es.bridge st.action idx).pending = es.bridge.pending
    rw [haction]
    rfl
  unfold totalWithdrawn
  rw [hpending]

/-- Withdrawal-ledger delta of a `depositWithFee` bridge step:
    `totalWithdrawn` is unchanged (`markConsumed` leaves `pending`
    untouched). -/
theorem depositWithFee_step_withdrawn
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {recip : ActorId} {ua pa : Amount} {dpid : DepositId} {sa : Amount}
    (haction : st.action = Action.depositWithFee recip ua pa dpid sa)
    (h : BridgeAdmissibleWith verify P dep es st)
    (r : ResourceId) :
    totalWithdrawn (apply_bridge_admissible_with verify P dep es st idx h) r
      = totalWithdrawn es r := by
  have hpending : (apply_bridge_admissible_with verify P dep es st idx h).bridge.pending
      = es.bridge.pending := by
    show (applyActionToBridgeState es.bridge st.action idx).pending = es.bridge.pending
    rw [haction]
    rfl
  unfold totalWithdrawn
  rw [hpending]

/-! ## Deposit-ledger deltas

A deposit records its amount under an id `BridgeAdmissibleWith` has just
checked is unused, so its effect is one new ledger entry. -/

/-- Deposit-ledger delta of a `deposit` bridge step: `totalDeposited` at
    `r` rises by `amt` if the deposit is for `r`, else is unchanged. -/
theorem deposit_step_deposited
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {r₀ : ResourceId} {recip : ActorId} {amt : Amount} {dpid : DepositId}
    (haction : st.action = Action.deposit r₀ recip amt dpid)
    (h : BridgeAdmissibleWith verify P dep es st)
    (r : ResourceId) :
    totalDeposited (apply_bridge_admissible_with verify P dep es st idx h) r
      = totalDeposited es r + (if r₀ = r then amt else 0) := by
  have hfresh : ¬ dpid ∈ es.bridge.consumed := by
    have hc := h.depositIdFresh (id := dpid) (by simp [LedgerAction.depositId?, haction])
    rw [TreeMap.mem_iff_contains, hc]; simp
  have hbridge : (apply_bridge_admissible_with verify P dep es st idx h).bridge
      = es.bridge.markConsumed dpid { resource := r₀, amount := amt } := by
    show applyActionToBridgeState es.bridge st.action idx = _
    rw [haction]
    rfl
  unfold totalDeposited
  rw [hbridge]
  exact ledgerSum_insert_absent (fun rec => DepositRecord.amountAt rec r)
    es.bridge.consumed dpid _ hfresh

/-- Deposit-ledger delta of a `depositWithFee` bridge step: ETH deposits
    rise by `userAmount + poolAmount`, every other resource is
    unchanged. -/
theorem depositWithFee_step_deposited
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {recip : ActorId} {ua pa : Amount} {dpid : DepositId} {sa : Amount}
    (haction : st.action = Action.depositWithFee recip ua pa dpid sa)
    (h : BridgeAdmissibleWith verify P dep es st)
    (r : ResourceId) :
    totalDeposited (apply_bridge_admissible_with verify P dep es st idx h) r
      = totalDeposited es r + (if 0 = r then ua + pa else 0) := by
  have hfresh : ¬ dpid ∈ es.bridge.consumed := by
    have hc := h.depositIdFresh (id := dpid) (by simp [LedgerAction.depositId?, haction])
    rw [TreeMap.mem_iff_contains, hc]; simp
  have hbridge : (apply_bridge_admissible_with verify P dep es st idx h).bridge
      = es.bridge.markConsumed dpid { resource := 0, amount := ua + pa } := by
    show applyActionToBridgeState es.bridge st.action idx = _
    rw [haction]
    rfl
  unfold totalDeposited
  rw [hbridge]
  exact ledgerSum_insert_absent (fun rec => DepositRecord.amountAt rec r)
    es.bridge.consumed dpid _ hfresh

/-- Deposit-ledger delta of a `withdraw` bridge step: `totalDeposited`
    is unchanged (`withdraw` mutates `pending`, leaving `consumed`). -/
theorem withdraw_step_deposited
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    {r₀ : ResourceId} {sender : ActorId} {amt : Amount} {rcp : EthAddress}
    {maxFee : Amount}
    (haction : st.action = Action.withdraw r₀ sender amt rcp maxFee)
    (h : BridgeAdmissibleWith verify P dep es st)
    (r : ResourceId) :
    totalDeposited (apply_bridge_admissible_with verify P dep es st idx h) r
      = totalDeposited es r := by
  have hconsumed : (apply_bridge_admissible_with verify P dep es st idx h).bridge.consumed
      = es.bridge.consumed := by
    show (applyActionToBridgeState es.bridge st.action idx).consumed = es.bridge.consumed
    rw [haction]
    rfl
  unfold totalDeposited
  rw [hconsumed]

/-- One bridge step preserves `WithdrawalsMonotonic`.  Deposits leave
    `pending` / `nextWdId` untouched; a withdrawal inserts at `nextWdId`
    and bumps the counter, so every prior id (`< nextWdId`) and the new
    id (`= nextWdId`) are both `< nextWdId + 1`. -/
theorem withdrawalsMonotonic_step
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat} {ba : BridgeAction}
    (haction : st.action = ba.toAction)
    (h : BridgeAdmissibleWith verify P dep es st)
    (hmono : WithdrawalsMonotonic es) :
    WithdrawalsMonotonic (apply_bridge_admissible_with verify P dep es st idx h) := by
  cases ba with
  | deposit r₀ recip amt dpid =>
      intro k hmem
      have hb : (apply_bridge_admissible_with verify P dep es st idx h).bridge
          = es.bridge.markConsumed dpid
              { resource := r₀, amount := amt } := by
        show applyActionToBridgeState es.bridge st.action idx = _
        rw [haction]; rfl
      rw [hb] at hmem ⊢
      exact hmono k hmem
  | depositWithFee recip ua pa dpid sa =>
      intro k hmem
      have hb : (apply_bridge_admissible_with verify P dep es st idx h).bridge
          = es.bridge.markConsumed dpid
              { resource := 0, amount := ua + pa } := by
        show applyActionToBridgeState es.bridge st.action idx = _
        rw [haction]; rfl
      rw [hb] at hmem ⊢
      exact hmono k hmem
  | withdraw r₀ sender amt rcp maxFee =>
      intro k hmem
      have hb : (apply_bridge_admissible_with verify P dep es st idx h).bridge
          = es.bridge.appendWithdrawal
              { resource := r₀, recipient := rcp, amount := amt,
                maxFee := maxFee, position := idx, wdId := es.bridge.nextWdId } := by
        show applyActionToBridgeState es.bridge st.action idx = _
        rw [haction]; rfl
      rw [hb] at hmem ⊢
      show k < es.bridge.nextWdId + 1
      rcases TreeMap.mem_insert.mp hmem with heq | hmem'
      · have hkeq : es.bridge.nextWdId = k := by
          rwa [Nat.compare_eq_eq] at heq
        subst hkeq
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hmono k hmem')

/-- One bridge step preserves the conservation equation at a resource.
    Each case combines the matching `*_step_withdrawn` (W),
    `*_step_supply` (S), and `*_step_deposited` (D) deltas with the
    equation before the step: deposits mint and withdrawals burn
    exactly in lockstep with the ledger. -/
@[api] theorem bridgeConserves_step_at
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {dep : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat} {ba : BridgeAction}
    (haction : st.action = ba.toAction)
    (h : BridgeAdmissibleWith verify P dep es st)
    (hmono : WithdrawalsMonotonic es) (r : ResourceId)
    (hIH : totalWithdrawn es r + TotalSupply es.base r = totalDeposited es r) :
    let es' := apply_bridge_admissible_with verify P dep es st idx h
    totalWithdrawn es' r + TotalSupply es'.base r = totalDeposited es' r := by
  cases ba with
  | deposit r₀ recip amt dpid =>
      have hW := deposit_step_withdrawn (idx := idx) haction h r
      have hS := deposit_step_supply (idx := idx) haction h r
      have hD := deposit_step_deposited (idx := idx) haction h r
      show _ + _ = _
      omega
  | depositWithFee recip ua pa dpid sa =>
      have hW := depositWithFee_step_withdrawn (idx := idx) haction h r
      have hS := depositWithFee_step_supply (idx := idx) haction h r
      have hD := depositWithFee_step_deposited (idx := idx) haction h r
      show _ + _ = _
      omega
  | withdraw r₀ sender amt rcp maxFee =>
      have hW := withdraw_step_withdrawn (idx := idx) haction h hmono r
      have hS := withdraw_step_supply (idx := idx) haction h r
      have hD := withdraw_step_deposited (idx := idx) haction h r
      show _ + _ = _
      omega

end Bridge
end LegalKernel
