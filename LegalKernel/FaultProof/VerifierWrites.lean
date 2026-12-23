-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.VerifierWrites — the write derivation an L1
verifier can perform, holding only proven cell values.

`StepWriteSets.lean` proves the per-variant write-set completeness its
fold lands on the published root.  That bundle's `newValue` column is
read off `productionApplyBudget es st idx` — it is the SEQUENCER's
computation, from the pre-state and the post-state.  A verifier holds
neither: it has a 32-byte pre-root and a bundle of openings some party
submitted.  Folding what it is handed is not adjudication, because the
`newValue` column would be the responder's to choose, and a responder
who can choose it can fold to any root.

So the verifier must DERIVE each written cell's new value from the
PROVEN pre-values.  This module is that derivation, and the theorems
that it agrees with the sequencer's.
`docs/dev_history/state_root_merkleisation_plan.md` §4 step 3 is the
specification; `docs/audits/19-findings-and-followups.md` records why
it is the largest remaining piece of the state-root swap.

**Scope.**

  * **The nonce.**  `Action.writeCells` declares `.nonce signer` on
    every variant and the advance is the same on every one, `pre + 1`,
    so the derivation is a single proof.
  * **The budget**, for every actor.  `deriveBudget` reads
    `Authority.nextBudgets` at one actor.  It takes three cells: the
    target's own, the signer's, because a signer who cannot pay leaves
    every budget as it was, and the action cost.

  * **The balances**, for every variant that writes one — transfer,
    mint, reward, burn, deposit, withdraw, depositWithFee,
    topUpActionBudget, reclaimAmmReserves, reserveSwap.  This is the per-variant part, and
    the only part the L1 handlers already compute; what they do NOT do
    is either of the two things every derivation here does:

      * **The precondition is evaluated, not asserted.**  `step_impl`
        is `if pre then apply_impl else id`, so a failing precondition
        advances no balance and the cells keep their pre-values.  The
        handlers revert instead, and a revert is not a verdict — the
        terminal step is callable only by whoever's turn it is, so any
        reverting input costs the responsible party the game by
        timeout, and the turn can land on the challenger.
      * **The reader is partial.**  A cell the bundle does not open is
        not a zero balance; `none` in, `none` out, so a responder
        cannot omit an opening and get a value of their choosing.

    The chained ones write `x`, then write `y` reading the
    ALREADY-WRITTEN state, whose `x = y` case is reachable (a
    self-transfer) and is where reading the second cell from the
    pre-state would miscount.

  * **The registry, local-policy and bridge cells** of the eight
    variants that write them.  These are the cheap ones, and for a
    reason worth naming: their post-values come from the ACTION's own
    fields, so a verifier reads them off the logged action and needs no
    proven cell — which also makes them the cells an L1 ignoring its
    declared writes is most obviously wrong about, since the value is
    right there in the calldata.

    Two exceptions.  `revokeLocalPolicy`'s value is the canonical
    ABSENT marker, not an encoded empty policy: `revoke` ERASES the
    entry and `getCellValue` keys off the map, so "declared a policy
    with no clauses" and "declared nothing" are different cell values.
    And `withdraw`'s counter is `pre + 1` from the proven
    `.bridgeNextWdId` cell — the same fail-closed shape as the nonce,
    for the same reason: a reset counter would let a later withdrawal
    overwrite an earlier one's pending cell.

**Every cell kind a step can write is covered.**  What remains is the
Solidity mirror of these functions and the corpus column that pins the
two stacks against each other.

**Which decoder.**  This module decodes with `Encodable.decode`, whose
round-trip is `Encoding.nat_roundtrip`; the step-VM corpus pins the L1's
decoder against it.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.FaultProof.Frontier
import LegalKernel.FaultProof.StepVMCoherence
import LegalKernel.FaultProof.StepWriteSets

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.Runtime

/-! ## The counter cells

The nonce, the withdrawal counter, the budgets and the action cost are
one CBE `Nat` each. -/

/-- The number a counter cell holds.

    `Option` because the input is untrusted: a verifier is handed
    whatever bytes the responder put in the bundle, and falling back to
    `0` would silently reset a counter.  The residual stream must be
    EMPTY: accepting trailing bytes would let two distinct bundles
    produce the same derived write. -/
def decodeNatCellValue (value : ByteArray) : Option Nat :=
  match Encodable.decode (T := Nat) value.data.toList with
  | .ok (n, []) => some n
  | _           => none

/-- A counter cell reads back, below the `2^64` its CBE head carries. -/
theorem decodeNatCellValue_natCellValue (n : Nat) (h : n < 256 ^ 8) :
    decodeNatCellValue (natCellValue n) = some n := by
  have h_rt := Encoding.nat_roundtrip n [] h
  rw [List.append_nil] at h_rt
  unfold decodeNatCellValue natCellValue
  rw [List.toList_toArray, h_rt]

/-- What a counter cell reads back fits the 8-byte head it was read from. -/
theorem decodeNatCellValue_lt {value : ByteArray} {n : Nat}
    (h : decodeNatCellValue value = some n) : n < 256 ^ 8 := by
  unfold decodeNatCellValue at h
  split at h
  · next h_dec =>
    cases h
    change cborHeadDecode _ cbeTagUint = _ at h_dec
    unfold cborHeadDecode at h_dec
    split at h_dec
    · cases h_dec
    · split at h_dec
      · cases h_dec
      · exact natFromBytesLE_lt 8 _ _ _ h_dec
  · cases h

/-- **A counter cell's post-value, from its proven pre-value alone**:
    `pre + 1`.  Every step writes the signer's nonce this way and a
    withdrawal writes the withdrawal counter; a reset nonce is a replay,
    and a reset withdrawal counter lets a later withdrawal overwrite an
    earlier one's pending cell. -/
def deriveCounterCellValue (preValue : ByteArray) : Option ByteArray :=
  (decodeNatCellValue preValue).map fun n => natCellValue (n + 1)

/-- **The nonce advances by exactly one, at the signer, on every
    signed action**, and nowhere on a queued one.

    The companion to `productionApplyBudget_expectsNonce_of_ne`, which
    says it moves nowhere else.  Together they are the whole footprint
    of the nonce ledger, and neither is per-variant: `kernelCoreApply`
    uses the signer's nonce before it dispatches on the action at
    all. -/
theorem productionApplyBudget_expectsNonce_signer
    (es : ExtendedState) (st : LedgerAction) (idx : Nat) :
    Authority.expectsNonce (productionApplyBudget es st idx) st.signer =
      match st.origin with
      | .signed .. => Authority.expectsNonce es st.signer + 1
      | .queued    => Authority.expectsNonce es st.signer := by
  have h_n : Authority.expectsNonce (productionApplyBudget es st idx) st.signer
      = Authority.expectsNonce (st.useNonce es) st.signer :=
    congrArg (fun n : NonceState => n.next[st.signer]?.getD 0) (kernelCoreApply_nonces es st)
  rw [h_n, LedgerAction.expectsNonce_useNonce, if_pos rfl]
  rfl

/-- The signer's nonce cell after `st`, from its proven pre-value. -/
def deriveNonceCellValue (st : LedgerAction) (preValue : ByteArray) : Option ByteArray :=
  match st.origin with
  | .signed .. => deriveCounterCellValue preValue
  | .queued    => some preValue

/-- **The verifier's nonce write is the sequencer's nonce write**, with
    no access to the post-state and no dependence on the action beyond
    the signer and its origin. -/
theorem deriveNonceCellValue_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (h : Authority.expectsNonce es st.signer < 256 ^ 8) :
    deriveNonceCellValue st (getCellValue es (.nonce st.signer))
      = some (getCellValue (productionApplyBudget es st idx) (.nonce st.signer)) := by
  show deriveNonceCellValue st (natCellValue _) = some (natCellValue _)
  rw [productionApplyBudget_expectsNonce_signer]
  unfold deriveNonceCellValue deriveCounterCellValue
  split
  · rw [decodeNatCellValue_natCellValue _ h]; rfl
  · rfl

/-! ## The budget cell

The second cell every action writes, and one equation for all of them:
the purchase is credited, then the signer is charged. -/

/-- **One actor's budget after a step**, from the action cost and the
    pre-budgets of the signer and the actor.  A signer who cannot pay
    leaves every budget as it was, so the target's own cell is not
    enough: a derivation that read it alone would credit a recipient on
    a step nobody paid for. -/
def deriveBudget (cost signerPre targetPre : Nat) (action : Action)
    (signer target : ActorId) : Nat :=
  if signer ≠ Bridge.bridgeActor ∧ signerPre + budgetCreditTo action signer < cost then
    targetPre
  else
    targetPre + budgetCreditTo action target - budgetChargeTo cost signer target

/-- **The verifier's budget is the sequencer's**, for every actor. -/
theorem deriveBudget_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat) (a : ActorId) :
    deriveBudget (st.cost es.actionCost) (es.budgets.balance st.signer) (es.budgets.balance a)
        st.action st.signer a
      = (productionApplyBudget es st idx).budgets.balance a := by
  show _ = ((nextBudgets (st.cost es.actionCost) st.action st.signer es.budgets).getD
    es.budgets).balance a
  unfold deriveBudget
  cases h : nextBudgets (st.cost es.actionCost) st.action st.signer es.budgets with
  | none => rw [if_pos ((nextBudgets_eq_none_iff _ _ _ _).mp h)]; rfl
  | some b' =>
    have h_ne : ¬ nextBudgets (st.cost es.actionCost) st.action st.signer es.budgets = none := by
      simp [h]
    rw [if_neg fun hc => h_ne ((nextBudgets_eq_none_iff _ _ _ _).mpr hc)]
    have := budget_changes_only_by_grant_or_charge h a
    show _ = b'.balance a
    omega

/-- **The verifier's budget write**, from three proven cells: the action
    cost, the signer's budget and the target's own. -/
def deriveBudgetCellValue (costValue signerValue targetValue : ByteArray)
    (st : LedgerAction) (target : ActorId) : Option ByteArray := do
  let cost ← decodeNatCellValue costValue
  let signerPre ← decodeNatCellValue signerValue
  let targetPre ← decodeNatCellValue targetValue
  return natCellValue (deriveBudget (st.cost cost) signerPre targetPre st.action st.signer target)

/-- **The verifier's budget write is the sequencer's, in bytes.** -/
theorem deriveBudgetCellValue_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat) (a : ActorId)
    (h_cost : es.actionCost < 256 ^ 8)
    (h_budget : ∀ x : ActorId, es.budgets.balance x < 256 ^ 8) :
    deriveBudgetCellValue (getCellValue es .actionCost)
        (getCellValue es (.budget st.signer)) (getCellValue es (.budget a)) st a
      = some (getCellValue (productionApplyBudget es st idx) (.budget a)) := by
  rw [getCellValue_actionCost, getCellValue_budget, getCellValue_budget, getCellValue_budget,
    ← deriveBudget_correct es st idx a]
  unfold deriveBudgetCellValue
  rw [decodeNatCellValue_natCellValue _ h_cost, decodeNatCellValue_natCellValue _ (h_budget _),
    decodeNatCellValue_natCellValue _ (h_budget _)]
  rfl

/-! ## Balance cells

The per-variant part, and the only part the L1 handlers already
compute — which is why it is also the part where the difference
between what they compute and what they OWE is easiest to miss.

Two things every balance derivation here does that the current
handlers do not.

**The precondition is evaluated, not asserted.**  `step_impl` is
`if pre then apply_impl else id`, so an action whose precondition fails
advances no balance and its cells keep their pre-values.  The handlers
REVERT instead (`InsufficientBalance`), and a revert is not a verdict:
the terminal step is callable only by whoever's turn it is, so any
reverting input costs the responsible party the game by timeout — and
the turn can land on the challenger.  Returning the pre-values is the
mirror of `step_impl` and removes the weapon.

**The reader is partial.**  A cell the bundle does not carry is not a
zero balance; it is a cell the verifier cannot see, and deriving from
it would let a responder omit an opening and get a value of their
choosing.  `none` in, `none` out.
-/

/-- What a balance derivation reads: the proven pre-value of a
    `(resource, actor)` cell, or `none` when the bundle does not open
    it. -/
abbrev BalanceReader := ResourceId → ActorId → Option Nat

/-- The reader backed by a state — what the agreement theorems
    instantiate, and what an honest sequencer's bundle presents. -/
def stateBalanceReader (es : ExtendedState) : BalanceReader :=
  fun r a => some (LegalKernel.getBalance es.base r a)

/-- **`transfer`'s balance writes, derived from proven pre-values.**

    The self-transfer branch mirrors §4.11's read-after-debit: the law
    debits the sender and then reads the receiver from the DEBITED
    state, so when the two coincide the net change is zero.  A
    derivation that debited and credited independently would move the
    root on a self-transfer, and a self-transfer is a cheap action any
    actor can submit.

    The `else` branch is the no-op: precondition false, both cells keep
    their pre-values. -/
def deriveTransferBalances (read : BalanceReader)
    (r : ResourceId) (sender receiver : ActorId) (amount : Amount) :
    Option (List ((ResourceId × ActorId) × Nat)) :=
  match read r sender, read r receiver with
  | some sBal, some rBal =>
    if amount > 0 ∧ amount ≤ sBal ∧
       (if sender = receiver then sBal - amount else rBal) + amount
         < Laws.maxAmount then
      if sender = receiver then
        some [((r, sender), sBal), ((r, receiver), sBal)]
      else
        some [((r, sender), sBal - amount), ((r, receiver), rBal + amount)]
    else
      some [((r, sender), sBal), ((r, receiver), rBal)]
  | _, _ => none

/-- **The verifier's transfer balances are the sequencer's**, for the two
    actions that run the transfer law: `transfer` and `topUpActionBudget`,
    which pays the gas pool.

    The worked shape for the other balance-writing variants: read
    the touched cells, evaluate the law's precondition from them, and
    branch — the advance on one side, the pre-values on the other.
    Nothing here consults the post-state. -/
theorem deriveTransferBalances_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (r : ResourceId) (sender receiver : ActorId) (amount : Amount)
    (h_act : st.action.toTransition st.signer = Laws.transfer r sender receiver amount) :
    deriveTransferBalances (stateBalanceReader es) r sender receiver amount
      = some [ ((r, sender), LegalKernel.getBalance
                  (productionApplyBudget es st idx).base r sender)
             , ((r, receiver), LegalKernel.getBalance
                  (productionApplyBudget es st idx).base r receiver) ] := by
  rw [productionApplyBudget_base, h_act]
  show (match some (LegalKernel.getBalance es.base r sender),
              some (LegalKernel.getBalance es.base r receiver) with
        | some sBal, some rBal =>
          if amount > 0 ∧ amount ≤ sBal ∧
             (if sender = receiver then sBal - amount else rBal) + amount
               < Laws.maxAmount then
            if sender = receiver then
              some [((r, sender), sBal), ((r, receiver), sBal)]
            else
              some [((r, sender), sBal - amount), ((r, receiver), rBal + amount)]
          else
            some [((r, sender), sBal), ((r, receiver), rBal)]
        | _, _ => none) = _
  simp only []
  -- The law's ceiling conjunct reads the receiver from the DEBITED
  -- state; the derivation branches on `sender = receiver` instead,
  -- because it holds pre-values rather than a state.  Same number.
  have h_read : LegalKernel.getBalance
        (setBalance es.base r sender
          (LegalKernel.getBalance es.base r sender - amount)) r receiver
      = (if sender = receiver then LegalKernel.getBalance es.base r sender - amount
         else LegalKernel.getBalance es.base r receiver) := by
    by_cases h : sender = receiver
    · subst h; rw [getBalance_setBalance_same, if_pos rfl]
    · rw [getBalance_setBalance_other _ r r sender receiver _ (Or.inr h), if_neg h]
  -- `Laws.transfer.pre` is `getBalance ≥ amount ∧ amount > 0 ∧ …`; the
  -- derivation orders the first two the other way, so the two guards
  -- agree only after commuting them.
  have h_iff : (amount > 0 ∧ amount ≤ LegalKernel.getBalance es.base r sender ∧
        (if sender = receiver then LegalKernel.getBalance es.base r sender - amount
         else LegalKernel.getBalance es.base r receiver) + amount < Laws.maxAmount)
      ↔ (Laws.transfer r sender receiver amount).pre es.base := by
    show _ ↔ (LegalKernel.getBalance es.base r sender ≥ amount ∧ amount > 0 ∧
              Laws.AmountBounded (setBalance es.base r sender
                (LegalKernel.getBalance es.base r sender - amount)) r receiver amount)
    unfold Laws.AmountBounded
    rw [h_read]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  unfold step_impl
  by_cases h_pre : amount > 0 ∧ amount ≤ LegalKernel.getBalance es.base r sender ∧
      (if sender = receiver then LegalKernel.getBalance es.base r sender - amount
       else LegalKernel.getBalance es.base r receiver) + amount < Laws.maxAmount
  · rw [if_pos h_pre, if_pos (h_iff.mp h_pre)]
    show _ = some [((r, sender), LegalKernel.getBalance
                      ((Laws.transfer r sender receiver amount).apply_impl es.base) r sender),
                   ((r, receiver), LegalKernel.getBalance
                      ((Laws.transfer r sender receiver amount).apply_impl es.base) r receiver)]
    simp only [Laws.transfer]
    by_cases h_self : sender = receiver
    · subst h_self
      rw [if_pos rfl]
      -- Debit then credit at the SAME cell: the credit reads the
      -- debited value, so the net is the pre-balance.
      rw [getBalance_setBalance_same]
      rw [getBalance_setBalance_same]
      have h_ge : amount ≤ LegalKernel.getBalance es.base r sender := h_pre.2.1
      have : LegalKernel.getBalance es.base r sender - amount + amount
          = LegalKernel.getBalance es.base r sender := Nat.sub_add_cancel h_ge
      rw [this]
    · rw [if_neg h_self]
      -- Distinct cells: the credit misses the sender, and the
      -- receiver's pre-value is read from the debited state (same
      -- value, since the debit missed it).
      rw [getBalance_setBalance_same]
      rw [getBalance_setBalance_other _ r r receiver sender _ (Or.inr (fun h => h_self h.symm))]
      rw [getBalance_setBalance_same]
      rw [getBalance_setBalance_other _ r r sender receiver _ (Or.inr h_self)]
  · rw [if_neg h_pre, if_neg (fun h => h_pre (h_iff.mpr h))]

/-- **`mint` / `reward`'s balance write.**

    Both laws are `setBalance r to (pre + amount)` under `amount > 0`,
    so they share a derivation.  Kept as one function with the variant
    named at the call site rather than two identical copies — a second
    spelling is a second place for the credit arithmetic to drift, and
    the two laws differ in classification (`IsMonotonic` vs
    conservation tier), not in cell effect. -/
def deriveCreditBalance (read : BalanceReader)
    (r : ResourceId) (to : ActorId) (amount : Amount) :
    Option (List ((ResourceId × ActorId) × Nat)) :=
  match read r to with
  | some bal =>
    if amount > 0 ∧ bal + amount < Laws.maxAmount then some [((r, to), bal + amount)]
    else some [((r, to), bal)]
  | none => none

/-- **`burn`'s balance write** — a debit under a sufficiency check. -/
def deriveBurnBalance (read : BalanceReader)
    (r : ResourceId) (fromActor : ActorId) (amount : Amount) :
    Option (List ((ResourceId × ActorId) × Nat)) :=
  match read r fromActor with
  | some bal =>
    if amount > 0 ∧ amount ≤ bal then some [((r, fromActor), bal - amount)]
    else some [((r, fromActor), bal)]
  | none => none

/-- The verifier's `mint` balance is the sequencer's. -/
theorem deriveCreditBalance_correct_mint
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (r : ResourceId) (to : ActorId) (amount : Amount)
    (h_act : st.action = .mint r to amount) :
    deriveCreditBalance (stateBalanceReader es) r to amount
      = some [((r, to), LegalKernel.getBalance
                (productionApplyBudget es st idx).base r to)] := by
  rw [productionApplyBudget_base, h_act]
  show (if amount > 0 ∧ LegalKernel.getBalance es.base r to + amount < Laws.maxAmount then
          some [((r, to), LegalKernel.getBalance es.base r to + amount)]
        else some [((r, to), LegalKernel.getBalance es.base r to)]) = _
  unfold step_impl
  by_cases h : amount > 0 ∧ LegalKernel.getBalance es.base r to + amount < Laws.maxAmount
  · rw [if_pos h, if_pos (show (Action.toTransition (.mint r to amount) st.signer).pre es.base from h)]
    show _ = some [((r, to), LegalKernel.getBalance
                      ((Laws.mint r to amount).apply_impl es.base) r to)]
    simp only [Laws.mint]
    rw [getBalance_setBalance_same]
  · rw [if_neg h, if_neg (show ¬ (Action.toTransition (.mint r to amount) st.signer).pre es.base from h)]

/-- ...and the verifier's `reward` balance likewise.  Stated separately
    because the two are different `Action` constructors even though the
    transitions coincide; a shared statement would hide a future
    divergence rather than prevent one. -/
theorem deriveCreditBalance_correct_reward
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (r : ResourceId) (to : ActorId) (amount : Amount)
    (h_act : st.action = .reward r to amount) :
    deriveCreditBalance (stateBalanceReader es) r to amount
      = some [((r, to), LegalKernel.getBalance
                (productionApplyBudget es st idx).base r to)] := by
  rw [productionApplyBudget_base, h_act]
  show (if amount > 0 ∧ LegalKernel.getBalance es.base r to + amount < Laws.maxAmount then
          some [((r, to), LegalKernel.getBalance es.base r to + amount)]
        else some [((r, to), LegalKernel.getBalance es.base r to)]) = _
  unfold step_impl
  by_cases h : amount > 0 ∧ LegalKernel.getBalance es.base r to + amount < Laws.maxAmount
  · rw [if_pos h,
      if_pos (show (Action.toTransition (.reward r to amount) st.signer).pre es.base from h)]
    show _ = some [((r, to), LegalKernel.getBalance
                      ((Laws.reward r to amount).apply_impl es.base) r to)]
    simp only [Laws.reward]
    rw [getBalance_setBalance_same]
  · rw [if_neg h,
      if_neg (show ¬ (Action.toTransition (.reward r to amount) st.signer).pre es.base from h)]

/-- The verifier's `burn` balance is the sequencer's. -/
theorem deriveBurnBalance_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (r : ResourceId) (fromActor : ActorId) (amount : Amount)
    (h_act : st.action = .burn r fromActor amount) :
    deriveBurnBalance (stateBalanceReader es) r fromActor amount
      = some [((r, fromActor), LegalKernel.getBalance
                (productionApplyBudget es st idx).base r fromActor)] := by
  rw [productionApplyBudget_base, h_act]
  show (if amount > 0 ∧ amount ≤ LegalKernel.getBalance es.base r fromActor then
          some [((r, fromActor), LegalKernel.getBalance es.base r fromActor - amount)]
        else some [((r, fromActor), LegalKernel.getBalance es.base r fromActor)]) = _
  have h_iff : (amount > 0 ∧ amount ≤ LegalKernel.getBalance es.base r fromActor)
      ↔ (Action.toTransition (.burn r fromActor amount) st.signer).pre es.base :=
    ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  unfold step_impl
  by_cases h : amount > 0 ∧ amount ≤ LegalKernel.getBalance es.base r fromActor
  · rw [if_pos h, if_pos (h_iff.mp h)]
    show _ = some [((r, fromActor), LegalKernel.getBalance
                      ((Laws.burn r fromActor amount).apply_impl es.base) r fromActor)]
    simp only [Laws.burn]
    rw [getBalance_setBalance_same]
  · rw [if_neg h, if_neg (fun hc => h (h_iff.mpr hc))]

/-- **`deposit`'s balance write** — an UNCONDITIONAL credit.

    `Laws.deposit.pre` is `True`: a bridge deposit's admissibility is
    settled by the bridge gate (the consumed-deposit cell, the attested
    receipt), not by the kernel transition, so there is no branch here
    and a zero-amount deposit credits zero rather than being refused.
    Separate from `deriveCreditBalance` for exactly that reason —
    reusing the `amount > 0` guarded one would silently no-op a
    legitimate zero deposit. -/
def deriveDepositBalance (read : BalanceReader)
    (r : ResourceId) (recipient : ActorId) (amount : Amount) :
    Option (List ((ResourceId × ActorId) × Nat)) :=
  match read r recipient with
  | some bal =>
    if bal + amount < Laws.maxAmount then some [((r, recipient), bal + amount)]
    else some [((r, recipient), bal)]
  | none     => none

/-- **`withdraw`'s balance write** — a debit under a sufficiency
    check, the `burn` shape with the conjuncts in the other order. -/
def deriveWithdrawBalance (read : BalanceReader)
    (r : ResourceId) (sender : ActorId) (amount : Amount) :
    Option (List ((ResourceId × ActorId) × Nat)) :=
  match read r sender with
  | some bal =>
    if 0 < amount ∧ amount ≤ bal then some [((r, sender), bal - amount)]
    else some [((r, sender), bal)]
  | none => none

/-- The verifier's `deposit` balance is the sequencer's. -/
theorem deriveDepositBalance_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (r : ResourceId) (recipient : ActorId) (amount : Amount)
    (d : LegalKernel.Bridge.DepositId)
    (h_act : st.action = .deposit r recipient amount d) :
    deriveDepositBalance (stateBalanceReader es) r recipient amount
      = some [((r, recipient), LegalKernel.getBalance
                (productionApplyBudget es st idx).base r recipient)] := by
  rw [productionApplyBudget_base, h_act]
  show (if LegalKernel.getBalance es.base r recipient + amount < Laws.maxAmount then
          some [((r, recipient), LegalKernel.getBalance es.base r recipient + amount)]
        else some [((r, recipient), LegalKernel.getBalance es.base r recipient)]) = _
  unfold step_impl
  by_cases h : LegalKernel.getBalance es.base r recipient + amount < Laws.maxAmount
  · rw [if_pos h, if_pos (show (Action.toTransition (.deposit r recipient amount d)
      st.signer).pre es.base from h)]
    show _ = some [((r, recipient), LegalKernel.getBalance
                      ((Laws.deposit r recipient amount d).apply_impl es.base) r recipient)]
    simp only [Laws.deposit]
    rw [getBalance_setBalance_same]
  · rw [if_neg h, if_neg (show ¬ (Action.toTransition (.deposit r recipient amount d)
      st.signer).pre es.base from h)]

/-- The verifier's `withdraw` balance is the sequencer's. -/
theorem deriveWithdrawBalance_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (r : ResourceId) (sender : ActorId) (amount : Amount)
    (rcp : LegalKernel.Bridge.EthAddress)
    (h_act : st.action = .withdraw r sender amount rcp) :
    deriveWithdrawBalance (stateBalanceReader es) r sender amount
      = some [((r, sender), LegalKernel.getBalance
                (productionApplyBudget es st idx).base r sender)] := by
  rw [productionApplyBudget_base, h_act]
  show (if 0 < amount ∧ amount ≤ LegalKernel.getBalance es.base r sender then
          some [((r, sender), LegalKernel.getBalance es.base r sender - amount)]
        else some [((r, sender), LegalKernel.getBalance es.base r sender)]) = _
  have h_iff : (0 < amount ∧ amount ≤ LegalKernel.getBalance es.base r sender)
      ↔ (Action.toTransition (.withdraw r sender amount rcp) st.signer).pre es.base :=
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  unfold step_impl
  by_cases h : 0 < amount ∧ amount ≤ LegalKernel.getBalance es.base r sender
  · rw [if_pos h, if_pos (h_iff.mp h)]
    show _ = some [((r, sender), LegalKernel.getBalance
                      ((Laws.withdraw r sender amount rcp).apply_impl es.base) r sender)]
    simp only [Laws.withdraw]
    rw [getBalance_setBalance_same]
  · rw [if_neg h, if_neg (fun hc => h (h_iff.mpr hc))]

/-! ### The two-cell chain

Several balance-writing variants share one shape: write `x`, then
write `y` reading the ALREADY-WRITTEN state.  `transfer` is the same
shape and was proved directly above.

The `x = y` case is what makes the chain more than two independent
writes, and it is reachable in every one of them — a self-transfer, a
signer who IS the pool actor.  Reading the second cell from the
pre-state instead would over- or under-count by the first write.
-/

/-- Both cells of a chained same-resource pair, after the chain. -/
theorem getBalance_chain_pair (s : State) (r : ResourceId) (x y : ActorId)
    (fx fy : Nat → Nat) :
    LegalKernel.getBalance
        (setBalance (setBalance s r x (fx (LegalKernel.getBalance s r x))) r y
          (fy (LegalKernel.getBalance
            (setBalance s r x (fx (LegalKernel.getBalance s r x))) r y))) r y
      = fy (if x = y then fx (LegalKernel.getBalance s r x)
            else LegalKernel.getBalance s r y) := by
  rw [getBalance_setBalance_same]
  by_cases h : x = y
  · subst h
    rw [getBalance_setBalance_same, if_pos rfl]
  · rw [getBalance_setBalance_other _ r r x y _ (Or.inr h), if_neg h]

/-- ...and the first cell, which the second write moves only when the
    two coincide. -/
theorem getBalance_chain_pair_first (s : State) (r : ResourceId) (x y : ActorId)
    (fx fy : Nat → Nat) :
    LegalKernel.getBalance
        (setBalance (setBalance s r x (fx (LegalKernel.getBalance s r x))) r y
          (fy (LegalKernel.getBalance
            (setBalance s r x (fx (LegalKernel.getBalance s r x))) r y))) r x
      = (if x = y then fy (fx (LegalKernel.getBalance s r x))
         else fx (LegalKernel.getBalance s r x)) := by
  by_cases h : x = y
  · subst h
    rw [getBalance_setBalance_same, getBalance_setBalance_same, if_pos rfl]
  · rw [getBalance_setBalance_other _ r r y x _ (Or.inr (fun he => h he.symm)),
      getBalance_setBalance_same, if_neg h]

/-- **What the credit leg reads, in the form the derivation holds it.**

    Every chained law states its ceiling conjunct over the POST-DEBIT
    state, because that is the state its credit reads.  A verifier
    holds pre-values rather than a state, so it must branch on
    `x = y` instead.  This is the bridge between the two spellings,
    and it is shared by every chained variant. -/
theorem getBalance_chain_second_read (s : State) (r : ResourceId) (x y : ActorId)
    (fx : Nat → Nat) :
    LegalKernel.getBalance (setBalance s r x (fx (LegalKernel.getBalance s r x))) r y
      = (if x = y then fx (LegalKernel.getBalance s r x)
         else LegalKernel.getBalance s r y) := by
  by_cases h : x = y
  · subst h; rw [getBalance_setBalance_same, if_pos rfl]
  · rw [getBalance_setBalance_other _ r r x y _ (Or.inr h), if_neg h]

/-- **The chained pair's derivation.**  `fx` and `fy` are the law's own
    per-cell arithmetic; the branch on `x = y` is the chain's, not the
    law's, so every caller gets it right by construction. -/
def deriveChainPair (read : BalanceReader) (r : ResourceId) (x y : ActorId)
    (fx fy : Nat → Nat) : Option (List ((ResourceId × ActorId) × Nat)) :=
  match read r x, read r y with
  | some bx, some by' =>
    let nx := fx bx
    let ny := fy (if x = y then nx else by')
    some [((r, x), if x = y then ny else nx), ((r, y), ny)]
  | _, _ => none

/-- The chained pair's derivation is the chain. -/
theorem deriveChainPair_correct (es : ExtendedState) (r : ResourceId)
    (x y : ActorId) (fx fy : Nat → Nat) :
    deriveChainPair (stateBalanceReader es) r x y fx fy
      = some [ ((r, x), LegalKernel.getBalance
                  (setBalance (setBalance es.base r x
                    (fx (LegalKernel.getBalance es.base r x))) r y
                    (fy (LegalKernel.getBalance (setBalance es.base r x
                      (fx (LegalKernel.getBalance es.base r x))) r y))) r x)
             , ((r, y), LegalKernel.getBalance
                  (setBalance (setBalance es.base r x
                    (fx (LegalKernel.getBalance es.base r x))) r y
                    (fy (LegalKernel.getBalance (setBalance es.base r x
                      (fx (LegalKernel.getBalance es.base r x))) r y))) r y) ] := by
  rw [getBalance_chain_pair, getBalance_chain_pair_first]
  -- The derivation's own `if x = y then ny else nx` is the same
  -- branch, so both sides reduce to the identical pair.
  show some [((r, x), if x = y then
                fy (if x = y then fx (LegalKernel.getBalance es.base r x)
                    else LegalKernel.getBalance es.base r y)
              else fx (LegalKernel.getBalance es.base r x)),
             ((r, y), fy (if x = y then fx (LegalKernel.getBalance es.base r x)
                          else LegalKernel.getBalance es.base r y))] = _
  by_cases h : x = y
  · simp only [if_pos h]
  · simp only [if_neg h]

/-! ### The three-cell chain

`depositWithFee` (Workstream SB) writes THREE chained same-resource
cells — the recipient, the pool's net leg, and the AMM reserve seed —
so the two-cell machinery above does not reach it.  The value-form
read lemmas below are the chain's plumbing: what a read sees through
one, two, or three preceding writes at the same resource.  They are
stated over abstract written VALUES (not the laws' arithmetic) so any
future three-write chain reuses them unchanged. -/

/-- Reading through one same-resource write, value form. -/
theorem getBalance_one_write_read (s : State) (r : ResourceId) (x w : ActorId)
    (vx : Nat) :
    LegalKernel.getBalance (setBalance s r x vx) r w
      = (if x = w then vx else LegalKernel.getBalance s r w) := by
  by_cases h : x = w
  · subst h; rw [getBalance_setBalance_same, if_pos rfl]
  · rw [getBalance_setBalance_other _ r r x w _ (Or.inr h), if_neg h]

/-- Reading through two same-resource writes, value form: the LATER
    write wins on a coincidence. -/
theorem getBalance_two_writes_read (s : State) (r : ResourceId) (x y w : ActorId)
    (vx vy : Nat) :
    LegalKernel.getBalance (setBalance (setBalance s r x vx) r y vy) r w
      = (if y = w then vy else if x = w then vx
         else LegalKernel.getBalance s r w) := by
  by_cases h : y = w
  · subst h; rw [getBalance_setBalance_same, if_pos rfl]
  · rw [getBalance_setBalance_other _ r r y w _ (Or.inr h), if_neg h,
      getBalance_one_write_read]

/-- Reading through three same-resource writes, value form. -/
theorem getBalance_three_writes_read (s : State) (r : ResourceId)
    (x y z w : ActorId) (vx vy vz : Nat) :
    LegalKernel.getBalance
        (setBalance (setBalance (setBalance s r x vx) r y vy) r z vz) r w
      = (if z = w then vz else if y = w then vy else if x = w then vx
         else LegalKernel.getBalance s r w) := by
  by_cases h : z = w
  · subst h; rw [getBalance_setBalance_same, if_pos rfl]
  · rw [getBalance_setBalance_other _ r r z w _ (Or.inr h), if_neg h,
      getBalance_two_writes_read]

/-- **The chained triple's derivation.**  `fx`/`fy`/`fz` are the law's
    per-cell arithmetic; every aliasing branch is the chain's own, so
    a caller cannot get the coincidence cases wrong.  The published
    value for an EARLIER cell is the LAST write that lands on it. -/
def deriveChainTriple (read : BalanceReader) (r : ResourceId) (x y z : ActorId)
    (fx fy fz : Nat → Nat) : Option (List ((ResourceId × ActorId) × Nat)) :=
  match read r x, read r y, read r z with
  | some bx, some by', some bz =>
    let nx := fx bx
    let ny := fy (if x = y then nx else by')
    let nz := fz (if y = z then ny else if x = z then nx else bz)
    some [ ((r, x), if z = x then nz else if y = x then ny else nx)
         , ((r, y), if z = y then nz else ny)
         , ((r, z), nz) ]
  | _, _, _ => none

/-- The chained triple's derivation is the chain. -/
theorem deriveChainTriple_correct (es : ExtendedState) (r : ResourceId)
    (x y z : ActorId) (fx fy fz : Nat → Nat) :
    deriveChainTriple (stateBalanceReader es) r x y z fx fy fz
      = (let s1 := setBalance es.base r x
            (fx (LegalKernel.getBalance es.base r x))
         let s2 := setBalance s1 r y (fy (LegalKernel.getBalance s1 r y))
         let s3 := setBalance s2 r z (fz (LegalKernel.getBalance s2 r z))
         some [ ((r, x), LegalKernel.getBalance s3 r x)
              , ((r, y), LegalKernel.getBalance s3 r y)
              , ((r, z), LegalKernel.getBalance s3 r z) ]) := by
  show deriveChainTriple (stateBalanceReader es) r x y z fx fy fz = _
  unfold deriveChainTriple stateBalanceReader
  -- The one-write lemma alone normalises every read: simp rewrites
  -- innermost-first, so each outer chain collapses one write at a time.
  simp only [getBalance_one_write_read]
  -- Both sides are now if-trees over the three pre-values whose
  -- conditions differ only in orientation; align them branchwise.
  by_cases hzx : z = x
  · subst hzx
    by_cases hzy : z = y
    · subst hzy; simp
    · simp [hzy]
  · by_cases hyx : y = x
    · subst hyx
      by_cases hyz : y = z
      · exact absurd hyz.symm hzx
      · simp [hyz, hzx]
    · by_cases hzy : z = y
      · subst hzy
        simp [hyx]
      · by_cases hxy : x = y
        · exact absurd hxy.symm hyx
        · by_cases hyz : y = z
          · exact absurd hyz.symm hzy
          · by_cases hxz : x = z
            · exact absurd hxz.symm hzx
            · simp [hxy, hyz, hxz, hyx, hzy, hzx]

/-- **`depositWithFee`'s balance writes** (Workstream SB) — the
    three-leg split: credit the recipient's `userAmount`, then the
    pool's NET `poolAmount − seedAmount`, then the reserve's
    `seedAmount`, each leg reading the already-written state.  The
    evaluated precondition mirrors the law's four conjuncts over the
    read values — a failing conjunct plans all three cells at their
    pre-values (the no-op branch), never a truncated split. -/
def deriveDepositWithFeeBalances (read : BalanceReader)
    (r : ResourceId) (recipient poolActor : ActorId)
    (userAmount poolAmount : Amount) (seedAmount : Amount)
    (reserveActor : ActorId) :
    Option (List ((ResourceId × ActorId) × Nat)) :=
  match read r recipient, read r poolActor, read r reserveActor with
  | some recipBal, some poolBal, some resBal =>
    if recipBal + userAmount < Laws.maxAmount ∧
       (if recipient = poolActor then recipBal + userAmount else poolBal)
         + (poolAmount - seedAmount) < Laws.maxAmount ∧
       seedAmount ≤ poolAmount ∧
       (if poolActor = reserveActor then
          (if recipient = poolActor then recipBal + userAmount else poolBal)
            + (poolAmount - seedAmount)
        else if recipient = reserveActor then recipBal + userAmount
        else resBal) + seedAmount < Laws.maxAmount then
      deriveChainTriple read r recipient poolActor reserveActor
        (fun b => b + userAmount) (fun b => b + (poolAmount - seedAmount))
        (fun b => b + seedAmount)
    else
      some [ ((r, recipient), recipBal), ((r, poolActor), poolBal)
           , ((r, reserveActor), resBal) ]
  | _, _, _ => none

/-- The verifier's `depositWithFee` balances are the sequencer's —
    all three legs of the Workstream SB split, with the seed target
    pinned to `Bridge.ammReserveActor` exactly as the compiled law
    pins it. -/
theorem deriveDepositWithFeeBalances_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (recipient : ActorId) (userAmount poolAmount : Amount)
    (d : LegalKernel.Bridge.DepositId) (sa : Amount)
    (h_act : st.action = .depositWithFee recipient userAmount poolAmount d sa) :
    deriveDepositWithFeeBalances (stateBalanceReader es) 0 recipient Bridge.gasPoolActor
        userAmount poolAmount sa Bridge.ammReserveActor
      = some [ ((0, recipient), LegalKernel.getBalance
                  (productionApplyBudget es st idx).base 0 recipient)
             , ((0, Bridge.gasPoolActor), LegalKernel.getBalance
                  (productionApplyBudget es st idx).base 0 Bridge.gasPoolActor)
             , ((0, Bridge.ammReserveActor), LegalKernel.getBalance
                  (productionApplyBudget es st idx).base 0
                  Bridge.ammReserveActor) ] := by
  rw [productionApplyBudget_base, h_act]
  unfold deriveDepositWithFeeBalances stateBalanceReader step_impl
  simp only []
  have h_iff : (LegalKernel.getBalance es.base 0 recipient + userAmount
        < Laws.maxAmount ∧
      (if recipient = Bridge.gasPoolActor then
         LegalKernel.getBalance es.base 0 recipient + userAmount
       else LegalKernel.getBalance es.base 0 Bridge.gasPoolActor)
        + (poolAmount - sa) < Laws.maxAmount ∧
      sa ≤ poolAmount ∧
      (if Bridge.gasPoolActor = Bridge.ammReserveActor then
         (if recipient = Bridge.gasPoolActor then
            LegalKernel.getBalance es.base 0 recipient + userAmount
          else LegalKernel.getBalance es.base 0 Bridge.gasPoolActor)
           + (poolAmount - sa)
       else if recipient = Bridge.ammReserveActor then
         LegalKernel.getBalance es.base 0 recipient + userAmount
       else LegalKernel.getBalance es.base 0 Bridge.ammReserveActor)
        + sa < Laws.maxAmount)
      ↔ (Action.toTransition (.depositWithFee recipient userAmount poolAmount d sa) st.signer).pre es.base := by
    show _ ↔ (Laws.AmountBounded es.base 0 recipient userAmount ∧
              Laws.AmountBounded (setBalance es.base 0 recipient
                (LegalKernel.getBalance es.base 0 recipient + userAmount))
                0 Bridge.gasPoolActor (poolAmount - sa) ∧
              sa ≤ poolAmount ∧
              Laws.AmountBounded
                (setBalance
                  (setBalance es.base 0 recipient
                    (LegalKernel.getBalance es.base 0 recipient + userAmount))
                  0 Bridge.gasPoolActor
                  (LegalKernel.getBalance
                    (setBalance es.base 0 recipient
                      (LegalKernel.getBalance es.base 0 recipient + userAmount))
                    0 Bridge.gasPoolActor + (poolAmount - sa)))
                0 Bridge.ammReserveActor sa)
    unfold Laws.AmountBounded
    simp only [getBalance_one_write_read]
  by_cases h : LegalKernel.getBalance es.base 0 recipient + userAmount
        < Laws.maxAmount ∧
      (if recipient = Bridge.gasPoolActor then
         LegalKernel.getBalance es.base 0 recipient + userAmount
       else LegalKernel.getBalance es.base 0 Bridge.gasPoolActor)
        + (poolAmount - sa) < Laws.maxAmount ∧
      sa ≤ poolAmount ∧
      (if Bridge.gasPoolActor = Bridge.ammReserveActor then
         (if recipient = Bridge.gasPoolActor then
            LegalKernel.getBalance es.base 0 recipient + userAmount
          else LegalKernel.getBalance es.base 0 Bridge.gasPoolActor)
           + (poolAmount - sa)
       else if recipient = Bridge.ammReserveActor then
         LegalKernel.getBalance es.base 0 recipient + userAmount
       else LegalKernel.getBalance es.base 0 Bridge.ammReserveActor)
        + sa < Laws.maxAmount
  · rw [if_pos h, if_pos (h_iff.mp h)]
    exact deriveChainTriple_correct es 0 recipient Bridge.gasPoolActor
      Bridge.ammReserveActor _ _ _
  · rw [if_neg h, if_neg (fun hc => h (h_iff.mpr hc))]

/-- **`reclaimAmmReserves`' balance writes** — the post-disable sweep:
    debit the reserve actor its ENTIRE balance, credit the pool.

    The precondition is an EQUALITY (`balance = amount`), not a
    sufficiency: an exact sweep, so a partial reclaim is a no-op. -/
def deriveReclaimBalances (read : BalanceReader)
    (r : ResourceId) (reserveActor poolActor : ActorId) (amount : Amount) :
    Option (List ((ResourceId × ActorId) × Nat)) :=
  match read r reserveActor, read r poolActor with
  | some reserveBal, some poolBal =>
    if reserveBal = amount ∧ reserveActor ≠ poolActor ∧ amount > 0 ∧
       (if reserveActor = poolActor then reserveBal - amount else poolBal) + amount
         < Laws.maxAmount then
      deriveChainPair read r reserveActor poolActor
        (fun b => b - amount) (fun b => b + amount)
    else
      some [((r, reserveActor), reserveBal), ((r, poolActor), poolBal)]
  | _, _ => none

/-- The verifier's `reclaimAmmReserves` balances are the sequencer's. -/
theorem deriveReclaimBalances_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (r : ResourceId) (amount : Amount) (reserveActor poolActor : ActorId)
    (h_act : st.action = .reclaimAmmReserves r amount reserveActor poolActor) :
    deriveReclaimBalances (stateBalanceReader es) r reserveActor poolActor amount
      = some [ ((r, reserveActor), LegalKernel.getBalance
                  (productionApplyBudget es st idx).base r reserveActor)
             , ((r, poolActor), LegalKernel.getBalance
                  (productionApplyBudget es st idx).base r poolActor) ] := by
  rw [productionApplyBudget_base, h_act]
  unfold deriveReclaimBalances stateBalanceReader step_impl
  simp only []
  have h_read := getBalance_chain_second_read es.base r reserveActor poolActor
    (fun b => b - amount)
  have h_iff : (LegalKernel.getBalance es.base r reserveActor = amount ∧
      reserveActor ≠ poolActor ∧ amount > 0 ∧
      (if reserveActor = poolActor then
         LegalKernel.getBalance es.base r reserveActor - amount
       else LegalKernel.getBalance es.base r poolActor) + amount < Laws.maxAmount)
      ↔ (Action.toTransition (.reclaimAmmReserves r amount reserveActor poolActor)
          st.signer).pre es.base := by
    show _ ↔ (LegalKernel.getBalance es.base r reserveActor = amount ∧
              reserveActor ≠ poolActor ∧ amount > 0 ∧
              Laws.AmountBounded (setBalance es.base r reserveActor
                (LegalKernel.getBalance es.base r reserveActor - amount))
                r poolActor amount)
    unfold Laws.AmountBounded
    rw [h_read]
  by_cases h : LegalKernel.getBalance es.base r reserveActor = amount ∧
      reserveActor ≠ poolActor ∧ amount > 0 ∧
      (if reserveActor = poolActor then
         LegalKernel.getBalance es.base r reserveActor - amount
       else LegalKernel.getBalance es.base r poolActor) + amount < Laws.maxAmount
  · rw [if_pos h, if_pos (h_iff.mp h)]
    exact deriveChainPair_correct es r reserveActor poolActor _ _
  · rw [if_neg h, if_neg (fun hc => h (h_iff.mpr hc))]

/-- **`reserveSwap`'s balance writes** (Workstream SB) — the four-cell
    variant: the user and the reserve each move at BOTH resources.

    The quote is RE-DERIVED from the two opened reserve pre-values at
    the fixed `AmmMath.swapFeeBps` — exactly the computation
    `Laws.reserveQuote` performs over the pre-state, which is what
    makes the law fault-proof-adjudicable: a verifier holding only
    proven pre-values reproduces the price the sequencer charged.

    The evaluated precondition mirrors the law's nine conjuncts over
    the read values; the two `AmountBounded` conjuncts collapse to
    plain reads because `user ≠ reserveActor` and
    `fromResource ≠ toResource` sit EARLIER in the same conjunction,
    so the chained intermediate reads see no aliased write.  A failing
    precondition plans all four cells at their pre-values (the no-op
    branch), never a partial application. -/
def deriveReserveSwapBalances (read : BalanceReader)
    (fromResource toResource : ResourceId) (user : ActorId)
    (amountIn minAmountOut : Amount) (reserveActor : ActorId) :
    Option (List ((ResourceId × ActorId) × Nat)) :=
  match read fromResource user, read fromResource reserveActor,
        read toResource reserveActor, read toResource user with
  | some userFromBal, some resFromBal, some resToBal, some userToBal =>
    if amountIn > 0 ∧ fromResource ≠ toResource ∧ user ≠ reserveActor ∧
       userFromBal ≥ amountIn ∧
       -- The minimum-liquidity floor, re-derived from OPENED pre-values
       -- exactly as the law states it over the pre-state.
       Bridge.AmmMath.minimumLiquidity ≤ resFromBal ∧
       Bridge.AmmMath.minimumLiquidity ≤ resToBal ∧
       Bridge.AmmMath.minimumLiquidity
         ≤ resToBal - Bridge.AmmMath.getAmountOut amountIn resFromBal
             resToBal Bridge.AmmMath.swapFeeBps ∧
       max 1 minAmountOut ≤ Bridge.AmmMath.getAmountOut amountIn resFromBal
         resToBal Bridge.AmmMath.swapFeeBps ∧
       resFromBal + amountIn < Laws.maxAmount ∧
       userToBal + Bridge.AmmMath.getAmountOut amountIn resFromBal resToBal
         Bridge.AmmMath.swapFeeBps < Laws.maxAmount ∧
       amountIn * (Bridge.AmmMath.bpsDenominator - Bridge.AmmMath.swapFeeBps)
           * resToBal < Laws.maxAmount ∧
       resFromBal * Bridge.AmmMath.bpsDenominator
           + amountIn * (Bridge.AmmMath.bpsDenominator - Bridge.AmmMath.swapFeeBps)
           < Laws.maxAmount then
      some [ ((fromResource, user), userFromBal - amountIn)
           , ((fromResource, reserveActor), resFromBal + amountIn)
           , ((toResource, reserveActor), resToBal - Bridge.AmmMath.getAmountOut
                amountIn resFromBal resToBal Bridge.AmmMath.swapFeeBps)
           , ((toResource, user), userToBal + Bridge.AmmMath.getAmountOut
                amountIn resFromBal resToBal Bridge.AmmMath.swapFeeBps) ]
    else
      some [ ((fromResource, user), userFromBal)
           , ((fromResource, reserveActor), resFromBal)
           , ((toResource, reserveActor), resToBal)
           , ((toResource, user), userToBal) ]
  | _, _, _, _ => none

/-- The verifier's `reserveSwap` balances are the sequencer's. -/
theorem deriveReserveSwapBalances_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (fromResource toResource : ResourceId) (user : ActorId)
    (amountIn minAmountOut : Amount) (reserveActor : ActorId)
    (h_act : st.action = .reserveSwap fromResource toResource user amountIn
      minAmountOut reserveActor) :
    deriveReserveSwapBalances (stateBalanceReader es) fromResource toResource
        user amountIn minAmountOut reserveActor
      = some [ ((fromResource, user), LegalKernel.getBalance
                  (productionApplyBudget es st idx).base fromResource user)
             , ((fromResource, reserveActor), LegalKernel.getBalance
                  (productionApplyBudget es st idx).base fromResource reserveActor)
             , ((toResource, reserveActor), LegalKernel.getBalance
                  (productionApplyBudget es st idx).base toResource reserveActor)
             , ((toResource, user), LegalKernel.getBalance
                  (productionApplyBudget es st idx).base toResource user) ] := by
  rw [productionApplyBudget_base, h_act]
  unfold deriveReserveSwapBalances stateBalanceReader step_impl
  simp only []
  have h_iff : (amountIn > 0 ∧ fromResource ≠ toResource ∧ user ≠ reserveActor ∧
      LegalKernel.getBalance es.base fromResource user ≥ amountIn ∧
      Bridge.AmmMath.minimumLiquidity
          ≤ LegalKernel.getBalance es.base fromResource reserveActor ∧
      Bridge.AmmMath.minimumLiquidity
          ≤ LegalKernel.getBalance es.base toResource reserveActor ∧
      Bridge.AmmMath.minimumLiquidity
          ≤ LegalKernel.getBalance es.base toResource reserveActor
              - Bridge.AmmMath.getAmountOut amountIn
                  (LegalKernel.getBalance es.base fromResource reserveActor)
                  (LegalKernel.getBalance es.base toResource reserveActor)
                  Bridge.AmmMath.swapFeeBps ∧
      max 1 minAmountOut ≤ Bridge.AmmMath.getAmountOut amountIn
        (LegalKernel.getBalance es.base fromResource reserveActor)
        (LegalKernel.getBalance es.base toResource reserveActor)
        Bridge.AmmMath.swapFeeBps ∧
      LegalKernel.getBalance es.base fromResource reserveActor + amountIn
        < Laws.maxAmount ∧
      LegalKernel.getBalance es.base toResource user + Bridge.AmmMath.getAmountOut
        amountIn (LegalKernel.getBalance es.base fromResource reserveActor)
        (LegalKernel.getBalance es.base toResource reserveActor)
        Bridge.AmmMath.swapFeeBps < Laws.maxAmount ∧
      amountIn * (Bridge.AmmMath.bpsDenominator - Bridge.AmmMath.swapFeeBps)
          * LegalKernel.getBalance es.base toResource reserveActor
          < Laws.maxAmount ∧
      LegalKernel.getBalance es.base fromResource reserveActor
            * Bridge.AmmMath.bpsDenominator
          + amountIn * (Bridge.AmmMath.bpsDenominator - Bridge.AmmMath.swapFeeBps)
          < Laws.maxAmount)
      ↔ (Action.toTransition (.reserveSwap fromResource toResource user amountIn
          minAmountOut reserveActor) st.signer).pre es.base := by
    show _ ↔ (amountIn > 0 ∧ fromResource ≠ toResource ∧ user ≠ reserveActor ∧
      LegalKernel.getBalance es.base fromResource user ≥ amountIn ∧
      Bridge.AmmMath.minimumLiquidity
          ≤ LegalKernel.getBalance es.base fromResource reserveActor ∧
      Bridge.AmmMath.minimumLiquidity
          ≤ LegalKernel.getBalance es.base toResource reserveActor ∧
      Bridge.AmmMath.minimumLiquidity
          ≤ LegalKernel.getBalance es.base toResource reserveActor
              - Laws.reserveQuote es.base fromResource toResource
                  reserveActor amountIn ∧
      max 1 minAmountOut ≤ Laws.reserveQuote es.base fromResource toResource
        reserveActor amountIn ∧
      Laws.AmountBounded (setBalance es.base fromResource user
        (LegalKernel.getBalance es.base fromResource user - amountIn))
        fromResource reserveActor amountIn ∧
      Laws.AmountBounded
        (setBalance
          (setBalance
            (setBalance es.base fromResource user
              (LegalKernel.getBalance es.base fromResource user - amountIn))
            fromResource reserveActor
            (LegalKernel.getBalance
              (setBalance es.base fromResource user
                (LegalKernel.getBalance es.base fromResource user - amountIn))
              fromResource reserveActor + amountIn))
          toResource reserveActor
          (LegalKernel.getBalance
            (setBalance
              (setBalance es.base fromResource user
                (LegalKernel.getBalance es.base fromResource user - amountIn))
              fromResource reserveActor
              (LegalKernel.getBalance
                (setBalance es.base fromResource user
                  (LegalKernel.getBalance es.base fromResource user - amountIn))
                fromResource reserveActor + amountIn))
            toResource reserveActor
            - Laws.reserveQuote es.base fromResource toResource reserveActor amountIn))
        toResource user
        (Laws.reserveQuote es.base fromResource toResource reserveActor amountIn) ∧
      Laws.reserveQuoteDomainBounded es.base fromResource toResource
        reserveActor amountIn)
    unfold Laws.AmountBounded Laws.reserveQuote Laws.reserveQuoteDomainBounded
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, hfloor, h7, h8, h9, h10a, h10b⟩
      refine ⟨h1, h2, h3, h4, h5, h6, hfloor, h7, ?_, ?_, h10a, h10b⟩
      · rw [getBalance_setBalance_other es.base fromResource fromResource user
          reserveActor _ (Or.inr h3)]
        exact h8
      · rw [getBalance_setBalance_other _ toResource toResource reserveActor user _
              (Or.inr (Ne.symm h3)),
            getBalance_setBalance_other _ fromResource toResource reserveActor user _
              (Or.inl h2),
            getBalance_setBalance_other es.base fromResource toResource user user _
              (Or.inl h2)]
        exact h9
    · rintro ⟨h1, h2, h3, h4, h5, h6, hfloor, h7, h8, h9, h10a, h10b⟩
      refine ⟨h1, h2, h3, h4, h5, h6, hfloor, h7, ?_, ?_, h10a, h10b⟩
      · rw [getBalance_setBalance_other es.base fromResource fromResource user
          reserveActor _ (Or.inr h3)] at h8
        exact h8
      · rw [getBalance_setBalance_other _ toResource toResource reserveActor user _
              (Or.inr (Ne.symm h3)),
            getBalance_setBalance_other _ fromResource toResource reserveActor user _
              (Or.inl h2),
            getBalance_setBalance_other es.base fromResource toResource user user _
              (Or.inl h2)] at h9
        exact h9
  by_cases h : amountIn > 0 ∧ fromResource ≠ toResource ∧ user ≠ reserveActor ∧
      LegalKernel.getBalance es.base fromResource user ≥ amountIn ∧
      Bridge.AmmMath.minimumLiquidity
          ≤ LegalKernel.getBalance es.base fromResource reserveActor ∧
      Bridge.AmmMath.minimumLiquidity
          ≤ LegalKernel.getBalance es.base toResource reserveActor ∧
      Bridge.AmmMath.minimumLiquidity
          ≤ LegalKernel.getBalance es.base toResource reserveActor
              - Bridge.AmmMath.getAmountOut amountIn
                  (LegalKernel.getBalance es.base fromResource reserveActor)
                  (LegalKernel.getBalance es.base toResource reserveActor)
                  Bridge.AmmMath.swapFeeBps ∧
      max 1 minAmountOut ≤ Bridge.AmmMath.getAmountOut amountIn
        (LegalKernel.getBalance es.base fromResource reserveActor)
        (LegalKernel.getBalance es.base toResource reserveActor)
        Bridge.AmmMath.swapFeeBps ∧
      LegalKernel.getBalance es.base fromResource reserveActor + amountIn
        < Laws.maxAmount ∧
      LegalKernel.getBalance es.base toResource user + Bridge.AmmMath.getAmountOut
        amountIn (LegalKernel.getBalance es.base fromResource reserveActor)
        (LegalKernel.getBalance es.base toResource reserveActor)
        Bridge.AmmMath.swapFeeBps < Laws.maxAmount ∧
      amountIn * (Bridge.AmmMath.bpsDenominator - Bridge.AmmMath.swapFeeBps)
          * LegalKernel.getBalance es.base toResource reserveActor
          < Laws.maxAmount ∧
      LegalKernel.getBalance es.base fromResource reserveActor
            * Bridge.AmmMath.bpsDenominator
          + amountIn * (Bridge.AmmMath.bpsDenominator - Bridge.AmmMath.swapFeeBps)
          < Laws.maxAmount
  · rw [if_pos h, if_pos (h_iff.mp h)]
    show _ = some
      [ ((fromResource, user), LegalKernel.getBalance
          ((Laws.reserveSwap fromResource toResource user amountIn minAmountOut
            reserveActor).apply_impl es.base) fromResource user)
      , ((fromResource, reserveActor), LegalKernel.getBalance
          ((Laws.reserveSwap fromResource toResource user amountIn minAmountOut
            reserveActor).apply_impl es.base) fromResource reserveActor)
      , ((toResource, reserveActor), LegalKernel.getBalance
          ((Laws.reserveSwap fromResource toResource user amountIn minAmountOut
            reserveActor).apply_impl es.base) toResource reserveActor)
      , ((toResource, user), LegalKernel.getBalance
          ((Laws.reserveSwap fromResource toResource user amountIn minAmountOut
            reserveActor).apply_impl es.base) toResource user) ]
    obtain ⟨-, h2, h3, -⟩ := h
    have hv1 : LegalKernel.getBalance
        ((Laws.reserveSwap fromResource toResource user amountIn minAmountOut
          reserveActor).apply_impl es.base) fromResource user
        = LegalKernel.getBalance es.base fromResource user - amountIn := by
      simp only [Laws.reserveSwap]
      rw [getBalance_setBalance_other _ toResource fromResource user user _
            (Or.inl (Ne.symm h2)),
          getBalance_setBalance_other _ toResource fromResource reserveActor user _
            (Or.inl (Ne.symm h2)),
          getBalance_setBalance_other _ fromResource fromResource reserveActor user _
            (Or.inr (Ne.symm h3)),
          getBalance_setBalance_same]
    have hv2 : LegalKernel.getBalance
        ((Laws.reserveSwap fromResource toResource user amountIn minAmountOut
          reserveActor).apply_impl es.base) fromResource reserveActor
        = LegalKernel.getBalance es.base fromResource reserveActor + amountIn := by
      simp only [Laws.reserveSwap]
      rw [getBalance_setBalance_other _ toResource fromResource user reserveActor _
            (Or.inl (Ne.symm h2)),
          getBalance_setBalance_other _ toResource fromResource reserveActor
            reserveActor _ (Or.inl (Ne.symm h2)),
          getBalance_setBalance_same,
          getBalance_setBalance_other es.base fromResource fromResource user
            reserveActor _ (Or.inr h3)]
    have hv3 : LegalKernel.getBalance
        ((Laws.reserveSwap fromResource toResource user amountIn minAmountOut
          reserveActor).apply_impl es.base) toResource reserveActor
        = LegalKernel.getBalance es.base toResource reserveActor
            - Laws.reserveQuote es.base fromResource toResource reserveActor
                amountIn := by
      simp only [Laws.reserveSwap]
      rw [getBalance_setBalance_other _ toResource toResource user reserveActor _
            (Or.inr h3),
          getBalance_setBalance_same,
          getBalance_setBalance_other _ fromResource toResource reserveActor
            reserveActor _ (Or.inl h2),
          getBalance_setBalance_other es.base fromResource toResource user
            reserveActor _ (Or.inl h2)]
    have hv4 : LegalKernel.getBalance
        ((Laws.reserveSwap fromResource toResource user amountIn minAmountOut
          reserveActor).apply_impl es.base) toResource user
        = LegalKernel.getBalance es.base toResource user
            + Laws.reserveQuote es.base fromResource toResource reserveActor
                amountIn := by
      simp only [Laws.reserveSwap]
      rw [getBalance_setBalance_same,
          getBalance_setBalance_other _ toResource toResource reserveActor user _
            (Or.inr (Ne.symm h3)),
          getBalance_setBalance_other _ fromResource toResource reserveActor user _
            (Or.inl h2),
          getBalance_setBalance_other es.base fromResource toResource user user _
            (Or.inl h2)]
    rw [hv1, hv2, hv3, hv4]
    rfl
  · rw [if_neg h, if_neg (fun hc => h (h_iff.mpr hc))]

/-! ## Registry and local-policy cells

Four variants, and they are the easiest of the set for a reason worth
naming: their post-values are functions of the ACTION's own fields
alone.  A verifier reads them off the logged action and needs no proven
cell at all — no `BalanceReader`, no precondition branch (all four
compile to kernel-inert transitions, so `step_impl` cannot no-op them
away).

That also makes them the cells where an L1 that simply ignored its
declared writes would be most obviously wrong: the value is right
there in the calldata.
-/

/-- **`replaceKey` / `registerIdentity`'s registry write.**

    Both are `registry.insert actor key`, so both derive the same way.
    The value goes through the CBE byte-string encoder rather than
    being emitted raw: `PublicKey` is a bare `ByteArray` and
    `registerIdentity` accepts any value, so a registration with the
    EMPTY key would otherwise read exactly like an absent one — and
    registration is an admissibility gate, so those are different
    states. -/
def deriveRegistryCellValue (key : Authority.PublicKey) : ByteArray :=
  ByteArray.mk (Encodable.encode (T := ByteArray) key).toArray

/-- **`declareLocalPolicy`'s local-policy write.** -/
def deriveDeclaredPolicyCellValue (policy : Authority.LocalPolicy) : ByteArray :=
  ByteArray.mk (Encodable.encode (T := Authority.LocalPolicy) policy).toArray

/-- **`revokeLocalPolicy`'s local-policy write** — the canonical ABSENT
    value, because `revoke` erases the entry rather than storing an
    empty policy.

    The distinction is load-bearing: `getCellValue` keys off the MAP,
    not `lookup`, so "declared a policy with no clauses" and "declared
    nothing" are different cell values.  A derivation that emitted an
    encoded empty policy here would move the root to a state the
    advance never reaches. -/
def deriveRevokedPolicyCellValue : ByteArray := ByteArray.empty

/-- The verifier's `replaceKey` registry write is the sequencer's. -/
theorem deriveRegistryCellValue_correct_replaceKey
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (actor : ActorId) (newKey : Authority.PublicKey)
    (h_act : st.action = .replaceKey actor newKey) :
    deriveRegistryCellValue newKey
      = getCellValue (productionApplyBudget es st idx) (.registry actor) := by
  have h_reg : (productionApplyBudget es st idx).registry
      = (kernelCoreApply es st).registry := rfl
  show _ = (match (productionApplyBudget es st idx).registry[actor]? with
            | some pk => ByteArray.mk (Encodable.encode (T := ByteArray) pk).toArray
            | none    => ByteArray.empty)
  rw [h_reg]
  unfold kernelCoreApply
  rw [h_act]
  show _ = (match ((Authority.advanceNonce _ st.signer).registry.insert
              actor newKey)[actor]? with
            | some pk => ByteArray.mk (Encodable.encode (T := ByteArray) pk).toArray
            | none    => ByteArray.empty)
  rw [LegalKernel.RBMap.find?_insert_self _ actor newKey]
  rfl

/-- ...and the `registerIdentity` one likewise. -/
theorem deriveRegistryCellValue_correct_registerIdentity
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (actor : ActorId) (pk : Authority.PublicKey)
    (h_act : st.action = .registerIdentity actor pk) :
    deriveRegistryCellValue pk
      = getCellValue (productionApplyBudget es st idx) (.registry actor) := by
  have h_reg : (productionApplyBudget es st idx).registry
      = (kernelCoreApply es st).registry := rfl
  show _ = (match (productionApplyBudget es st idx).registry[actor]? with
            | some k => ByteArray.mk (Encodable.encode (T := ByteArray) k).toArray
            | none    => ByteArray.empty)
  rw [h_reg]
  unfold kernelCoreApply
  rw [h_act]
  show _ = (match ((Authority.advanceNonce _ st.signer).registry.insert
              actor pk)[actor]? with
            | some k => ByteArray.mk (Encodable.encode (T := ByteArray) k).toArray
            | none   => ByteArray.empty)
  rw [LegalKernel.RBMap.find?_insert_self _ actor pk]
  rfl

/-- The verifier's `declareLocalPolicy` write is the sequencer's. -/
theorem deriveDeclaredPolicyCellValue_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (policy : Authority.LocalPolicy)
    (h_act : st.action = .declareLocalPolicy policy) :
    deriveDeclaredPolicyCellValue policy
      = getCellValue (productionApplyBudget es st idx) (.localPolicy st.signer) := by
  have h_lp : (productionApplyBudget es st idx).localPolicies
      = (kernelCoreApply es st).localPolicies := rfl
  show _ = (match (productionApplyBudget es st idx).localPolicies[st.signer]? with
            | some p => ByteArray.mk
                          (Encodable.encode (T := Authority.LocalPolicy) p).toArray
            | none   => ByteArray.empty)
  rw [h_lp]
  unfold kernelCoreApply
  rw [h_act]
  show _ = (match ((Authority.advanceNonce _ st.signer).localPolicies.declare
              st.signer policy)[st.signer]? with
            | some p => ByteArray.mk
                          (Encodable.encode (T := Authority.LocalPolicy) p).toArray
            | none   => ByteArray.empty)
  unfold Authority.LocalPolicies.declare
  rw [LegalKernel.RBMap.find?_insert_self _ st.signer policy]
  rfl

/-- **`declareLocalPolicy`'s cell value IS its action fields.**

    Both are `Encodable.encode (T := LocalPolicy) policy`, so an L1
    holding the calldata already holds the cell value and does not need
    a `LocalPolicy` encoder of its own — which would otherwise be the
    single largest encoder the step VM had to carry, since a policy is
    an array of clauses rather than a fixed-width record.

    Worth stating rather than noticing: the two are equal by
    construction TODAY, and a future change to either the L1 field
    layout or the cell encoding would silently break the flip's
    smallest assumption.  Stated as a theorem, that change fails to
    compile instead. -/
theorem deriveDeclaredPolicyCellValue_eq_actionFields
    (policy : Authority.LocalPolicy) :
    deriveDeclaredPolicyCellValue policy
      = FaultProof.StepVMCoherence.actionFieldsForL1 (.declareLocalPolicy policy) := rfl

/-- ...and `replaceKey` / `registerIdentity`'s key is the action
    fields' TAIL, after the 8-byte actor id.

    So the registry write needs only `CBEEncode.bytesValue` over a
    calldata slice — no key encoder either. -/
theorem registry_key_is_action_fields_tail
    (actor : ActorId) (newKey : Authority.PublicKey) :
    FaultProof.StepVMCoherence.actionFieldsForL1 (.replaceKey actor newKey)
      = FaultProof.StepVMCoherence.uint64BE actor.toNat ++ newKey := rfl

/-- The verifier's `revokeLocalPolicy` write is the sequencer's.

    The one of the four whose derived value is the ABSENT marker rather
    than an encoding, because `revoke` erases the map entry.  Proved
    through `TreeMap.getElem?_erase_self` rather than through
    `lookup_revoke_self`: `lookup` DEFAULTS an absent actor to
    `LocalPolicy.empty`, so it cannot distinguish the two states the
    cell must, and a proof routed through it would be proving the wrong
    thing. -/
theorem deriveRevokedPolicyCellValue_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (h_act : st.action = .revokeLocalPolicy) :
    deriveRevokedPolicyCellValue
      = getCellValue (productionApplyBudget es st idx) (.localPolicy st.signer) := by
  have h_lp : (productionApplyBudget es st idx).localPolicies
      = (kernelCoreApply es st).localPolicies := rfl
  show _ = (match (productionApplyBudget es st idx).localPolicies[st.signer]? with
            | some p => ByteArray.mk
                          (Encodable.encode (T := Authority.LocalPolicy) p).toArray
            | none   => ByteArray.empty)
  rw [h_lp]
  unfold kernelCoreApply
  rw [h_act]
  show _ = (match ((Authority.advanceNonce _ st.signer).localPolicies.revoke
              st.signer)[st.signer]? with
            | some p => ByteArray.mk
                          (Encodable.encode (T := Authority.LocalPolicy) p).toArray
            | none   => ByteArray.empty)
  unfold Authority.LocalPolicies.revoke
  rw [Std.TreeMap.getElem?_erase_self]
  rfl

/-! ## Bridge cells

Three variants write them: `deposit` and `depositWithFee` mark a
deposit consumed; `withdraw` appends a pending withdrawal and bumps the
counter.

`withdraw` is the one whose write set is not a function of
`(action, signer)`: the pending cell is keyed by the pre-state's
`nextWdId`, which is itself a cell.  A verifier reads that cell to
learn WHICH cell to write, which is exactly why `Action.stateWriteCells`
exists and why `bridgeNextWdId` is in the write set alongside the
pending entry rather than being an implementation detail.
-/

/-- **`deposit` / `depositWithFee`'s consumed-deposit write.**

    The record is built entirely from the action's own fields, so a
    verifier needs no proven cell. -/
def deriveConsumedCellValue (rec : LegalKernel.Bridge.DepositRecord) : ByteArray :=
  ByteArray.mk (Encoding.Bridge.DepositRecord.encode rec).toArray

/-- **`withdraw`'s pending-withdrawal write.** -/
def derivePendingCellValue (wd : LegalKernel.Bridge.PendingWithdrawal) : ByteArray :=
  ByteArray.mk (Encoding.Bridge.PendingWithdrawal.encode wd).toArray

/-- The verifier's consumed-cell write is the sequencer's, for both
    deposit actions. -/
theorem deriveConsumedCellValue_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (d : LegalKernel.Bridge.DepositId) (rec : LegalKernel.Bridge.DepositRecord)
    (h_act : Bridge.applyActionToBridgeState es.bridge st.action idx = es.bridge.markConsumed d rec) :
    deriveConsumedCellValue rec
      = getCellValue (productionApplyBudget es st idx) (.bridgeConsumed d) := by
  show _ = (if (productionApplyBudget es st idx).bridge.consumed.contains d then
              match (productionApplyBudget es st idx).bridge.consumed[d]? with
              | some rec => ByteArray.mk (Encoding.Bridge.DepositRecord.encode rec).toArray
              | none     => ByteArray.empty
            else ByteArray.empty)
  rw [productionApplyBudget_bridge, h_act]
  unfold LegalKernel.Bridge.BridgeState.markConsumed
  show _ = (if (es.bridge.consumed.insert d _).contains d then
              match (es.bridge.consumed.insert d _)[d]? with
              | some rec => ByteArray.mk (Encoding.Bridge.DepositRecord.encode rec).toArray
              | none     => ByteArray.empty
            else ByteArray.empty)
  rw [Std.TreeMap.contains_insert_self, if_pos rfl,
    LegalKernel.RBMap.find?_insert_self _ d _]
  rfl

/-- The verifier's `withdraw` pending-cell write is the sequencer's —
    at the cell the PRE-state's counter names. -/
theorem derivePendingCellValue_correct
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (r : ResourceId) (sender : ActorId) (amount : Amount)
    (rcp : LegalKernel.Bridge.EthAddress)
    (h_act : st.action = .withdraw r sender amount rcp) :
    derivePendingCellValue
        { resource := r, recipient := rcp, amount := amount, l2LogIndex := idx
        , wdId := es.bridge.nextWdId }
      = getCellValue (productionApplyBudget es st idx)
          (.bridgePending es.bridge.nextWdId) := by
  show _ = (match (productionApplyBudget es st idx).bridge.pending[es.bridge.nextWdId]? with
            | some pw => ByteArray.mk
                           (Encoding.Bridge.PendingWithdrawal.encode pw).toArray
            | none    => ByteArray.empty)
  rw [productionApplyBudget_bridge, h_act]
  show _ = (match (LegalKernel.Bridge.BridgeState.appendWithdrawal es.bridge
              { resource := r, recipient := rcp, amount := amount,
                l2LogIndex := idx,
                wdId := es.bridge.nextWdId }).pending[es.bridge.nextWdId]? with
            | some pw => ByteArray.mk
                           (Encoding.Bridge.PendingWithdrawal.encode pw).toArray
            | none    => ByteArray.empty)
  unfold LegalKernel.Bridge.BridgeState.appendWithdrawal
  show _ = (match (es.bridge.pending.insert es.bridge.nextWdId _)[es.bridge.nextWdId]? with
            | some pw => ByteArray.mk
                           (Encoding.Bridge.PendingWithdrawal.encode pw).toArray
            | none    => ByteArray.empty)
  rw [LegalKernel.RBMap.find?_insert_self _ es.bridge.nextWdId _]
  rfl

/-- The verifier's `withdraw` counter write is the sequencer's. -/
theorem deriveCounterCellValue_correct_nextWdId
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (r : ResourceId) (sender : ActorId) (amount : Amount)
    (rcp : LegalKernel.Bridge.EthAddress)
    (h_act : st.action = .withdraw r sender amount rcp)
    (h_bound : es.bridge.nextWdId < 256 ^ 8) :
    deriveCounterCellValue (getCellValue es .bridgeNextWdId)
      = some (getCellValue (productionApplyBudget es st idx) .bridgeNextWdId) := by
  show (decodeNatCellValue (natCellValue _)).map _ = some (natCellValue _)
  rw [decodeNatCellValue_natCellValue _ h_bound, productionApplyBudget_bridge, h_act]
  rfl

/-! ## Which steps a fault proof can adjudicate

Deriving each cell's VALUE is only half of what a verifier needs.  It
must also derive the write SET — which cells the step touches — because
a bundle that omits one folds successfully onto a root where that cell
never moved.

For every other variant the set is a function of `(action, signer)`
plus cells the bundle itself proves: `withdraw`'s pending cell is keyed
by the proven `.bridgeNextWdId`, and everything else is static.  A
verifier re-derives the list and rejects a bundle that does not match
it.

The two bulk variants are not.  Their write set is the actor set at a
resource, `smtCellKey` is a HASH of the cell's identity, so balance
cells at one resource share no key prefix and no subtree argument
enumerates them — a verifier holding only the pre-root cannot tell a
complete recipient list from one missing an entry.

**The decision recorded here is to exclude them.**  A deployment
leaning on the fault proof must not authorise `distributeOthers` /
`proportionalDilute`, which its `AuthorityPolicy` already expresses —
the two laws remain available to deployments using the
adjudicator-quorum backstop.  Chosen over the two alternatives (a
per-resource actor-set cell, which would widen nearly every variant's
write set; or moving the recipient list into the action's fields, which
would change frozen `Action` indices 6/7 and their encoders) because it
costs nothing and is reversible: either alternative can be adopted
later without undoing this.

`FaultProofAdjudicable` makes that a checkable predicate rather than a
sentence in a runbook.
-/

/-- Whether a fault proof can adjudicate a step over this action.

    `false` exactly on the two bulk variants, whose write set a
    verifier cannot re-derive from the pre-root. -/
def FaultProofAdjudicable : Action → Bool
  | .distributeOthers _ _ _   => false
  | .proportionalDilute _ _ _ => false
  | _                         => true

/-- The two bulk variants are the ONLY inadjudicable ones.

    Stated as an iff so the predicate cannot quietly widen: adding a
    variant to `FaultProofAdjudicable`'s `false` list without a reason
    would break this, and so would a new `Action` constructor whose
    write set is state-keyed in a way a verifier cannot re-derive. -/
theorem faultProofAdjudicable_eq_false_iff (a : Action) :
    FaultProofAdjudicable a = false ↔
      ((∃ r e amt, a = .distributeOthers r e amt) ∨
       (∃ r e amt, a = .proportionalDilute r e amt)) := by
  constructor
  · intro h
    cases a with
    | distributeOthers r e amt => exact Or.inl ⟨r, e, amt, rfl⟩
    | proportionalDilute r e amt => exact Or.inr ⟨r, e, amt, rfl⟩
    | _ => exact absurd h (by simp [FaultProofAdjudicable])
  · rintro (⟨r, e, amt, rfl⟩ | ⟨r, e, amt, rfl⟩) <;> rfl

/-! ## Alias consistency

A plan may name the same balance cell twice — every aliasable variant
reaches that case cheaply and permissionlessly (a self-transfer, a
self-delegated top-up, a `depositWithFee` whose recipient is the pool).
Under the chained fold that was harmless: each occurrence read the
RUNNING value, so the second write simply landed the value the first
one had.  A pre-root multiproof opens each cell ONCE, so the plan is
consulted per cell rather than per occurrence, and the question "which
entry wins" becomes real.

The answer is that it cannot matter, and these lemmas are why: at an
alias the two entries carry the same value in every variant.  Either
the branch is guarded against the alias outright, or both entries are
pre-values obtained from the SAME reader call at the SAME key — and a
reader is a function.

`plannedBalanceAt?` refuses a disagreeing duplicate rather than
resolving one.  These lemmas say that refusal is unreachable, which is
what makes it free; what it buys is that a future derivation bug fails
closed instead of silently picking whichever entry the search finds
first. -/

/-- Alias consistency for a two-entry plan reduces to one implication:
    if the keys coincide, the values must.  Every `derive*Balances`
    result is at most two entries, so this is the whole obligation. -/
theorem aliasConsistent_pair (k₁ k₂ : ResourceId × ActorId) (v₁ v₂ : Nat)
    (h : k₁ = k₂ → v₁ = v₂) : aliasConsistent [(k₁, v₁), (k₂, v₂)] = true := by
  by_cases hk : k₁ = k₂
  · subst hk
    have hv : v₁ = v₂ := h rfl
    subst hv
    simp [aliasConsistent]
  · have hk' : ¬ k₂ = k₁ := fun he => hk he.symm
    simp [aliasConsistent, hk, hk']

/-- A singleton plan is trivially consistent. -/
theorem aliasConsistent_singleton (k : ResourceId × ActorId) (v : Nat) :
    aliasConsistent [(k, v)] = true := by simp [aliasConsistent]

/-- The empty plan is trivially consistent. -/
theorem aliasConsistent_nil :
    aliasConsistent ([] : List ((ResourceId × ActorId) × Nat)) = true := by
  simp [aliasConsistent]

/-- **The chained pair is alias-consistent.**  Its `x = y` branch
    already exists — it is what makes the chain's second read see the
    first write — and it lands the SAME value in both slots, which is
    the property the frontier needs.  Four of the aliasable variants
    route through here, so they are covered at once. -/
theorem deriveChainPair_alias_consistent (read : BalanceReader) (r : ResourceId)
    (x y : ActorId) (fx fy : Nat → Nat)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h : deriveChainPair read r x y fx fy = some plan) :
    aliasConsistent plan = true := by
  unfold deriveChainPair at h
  cases hx : read r x with
  | none => rw [hx] at h; cases read r y <;> simp at h
  | some bx =>
    cases hy : read r y with
    | none => rw [hx, hy] at h; simp at h
    | some by' =>
      rw [hx, hy] at h
      simp only [Option.some.injEq] at h
      subst h
      refine aliasConsistent_pair _ _ _ _ (fun hk => ?_)
      have hxy : x = y := (Prod.mk.injEq .. ▸ hk).2
      simp [hxy]

/-- A pair of PRE-VALUES read at two keys is alias-consistent: when the
    keys coincide the two values come from the same reader call, and a
    reader is a function.  This is the shape every refusal branch
    takes — a failing precondition leaves both cells alone. -/
theorem aliasConsistent_read_pair (read : BalanceReader) (r₁ r₂ : ResourceId)
    (a₁ a₂ : ActorId) (v₁ v₂ : Nat)
    (h₁ : read r₁ a₁ = some v₁) (h₂ : read r₂ a₂ = some v₂) :
    aliasConsistent [((r₁, a₁), v₁), ((r₂, a₂), v₂)] = true := by
  refine aliasConsistent_pair _ _ _ _ (fun hk => ?_)
  have hr : r₁ = r₂ := (Prod.mk.injEq .. ▸ hk).1
  have ha : a₁ = a₂ := (Prod.mk.injEq .. ▸ hk).2
  subst hr; subst ha
  rw [h₁] at h₂
  exact (Option.some.injEq .. ▸ h₂)

/-- `deriveTransferBalances` is alias-consistent.  Its `sender =
    receiver` branch already lands the same value in both slots (which
    is why the corpus cannot tell a first-occurrence rule from a
    last-occurrence one); the refusal branch is a pair of pre-values. -/
theorem deriveTransferBalances_alias_consistent (read : BalanceReader)
    (r : ResourceId) (sender receiver : ActorId) (amount : Amount)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h : deriveTransferBalances read r sender receiver amount = some plan) :
    aliasConsistent plan = true := by
  unfold deriveTransferBalances at h
  cases hs : read r sender with
  | none => rw [hs] at h; cases read r receiver <;> simp at h
  | some sBal =>
    cases hr : read r receiver with
    | none => rw [hs, hr] at h; simp at h
    | some rBal =>
      rw [hs, hr] at h
      simp only [] at h
      by_cases hpre : amount > 0 ∧ amount ≤ sBal ∧
          (if sender = receiver then sBal - amount else rBal) + amount
            < Laws.maxAmount
      · rw [if_pos hpre] at h
        by_cases hsr : sender = receiver
        · rw [if_pos hsr] at h
          simp only [Option.some.injEq] at h
          subst h
          exact aliasConsistent_pair _ _ _ _ (fun _ => rfl)
        · rw [if_neg hsr] at h
          simp only [Option.some.injEq] at h
          subst h
          refine aliasConsistent_pair _ _ _ _ (fun hk => ?_)
          exact absurd ((Prod.mk.injEq ..).mp hk).2 hsr
      · rw [if_neg hpre] at h
        simp only [Option.some.injEq] at h
        subst h
        exact aliasConsistent_read_pair read r r sender receiver sBal rBal hs hr

/-- `deriveReclaimBalances` is alias-consistent: `reserveActor ≠
    poolActor` guards the admitted branch, and the refusal branch is a
    pair of pre-values. -/
theorem deriveReclaimBalances_alias_consistent (read : BalanceReader)
    (r : ResourceId) (reserveActor poolActor : ActorId) (amount : Amount)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h : deriveReclaimBalances read r reserveActor poolActor amount = some plan) :
    aliasConsistent plan = true := by
  unfold deriveReclaimBalances at h
  cases hs : read r reserveActor with
  | none => rw [hs] at h; cases read r poolActor <;> simp at h
  | some reserveBal =>
    cases hq : read r poolActor with
    | none => rw [hs, hq] at h; simp at h
    | some poolBal =>
      rw [hs, hq] at h
      simp only [] at h
      by_cases hpre : reserveBal = amount ∧ reserveActor ≠ poolActor ∧ amount > 0 ∧
          (if reserveActor = poolActor then reserveBal - amount else poolBal) + amount
            < Laws.maxAmount
      · rw [if_pos hpre] at h
        exact deriveChainPair_alias_consistent read r reserveActor poolActor _ _ plan h
      · rw [if_neg hpre] at h
        simp only [Option.some.injEq] at h
        subst h
        exact aliasConsistent_read_pair read r r reserveActor poolActor
          reserveBal poolBal hs hq

/-- One `aliasConsistent` atom: an entry pair is consistent exactly
    when key agreement forces value agreement.  The per-pair core
    `aliasConsistent_pair` proves inline, factored out so the
    four-entry plan below states its sixteen atoms once each. -/
private theorem alias_atom (k₁ k₂ : ResourceId × ActorId) (v₁ v₂ : Nat)
    (h : k₁ = k₂ → v₁ = v₂) : (!(k₁ == k₂) || (v₁ == v₂)) = true := by
  by_cases hk : k₁ = k₂
  · subst hk
    simp [h rfl]
  · simp [hk]

/-- Alias consistency for a four-entry plan reduces to the six
    unordered key-implications (the diagonal and the mirrored halves
    follow).  `reserveSwap` is the first four-cell variant, so this is
    the first plan the two-entry `aliasConsistent_pair` cannot serve. -/
theorem aliasConsistent_quad (k₁ k₂ k₃ k₄ : ResourceId × ActorId)
    (v₁ v₂ v₃ v₄ : Nat)
    (h₁₂ : k₁ = k₂ → v₁ = v₂) (h₁₃ : k₁ = k₃ → v₁ = v₃)
    (h₁₄ : k₁ = k₄ → v₁ = v₄) (h₂₃ : k₂ = k₃ → v₂ = v₃)
    (h₂₄ : k₂ = k₄ → v₂ = v₄) (h₃₄ : k₃ = k₄ → v₃ = v₄) :
    aliasConsistent [(k₁, v₁), (k₂, v₂), (k₃, v₃), (k₄, v₄)] = true := by
  have h₂₁ : k₂ = k₁ → v₂ = v₁ := fun h => (h₁₂ h.symm).symm
  have h₃₁ : k₃ = k₁ → v₃ = v₁ := fun h => (h₁₃ h.symm).symm
  have h₄₁ : k₄ = k₁ → v₄ = v₁ := fun h => (h₁₄ h.symm).symm
  have h₃₂ : k₃ = k₂ → v₃ = v₂ := fun h => (h₂₃ h.symm).symm
  have h₄₂ : k₄ = k₂ → v₄ = v₂ := fun h => (h₂₄ h.symm).symm
  have h₄₃ : k₄ = k₃ → v₄ = v₃ := fun h => (h₃₄ h.symm).symm
  unfold aliasConsistent
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨⟨alias_atom _ _ _ _ (fun _ => rfl), alias_atom _ _ _ _ h₁₂,
          alias_atom _ _ _ _ h₁₃, alias_atom _ _ _ _ h₁₄⟩,
         ⟨alias_atom _ _ _ _ h₂₁, alias_atom _ _ _ _ (fun _ => rfl),
          alias_atom _ _ _ _ h₂₃, alias_atom _ _ _ _ h₂₄⟩,
         ⟨alias_atom _ _ _ _ h₃₁, alias_atom _ _ _ _ h₃₂,
          alias_atom _ _ _ _ (fun _ => rfl), alias_atom _ _ _ _ h₃₄⟩,
         ⟨alias_atom _ _ _ _ h₄₁, alias_atom _ _ _ _ h₄₂,
          alias_atom _ _ _ _ h₄₃, alias_atom _ _ _ _ (fun _ => rfl)⟩⟩

/-- `deriveReserveSwapBalances` is alias-consistent.  In the admitted
    branch the four keys are pairwise distinct — `fromResource ≠
    toResource` and `user ≠ reserveActor` are precondition conjuncts —
    so every key-implication is vacuous; in the refusal branch all
    four values are pre-values, so coinciding keys name the same
    reader call. -/
theorem deriveReserveSwapBalances_alias_consistent (read : BalanceReader)
    (fromResource toResource : ResourceId) (user : ActorId)
    (amountIn minAmountOut : Amount) (reserveActor : ActorId)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h : deriveReserveSwapBalances read fromResource toResource user amountIn
           minAmountOut reserveActor = some plan) :
    aliasConsistent plan = true := by
  unfold deriveReserveSwapBalances at h
  cases hfu : read fromResource user with
  | none =>
      rw [hfu] at h
      cases read fromResource reserveActor <;>
        cases read toResource reserveActor <;>
          cases read toResource user <;> simp at h
  | some userFromBal =>
  cases hfr : read fromResource reserveActor with
  | none =>
      rw [hfu, hfr] at h
      cases read toResource reserveActor <;> cases read toResource user <;>
        simp at h
  | some resFromBal =>
  cases htr : read toResource reserveActor with
  | none => rw [hfu, hfr, htr] at h; cases read toResource user <;> simp at h
  | some resToBal =>
  cases htu : read toResource user with
  | none => rw [hfu, hfr, htr, htu] at h; simp at h
  | some userToBal =>
      rw [hfu, hfr, htr, htu] at h
      simp only [] at h
      by_cases hpre : amountIn > 0 ∧ fromResource ≠ toResource ∧
          user ≠ reserveActor ∧ userFromBal ≥ amountIn ∧
          Bridge.AmmMath.minimumLiquidity ≤ resFromBal ∧
          Bridge.AmmMath.minimumLiquidity ≤ resToBal ∧
          Bridge.AmmMath.minimumLiquidity
            ≤ resToBal - Bridge.AmmMath.getAmountOut amountIn resFromBal
                resToBal Bridge.AmmMath.swapFeeBps ∧
          max 1 minAmountOut ≤ Bridge.AmmMath.getAmountOut amountIn resFromBal
            resToBal Bridge.AmmMath.swapFeeBps ∧
          resFromBal + amountIn < Laws.maxAmount ∧
          userToBal + Bridge.AmmMath.getAmountOut amountIn resFromBal resToBal
            Bridge.AmmMath.swapFeeBps < Laws.maxAmount ∧
          amountIn * (Bridge.AmmMath.bpsDenominator - Bridge.AmmMath.swapFeeBps)
              * resToBal < Laws.maxAmount ∧
          resFromBal * Bridge.AmmMath.bpsDenominator
              + amountIn * (Bridge.AmmMath.bpsDenominator
                  - Bridge.AmmMath.swapFeeBps)
              < Laws.maxAmount
      · rw [if_pos hpre] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨-, h2, h3, -⟩ := hpre
        refine aliasConsistent_quad _ _ _ _ _ _ _ _
          (fun hk => ?_) (fun hk => ?_) (fun hk => ?_)
          (fun hk => ?_) (fun hk => ?_) (fun hk => ?_)
        · exact absurd ((Prod.mk.injEq ..).mp hk).2 h3
        · exact absurd ((Prod.mk.injEq ..).mp hk).1 h2
        · exact absurd ((Prod.mk.injEq ..).mp hk).1 h2
        · exact absurd ((Prod.mk.injEq ..).mp hk).1 h2
        · exact absurd ((Prod.mk.injEq ..).mp hk).1 h2
        · exact absurd ((Prod.mk.injEq ..).mp hk).2 (Ne.symm h3)
      · rw [if_neg hpre] at h
        simp only [Option.some.injEq] at h
        subst h
        -- All four entries are pre-values: a key coincidence names the
        -- same reader call, and a reader is a function.
        refine aliasConsistent_quad _ _ _ _ _ _ _ _
          (fun hk => ?_) (fun hk => ?_) (fun hk => ?_)
          (fun hk => ?_) (fun hk => ?_) (fun hk => ?_)
        · have hcall : read fromResource user = read fromResource reserveActor :=
            congr (congrArg read (congrArg Prod.fst hk)) (congrArg Prod.snd hk)
          rw [hfu, hfr] at hcall
          exact Option.some.inj hcall
        · have hcall : read fromResource user = read toResource reserveActor :=
            congr (congrArg read (congrArg Prod.fst hk)) (congrArg Prod.snd hk)
          rw [hfu, htr] at hcall
          exact Option.some.inj hcall
        · have hcall : read fromResource user = read toResource user :=
            congr (congrArg read (congrArg Prod.fst hk)) (congrArg Prod.snd hk)
          rw [hfu, htu] at hcall
          exact Option.some.inj hcall
        · have hcall : read fromResource reserveActor = read toResource reserveActor :=
            congr (congrArg read (congrArg Prod.fst hk)) (congrArg Prod.snd hk)
          rw [hfr, htr] at hcall
          exact Option.some.inj hcall
        · have hcall : read fromResource reserveActor = read toResource user :=
            congr (congrArg read (congrArg Prod.fst hk)) (congrArg Prod.snd hk)
          rw [hfr, htu] at hcall
          exact Option.some.inj hcall
        · have hcall : read toResource reserveActor = read toResource user :=
            congr (congrArg read (congrArg Prod.fst hk)) (congrArg Prod.snd hk)
          rw [htr, htu] at hcall
          exact Option.some.inj hcall

/-- Alias consistency for a three-entry plan reduces to the three
    unordered key-implications (the diagonal and the mirrored halves
    follow).  `depositWithFee`'s three-leg split (Workstream SB) is
    the first three-cell plan. -/
theorem aliasConsistent_triple (k₁ k₂ k₃ : ResourceId × ActorId)
    (v₁ v₂ v₃ : Nat)
    (h₁₂ : k₁ = k₂ → v₁ = v₂) (h₁₃ : k₁ = k₃ → v₁ = v₃)
    (h₂₃ : k₂ = k₃ → v₂ = v₃) :
    aliasConsistent [(k₁, v₁), (k₂, v₂), (k₃, v₃)] = true := by
  have h₂₁ : k₂ = k₁ → v₂ = v₁ := fun h => (h₁₂ h.symm).symm
  have h₃₁ : k₃ = k₁ → v₃ = v₁ := fun h => (h₁₃ h.symm).symm
  have h₃₂ : k₃ = k₂ → v₃ = v₂ := fun h => (h₂₃ h.symm).symm
  unfold aliasConsistent
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨⟨alias_atom _ _ _ _ (fun _ => rfl), alias_atom _ _ _ _ h₁₂,
          alias_atom _ _ _ _ h₁₃⟩,
         ⟨alias_atom _ _ _ _ h₂₁, alias_atom _ _ _ _ (fun _ => rfl),
          alias_atom _ _ _ _ h₂₃⟩,
         ⟨alias_atom _ _ _ _ h₃₁, alias_atom _ _ _ _ h₃₂,
          alias_atom _ _ _ _ (fun _ => rfl)⟩⟩

/-- **The chained triple is alias-consistent.**  Every coincidence
    branch already exists in the chain — it is what a later write's
    read sees — and the published value for a coinciding key is the
    LAST write's, in every slot. -/
theorem deriveChainTriple_alias_consistent (read : BalanceReader) (r : ResourceId)
    (x y z : ActorId) (fx fy fz : Nat → Nat)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h : deriveChainTriple read r x y z fx fy fz = some plan) :
    aliasConsistent plan = true := by
  unfold deriveChainTriple at h
  cases hx : read r x with
  | none =>
      rw [hx] at h
      cases read r y <;> cases read r z <;> simp at h
  | some bx =>
  cases hy : read r y with
  | none => rw [hx, hy] at h; cases read r z <;> simp at h
  | some by' =>
  cases hz : read r z with
  | none => rw [hx, hy, hz] at h; simp at h
  | some bz =>
      rw [hx, hy, hz] at h
      simp only [Option.some.injEq] at h
      subst h
      refine aliasConsistent_triple _ _ _ _ _ _
        (fun hk => ?_) (fun hk => ?_) (fun hk => ?_)
      · have hxy : x = y := ((Prod.mk.injEq ..).mp hk).2
        subst hxy
        simp
      · have hxz : x = z := ((Prod.mk.injEq ..).mp hk).2
        subst hxz
        simp
      · have hyz : y = z := ((Prod.mk.injEq ..).mp hk).2
        subst hyz
        simp

/-- `deriveDepositWithFeeBalances` is alias-consistent.

    The admitted branch is the chained triple, whose coincidence
    branches land the LAST write's value in every coinciding slot; the
    refusal branch is three pre-values, where a key coincidence names
    the same reader call. -/
theorem deriveDepositWithFeeBalances_alias_consistent (read : BalanceReader)
    (r : ResourceId) (recipient poolActor : ActorId)
    (userAmount poolAmount seedAmount : Amount) (reserveActor : ActorId)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h : deriveDepositWithFeeBalances read r recipient poolActor
           userAmount poolAmount seedAmount reserveActor = some plan) :
    aliasConsistent plan = true := by
  unfold deriveDepositWithFeeBalances at h
  cases hr : read r recipient with
  | none =>
      rw [hr] at h
      cases read r poolActor <;> cases read r reserveActor <;> simp at h
  | some recipBal =>
  cases hq : read r poolActor with
  | none => rw [hr, hq] at h; cases read r reserveActor <;> simp at h
  | some poolBal =>
  cases hs : read r reserveActor with
  | none => rw [hr, hq, hs] at h; simp at h
  | some resBal =>
      rw [hr, hq, hs] at h
      simp only [] at h
      by_cases hpre : recipBal + userAmount < Laws.maxAmount ∧
          (if recipient = poolActor then recipBal + userAmount else poolBal)
            + (poolAmount - seedAmount) < Laws.maxAmount ∧
          seedAmount ≤ poolAmount ∧
          (if poolActor = reserveActor then
             (if recipient = poolActor then recipBal + userAmount else poolBal)
               + (poolAmount - seedAmount)
           else if recipient = reserveActor then recipBal + userAmount
           else resBal) + seedAmount < Laws.maxAmount
      · rw [if_pos hpre] at h
        exact deriveChainTriple_alias_consistent read r recipient poolActor
          reserveActor _ _ _ plan h
      · rw [if_neg hpre] at h
        simp only [Option.some.injEq] at h
        subst h
        refine aliasConsistent_triple _ _ _ _ _ _
          (fun hk => ?_) (fun hk => ?_) (fun hk => ?_)
        · have hcall : read r recipient = read r poolActor :=
            congr (congrArg read (congrArg Prod.fst hk)) (congrArg Prod.snd hk)
          rw [hr, hq] at hcall
          exact Option.some.inj hcall
        · have hcall : read r recipient = read r reserveActor :=
            congr (congrArg read (congrArg Prod.fst hk)) (congrArg Prod.snd hk)
          rw [hr, hs] at hcall
          exact Option.some.inj hcall
        · have hcall : read r poolActor = read r reserveActor :=
            congr (congrArg read (congrArg Prod.fst hk)) (congrArg Prod.snd hk)
          rw [hq, hs] at hcall
          exact Option.some.inj hcall

/-- The four single-cell derivations are alias-consistent: one entry
    cannot alias anything. -/
theorem deriveCreditBalance_alias_consistent (read : BalanceReader)
    (r : ResourceId) (to : ActorId) (amount : Amount)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h : deriveCreditBalance read r to amount = some plan) :
    aliasConsistent plan = true := by
  unfold deriveCreditBalance at h
  cases hb : read r to with
  | none => rw [hb] at h; simp at h
  | some bal =>
    rw [hb] at h
    simp only [] at h
    by_cases hpos : amount > 0 ∧ bal + amount < Laws.maxAmount
    · rw [if_pos hpos] at h; simp only [Option.some.injEq] at h; subst h
      exact aliasConsistent_singleton _ _
    · rw [if_neg hpos] at h; simp only [Option.some.injEq] at h; subst h
      exact aliasConsistent_singleton _ _

/-- `deriveBurnBalance` writes one cell. -/
theorem deriveBurnBalance_alias_consistent (read : BalanceReader)
    (r : ResourceId) (fromActor : ActorId) (amount : Amount)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h : deriveBurnBalance read r fromActor amount = some plan) :
    aliasConsistent plan = true := by
  unfold deriveBurnBalance at h
  cases hb : read r fromActor with
  | none => rw [hb] at h; simp at h
  | some bal =>
    rw [hb] at h
    simp only [] at h
    by_cases hpre : amount > 0 ∧ amount ≤ bal
    · rw [if_pos hpre] at h; simp only [Option.some.injEq] at h; subst h
      exact aliasConsistent_singleton _ _
    · rw [if_neg hpre] at h; simp only [Option.some.injEq] at h; subst h
      exact aliasConsistent_singleton _ _

/-- `deriveDepositBalance` writes one cell. -/
theorem deriveDepositBalance_alias_consistent (read : BalanceReader)
    (r : ResourceId) (recipient : ActorId) (amount : Amount)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h : deriveDepositBalance read r recipient amount = some plan) :
    aliasConsistent plan = true := by
  unfold deriveDepositBalance at h
  cases hb : read r recipient with
  | none => rw [hb] at h; simp at h
  | some bal =>
    rw [hb] at h
    simp only [] at h
    by_cases hpre : bal + amount < Laws.maxAmount
    · rw [if_pos hpre] at h; simp only [Option.some.injEq] at h; subst h
      exact aliasConsistent_singleton _ _
    · rw [if_neg hpre] at h; simp only [Option.some.injEq] at h; subst h
      exact aliasConsistent_singleton _ _

/-- `deriveWithdrawBalance` writes one cell. -/
theorem deriveWithdrawBalance_alias_consistent (read : BalanceReader)
    (r : ResourceId) (sender : ActorId) (amount : Amount)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h : deriveWithdrawBalance read r sender amount = some plan) :
    aliasConsistent plan = true := by
  unfold deriveWithdrawBalance at h
  cases hb : read r sender with
  | none => rw [hb] at h; simp at h
  | some bal =>
    rw [hb] at h
    simp only [] at h
    by_cases hpre : 0 < amount ∧ amount ≤ bal
    · rw [if_pos hpre] at h; simp only [Option.some.injEq] at h; subst h
      exact aliasConsistent_singleton _ _
    · rw [if_neg hpre] at h; simp only [Option.some.injEq] at h; subst h
      exact aliasConsistent_singleton _ _

/-! ## Reader congruence

A derivation reads a fixed, small set of cells and is otherwise blind
to the reader.  So two readers agreeing at those cells produce the same
plan — which is what lets the honest bundle's PARTIAL reader stand in
for the state's TOTAL one without the derivations knowing the
difference.

Stated per derivation rather than as one lemma over `plannedBalances`
because "the cells it reads" is a different set for each, and naming
them in the signature is what makes the hypothesis checkable at the
call site.  Each proof is the same two moves: rewrite the reads,
recurse into the chained pair where there is one.
-/

/-- `deriveChainPair` reads its two cells and nothing else. -/
theorem deriveChainPair_congr (read₁ read₂ : BalanceReader) (r : ResourceId)
    (x y : ActorId) (fx fy : Nat → Nat)
    (hx : read₁ r x = read₂ r x) (hy : read₁ r y = read₂ r y) :
    deriveChainPair read₁ r x y fx fy = deriveChainPair read₂ r x y fx fy := by
  unfold deriveChainPair; rw [hx, hy]

/-- `transfer` reads the sender's and the receiver's cells. -/
theorem deriveTransferBalances_congr (read₁ read₂ : BalanceReader)
    (r : ResourceId) (sender receiver : ActorId) (amount : Amount)
    (hs : read₁ r sender = read₂ r sender)
    (hr : read₁ r receiver = read₂ r receiver) :
    deriveTransferBalances read₁ r sender receiver amount
      = deriveTransferBalances read₂ r sender receiver amount := by
  unfold deriveTransferBalances; rw [hs, hr]

/-- `mint` / `reward` read the credited cell. -/
theorem deriveCreditBalance_congr (read₁ read₂ : BalanceReader)
    (r : ResourceId) (to : ActorId) (amount : Amount)
    (h : read₁ r to = read₂ r to) :
    deriveCreditBalance read₁ r to amount = deriveCreditBalance read₂ r to amount := by
  unfold deriveCreditBalance; rw [h]

/-- `burn` reads the debited cell. -/
theorem deriveBurnBalance_congr (read₁ read₂ : BalanceReader)
    (r : ResourceId) (fromActor : ActorId) (amount : Amount)
    (h : read₁ r fromActor = read₂ r fromActor) :
    deriveBurnBalance read₁ r fromActor amount
      = deriveBurnBalance read₂ r fromActor amount := by
  unfold deriveBurnBalance; rw [h]

/-- `deposit` reads the recipient's cell. -/
theorem deriveDepositBalance_congr (read₁ read₂ : BalanceReader)
    (r : ResourceId) (recipient : ActorId) (amount : Amount)
    (h : read₁ r recipient = read₂ r recipient) :
    deriveDepositBalance read₁ r recipient amount
      = deriveDepositBalance read₂ r recipient amount := by
  unfold deriveDepositBalance; rw [h]

/-- `withdraw` reads the sender's cell. -/
theorem deriveWithdrawBalance_congr (read₁ read₂ : BalanceReader)
    (r : ResourceId) (sender : ActorId) (amount : Amount)
    (h : read₁ r sender = read₂ r sender) :
    deriveWithdrawBalance read₁ r sender amount
      = deriveWithdrawBalance read₂ r sender amount := by
  unfold deriveWithdrawBalance; rw [h]

/-- `deriveChainTriple` reads its three cells and nothing else. -/
theorem deriveChainTriple_congr (read₁ read₂ : BalanceReader) (r : ResourceId)
    (x y z : ActorId) (fx fy fz : Nat → Nat)
    (hx : read₁ r x = read₂ r x) (hy : read₁ r y = read₂ r y)
    (hz : read₁ r z = read₂ r z) :
    deriveChainTriple read₁ r x y z fx fy fz
      = deriveChainTriple read₂ r x y z fx fy fz := by
  unfold deriveChainTriple; rw [hx, hy, hz]

/-- `depositWithFee` reads the recipient's, the pool's, and the
    reserve's cells. -/
theorem deriveDepositWithFeeBalances_congr (read₁ read₂ : BalanceReader)
    (r : ResourceId) (recipient poolActor : ActorId)
    (userAmount poolAmount seedAmount : Amount) (reserveActor : ActorId)
    (hr : read₁ r recipient = read₂ r recipient)
    (hp : read₁ r poolActor = read₂ r poolActor)
    (hs : read₁ r reserveActor = read₂ r reserveActor) :
    deriveDepositWithFeeBalances read₁ r recipient poolActor userAmount
        poolAmount seedAmount reserveActor
      = deriveDepositWithFeeBalances read₂ r recipient poolActor userAmount
          poolAmount seedAmount reserveActor := by
  unfold deriveDepositWithFeeBalances
  rw [hr, hp, hs, deriveChainTriple_congr read₁ read₂ r recipient poolActor
        reserveActor (fun b => b + userAmount)
        (fun b => b + (poolAmount - seedAmount)) (fun b => b + seedAmount)
        hr hp hs]

/-- `reclaimAmmReserves` reads the reserve actor's and the pool's
    cells. -/
theorem deriveReclaimBalances_congr (read₁ read₂ : BalanceReader)
    (r : ResourceId) (reserveActor poolActor : ActorId) (amount : Amount)
    (hres : read₁ r reserveActor = read₂ r reserveActor)
    (hpool : read₁ r poolActor = read₂ r poolActor) :
    deriveReclaimBalances read₁ r reserveActor poolActor amount
      = deriveReclaimBalances read₂ r reserveActor poolActor amount := by
  unfold deriveReclaimBalances
  rw [hres, hpool, deriveChainPair_congr read₁ read₂ r reserveActor poolActor
        (fun b => b - amount) (fun b => b + amount) hres hpool]

/-- `reserveSwap` reads the user's and the reserve actor's cells at
    both swap resources — four reads, all of which the plan (and the
    re-derived quote) is a function of. -/
theorem deriveReserveSwapBalances_congr (read₁ read₂ : BalanceReader)
    (fromResource toResource : ResourceId) (user : ActorId)
    (amountIn minAmountOut : Amount) (reserveActor : ActorId)
    (hfu : read₁ fromResource user = read₂ fromResource user)
    (hfr : read₁ fromResource reserveActor = read₂ fromResource reserveActor)
    (htr : read₁ toResource reserveActor = read₂ toResource reserveActor)
    (htu : read₁ toResource user = read₂ toResource user) :
    deriveReserveSwapBalances read₁ fromResource toResource user amountIn
        minAmountOut reserveActor
      = deriveReserveSwapBalances read₂ fromResource toResource user amountIn
          minAmountOut reserveActor := by
  unfold deriveReserveSwapBalances
  rw [hfu, hfr, htr, htu]

end FaultProof
end LegalKernel
