-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.GasPoolCover
import LegalKernel.Runtime.Exit
import LegalKernel.Runtime.PosterPay
import LegalKernel.Runtime.SwapReachable

/-!
LegalKernel.Runtime.ExitCover: the bridge holds enough for everything that
the exit can pay (remediation plan §10.7, BF.8a; Genesis Plan §15D.6).

What was deposited of a resource is what the ledger holds of it and what its
withdrawals took out.  The gas pool holds the price of every unspent budget
unit and the swap reserve what every open order gets, and neither pool is
paid itself.  A deposit that is not credited is not in the ledger at all.  So
the claims add up to no more than the deposits.

This module is **not** part of the trusted computing base.
-/

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Bridge LegalKernel.FaultProof

/-! ## A list is a run -/

/-- A list whose places rise runs as the runtime's fold does, over the actions
    that its entries hold. -/
private theorem runList_fold (cfg : RuntimeConfig) (record : List L1Deposit) :
    ∀ (list : List (Nat × ListEntry)) (p : ReplayPoint), (∀ e ∈ list, p.idx ≤ e.1) →
      list.Pairwise (·.1 < ·.1) → (∀ e ∈ list, e.2.terms.pay ≤ e.2.terms.charge) →
        ∃ log, (runtimeFold cfg p log).state = runList cfg record p.state list ∧
          ∀ st ∈ runtimeFoldLogged cfg p log, st.terms.pay ≤ st.terms.charge := by
  intro list
  induction list with
  | nil => exact fun _ _ _ _ => ⟨[], rfl, nofun⟩
  | cons e list ih =>
    intro p h_from h_order h_pay
    obtain ⟨h_e, h_order⟩ := List.pairwise_cons.mp h_order
    have h_pay' := fun x hx => h_pay x (List.mem_cons_of_mem _ hx)
    have h_from' := fun x hx => h_from x (List.mem_cons_of_mem _ hx)
    have h_run : runList cfg record p.state (e :: list) =
        runList cfg record (((e.2.action? record p.state).map
          (runOrSkip cfg p.state e.1)).getD p.state) list := by
      rw [← ListEntry.run_eq_action]; rfl
    rw [h_run]
    cases h_a : e.2.action? record p.state with
    | none => exact ih p h_from' h_order h_pay'
    | some st =>
      show ∃ log, _ = runList cfg record (runOrSkip cfg p.state e.1 st) list ∧ _
      unfold runOrSkip
      cases h_step : runtimeStep cfg p.state e.1 st with
      | error _ => exact ih p h_from' h_order h_pay'
      | ok es' =>
        obtain ⟨log, h_log, h_logged⟩ := ih ⟨e.1 + 1, es'⟩ (fun x hx => h_e x hx) h_order h_pay'
        refine ⟨(e.1, st) :: log, ?_, fun x hx => ?_⟩
        · simp only [runtimeFold, ite_eq_left (h_from e List.mem_cons_self), h_step]
          exact h_log
        · simp only [runtimeFoldLogged, ite_eq_left (h_from e List.mem_cons_self), h_step] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [ListEntry.action_terms record p.state e.2 _ h_a]
            exact h_pay e List.mem_cons_self
          · exact h_logged x hx

/-! ## Sums -/

/-- The sum over a list of what `w` gives where `pick` picks something is the
    sum over what it picks. -/
private theorem sum_picked {α β : Type} (pick : α → Option β) (w : β → Nat) (l : List α) :
    (l.map fun a => (pick a).elim 0 w).sum = ((l.filterMap pick).map w).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : pick a <;> simp [h, ih]

/-- Picking keeps a list without repetition, if no two things pick the same. -/
private theorem nodup_picked {α β : Type} {pick : α → Option β}
    (h_pick : ∀ a a' b, pick a = some b → pick a' = some b → a = a') {l : List α} (h : l.Nodup) :
    (l.filterMap pick).Nodup :=
  List.Pairwise.filterMap pick (fun _ _ h_ne _ h_b _ h_b' h_eq => by
    subst h_eq; exact h_ne (h_pick _ _ _ h_b h_b')) h

/-- Different accounts hold no more than there is. -/
private theorem balances_le_supply (s : State) (r : ResourceId) {accounts : List ActorId}
    (h : accounts.Nodup) : (accounts.map (getBalance s r)).sum ≤ TotalSupply s r := by
  unfold TotalSupply getBalance
  cases s.balances[r]? with
  | none =>
    refine Nat.le_of_eq ?_
    induction accounts with
    | nil => rfl
    | cons _ _ ih => simpa using ih (List.nodup_cons.mp h).2
  | some m =>
    simp only
    rw [RBMap.sumValues_eq_values_sum]
    refine Nat.le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun a _ => ?_)))
      (Swaps.weigh_keys_le (fun _ v => v) h m)
    show m[a]?.getD 0 = m[a]?.elim 0 id
    cases m[a]? <;> rfl

/-- Different accounts have no more budget than there is. -/
private theorem budgets_le_total (b : BudgetState) {accounts : List ActorId}
    (h : accounts.Nodup) : (accounts.map b.balance).sum ≤ b.total := by
  unfold BudgetState.total BudgetState.balance
  rw [RBMap.sumValues_eq_values_sum]
  refine Nat.le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun a _ => ?_)))
    (Swaps.weigh_keys_le (fun _ v => v) h b)
  show b[a]?.getD 0 = b[a]?.elim 0 id
  cases b[a]? <;> rfl

/-! ## What the claims are worth -/

/-- What a payment is of a resource. -/
def Payment.amountAt (p : Payment) (r : ResourceId) : Nat := if p.resource = r then p.amount else 0

/-- What an account is paid is what it is owed at most, and a pool is paid
    nothing. -/
private theorem payTo_le (book : AddressBook) (es : ExtendedState) (a : ActorId)
    (r r' : ResourceId) (x : Nat) :
    (payTo book es a r' x).elim 0 (·.amountAt r) ≤
      if r' = r ∧ a ≠ gasPoolActor ∧ a ≠ ammReserveActor then x else 0 := by
  unfold payTo
  split
  · exact Nat.zero_le _
  · by_cases h : a = gasPoolActor ∨ a = ammReserveActor
    · simp [payee, h]
    · obtain ⟨h₁, h₂⟩ := not_or.mp h
      cases payee book es a with
      | none => exact Nat.zero_le _
      | some to => simp [Payment.amountAt, h₁, h₂]

/-- The sum of the four kinds. -/
private theorem add_up {paid balances budgets deposits orders pool reserve supply withdrawn
    credited deposited : Nat} (h : paid ≤ balances + budgets + deposits + orders)
    (h₁ : pool + (reserve + balances) ≤ supply) (h₂ : budgets ≤ pool) (h₃ : orders ≤ reserve)
    (h₄ : deposits + credited ≤ deposited) (h₅ : withdrawn + supply = credited) :
    withdrawn + paid ≤ deposited := by omega

/-- What the exit pays of `r` for different claims, with what is locked and what
    was withdrawn, is no more than what was deposited.  Strategy: the claims of
    each kind are bounded by what stands for them: the ledger's supply, the gas
    pool, the swap reserve, and the deposits the ledger has not seen. -/
private theorem claims_covered {record : List L1Deposit}
    {es : ExtendedState} {book : AddressBook} {r : ResourceId}
    (h_books : totalWithdrawn es r + TotalSupply es.base r = totalDeposited es r)
    (h_consumed : ∀ (id : DepositId) e, es.bridge.consumed[id]? = some e →
      record[id]?.map L1Deposit.entry = some e)
    (h_pool : weiPerBudgetUnit * es.budgets.total ≤ getBalance es.base 0 gasPoolActor)
    (h_orders : Swaps.weigh (fun k o => if Swaps.paidIn k.1.2 = r then
      (es.swaps.round? k.1.1).elim 0 (·.round.out k.1.2 o.amount) else 0) es.swaps.orders ≤
        getBalance es.base r ammReserveActor)
    {claims : List ExitClaim} (h : claims.Nodup) :
    totalWithdrawn es r +
        (claims.map fun c => (c.payment book record es).elim 0 (·.amountAt r)).sum ≤
      depositedOnL1 record r := by
  let balanceOf : ExitClaim → Option ActorId
    | .balance r' a => if r' = r ∧ a ≠ gasPoolActor ∧ a ≠ ammReserveActor then some a else none
    | _ => none
  let budgetOf : ExitClaim → Option ActorId
    | .budget a => if r = 0 then some a else none
    | _ => none
  let depositOf : ExitClaim → Option DepositId
    | .deposit id => if es.bridge.consumed[id]? = none then some id else none
    | _ => none
  let orderOf : ExitClaim → Option Swaps.OrderKey
    | .order n r' a => some ((n, r'), a)
    | _ => none
  let share (k : Swaps.OrderKey) (o : Swaps.Order) : Nat := if Swaps.paidIn k.1.2 = r then
    (es.swaps.round? k.1.1).elim 0 (·.round.out k.1.2 o.amount) else 0
  let shareOf (k : Swaps.OrderKey) : Nat := es.swaps.orders[k]?.elim 0 (share k)
  -- A claim is worth no more than what stands for it.
  have h_each (c : ExitClaim) : (c.payment book record es).elim 0 (·.amountAt r) ≤
      (balanceOf c).elim 0 (getBalance es.base r) +
        (budgetOf c).elim 0 (weiPerBudgetUnit * es.budgets.balance ·) +
          (depositOf c).elim 0 (creditAt record r) + (orderOf c).elim 0 shareOf := by
    cases c with
    | balance r' a =>
      refine Nat.le_trans (payTo_le book es a r r' _) ?_
      simp only [balanceOf, budgetOf, depositOf, orderOf]
      split
      · next h => rw [h.1]; exact Nat.le_refl _
      · exact Nat.zero_le _
    | budget a =>
      refine Nat.le_trans (payTo_le book es a r 0 _) ?_
      by_cases h : r = 0
      · subst h
        simp only [balanceOf, budgetOf, depositOf, orderOf]
        split <;> simp
      · rw [ite_eq_right fun h' => h h'.1.symm]; exact Nat.zero_le _
    | deposit id =>
      simp only [ExitClaim.payment]
      cases h_d : record[id]? with
      | none => exact Nat.zero_le _
      | some d =>
        simp only [Option.bind_some, balanceOf, budgetOf, depositOf, orderOf]
        split
        · refine Nat.le_trans (payTo_le book es d.recipient r d.resource _) ?_
          simp only [Option.elim_none, Option.elim_some, creditAt, h_d, L1Deposit.entry,
            DepositRecord.amountAt]
          split
          · next h => simp [h.1]
          · exact Nat.zero_le _
        · exact Nat.zero_le _
    | order n r' a =>
      simp only [ExitClaim.payment, balanceOf, budgetOf, depositOf, orderOf, shareOf, share]
      cases h_n : es.swaps.round? n with
      | none => exact Nat.zero_le _
      | some round =>
        cases h_o : es.swaps.order? n r' a with
        | none => exact Nat.zero_le _
        | some o =>
          have h_o : es.swaps.orders[((n, r'), a)]? = some o := h_o
          refine Nat.le_trans (payTo_le book es a r (Swaps.paidIn r') _) ?_
          simp only [h_o, h_n, Option.elim_none, Option.elim_some]
          split
          · next h => simp [h.1]
          · exact Nat.zero_le _
  have h_sum : (claims.map fun c => (c.payment book record es).elim 0 (·.amountAt r)).sum ≤
      ((claims.filterMap balanceOf).map (getBalance es.base r)).sum +
        ((claims.filterMap budgetOf).map (weiPerBudgetUnit * es.budgets.balance ·)).sum +
          ((claims.filterMap depositOf).map (creditAt record r)).sum +
            ((claims.filterMap orderOf).map shareOf).sum := by
    rw [← sum_picked, ← sum_picked, ← sum_picked, ← sum_picked]
    clear h
    induction claims with
    | nil => exact Nat.zero_le _
    | cons c claims ih =>
      have := h_each c
      simp only [List.map_cons, List.sum_cons]
      omega
  -- The balances, with the two pools', are in the supply.
  have h_balances : getBalance es.base r gasPoolActor + (getBalance es.base r ammReserveActor +
      ((claims.filterMap balanceOf).map (getBalance es.base r)).sum) ≤ TotalSupply es.base r := by
    have h_nodup : (claims.filterMap balanceOf).Nodup := nodup_picked (fun c c' a h h' => by
      cases c <;> cases c' <;> simp_all [balanceOf]) h
    have h_free : ∀ a ∈ claims.filterMap balanceOf, a ≠ gasPoolActor ∧ a ≠ ammReserveActor := by
      intro a h_a
      obtain ⟨c, -, h_c⟩ := List.mem_filterMap.mp h_a
      cases c <;> simp only [balanceOf, reduceCtorEq] at h_c
      split at h_c <;> cases h_c
      next h => exact h.2
    simpa using balances_le_supply es.base r
      (accounts := gasPoolActor :: ammReserveActor :: claims.filterMap balanceOf)
      (List.nodup_cons.mpr ⟨by
        rw [List.mem_cons]
        exact fun h => h.elim (by decide) fun h => (h_free _ h).1 rfl,
        List.nodup_cons.mpr ⟨fun h => (h_free _ h).2 rfl, h_nodup⟩⟩)
  -- The gas pool covers the budgets.
  have h_budgets : ((claims.filterMap budgetOf).map (weiPerBudgetUnit * es.budgets.balance ·)).sum ≤
      getBalance es.base r gasPoolActor := by
    by_cases h_r : r = 0
    · subst h_r
      have h_nodup : (claims.filterMap budgetOf).Nodup := nodup_picked (fun c c' a h h' => by
        cases c <;> cases c' <;> simp_all [budgetOf]) h
      refine Nat.le_trans (Nat.le_trans (Nat.le_of_eq ?_)
        (Nat.mul_le_mul_left _ (budgets_le_total es.budgets h_nodup))) h_pool
      induction claims.filterMap budgetOf with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    · have : claims.filterMap budgetOf = [] := List.filterMap_eq_nil_iff.mpr fun c _ => by
        cases c <;> simp [budgetOf, h_r]
      rw [this]; exact Nat.zero_le _
  -- The swap reserve covers the open orders.
  have h_swaps : ((claims.filterMap orderOf).map shareOf).sum ≤
      getBalance es.base r ammReserveActor := by
    have h_nodup : (claims.filterMap orderOf).Nodup := nodup_picked (fun c c' a h h' => by
      cases c <;> cases c' <;> dsimp only [orderOf] at h h' <;>
        first | contradiction | (cases h; cases h'; rfl)) h
    exact Nat.le_trans (Swaps.weigh_keys_le share h_nodup es.swaps.orders) h_orders
  -- The deposits that are not credited come on top of those that are.
  have h_deposits : ((claims.filterMap depositOf).map (creditAt record r)).sum +
      totalDeposited es r ≤ depositedOnL1 record r := by
    have h_nodup : (claims.filterMap depositOf).Nodup := nodup_picked (fun c c' a h h' => by
      cases c <;> cases c' <;> simp_all [depositOf]) h
    have h_credited : totalDeposited es r =
        ((es.bridge.consumed.toList.map (·.1)).map (creditAt record r)).sum := by
      rw [totalDeposited, ledgerSum_eq_listSum (fun e => DepositRecord.amountAt e r), List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      have := h_consumed x.1 x.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx)
      obtain ⟨d, h_d, h_e⟩ := Option.map_eq_some_iff.mp this
      simp only [Function.comp, creditAt, h_d, h_e]
    rw [h_credited, ← List.sum_append, ← List.map_append]
    refine credits_le_record record r _ (List.nodup_append.mpr
      ⟨h_nodup, ?_, fun id h_id id' h_id' h_eq => ?_⟩)
    · rw [Std.TreeMap.map_fst_toList_eq_keys]; exact Std.TreeMap.nodup_keys
    · subst h_eq
      obtain ⟨c, -, h_c⟩ := List.mem_filterMap.mp h_id
      obtain ⟨x, h_x, rfl⟩ := List.mem_map.mp h_id'
      have := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h_x
      cases c <;> simp only [depositOf, reduceCtorEq] at h_c
      split at h_c
      · next h => cases h_c; rw [h] at this; cases this
      · cases h_c
  exact add_up h_sum h_balances h_budgets h_swaps h_deposits h_books

/-- **The exit is covered.**  Whatever is paid of a bridged resource,
    withdrawals before and after the chain is closed and everything the exit
    pays, comes to no more than what was deposited of it on L1.

    The ledger ran any list of entries whose posters were paid no more than
    was charged, which `poster_pay_le_charges` says of every turn. -/
@[headline "BF" "The bridge holds enough for everything the exit pays"]
theorem exit_covered {H : ByteArray → ByteArray} {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
    {list : List (Nat × ListEntry)}
    (h_deployment : DepositsFromL1 cfg T bridged genesis)
    (h_record : BridgeAccepts bridged record)
    (h_pool : PoolGuardedPolicy cfg.policy) (h_reserve : ReserveGuardedPolicy cfg.policy)
    (h_budgets : weiPerBudgetUnit * genesis.budgets.total ≤ getBalance genesis.base 0 gasPoolActor)
    (h_swaps : genesis.swaps = .empty)
    (h_order : list.Pairwise (·.1 < ·.1)) (h_pay : ∀ e ∈ list, e.2.terms.pay ≤ e.2.terms.charge)
    (book : AddressBook) (root : StateCommit) (calls : List ExitBook.Call)
    (h_calls : ∀ c ∈ calls, c.OfLedger H book record (runList cfg record genesis list) root) :
    let b := ExitBook.run H book record {} calls
    ∀ r ∈ bridged, b.withdrawals.paidOut r + b.paidOut r ≤ depositedOnL1 record r := by
  intro b r h_r
  obtain ⟨-, h_once, -, h_owed⟩ := ExitBook.exit_paid_once book record _ root calls h_calls
  obtain ⟨log, h_log, h_logged⟩ := runList_fold cfg record list ⟨0, genesis⟩
    (fun _ _ => Nat.zero_le _) h_order h_pay
  have h_pool := pool_covers_unspent_budget cfg h_pool ⟨0, genesis⟩ log h_logged h_budgets
  have h_orders := (runtimeFold_tracked cfg h_reserve ⟨0, genesis⟩ log h_swaps).orders_covered r
  rw [h_log] at h_orders
  dsimp only at h_pool
  rw [h_log] at h_pool
  have h_claims := claims_covered (book := book)
    ((books_runList list h_deployment h_record).2 r h_r)
    (fun id e h => (only_recorded_deposits_credited h_deployment h_record id e h).2)
    h_pool h_orders h_once
  have h_paid : b.paidOut r = ((b.paid.map (·.1)).map fun c =>
      (c.payment book record (runList cfg record genesis list)).elim 0 (·.amountAt r)).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    show _ = (p.1.payment book record _).elim 0 _
    rw [h_owed p hp]; rfl
  rw [h_paid]
  exact Nat.le_trans (Nat.add_le_add_right
    (ExitBook.withdrawals_covered calls h_calls r) _) h_claims

end LegalKernel.Runtime
