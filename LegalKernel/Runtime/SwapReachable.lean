-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.PolicyTables
import LegalKernel.FaultProof.BoundsReachable
import LegalKernel.Meta.Attributes
import LegalKernel.Runtime.CanonicalReachable
import LegalKernel.Swaps.Book

/-!
# LegalKernel.Runtime.SwapReachable — what holds of every run's swap rounds

Genesis Plan §8.12; design `docs/planning/swap_rounds_design.md` §5.

The guarantees are about every submission the runtime folds, from a state
without swaps, under a policy that lets nobody take from the pool's reserve
but by settling an order (`ReserveGuardedPolicy`, which the binary's table
is: `binaryTable_reserveGuarded`):

* `round_price_uniform`: a round pays all its orders at one price, which is
  within 2% of the one it started at.
* `order_gets_its_minimum`: an order is paid at least what it asked for.
* `accepted_order_settles`: once its round is over an order is paid once, or
  can be.
* `round_conserves`: the reserve holds what the pool owes, and what is left
  over is worth no less than at the start.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof (BalancesBounded balancesBounded_apply_impl)
open LegalKernel.Swaps

/-! ## Who may take from the reserve -/

/-- The action takes nothing from the pool's reserve, unless it is a swap. -/
def Action.sparesReserve (signer : ActorId) (action : Action) : Prop :=
  match action with
  | .swap _ => True
  | _ => ∀ d ∈ action.debits signer, d.2 ≠ ammReserveActor

/-- **The policy guards the reserve**: it authorises nobody to take from it
    but by a swap. -/
def ReserveGuardedPolicy (P : AuthorityPolicy) : Prop :=
  ∀ signer act, P.authorized signer act → Action.sparesReserve signer act

/-- **The binary's table guards the reserve.**  It signs nothing, every
    signer is bound to its own balance, and a room pays from its own accounts. -/
@[api] theorem binaryTable_reserveGuarded : ReserveGuardedPolicy binaryTable.toPolicy := by
  intro signer act hauth
  obtain ⟨_, _, hne, hbind⟩ := (binaryTable_authorized_iff signer act).1 hauth
  cases act with
  | swap a => trivial
  | room a | agent a =>
    intro d hd
    cases h : a.payment? with
    | none => simp [Action.debits, h] at hd
    | some p =>
      obtain ⟨r, treasury, recipient, amount⟩ := p
      simp only [Action.debits, h, Option.map_some, Option.toList_some, List.mem_singleton] at hd
      subst hd
      exact a.payment?_ne h (by decide : ammReserveActor < _)
  | deal a =>
    have hcourt : courtActor ≠ ammReserveActor := by decide
    cases a <;> simp_all [Action.sparesReserve, Action.debits, Deals.DealAction.payment?]
  | _ =>
    simp_all [signerBinding, Action.sparesReserve, Action.debits, Action.principal?,
      gasPoolActor, ammReserveActor]

/-- A deposit takes nothing from anybody. -/
private theorem sparesReserve_of_deposit {st : LedgerAction} (h : st.depositId?.isSome = true) :
    Action.sparesReserve st.signer st.action := by
  unfold LedgerAction.depositId? at h
  cases h_a : st.action <;> rw [h_a] at h <;>
    first | (simp [Action.sparesReserve, Action.debits]; done) | cases h

/-! ## One step -/

/-- The swap actions among a run's, each with the account it is for. -/
def swapLog (log : List LedgerAction) : SwapLog :=
  log.filterMap fun st => st.action.swap? st.signer

/-- An order for somebody is paid like their own. -/
private theorem toTransition_of_swap? {action : Action} {signer account : ActorId} {a : SwapAction}
    (h : action.swap? signer = some (account, a)) :
    action.toTransition signer = Laws.transfer (a.payment account).1 (a.payment account).2.1
      (a.payment account).2.2.1 (a.payment account).2.2.2 := by
  unfold Action.swap? at h
  split at h <;> cases h <;> rfl

/-- A payment that goes through moves its amount between two accounts and
    touches no other cell. -/
private theorem transfer_moves {s : State} {r : ResourceId} {source to : ActorId} {amount : Amount}
    (h : (Laws.transfer r source to amount).pre s) (hne : source ≠ to) :
    let s' := step_impl s (Laws.transfer r source to amount)
    getBalance s' r source + amount = getBalance s r source ∧
      getBalance s' r to = getBalance s r to + amount ∧
      ∀ r', r' ≠ r → ∀ a, getBalance s' r' a = getBalance s r' a := by
  have h_le : amount ≤ getBalance s r source := h.1
  dsimp only
  unfold step_impl
  rw [ite_eq_left h]
  simp only [Laws.transfer]
  refine ⟨?_, ?_, fun r' hr a => ?_⟩
  · rw [getBalance_setBalance_other _ _ _ _ _ _ (.inr hne.symm), getBalance_setBalance_same]
    exact Nat.sub_add_cancel h_le
  · rw [getBalance_setBalance_same, getBalance_setBalance_other _ _ _ _ _ _ (.inr hne)]
  · rw [getBalance_setBalance_other _ _ _ _ _ _ (.inl hr.symm),
      getBalance_setBalance_other _ _ _ _ _ _ (.inl hr.symm)]

/-- **An accepted step keeps the books**, with its swap action, if it is one,
    in the log. -/
private theorem runtimeStep_tracked {cfg : RuntimeConfig} (hguard : ReserveGuardedPolicy cfg.policy)
    {es es' : ExtendedState} {idx : Nat} {st : LedgerAction}
    (hok : runtimeStep cfg es idx st = .ok es') {floor : Nat} {L : SwapLog}
    (h : Tracked floor L es.swaps (reserveOf es.base)) :
    Tracked floor (L ++ swapLog [st]) es'.swaps (reserveOf es'.base) := by
  obtain ⟨hbase, _, _, _, _, _, _, hs, _⟩ := runtimeStep_fields cfg es es' idx st hok
  obtain ⟨hadm, _⟩ := (runtimeStep_ok_iff cfg es es' idx st).1 hok
  obtain ⟨action, signer, origin⟩ := st
  unfold nextSwaps at hs
  have h_log : swapLog [⟨action, signer, origin⟩] = (action.swap? signer).toList := by
    unfold swapLog; cases h : action.swap? signer <;> simp [h]
  rw [h_log]
  cases h_swap : action.swap? signer with
  | some s =>
    obtain ⟨account, a⟩ := s
    have hpre := hadm.1.2.2.1
    dsimp only at hpre hs hbase
    rw [toTransition_of_swap? h_swap] at hpre hbase
    rw [h_swap] at hs
    refine h.step (now := Governance.turnOf idx) (signer := account) hs ?_
    have h_account : (a.payment account).2.1 ≠ (a.payment account).2.2.1 := by
      cases a <;>
        simp only [SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
          guard_eq_some] at hs
      · obtain ⟨_, ⟨_, _, h_signer⟩, _⟩ := hs; exact h_signer
      · obtain ⟨_, ⟨_, h_payee⟩, _⟩ := hs; exact Ne.symm h_payee
    obtain ⟨h_from, h_to, h_rest⟩ := transfer_moves hpre h_account
    unfold reserveOf
    rw [hbase]
    cases a with
    | order n r q m => exact ⟨h_to, fun r' hr => h_rest r' hr _⟩
    | settle n r x out => exact ⟨h_from, fun r' hr => h_rest r' hr _⟩
  | none =>
    dsimp only at hs
    rw [h_swap] at hs
    rw [← Option.some.inj hs, Option.toList_none, List.append_nil]
    refine h.gift fun r => ?_
    unfold reserveOf
    rw [hbase]
    refine balance_nondecreasing_of_not_debited _ _ _ _ _ fun hd => ?_
    have h_spares : Action.sparesReserve signer action :=
      hadm.authorized_or_deposit.elim (hguard _ _) sparesReserve_of_deposit
    unfold Action.sparesReserve at h_spares
    split at h_spares
    · cases h_swap
    · exact h_spares _ hd rfl

/-! ## Any run -/

/-- **A run keeps the books.** -/
theorem runtimeFold_tracked (cfg : RuntimeConfig) (hguard : ReserveGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.swaps = .empty) :
    Tracked (reserveOf p.state.base 0 * reserveOf p.state.base 1)
      (swapLog (runtimeFoldLogged cfg p log)) (runtimeFold cfg p log).state.swaps
      (reserveOf (runtimeFold cfg p log).state.base) := by
  have h := runtimeFold_induction (cfg := cfg)
    (motive := fun p q logged => ∀ floor L, Tracked floor L p.state.swaps (reserveOf p.state.base) →
      Tracked floor (L ++ swapLog logged) q.state.swaps (reserveOf q.state.base))
    (fun _ _ L h => by rw [swapLog, List.filterMap_nil, List.append_nil]; exact h)
    (fun p pos st es' q logged _ hok ih floor L h => by
      have := ih floor _ (runtimeStep_tracked hguard hok h)
      rwa [List.append_assoc, swapLog, swapLog, ← List.filterMap_append, List.singleton_append]
        at this)
    p log _ [] (.inl ⟨rfl, h_empty, Nat.le_refl _⟩)
  rwa [List.nil_append] at h

/-- Every balance stays under the ceiling along a run. -/
private theorem runtimeFold_bounded (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (h : BalancesBounded p.state) :
    BalancesBounded (runtimeFold cfg p log).state := by
  refine runtimeFold_induction (cfg := cfg)
    (motive := fun p q _ => BalancesBounded p.state → BalancesBounded q.state)
    (fun _ h => h) (fun p pos st es' q logged _ hok ih h => ih ?_) p log h
  obtain ⟨hadm, _⟩ := (runtimeStep_ok_iff cfg p.state es' pos st).1 hok
  have hpre : (Action.toTransition st.action st.signer).pre p.state.base := hadm.1.2.2.1
  intro r a
  rw [(runtimeStep_fields cfg p.state es' pos st hok).1]
  unfold step_impl
  rw [ite_eq_left hpre]
  exact balancesBounded_apply_impl st.action st.signer p.state.base h hpre r a

/-- **One price for a round.**  After any run from a state without swaps,
    each round `n` has one set of totals `R`: it took what its orders paid
    in, its price is inside the band if it took an order, and every
    settlement of it paid exactly what `R` gives for the account's orders.
    Strategy: `R` is the round the books hold (`runtimeFold_tracked`). -/
@[headline "SR" "One price for a round, inside the band"]
theorem round_price_uniform (cfg : RuntimeConfig) (hguard : ReserveGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.swaps = .empty)
    (n : RoundId) :
    let L := swapLog (runtimeFoldLogged cfg p log)
    ∃ R : Round, R.tx = L.taken n 0 ∧ R.ty = L.taken n 1 ∧
      (∀ r a, L.Ordered ((n, r), a) → R.sound) ∧
      ∀ r a out, (((n, r), a), out) ∈ L.settled → out = R.out r (L.paidInto ((n, r), a)) := by
  rcases runtimeFold_tracked cfg hguard p log h_empty with ⟨hL, _, _⟩ | ⟨R, _, _, hb⟩
  · dsimp only
    rw [hL]
    refine ⟨.zero, rfl, rfl, fun r a h => ?_, fun r a out h => ?_⟩
    · obtain ⟨_, _, h⟩ := h; cases h
    · cases h
  · exact ⟨R n, (hb.totals n).1, (hb.totals n).2, fun r a h => (hb.ordered _ h).1,
      fun r a out h => (hb.paid _ out h).2.1⟩

/-- **An order gets its minimum.**  After any run from a state without
    swaps, a settlement paid at least the sum of what the account's orders
    asked for.  Strategy: each asked for no more than the worst price in the
    band gives (`Round.least`), and the round's price is in the band. -/
@[headline "SR" "An order gets its minimum"]
theorem order_gets_its_minimum (cfg : RuntimeConfig) (hguard : ReserveGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.swaps = .empty) :
    let L := swapLog (runtimeFoldLogged cfg p log)
    ∀ k out, (k, out) ∈ L.settled → L.asked k ≤ out := by
  intro L k out hk
  rcases runtimeFold_tracked cfg hguard p log h_empty with ⟨hL, _, _⟩ | ⟨R, _, _, hb⟩
  · rw [show L = [] from hL] at hk; cases hk
  · obtain ⟨h_ord, rfl, _⟩ := hb.paid k out hk
    exact Nat.le_trans (hb.minimum k) ((R k.1.1).least_le_out (hb.ordered k h_ord).1 _ _)

/-- **An accepted order settles, once.**  After any run from a state without
    swaps, no order was settled twice; and an order not settled yet can be in
    any turn after its round, by anybody: the settlement applies for some
    amount, which is not nothing and which the reserve holds.  Strategy: the
    books hold what every unpaid order gets (`Tracked.can_settle`). -/
@[headline "SR" "An accepted order settles, once"]
theorem accepted_order_settles (cfg : RuntimeConfig) (hguard : ReserveGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.swaps = .empty)
    (h_bounded : BalancesBounded p.state) :
    let L := swapLog (runtimeFoldLogged cfg p log)
    let q := (runtimeFold cfg p log).state
    (L.settled.map Prod.fst).Nodup ∧
      ∀ k, L.Ordered k → (∀ out, (k, out) ∉ L.settled) →
        ∀ now signer, k.1.1 < roundOf now → ∃ out,
          (nextSwaps now (.swap (.settle k.1.1 k.1.2 k.2 out)) signer q.base q.swaps).isSome ∧
            0 < out ∧ out ≤ reserveOf q.base (paidIn k.1.2) := by
  intro L q
  have h := runtimeFold_tracked cfg hguard p log h_empty
  refine ⟨?_, fun k h_ord h_unpaid now signer h_over => ?_⟩
  · rcases h with ⟨hL, _, _⟩ | ⟨_, _, _, hb⟩
    · rw [show L = [] from hL]; exact List.nodup_nil
    · exact hb.once
  · obtain ⟨out, s', h_apply, h_pos, h_le⟩ := h.can_settle
      (fun r => runtimeFold_bounded cfg p log h_bounded r _) h_ord h_unpaid h_over signer
    exact ⟨out, Option.isSome_iff_exists.mpr ⟨s', h_apply⟩, h_pos, h_le⟩

/-- **Swaps cost the pool nothing.**  After any run from a state without
    swaps, the reserve holds what the pool owes, and the product of what is
    left over is no less than the product of the reserves at the start: every
    payment rounds in the pool's favour and the fee stays in it.  Strategy:
    `Round.product_le` for each round, carried by the books. -/
@[headline "SR" "Swaps cost the pool nothing"]
theorem round_conserves (cfg : RuntimeConfig) (hguard : ReserveGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.swaps = .empty) :
    let q := (runtimeFold cfg p log).state
    q.swaps.owes 0 ≤ reserveOf q.base 0 ∧ q.swaps.owes 1 ≤ reserveOf q.base 1 ∧
      reserveOf p.state.base 0 * reserveOf p.state.base 1 ≤
        (reserveOf q.base 0 - q.swaps.owes 0) * (reserveOf q.base 1 - q.swaps.owes 1) :=
  (runtimeFold_tracked cfg hguard p log h_empty).solvent

end Runtime
end LegalKernel
