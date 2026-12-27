-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.DealGate
import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.StepVariants

/-!
# LegalKernel.FaultProof.DealCells — a deal action and its cells

Genesis Plan §8.13.  The counterpart of `RoomCells` for deals and juries.
A step touches and looks at the deal cells its action declares, nothing
else.  So a verifier that opened those cells can run the ledger's own rule
on them (`nextDeals_congr`), and a cell it did not open has not moved
(`dealDatum_nextDeals_of_not_written`).

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Deals

/-- What the deals hold at a cell; nothing at a cell of another kind. -/
def dealDatum (s : DealState) : CellTag → CellDatum
  | .juryPool p    => .juryPool s.pools[p]?
  | .juryPlace p i => .juryPlace s.places[(p, i)]?
  | .dealCount a   => .dealCount s.counts[a]?
  | .deal d        => .deal s.deals[d]?
  | .ballot d a    => .ballot s.ballots[(d, a)]?
  | _              => .counter 0

/-- The cells the deals fill. -/
def _root_.LegalKernel.FaultProof.CellTag.isDeal : CellTag → Bool
  | .juryPool _ | .juryPlace _ _ | .dealCount _ | .deal _ | .ballot _ _ => true
  | _ => false

/-- A state's deal cells are its deals' cells. -/
theorem cellDatum_eq_dealDatum (es : ExtendedState) {t : CellTag} (h : t.isDeal = true) :
    cellDatum es t = dealDatum es.deals t := by
  cases t <;> first | rfl | cases h

/-- So states that hold the same at a cell have the same deals there. -/
theorem dealDatum_of_cellDatum {es es' : ExtendedState} {t : CellTag}
    (h : cellDatum es t = cellDatum es' t) :
    dealDatum es.deals t = dealDatum es'.deals t := by
  cases t <;> first | rfl | exact h

/-- A payment moves balances, nothing else. -/
theorem not_mem_paymentCells {t : CellTag} (p : Option (ResourceId × ActorId × Laws.Credits))
    (h_balance : ∀ r x, t ≠ .balance r x) : t ∉ paymentCells p := by
  rcases p with _ | ⟨r, payer, cs⟩
  · exact List.not_mem_nil
  · intro h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact h_balance r x rfl

/-- A deal action writes deal cells and balances, nothing else. -/
theorem not_mem_dealAction_writeCells {t : CellTag} (signer : ActorId) (a : DealAction)
    (h_deal : t.isDeal = false) (h_balance : ∀ r x, t ≠ .balance r x) :
    t ∉ DealAction.writeCells signer a := by
  refine fun h => (List.mem_append.mp h).elim (not_mem_paymentCells _ h_balance) fun h => ?_
  cases a <;> cases t <;> simp_all [DealAction.dealCells, CellTag.isDeal]

/-- And it reads deal cells only. -/
theorem not_mem_dealAction_readCells {t : CellTag} (a : DealAction) (h_deal : t.isDeal = false) :
    t ∉ DealAction.readCells a := by
  cases a <;> cases t <;> simp_all [DealAction.readCells, CellTag.isDeal]

private theorem insert_ne {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] (m : Std.TreeMap κ α cmp) {k k' : κ} (v : α) (hk : k' ≠ k) :
    (m.insert k v)[k']? = m[k']? := by
  rw [Std.TreeMap.getElem?_insert, ite_eq_right fun he => hk (Std.LawfulEqCmp.eq_of_compare he).symm]

private theorem erase_ne {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] (m : Std.TreeMap κ α cmp) {k k' : κ} (hk : k' ≠ k) :
    (m.erase k)[k']? = m[k']? := by
  rw [Std.TreeMap.getElem?_erase, ite_eq_right fun he => hk (Std.LawfulEqCmp.eq_of_compare he).symm]

/-- Opening a deal writes its own cell. -/
private theorem dealDatum_openDeal {now : Governance.Turn} {n : UInt64} {terms : DealTerms}
    {s s' : DealState} (h : s.openDeal now n terms = some s') {t : CellTag}
    (ht : t ≠ .deal (terms.payer, n)) : dealDatum s' t = dealDatum s t := by
  simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, rfl⟩ := h
  cases t <;> first
    | rfl
    | exact congrArg _ (insert_ne _ _ (by simpa using ht))

/-- **A deal action leaves the cells it does not declare alone.** -/
theorem dealDatum_apply_of_not_written {now : Governance.Turn} {signer : ActorId}
    {s s' : DealState} {a : DealAction} (h : a.apply now signer s = some s') {t : CellTag}
    (ht : t ∉ DealAction.dealCells signer a) : dealDatum s' t = dealDatum s t := by
  cases a
  case openDeal n terms =>
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    simp only [DealAction.dealCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    obtain ⟨_, _, s₁, h₁, rfl⟩ := h
    refine Eq.trans ?_ (dealDatum_openDeal h₁ ht.2)
    cases t <;> first
      | rfl
      | exact congrArg _ (insert_ne _ _ (by simpa using ht.1))
  case setPlace pool place juror =>
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def] at h
    simp only [DealAction.dealCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    obtain ⟨_, _, h⟩ := h
    split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    · obtain ⟨_, _, _, _, rfl⟩ := h
      cases t <;> first
        | rfl
        | exact congrArg _ (insert_ne _ _ (by simpa using ht))
    · obtain ⟨_, _, rfl⟩ := h
      cases t <;> first
        | rfl
        | exact congrArg _ (insert_ne _ _ (by simpa using ht))
  case close deal pool _ _ _ _ _ _ =>
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def] at h
    simp only [DealAction.dealCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    · obtain ⟨_, _, rfl⟩ := h
      cases t <;> first
        | rfl
        | exact congrArg _ (erase_ne _ (by simpa using ht))
        | exact congrArg _ (insert_ne _ _ (by simpa using ht))
    · subst h
      cases t <;> first
        | rfl
        | exact congrArg _ (erase_ne _ (by simpa using ht))
  all_goals
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    simp only [DealAction.dealCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    repeat (first | subst h | obtain ⟨_, h⟩ := h)
    all_goals
      cases t <;> first
        | rfl
        | exact congrArg _ (insert_ne _ _ (by simpa using ht))
        | exact congrArg _ (erase_ne _ (by simpa using ht))

/-- **A deal action is a function of the cells it declares**: two states
    that agree on them take it or refuse it together, and agree on them
    afterwards. -/
theorem dealDatum_apply_congr (now : Governance.Turn) (signer : ActorId) {s s' : DealState}
    (a : DealAction)
    (h : ∀ t ∈ DealAction.dealCells signer a ++ DealAction.readCells a,
      dealDatum s t = dealDatum s' t) :
    ∀ t ∈ DealAction.dealCells signer a,
      (a.apply now signer s).map (dealDatum · t) = (a.apply now signer s').map (dealDatum · t) := by
  cases a
  case setPlace pool place juror =>
    have h_pool : s.pool? pool = s'.pool? pool :=
      CellDatum.juryPool.inj (h (.juryPool pool) (by simp [DealAction.dealCells]))
    have h_place : s.place? pool place = s'.place? pool place :=
      CellDatum.juryPlace.inj (h (.juryPlace pool place) (by simp [DealAction.dealCells]))
    have h_pools : s.pools[pool]? = s'.pools[pool]? := h_pool
    simp only [DealAction.dealCells, dealDatum, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, DealAction.apply]
    rw [h_pool, h_place]
    simp [h_pools, Option.map_bind, Function.comp_def, apply_ite (Option.map _)]
  case openDeal n terms =>
    have h_count : s.count? signer = s'.count? signer :=
      CellDatum.dealCount.inj (h (.dealCount signer) (by simp [DealAction.dealCells]))
    have h_deal : s.deal? (terms.payer, n) = s'.deal? (terms.payer, n) :=
      CellDatum.deal.inj (h (.deal (terms.payer, n)) (by simp [DealAction.dealCells]))
    simp only [DealAction.dealCells, dealDatum, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, DealAction.apply, DealState.openDeal]
    rw [h_count, h_deal]
    simp [Option.map_bind, Function.comp_def, Option.bind_assoc]
  all_goals
    simp only [DealAction.dealCells, DealAction.readCells, dealDatum, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, CellDatum.juryPool.injEq, CellDatum.juryPlace.injEq,
      CellDatum.deal.injEq, CellDatum.ballot.injEq] at h ⊢
    simp [DealAction.apply, DealState.pool?, DealState.place?, DealState.deal?,
      DealState.ballot?, h, Option.map_bind, Function.comp_def, apply_ite (Option.map _)]

/-! ## The deals after any action -/

/-- **A step moves no deal cell its action does not declare.** -/
theorem dealDatum_nextDeals_of_not_written (now : Governance.Turn) (a : Action) (signer : ActorId)
    (s : DealState) {t : CellTag} (ht : t ∉ a.writeCells signer) :
    dealDatum ((nextDeals now a signer s).getD s) t = dealDatum s t := by
  cases h : nextDeals now a signer s with
  | none => rfl
  | some s' =>
    rw [Option.getD_some]
    unfold nextDeals at h
    split at h
    · exact dealDatum_apply_of_not_written h fun hm =>
        ht (List.mem_append_left _ (List.mem_append_right _ hm))
    · split at h
      · next room n terms h_payer =>
        refine dealDatum_openDeal h fun he => ht ?_
        rw [he, h_payer]
        simp [Action.writeCells, RoomAction.writeCells]
      · cases h
    · cases h; rfl

/-- **The deals after a step are a function of the cells it opens**: from
    two states that agree on them it is taken or refused together, and
    the cells it writes come out the same. -/
theorem nextDeals_congr (now : Governance.Turn) (a : Action) (signer : ActorId)
    {s s' : DealState}
    (h : ∀ t ∈ a.writeCells signer ++ a.readCells signer, dealDatum s t = dealDatum s' t) :
    (nextDeals now a signer s).isSome = (nextDeals now a signer s').isSome ∧
      ∀ t ∈ a.writeCells signer,
        dealDatum ((nextDeals now a signer s).getD s) t
          = dealDatum ((nextDeals now a signer s').getD s') t := by
  -- It suffices to look at the cells the deals' own rule writes: if one comes
  -- out the same the rule was taken in both states or in neither, and it
  -- leaves the others alone.
  have reduce (own : List CellTag) {c : CellTag} (hc : c ∈ own)
      (h_own : ∀ t ∈ a.writeCells signer, t ∉ own → ∀ s₁ s₂, nextDeals now a signer s₁ = some s₂ →
        dealDatum s₂ t = dealDatum s₁ t)
      (h_key : ∀ t ∈ own, (nextDeals now a signer s).map (dealDatum · t)
        = (nextDeals now a signer s').map (dealDatum · t)) :
      (nextDeals now a signer s).isSome = (nextDeals now a signer s').isSome ∧
        ∀ t ∈ a.writeCells signer,
          dealDatum ((nextDeals now a signer s).getD s) t
            = dealDatum ((nextDeals now a signer s').getD s') t := by
    refine ⟨by simpa using congrArg Option.isSome (h_key c hc), fun t ht => ?_⟩
    have h_t := h t (List.mem_append_left _ ht)
    by_cases hw : t ∈ own
    · have := h_key t hw
      cases h₁ : nextDeals now a signer s <;> cases h₂ : nextDeals now a signer s' <;>
        simp_all
    · have h_none := h_key c hc
      cases h₁ : nextDeals now a signer s <;> cases h₂ : nextDeals now a signer s' <;>
        simp only [h₁, h₂, Option.map_some, Option.map_none, reduceCtorEq, Option.getD_none,
          Option.getD_some] at h_none ⊢
      · exact h_t
      · rw [h_own t ht hw _ _ h₁, h_own t ht hw _ _ h₂, h_t]
  cases a with
  | deal a =>
    have h_cells : ∀ t ∈ DealAction.dealCells signer a ++ DealAction.readCells a,
        dealDatum s t = dealDatum s' t := fun t ht => h t (by
      simp only [Action.writeCells, Action.readCells, DealAction.writeCells, List.mem_append,
        List.mem_cons] at ht ⊢
      rcases ht with ht | ht
      · exact .inl (.inl (.inr ht))
      · exact .inr (.inr (.inr ht)))
    obtain ⟨c, hc⟩ : ∃ c, c ∈ DealAction.dealCells signer a := by
      cases a <;> exact ⟨_, List.mem_cons_self⟩
    exact reduce _ hc (fun t _ hw _ _ h₁ => dealDatum_apply_of_not_written h₁ hw)
      (dealDatum_apply_congr now signer a h_cells)
  | room ra =>
    rcases ra with _ | _ | _ | _ | _ | ⟨room, n, _ | _ | _ | terms⟩
    case deal =>
      by_cases h_payer : terms.payer = Governance.treasuryOf room
      · refine reduce [.deal (terms.payer, n)] List.mem_cons_self (fun t _ hw s₁ s₂ h₁ => ?_)
          fun t ht => ?_
        · simp only [nextDeals, h_payer, ite_true] at h₁
          exact dealDatum_openDeal h₁ (by simpa using hw)
        · have h_deal := h (.deal (terms.payer, n))
            (by simp [Action.writeCells, RoomAction.writeCells, h_payer])
          rw [List.mem_singleton.mp ht]
          simp only [dealDatum, CellDatum.deal.injEq] at h_deal
          simp [nextDeals, h_payer, DealState.openDeal, DealState.deal?, h_payer ▸ h_deal, dealDatum,
            Option.map_bind, Function.comp_def]
      · simp only [nextDeals, h_payer, ite_false]
        exact ⟨trivial, fun t ht => h t (List.mem_append_left _ ht)⟩
    all_goals exact ⟨rfl, fun t ht => h t (List.mem_append_left _ ht)⟩
  | _ => exact ⟨rfl, fun t ht => h t (List.mem_append_left _ ht)⟩

end FaultProof
end LegalKernel
