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
A step touches and looks at the records its action declares, nothing
else.  So a verifier that opened those cells can run the ledger's own rule
on them (`nextDeals_congr`), and a cell it did not open has not moved
(`get_nextDeals_of_not_written`).

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Deals

/-- The records of a state that has these deals. -/
abbrev ofDeals (s : DealState) : Records := { deals := s }

/-- A payment moves balances, nothing else. -/
theorem not_mem_paymentCells {t : CellTag} (p : Option (ResourceId × ActorId × Laws.Credits))
    (h_balance : ∀ r x, t ≠ .balance r x) : t ∉ paymentCells p := by
  rcases p with _ | ⟨r, payer, cs⟩
  · exact List.not_mem_nil
  · intro h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact h_balance r x rfl

/-- A deal action writes records and balances, nothing else. -/
theorem not_mem_dealAction_writeCells {t : CellTag} (signer : ActorId) (a : DealAction)
    (h_record : ∀ k, t ≠ .record k) (h_balance : ∀ r x, t ≠ .balance r x) :
    t ∉ DealAction.writeCells signer a := by
  refine fun h => (List.mem_append.mp h).elim (not_mem_paymentCells _ h_balance) fun h => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
  exact h_record k rfl

/-- Opening a deal writes its own record. -/
private theorem get_openDeal {now : Governance.Turn} {n : UInt64} {terms : DealTerms}
    {s s' : DealState} (h : s.openDeal now n terms = some s') {k : RecordKey}
    (hk : k ≠ .deal (terms.payer, n)) : (ofDeals s').get k = (ofDeals s).get k := by
  simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  cases k <;> first
    | rfl
    | exact Records.insert_ne _ _ (by simpa using hk)

/-- **A deal action leaves the records it does not declare alone.** -/
theorem get_apply_of_not_written {now : Governance.Turn} {signer : ActorId}
    {s s' : DealState} {a : DealAction} (h : a.apply now signer s = some s') {k : RecordKey}
    (hk : k ∉ DealAction.writes signer a) : (ofDeals s').get k = (ofDeals s).get k := by
  cases a
  case openDeal n terms =>
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    simp only [DealAction.writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨_, _, s₁, h₁, rfl⟩ := h
    refine Eq.trans ?_ (get_openDeal h₁ hk.2)
    cases k <;> first
      | rfl
      | exact Records.insert_ne _ _ (by simpa using hk.1)
  all_goals
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    simp only [DealAction.writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    repeat' first
      | subst h
      | obtain ⟨_, h⟩ := h
      | (split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h)
    all_goals
      cases k <;> first
        | rfl
        | exact Records.insert_ne _ _ (by simpa using hk)
        | exact Records.erase_ne _ (by simpa using hk)

/-- **A deal action is a function of the records it declares**: two states
    that agree on them take it or refuse it together, and agree on them
    afterwards. -/
theorem get_apply_congr (now : Governance.Turn) (signer : ActorId) {s s' : DealState}
    (a : DealAction)
    (h : ∀ k ∈ DealAction.writes signer a ++ DealAction.reads a,
      (ofDeals s).get k = (ofDeals s').get k) :
    ∀ k ∈ DealAction.writes signer a,
      (a.apply now signer s).map (fun t => (ofDeals t).get k)
        = (a.apply now signer s').map (fun t => (ofDeals t).get k) := by
  cases a <;>
    simp only [DealAction.writes, DealAction.reads, Records.get, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h ⊢ <;>
    simp [DealAction.apply, DealState.openDeal, DealState.pool?, DealState.place?,
      DealState.count?, DealState.deal?, DealState.ballot?, h, Option.map_bind, Function.comp_def,
      Option.bind_assoc, apply_ite (Option.map _)]
  -- What is left are two ways to decide whether a deal is there.
  case openDeal => constructor <;> congr

/-! ## The deals after any action -/

/-- **A step moves no record of a deal that its action does not declare.** -/
theorem get_nextDeals_of_not_written (now : Governance.Turn) (a : Action) (signer : ActorId)
    (s : DealState) {k : RecordKey} (hk : .record k ∉ a.writeCells signer) :
    (ofDeals ((nextDeals now a signer s).getD s)).get k = (ofDeals s).get k := by
  cases h : nextDeals now a signer s with
  | none => rfl
  | some s' =>
    rw [Option.getD_some]
    unfold nextDeals at h
    split at h
    · exact get_apply_of_not_written h fun hm =>
        hk (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hm)))
    · split at h
      · next room n terms h_payer =>
        refine get_openDeal h fun he => hk ?_
        rw [he, h_payer]
        simp [Action.writeCells, RoomAction.writeCells]
      · cases h
    · cases h; rfl

/-- Opening a deal with terms that fit keeps the records fitting. -/
private theorem fit_openDeal {now : Governance.Turn} {n : UInt64} {t : DealTerms}
    {s s' : DealState} (ht : Encoding.DealTerms.fieldsBounded t) (h : s.openDeal now n t = some s')
    (hs : (ofDeals s).Fit) : (ofDeals s').Fit := by
  simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact hs.insert (.deal (t.payer, n)) rfl ⟨ht, nofun, nofun⟩

/-- **A step's records fit their encodings** if those before it did. -/
theorem fit_nextDeals {now : Governance.Turn} {a : Action} {signer : ActorId} {s s' : DealState}
    (hb : Encoding.Action.fieldsBounded a) (h : nextDeals now a signer s = some s')
    (hs : (ofDeals s).Fit) : (ofDeals s').Fit := by
  unfold nextDeals at h
  split at h
  · next a =>
    have old {id : DealId} {d : Deal} (h : s.deal? id = some d) : Encoding.Deal.fieldsBounded d :=
      hs.at (k := .deal id) d h
    cases a <;>
      simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
        guard_eq_some, Option.pure_def, Option.some.injEq] at h
    case openPool pool _ _ =>
      obtain ⟨_, _, rfl⟩ := h
      exact hs.insert (.juryPool pool) rfl hb
    case setPlace pool place _ =>
      obtain ⟨p, h₀, h⟩ := h
      split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      · obtain ⟨_, _, h⟩ := h
        split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        · subst h; exact hs.insert (.juryPlace pool place) rfl ⟨⟩
        · obtain ⟨_, _, rfl⟩ := h; exact hs.insert (.juryPlace pool place) rfl ⟨⟩
      · obtain ⟨_, _, rfl⟩ := h
        have hp : Encoding.JuryPool.fieldsBounded p := hs.at (k := .juryPool pool) p h₀
        exact Records.Fit.insert (hs.insert (.juryPool pool) (x := { p with places := place + 1 })
          rfl hp) (.juryPlace pool place) rfl ⟨⟩
    case openDeal =>
      obtain ⟨_, _, s₁, h₁, rfl⟩ := h
      exact (fit_openDeal hb h₁ hs).insert (.dealCount signer) rfl ⟨⟩
    case accept id =>
      obtain ⟨d, h₀, _, _, rfl⟩ := h
      exact hs.insert (.deal id) rfl (have := old h₀; this)
    case offer id _ _ _ _ =>
      obtain ⟨d, h₀, side, _, _, ⟨_, _, _, hshare, _⟩, rfl⟩ := h
      have hfit := old h₀
      have hx := Nat.lt_of_le_of_lt hshare hfit.1.2.1
      refine hs.insert (.deal id) rfl ?_
      unfold Deal.afterOffer
      cases side <;> dsimp only <;> (repeat' split) <;>
        first
          | exact ⟨hfit.1, by rintro _ ⟨⟩; exact hx, hfit.2.2⟩
          | exact ⟨hfit.1, hfit.2.1, by rintro _ ⟨⟩; exact hx⟩
    case ballot id _ _ _ _ _ _ _ _ _ =>
      obtain ⟨d, h₀, _, _, _, _, _, _, rfl⟩ := h
      refine (hs.insert (.deal id) rfl ?_).insert (.ballot id signer) rfl ⟨⟩
      unfold Deal.afterBallot
      have := old h₀
      split <;> exact this
    case appeal id _ _ =>
      obtain ⟨d, h₀, _, _, _, _, _, _, _, _, rfl⟩ := h
      exact hs.insert (.deal id) rfl (have := old h₀; this)
    case close id _ _ _ _ _ _ =>
      obtain ⟨d, _, _, _, _, _, rfl⟩ := h
      exact hs.set (k := .deal id) (v := none) nofun
  · split at h
    · exact fit_openDeal hb h hs
    · cases h
  · cases h; exact hs

/-- **The deals after a step are a function of the cells it opens**: from
    two states that agree on them it is taken or refused together, and
    the records it writes come out the same. -/
theorem nextDeals_congr (now : Governance.Turn) (a : Action) (signer : ActorId)
    {s s' : DealState}
    (h : ∀ k, .record k ∈ a.writeCells signer ++ a.readCells signer →
      (ofDeals s).get k = (ofDeals s').get k) :
    (nextDeals now a signer s).isSome = (nextDeals now a signer s').isSome ∧
      ∀ k, .record k ∈ a.writeCells signer →
        (ofDeals ((nextDeals now a signer s).getD s)).get k
          = (ofDeals ((nextDeals now a signer s').getD s')).get k := by
  -- The shared lemma, read on the deals alone.
  have reduce (own : List RecordKey) {c : RecordKey} (hc : c ∈ own)
      (h_own : ∀ s t, nextDeals now a signer s = some t → ∀ k, k ∉ own →
        (ofDeals t).get k = (ofDeals s).get k)
      (h_key : ∀ k ∈ own, (nextDeals now a signer s).map (fun t => (ofDeals t).get k)
        = (nextDeals now a signer s').map (fun t => (ofDeals t).get k)) := by
    have := Records.getD_congr (s := ofDeals s) (s' := ofDeals s')
      (n := (nextDeals now a signer s).map ofDeals) (n' := (nextDeals now a signer s').map ofDeals)
      (cells := fun k => .record k ∈ a.writeCells signer)
      (fun k hk => h k (List.mem_append_left _ hk)) own hc
      (fun _ ht => by obtain ⟨t, h₁, rfl⟩ := Option.map_eq_some_iff.mp ht; exact h_own s t h₁)
      (fun _ ht => by obtain ⟨t, h₁, rfl⟩ := Option.map_eq_some_iff.mp ht; exact h_own s' t h₁)
      (by simpa [Function.comp_def] using h_key)
    simpa using this
  have rest := fun k (hk : .record k ∈ a.writeCells signer) => h k (List.mem_append_left _ hk)
  cases a with
  | deal a =>
    obtain ⟨c, hc⟩ : ∃ c, c ∈ DealAction.writes signer a := by
      cases a <;> exact ⟨_, List.mem_cons_self⟩
    refine reduce _ hc (fun _ _ h₁ _ hw => get_apply_of_not_written h₁ hw)
      (get_apply_congr now signer a fun k hk => h k ?_)
    have : CellTag.record k ∈ (DealAction.writes signer a ++ DealAction.reads a).map .record :=
      List.mem_map_of_mem hk
    simp only [Action.writeCells, Action.readCells, DealAction.writeCells, List.mem_append,
      List.mem_cons, List.map_append] at this ⊢
    rcases this with h | h <;> simp [h]
  | room ra =>
    rcases ra with _ | _ | _ | _ | _ | ⟨room, n, _ | _ | _ | terms⟩
    case deal =>
      by_cases h_payer : terms.payer = Governance.treasuryOf room
      · refine reduce [.deal (terms.payer, n)] List.mem_cons_self (fun s₁ s₂ h₁ k hw => ?_)
          fun k hk => ?_
        · simp only [nextDeals, h_payer, ite_true] at h₁
          exact get_openDeal h₁ (by simpa using hw)
        · have h_deal := h (.deal (terms.payer, n))
            (by simp [Action.writeCells, RoomAction.writeCells, h_payer])
          have h_pool := h (.juryPool terms.pool) (by simp [Action.readCells, RoomAction.readCells])
          rw [List.mem_singleton.mp hk]
          simp only [Records.get] at h_deal h_pool
          simp [nextDeals, h_payer, DealState.openDeal, DealState.deal?, DealState.pool?,
            h_payer ▸ h_deal, h_pool, Records.get, Option.map_bind, Function.comp_def]
      · simp only [nextDeals, h_payer, ite_false]
        exact ⟨trivial, rest⟩
    all_goals exact ⟨rfl, rest⟩
  | _ => exact ⟨rfl, rest⟩

end FaultProof
end LegalKernel
