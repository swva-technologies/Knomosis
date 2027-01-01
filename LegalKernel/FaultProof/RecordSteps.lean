-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.RecordGate
import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.StepVariants

/-!
# LegalKernel.FaultProof.RecordSteps — an action and the records it opens

Genesis Plan §8.11 to §8.13.  An action on a room, a swap round or a deal
touches and looks at the records it declares, nothing else.  So a verifier that
opened those cells can run the ledger's own rules on them
(`Records.after_congr`), and a cell it did not open has not moved
(`Records.get_after_of_not_written`).  Each family has two lemmas about its own
rule; what follows from them is said once, for all of them.

This module is not part of the trusted computing base.
-/

namespace LegalKernel

open LegalKernel.FaultProof

/-! ## Which cells an action names -/

namespace FaultProof

open LegalKernel.Authority

/-- A room action writes records and balances, nothing else. -/
theorem not_mem_roomAction_writeCells {t : CellTag} (signer : ActorId) (a : Governance.RoomAction)
    (h_record : ∀ k, t ≠ .record k) (h_balance : ∀ r x, t ≠ .balance r x) :
    t ∉ RoomAction.writeCells signer a := by
  rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;> simp [RoomAction.writeCells, *]

/-- And it reads records only. -/
theorem not_mem_roomAction_readCells {t : CellTag} (signer : ActorId) (a : Governance.RoomAction)
    (h_record : ∀ k, t ≠ .record k) : t ∉ RoomAction.readCells signer a := by
  rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;> simp [RoomAction.readCells, *]

/-- A swap action writes records and balances, nothing else. -/
theorem not_mem_swapAction_writeCells {t : CellTag} (signer : ActorId) (a : Swaps.SwapAction)
    (h_record : ∀ k, t ≠ .record k) (h_balance : ∀ r x, t ≠ .balance r x) :
    t ∉ SwapAction.writeCells signer a := by
  cases a <;> simp [SwapAction.writeCells, *]

/-- A swap action's extra reads are balances. -/
theorem not_mem_swapAction_readCells {t : CellTag} (a : Swaps.SwapAction)
    (h_balance : ∀ r x, t ≠ .balance r x) : t ∉ SwapAction.readCells a := by
  cases a <;> simp [SwapAction.readCells, *]

/-- A payment moves balances, nothing else. -/
theorem not_mem_paymentCells {t : CellTag} (p : Option (ResourceId × ActorId × Laws.Credits))
    (h_balance : ∀ r x, t ≠ .balance r x) : t ∉ paymentCells p := by
  rcases p with _ | ⟨r, payer, cs⟩
  · exact List.not_mem_nil
  · intro h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact h_balance r x rfl

/-- A deal action writes records and balances, nothing else. -/
theorem not_mem_dealAction_writeCells {t : CellTag} (signer : ActorId) (a : Deals.DealAction)
    (h_record : ∀ k, t ≠ .record k) (h_balance : ∀ r x, t ≠ .balance r x) :
    t ∉ DealAction.writeCells signer a := by
  refine fun h => (List.mem_append.mp h).elim (not_mem_paymentCells _ h_balance) fun h => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
  exact h_record k rfl

/-- Where two states agree, they hold the same record. -/
theorem get_of_cellDatum {es es' : ExtendedState} {k : RecordKey}
    (h : cellDatum es (.record k) = cellDatum es' (.record k)) :
    es.records.get k = es'.records.get k := CellDatum.record_inj h

end FaultProof

namespace Authority.Records

open LegalKernel.Governance LegalKernel.Swaps LegalKernel.Deals

/-! ## Rooms -/

/-- **A room action leaves the records it does not declare alone.** -/
private theorem get_room_of_not_written {now : Turn} {signer : ActorId} {s : Records}
    {g : GovernanceState} {a : RoomAction} (h : a.apply now signer s.governance = some g)
    {k : RecordKey} (hk : .record k ∉ RoomAction.writeCells signer a) :
    ({ s with governance := g } : Records).get k = s.get k := by
  rcases a with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩
  all_goals
    simp only [RoomAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard,
      Option.pure_def, Option.some.injEq] at h
    simp only [RoomAction.writeCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    repeat (first | subst h | obtain ⟨_, h⟩ := h)
    cases k <;> first
      | rfl
      | exact insert_ne _ _ (by simpa using hk)
      | exact erase_ne _ (by simpa using hk)

/-- **A room action is a function of the records it declares.** -/
private theorem get_room_congr (now : Turn) (signer : ActorId) {s s' : Records} (a : RoomAction)
    (h : ∀ k, .record k ∈ RoomAction.writeCells signer a ++ RoomAction.readCells signer a →
      s.get k = s'.get k) :
    ∀ k, .record k ∈ RoomAction.writeCells signer a →
      (a.apply now signer s.governance).map (fun g => ({ s with governance := g } : Records).get k)
        = (a.apply now signer s'.governance).map fun g => ({ s' with governance := g } : Records).get k := by
  rcases a with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;>
    simp only [RoomAction.writeCells, RoomAction.readCells, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
      CellTag.record.injEq, reduceCtorEq, false_or, forall_eq_or_imp, forall_eq, Records.get] at h ⊢ <;>
    simp [RoomAction.apply, GovernanceState.room?, GovernanceState.role?,
      GovernanceState.proposal?, GovernanceState.vote?, h, Option.map_bind, Function.comp_def]

/-! ## Swap rounds -/

/-- **A swap action leaves the records it does not declare alone.** -/
private theorem get_swap_of_not_written {now : Turn} {signer : ActorId}
    {reserve : ResourceId → Amount} {s : Records} {w : SwapState} {a : SwapAction}
    (h : a.apply now signer reserve s.swaps = some w) {k : RecordKey}
    (hk : .record k ∉ SwapAction.writeCells signer a) :
    ({ s with swaps := w } : Records).get k = s.get k := by
  cases a
  all_goals
    simp only [SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard,
      Option.pure_def, Option.some.injEq] at h
    simp only [SwapAction.writeCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    repeat (first | subst h | obtain ⟨_, h⟩ := h)
    cases k <;> first
      | rfl
      | (exfalso; simp at hk; done)
      | exact insert_ne _ _ (by simpa using hk)
      | exact erase_ne _ (by simpa using hk)
      | (dsimp only [Records.get]
         split
         · exact erase_ne _ (by simpa using hk)
         · exact insert_ne _ _ (by simpa using hk))

/-- **A swap action is a function of the records it declares**, over reserves
    that agree where it looks. -/
private theorem get_swap_congr (now : Turn) (signer : ActorId)
    {reserve reserve' : ResourceId → Amount} {s s' : Records} (a : SwapAction)
    (h : ∀ k, .record k ∈ SwapAction.writeCells signer a → s.get k = s'.get k)
    (h_reserve : ∀ r, CellTag.balance r Bridge.ammReserveActor ∈
      SwapAction.writeCells signer a ++ SwapAction.readCells a → reserve r = reserve' r) :
    ∀ k, .record k ∈ SwapAction.writeCells signer a →
      (a.apply now signer reserve s.swaps).map (fun w => ({ s with swaps := w } : Records).get k)
        = (a.apply now signer reserve' s'.swaps).map fun w => ({ s' with swaps := w } : Records).get k := by
  cases a with
  | order n r q m =>
    by_cases hr : r = 0 ∨ r = 1
    · have h0 : reserve 0 = reserve' 0 := h_reserve 0 (by
        rcases hr with rfl | rfl <;> simp [SwapAction.writeCells, SwapAction.readCells, paidIn])
      have h1 : reserve 1 = reserve' 1 := h_reserve 1 (by
        rcases hr with rfl | rfl <;> simp [SwapAction.writeCells, SwapAction.readCells, paidIn])
      simp only [SwapAction.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.record.injEq, reduceCtorEq, false_or, forall_eq_or_imp, forall_eq, Records.get] at h ⊢
      have h_run : s.swaps.runRound n reserve = s'.swaps.runRound n reserve' := by
        unfold SwapState.runRound Pool.start; rw [h.1, h0, h1]
      simp [SwapAction.apply, h_run, SwapState.round?, SwapState.order?, h.2.1, h.2.2,
        Option.map_bind, Function.comp_def]
      exact ⟨rfl, rfl, rfl⟩
    · intro t _
      simp only [SwapAction.apply, hr, false_and, and_false, guard, ite_false]
      rfl
  | settle n r x o =>
    simp only [SwapAction.writeCells, List.mem_cons, List.not_mem_nil, or_false,
      CellTag.record.injEq, reduceCtorEq, false_or, forall_eq_or_imp, forall_eq, Records.get] at h ⊢
    simp [SwapAction.apply, SwapState.round?, SwapState.order?, h, Option.map_bind,
      Function.comp_def, apply_ite (fun m : Std.TreeMap RoundId RoundRecord compare => m[n]?)]

/-! ## Deals -/

/-- Opening a deal writes its own record. -/
private theorem get_openDeal {now : Turn} {n : UInt64} {terms : DealTerms}
    {s : Records} {d : DealState} (h : s.deals.openDeal now n terms = some d) {k : RecordKey}
    (hk : k ≠ .deal (terms.payer, n)) : ({ s with deals := d } : Records).get k = s.get k := by
  simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  cases k <;> first
    | rfl
    | exact insert_ne _ _ (by simpa using hk)

/-- **A deal action leaves the records it does not declare alone.** -/
private theorem get_deal_of_not_written {now : Turn} {signer : ActorId} {s : Records}
    {d : DealState} {a : DealAction} (h : a.apply now signer s.deals = some d) {k : RecordKey}
    (hk : k ∉ DealAction.writes signer a) : ({ s with deals := d } : Records).get k = s.get k := by
  cases a
  case openDeal n terms =>
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    simp only [DealAction.writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨_, _, s₁, h₁, rfl⟩ := h
    refine Eq.trans ?_ (get_openDeal (s := s) h₁ hk.2)
    cases k <;> first
      | rfl
      | exact insert_ne _ _ (by simpa using hk.1)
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
        | exact insert_ne _ _ (by simpa using hk)
        | exact erase_ne _ (by simpa using hk)

/-- **A deal action is a function of the records it declares.** -/
private theorem get_deal_congr (now : Turn) (signer : ActorId) {s s' : Records} (a : DealAction)
    (h : ∀ k ∈ DealAction.writes signer a ++ DealAction.reads a, s.get k = s'.get k) :
    ∀ k ∈ DealAction.writes signer a,
      (a.apply now signer s.deals).map (fun d => ({ s with deals := d } : Records).get k)
        = (a.apply now signer s'.deals).map fun d => ({ s' with deals := d } : Records).get k := by
  cases a <;>
    simp only [DealAction.writes, DealAction.reads, Records.get, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h ⊢ <;>
    simp [DealAction.apply, DealState.openDeal, DealState.pool?, DealState.place?,
      DealState.count?, DealState.deal?, DealState.ballot?, h, Option.map_bind, Function.comp_def,
      Option.bind_assoc, apply_ite (Option.map _)]
  -- What is left are two ways to decide whether a deal is there.
  case openDeal => constructor <;> congr

/-! ## All of them -/

/-- A state's part that an action does not touch, and one that it does, seen
    at a record. -/
private theorem get_getD {α : Type} {s : Records} {f : α → Records} {n : Option α} {x : α}
    (h_x : f x = s) {k : RecordKey} (h : ∀ y, n = some y → (f y).get k = s.get k) :
    (f (n.getD x)).get k = s.get k := by
  cases n with
  | none => rw [Option.getD_none, h_x]
  | some y => exact h y rfl

/-- **A step moves no record that its action does not declare.** -/
theorem get_after_of_not_written (now : Turn) (a : Action) (signer : ActorId) (base : State)
    (s : Records) {k : RecordKey} (hk : .record k ∉ a.writeCells signer) :
    (s.after now a signer base).get k = s.get k := by
  have h_rooms := get_getD (s := s) (f := ({ s with governance := · }))
    (n := nextGovernance now a signer s.governance) rfl (k := k) fun g h => by
      cases a with
      | room ra => exact get_room_of_not_written h fun hm => hk (List.mem_append_left _ hm)
      | _ => simp only [nextGovernance] at h; split at h <;> cases h; rfl
  have h_swaps := get_getD (s := s) (f := ({ s with swaps := · }))
    (n := nextSwaps now a signer base s.swaps) rfl (k := k) fun w h => by
      cases a with
      | swap sa => exact get_swap_of_not_written h fun hm => hk (List.mem_append_left _ hm)
      | _ => cases h; rfl
  have h_deals := get_getD (s := s) (f := ({ s with deals := · }))
    (n := nextDeals now a signer s.deals) rfl (k := k) fun d h => by
      unfold nextDeals at h
      split at h
      · exact get_deal_of_not_written h fun hm =>
          hk (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hm)))
      · split at h
        · next room n terms h_payer =>
          refine get_openDeal h fun he => hk ?_
          rw [he, h_payer]
          simp [Action.writeCells, RoomAction.writeCells]
        · cases h
      · cases h; rfl
  cases k <;> first | exact h_rooms | exact h_swaps | exact h_deals

/-- One rule of two states: taken or refused together, and the same at a
    record afterwards. -/
private theorem rule_congr {α : Type} {s s' : Records} {f f' : α → Records} {n n' : Option α}
    {x x' : α} (h_x : f x = s) (h_x' : f' x' = s') {cells : RecordKey → Prop}
    (h : ∀ k, cells k → s.get k = s'.get k) {c : RecordKey} (hc : cells c)
    (h_key : ∀ k, cells k → n.map (fun y => (f y).get k) = n'.map fun y => (f' y).get k) :
    n.isSome = n'.isSome ∧ ∀ k, cells k → (f (n.getD x)).get k = (f' (n'.getD x')).get k := by
  refine ⟨by simpa using congrArg Option.isSome (h_key c hc), fun k hk => ?_⟩
  have h_c := h_key k hk
  cases n <;> cases n' <;> simp only [Option.map, Option.some.injEq, reduceCtorEq] at h_c
  · simpa only [Option.getD_none, h_x, h_x'] using h k hk
  · exact h_c

/-- **The records after a step are a function of the cells it opens**: from
    two states that agree on them it is taken or refused together, and the
    records it writes come out the same. -/
theorem after_congr (now : Turn) (a : Action) (signer : ActorId) {es es' : ExtendedState}
    (h : ∀ t ∈ a.writeCells signer ++ a.readCells signer, cellDatum es t = cellDatum es' t) :
    es.records.accepts now a signer es.base = es'.records.accepts now a signer es'.base ∧
      ∀ k, .record k ∈ a.writeCells signer →
        (es.records.after now a signer es.base).get k
          = (es'.records.after now a signer es'.base).get k := by
  have at_ (k : RecordKey) (hk : .record k ∈ a.writeCells signer ++ a.readCells signer) :
      es.records.get k = es'.records.get k := get_of_cellDatum (h _ hk)
  have rest := fun k (hk : .record k ∈ a.writeCells signer) => at_ k (List.mem_append_left _ hk)
  have h_rooms : (nextGovernance now a signer es.governance).isSome
        = (nextGovernance now a signer es'.governance).isSome ∧
      ∀ k, .record k ∈ a.writeCells signer →
        ({ es.records with governance := (nextGovernance now a signer es.governance).getD es.governance }
            : Records).get k
          = ({ es'.records with governance := (nextGovernance now a signer es'.governance).getD es'.governance }
            : Records).get k := by
    cases a with
    | room ra =>
      obtain ⟨c, hc⟩ : ∃ c, .record c ∈ RoomAction.writeCells signer ra := by
        rcases ra with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;>
          first | exact ⟨_, .head _⟩ | exact ⟨_, .tail _ (.tail _ (.head _))⟩
      have key := get_room_congr now signer ra (s := es.records) (s' := es'.records) fun k hk => at_ k (by
        simp only [Action.writeCells, Action.readCells, List.mem_append, List.mem_cons] at hk ⊢
        rcases hk with hk | hk <;> simp [hk])
      have written {k : RecordKey} (hk : .record k ∈ Action.writeCells (.room ra) signer) :
          .record k ∈ RoomAction.writeCells signer ra := by simpa [Action.writeCells] using hk
      exact rule_congr (f := ({ es.records with governance := · })) (f' := ({ es'.records with governance := · }))
        rfl rfl rest (c := c) (List.mem_append_left _ hc) fun k hk => key k (written hk)
    | _ => simp only [nextGovernance]; split <;> exact ⟨rfl, rest⟩
  have h_swaps : (nextSwaps now a signer es.base es.swaps).isSome
        = (nextSwaps now a signer es'.base es'.swaps).isSome ∧
      ∀ k, .record k ∈ a.writeCells signer →
        ({ es.records with swaps := (nextSwaps now a signer es.base es.swaps).getD es.swaps } : Records).get k
          = ({ es'.records with swaps := (nextSwaps now a signer es'.base es'.swaps).getD es'.swaps }
            : Records).get k := by
    cases a with
    | swap sa =>
      obtain ⟨c, hc⟩ : ∃ c, .record c ∈ SwapAction.writeCells signer sa := by
        cases sa <;> exact ⟨_, .tail _ (.tail _ (.head _))⟩
      have written {k : RecordKey} (hk : .record k ∈ Action.writeCells (.swap sa) signer) :
          .record k ∈ SwapAction.writeCells signer sa := by simpa [Action.writeCells] using hk
      have key := get_swap_congr now signer sa (reserve := reserveOf es.base)
        (reserve' := reserveOf es'.base) (s := es.records) (s' := es'.records)
        (fun k hk => rest k (List.mem_append_left _ hk)) fun r hm =>
          CellDatum.amount.inj (h (.balance r Bridge.ammReserveActor) (by
            simp only [Action.writeCells, Action.readCells, List.mem_append, List.mem_cons] at hm ⊢
            rcases hm with hm | hm <;> simp [hm]))
      exact rule_congr (f := ({ es.records with swaps := · })) (f' := ({ es'.records with swaps := · }))
        rfl rfl rest (c := c) (List.mem_append_left _ hc) fun k hk => key k (written hk)
    | _ => exact ⟨rfl, rest⟩
  have h_deals : (nextDeals now a signer es.deals).isSome = (nextDeals now a signer es'.deals).isSome ∧
      ∀ k, .record k ∈ a.writeCells signer →
        ({ es.records with deals := (nextDeals now a signer es.deals).getD es.deals } : Records).get k
          = ({ es'.records with deals := (nextDeals now a signer es'.deals).getD es'.deals } : Records).get k := by
    cases a with
    | deal da =>
      obtain ⟨c, hc⟩ : ∃ c, c ∈ DealAction.writes signer da := by
        cases da <;> exact ⟨_, List.mem_cons_self⟩
      have written {k : RecordKey} : .record k ∈ Action.writeCells (.deal da) signer ↔
          k ∈ DealAction.writes signer da := by
        have := not_mem_paymentCells (t := .record k) (da.payment? signer) nofun
        simp [Action.writeCells, DealAction.writeCells, this]
      have key := get_deal_congr now signer da (s := es.records) (s' := es'.records) fun k hk => at_ k (by
        rcases List.mem_append.mp hk with hk | hk
        · exact List.mem_append_left _ (written.mpr hk)
        · simp [Action.readCells, hk])
      exact rule_congr (f := ({ es.records with deals := · })) (f' := ({ es'.records with deals := · }))
        rfl rfl rest (written.mpr hc) fun k hk => key k (written.mp hk)
    | room ra =>
      rcases ra with _ | _ | _ | _ | _ | ⟨room, n, _ | _ | _ | terms⟩
      case deal =>
        by_cases h_payer : terms.payer = treasuryOf room
        · have h_deal := at_ (.deal (terms.payer, n)) (by simp [Action.writeCells, RoomAction.writeCells, h_payer])
          have h_pool := at_ (.juryPool terms.pool) (by simp [Action.readCells, RoomAction.readCells])
          simp only [Records.get, ExtendedState.records] at h_deal h_pool
          refine rule_congr (f := ({ es.records with deals := · })) (f' := ({ es'.records with deals := · }))
            rfl rfl rest (c := .deal (terms.payer, n))
            (by simp [Action.writeCells, RoomAction.writeCells, h_payer]) fun k hk => ?_
          have h_prop := rest k hk
          simp only [Action.writeCells, RoomAction.writeCells, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, CellTag.record.injEq, reduceCtorEq, false_or] at hk
          rcases hk with rfl | rfl <;> simp only [Records.get, ExtendedState.records] at h_prop <;>
            simp [nextDeals, h_payer, DealState.openDeal, DealState.deal?, DealState.pool?,
              h_payer ▸ h_deal, h_pool, h_prop, Records.get, ExtendedState.records, Option.map_bind, Function.comp_def]
        · simp only [nextDeals, h_payer, ite_false]
          exact ⟨trivial, rest⟩
      all_goals exact ⟨rfl, rest⟩
    | _ => exact ⟨rfl, rest⟩
  refine ⟨?_, fun k hk => ?_⟩
  · simp only [accepts, ExtendedState.records, h_rooms.1, h_swaps.1, h_deals.1]
  · cases k <;> first | exact h_rooms.2 _ hk | exact h_swaps.2 _ hk | exact h_deals.2 _ hk

/-! ## Every record fits its encoding -/

/-- The rooms of a step fit: old rooms, whose charter hash it may keep, and
    rooms and effects the width gate checked. -/
private theorem fit_nextGovernance {now : Turn} {a : Action} {signer : ActorId} {s : Records}
    {g : GovernanceState} (hb : Encoding.Action.fieldsBounded a)
    (h : nextGovernance now a signer s.governance = some g) (hs : s.Fit) :
    ({ s with governance := g } : Records).Fit := by
  cases a with
  | room a =>
    replace h : a.apply now signer s.governance = some g := h
    have room_ {k : RoomId} {r : Room} (h : s.governance.room? k = some r) : Encoding.Room.fieldsBounded r :=
      hs.at (k := .room k) r h
    have effect_ {k : RoomId} {n : ProposalId} {p : Proposal} (h : s.governance.proposal? k n = some p) :
        Encoding.Effect.fieldsBounded p.effect := hs.at (k := .proposal k n) p h
    rcases a with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩
    all_goals
      simp only [RoomAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
    case openRoom => obtain ⟨_, _, rfl⟩ := h; exact hs.insert (.room _) rfl hb
    case setRole.false room actor =>
      obtain ⟨r, h, _, _, rfl⟩ := h
      exact (hs.insert (.room room) (x := { r with members := r.members - 1 }) rfl (have := room_ h; this)).set
        (k := .role room actor) (v := none) nofun
    case setRole.true room actor =>
      obtain ⟨r, h, _, _, rfl⟩ := h
      exact (hs.insert (.room room) (x := { r with members := r.members + 1 }) rfl (have := room_ h; this)).insert
        (.role room actor) rfl ⟨⟩
    case propose => obtain ⟨_, _, _, _, rfl⟩ := h; exact hs.insert (.proposal _ _) rfl hb
    case castVote room n c =>
      obtain ⟨_, _, p, h, _, _, rfl⟩ := h
      have he : (p.addVote c).effect = p.effect := by cases c <;> rfl
      exact (hs.insert (.proposal room n) (x := p.addVote c) rfl
        (show Encoding.Effect.fieldsBounded (p.addVote c).effect from he ▸ effect_ h)).insert
        (.vote room n signer) rfl ⟨⟩
    case cancelProposal =>
      obtain ⟨_, _, p, h, _, _, rfl⟩ := h
      exact hs.insert (.proposal _ _) rfl (have := effect_ h; this)
    case enact.payout | enact.deal =>
      obtain ⟨p, h, _, _, rfl⟩ := h
      exact hs.insert (.proposal _ _) rfl (have := effect_ h; this)
    case enact.charter room n _ _ _ _ =>
      obtain ⟨p, h, _, _, r, _, rfl⟩ := h
      exact (hs.insert (.proposal room n) (x := { p with outcome := .enacted }) rfl (have := effect_ h; this)).insert
        (.room room) rfl hb
    case enact.officers room n _ _ =>
      obtain ⟨p, h, _, _, r, h', rfl⟩ := h
      exact (hs.insert (.proposal room n) (x := { p with outcome := .enacted }) rfl (have := effect_ h; this)).insert
        (.room room) rfl (have := room_ h'; this)
  | _ => simp only [nextGovernance] at h; split at h <;> cases h; exact hs

/-- The swap rounds of a step fit: old ones, and ones whose amounts the
    action's own checks bound. -/
private theorem fit_nextSwaps {now : Turn} {a : Action} {signer : ActorId} {base : State}
    {s : Records} {w : SwapState} (h : nextSwaps now a signer base s.swaps = some w) (hs : s.Fit) :
    ({ s with swaps := w } : Records).Fit := by
  cases a with
  | swap a =>
    cases a with
    | order n r q m =>
      simp only [nextSwaps, SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
        guard_eq_some, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, _, p, _, _, ⟨hfits, hsound, _⟩, _, ⟨_, htotal⟩, rfl⟩ := h
      have hround : Encoding.Round.fieldsBounded (p.round.payIn r q) := by
        obtain ⟨_, _, hn, hd, _⟩ := hsound
        have key (x y tx ty : Nat) (hn : y + 2 * ty < sizeLimit) (hd : x + 2 * tx < sizeLimit) :
            x < sizeLimit ∧ y < sizeLimit ∧ tx < sizeLimit ∧ ty < sizeLimit := by omega
        exact key _ _ _ _ hn hd
      exact ((hs.insert .swapPool (x := { p with round := p.round.payIn r q }) rfl
        ⟨hround, hfits⟩).insert (.swapRound n) (x := ⟨p.round.payIn r q,
          if (s.swaps.order? n r signer).isSome then (s.swaps.round? n).elim 0 (·.orders)
          else (s.swaps.round? n).elim 0 (·.orders) + 1⟩) rfl hround).insert
        (.swapOrder n r signer) rfl (by exact htotal)
    | settle n r x out =>
      simp only [nextSwaps, SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
        guard_eq_some, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, _, rec, hrec, o, _, p, hpool, _, ⟨hfits, _⟩, p', hpay, rfl⟩ := h
      have hround : Encoding.Round.fieldsBounded (if p.number = n then p.close else p).round := by
        split
        · exact Encoding.Round.zero_fieldsBounded
        · exact (hs.at (k := .swapPool) p hpool).1
      have hp' : Encoding.Pool.fieldsBounded p' := by
        unfold Pool.pay at hpay
        split at hpay <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hpay <;>
          obtain ⟨_, rfl⟩ := hpay
        · exact ⟨hround, hfits.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hfits.2⟩
        · exact ⟨hround, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hfits.1, hfits.2⟩
      have pool := hs.insert .swapPool rfl hp'
      split
      · exact (pool.set (k := .swapRound n) (v := none) nofun).set (k := .swapOrder n r x) (v := none) nofun
      · exact (pool.insert (.swapRound n) (x := { rec with orders := rec.orders - 1 }) rfl
          (hs.at (k := .swapRound n) rec hrec)).set (k := .swapOrder n r x) (v := none) nofun
  | _ => cases h; exact hs

/-- Opening a deal with terms that fit keeps the records fitting. -/
private theorem fit_openDeal {now : Turn} {n : UInt64} {t : DealTerms}
    {s : Records} {d : DealState} (ht : Encoding.DealTerms.fieldsBounded t)
    (h : s.deals.openDeal now n t = some d) (hs : s.Fit) : ({ s with deals := d } : Records).Fit := by
  simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact hs.insert (.deal (t.payer, n)) rfl ⟨ht, nofun, nofun⟩

/-- The deals of a step fit: old ones, and ones whose amounts the action's
    own checks bound. -/
private theorem fit_nextDeals {now : Turn} {a : Action} {signer : ActorId} {s : Records}
    {d : DealState} (hb : Encoding.Action.fieldsBounded a) (h : nextDeals now a signer s.deals = some d)
    (hs : s.Fit) : ({ s with deals := d } : Records).Fit := by
  unfold nextDeals at h
  split at h
  · next a =>
    have old {id : DealId} {d : Deal} (h : s.deals.deal? id = some d) : Encoding.Deal.fieldsBounded d :=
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

/-- **A step's records fit their encodings** if those before it did. -/
theorem fit_after {now : Turn} {a : Action} {signer : ActorId} {base : State} {s : Records}
    (hb : Encoding.Action.fieldsBounded a) (hs : s.Fit) : (s.after now a signer base).Fit := by
  have rooms : ({ s with governance := (nextGovernance now a signer s.governance).getD s.governance }
      : Records).Fit := by
    cases h : nextGovernance now a signer s.governance with
    | none => exact hs
    | some g => exact fit_nextGovernance hb h hs
  unfold after
  generalize (nextGovernance now a signer s.governance).getD s.governance = g at rooms
  have swaps : ({ s with governance := g, swaps := (nextSwaps now a signer base s.swaps).getD s.swaps }
      : Records).Fit := by
    cases h : nextSwaps now a signer base s.swaps with
    | none => exact rooms
    | some w => exact fit_nextSwaps (s := { s with governance := g }) h rooms
  generalize (nextSwaps now a signer base s.swaps).getD s.swaps = w at swaps
  cases h : nextDeals now a signer s.deals with
  | none => exact swaps
  | some d => exact fit_nextDeals (s := { s with governance := g, swaps := w }) hb h swaps

end Authority.Records
end LegalKernel
