-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.SwapGate
import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.StepVariants

/-!
# LegalKernel.FaultProof.SwapCells — a swap action and its cells

Genesis Plan §8.12.  The counterpart of `RoomCells` for the swap rounds.
A swap action touches and looks at the cells it declares, nothing else.
So a verifier that opened those cells can run the ledger's own rule on
them (`nextSwaps_congr`), and a cell it did not open has not moved
(`swapDatum_nextSwaps_of_not_written`).

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Swaps
open LegalKernel.Bridge (ammReserveActor)

/-- What the swap state holds at a cell; nothing at a cell of another
    kind. -/
def swapDatum (s : SwapState) : CellTag → CellDatum
  | .swapPool          => .pool s.pool
  | .swapRound n       => .round s.rounds[n]?
  | .swapOrder n r a   => .order s.orders[((n, r), a)]?
  | _                  => .counter 0

/-- The cells the swap state fills. -/
def _root_.LegalKernel.FaultProof.CellTag.isSwap : CellTag → Bool
  | .swapPool | .swapRound _ | .swapOrder _ _ _ => true
  | _ => false

/-- A state's swap cells are its swap state's cells. -/
theorem cellDatum_eq_swapDatum (es : ExtendedState) {t : CellTag} (h : t.isSwap = true) :
    cellDatum es t = swapDatum es.swaps t := by
  cases t <;> first | rfl | cases h

/-- So states that hold the same at a cell have the same swaps there. -/
theorem swapDatum_of_cellDatum {es es' : ExtendedState} {t : CellTag}
    (h : cellDatum es t = cellDatum es' t) :
    swapDatum es.swaps t = swapDatum es'.swaps t := by
  cases t <;> first | rfl | exact h

/-- A swap action writes swap cells and balances, nothing else. -/
theorem not_mem_swapAction_writeCells {t : CellTag} (signer : ActorId) (a : SwapAction)
    (h_swap : t.isSwap = false) (h_balance : ∀ r x, t ≠ .balance r x) :
    t ∉ SwapAction.writeCells signer a := by
  cases a <;> cases t <;> simp_all [SwapAction.writeCells, CellTag.isSwap]

/-- A swap action's extra reads are balances. -/
theorem not_mem_swapAction_readCells {t : CellTag} (a : SwapAction)
    (h_balance : ∀ r x, t ≠ .balance r x) : t ∉ SwapAction.readCells a := by
  cases a <;> cases t <;> simp_all [SwapAction.readCells]

/-- **A swap action leaves the cells it does not declare alone.** -/
theorem swapDatum_apply_of_not_written {now : Governance.Turn} {signer : ActorId}
    {reserve : ResourceId → Amount} {s s' : SwapState} {a : SwapAction}
    (h : a.apply now signer reserve s = some s') {t : CellTag}
    (ht : t ∉ SwapAction.writeCells signer a) : swapDatum s' t = swapDatum s t := by
  have insert_ne {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      (m : Std.TreeMap κ α cmp) {k k' : κ} (v : α) (hk : k' ≠ k) : (m.insert k v)[k']? = m[k']? := by
    rw [Std.TreeMap.getElem?_insert, ite_eq_right fun he => hk (Std.LawfulEqCmp.eq_of_compare he).symm]
  have erase_ne {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      (m : Std.TreeMap κ α cmp) {k k' : κ} (hk : k' ≠ k) : (m.erase k)[k']? = m[k']? := by
    rw [Std.TreeMap.getElem?_erase, ite_eq_right fun he => hk (Std.LawfulEqCmp.eq_of_compare he).symm]
  cases a
  all_goals
    simp only [SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard,
      Option.pure_def, Option.some.injEq] at h
    simp only [SwapAction.writeCells, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at ht
    repeat (first | subst h | obtain ⟨_, h⟩ := h)
    cases t <;> first
      | rfl
      | (exfalso; simp at ht; done)
      | exact congrArg _ (insert_ne _ _ (by simpa using ht))
      | exact congrArg _ (erase_ne _ (by simpa using ht))
      | (refine congrArg CellDatum.round ?_
         dsimp only
         split
         · exact erase_ne _ (by simpa using ht)
         · exact insert_ne _ _ (by simpa using ht))

/-- **A swap action is a function of the cells it declares**: from two
    states that agree on them, over reserves that agree where it looks, it
    is taken or refused together, and they agree on them afterwards. -/
theorem swapDatum_apply_congr (now : Governance.Turn) (signer : ActorId)
    {reserve reserve' : ResourceId → Amount} {s s' : SwapState} (a : SwapAction)
    (h : ∀ t ∈ SwapAction.writeCells signer a, swapDatum s t = swapDatum s' t)
    (h_reserve : ∀ r x, CellTag.balance r x ∈
      SwapAction.writeCells signer a ++ SwapAction.readCells a → x = ammReserveActor →
      reserve r = reserve' r) :
    ∀ t ∈ SwapAction.writeCells signer a,
      (a.apply now signer reserve s).map (swapDatum · t)
        = (a.apply now signer reserve' s').map (swapDatum · t) := by
  cases a with
  | order n r q m =>
    by_cases hr : r = 0 ∨ r = 1
    · have h0 : reserve 0 = reserve' 0 := h_reserve 0 ammReserveActor (by
        rcases hr with rfl | rfl <;>
          simp [SwapAction.writeCells, SwapAction.readCells, paidIn]) rfl
      have h1 : reserve 1 = reserve' 1 := h_reserve 1 ammReserveActor (by
        rcases hr with rfl | rfl <;>
          simp [SwapAction.writeCells, SwapAction.readCells, paidIn]) rfl
      simp only [SwapAction.writeCells, swapDatum, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, CellDatum.pool.injEq, CellDatum.round.injEq,
        CellDatum.order.injEq, true_and] at h ⊢
      have h_run : s.runRound n reserve = s'.runRound n reserve' := by
        unfold SwapState.runRound Pool.start; rw [h.1, h0, h1]
      simp [SwapAction.apply, h_run, SwapState.round?, SwapState.order?, h.2.1, h.2.2,
        Option.map_bind, Function.comp_def]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro t _
      simp only [SwapAction.apply, hr, false_and, and_false, guard, ite_false]
      rfl
  | settle n r x o =>
    simp only [SwapAction.writeCells, swapDatum, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, CellDatum.pool.injEq, CellDatum.round.injEq,
      CellDatum.order.injEq, true_and] at h ⊢
    simp [SwapAction.apply, SwapState.round?, SwapState.order?, h, Option.map_bind,
      Function.comp_def, apply_ite (fun m : Std.TreeMap RoundId RoundRecord compare => m[n]?)]

/-! ## The swap rounds after any action -/

/-- **A step moves no swap cell its action does not declare.** -/
theorem swapDatum_nextSwaps_of_not_written (now : Governance.Turn) (a : Action) (signer : ActorId)
    (base : State) (s : SwapState) {t : CellTag} (ht : t ∉ a.writeCells signer) :
    swapDatum ((nextSwaps now a signer base s).getD s) t = swapDatum s t := by
  cases a with
  | swap a =>
    cases h : a.apply now signer (reserveOf base) s with
    | none => simp only [nextSwaps, h, Option.getD_none]
    | some s' =>
      simp only [nextSwaps, h, Option.getD_some]
      exact swapDatum_apply_of_not_written h fun hm => ht (List.mem_append_left _ hm)
  | _ => rfl

/-- **The swap rounds after a step are a function of the cells it opens**:
    from two states that agree on them it is taken or refused together, and
    the cells it writes come out the same. -/
theorem nextSwaps_congr (now : Governance.Turn) (a : Action) (signer : ActorId)
    {es es' : ExtendedState}
    (h : ∀ t ∈ a.writeCells signer ++ a.readCells signer, cellDatum es t = cellDatum es' t) :
    (nextSwaps now a signer es.base es.swaps).isSome
        = (nextSwaps now a signer es'.base es'.swaps).isSome ∧
      ∀ t ∈ a.writeCells signer,
        swapDatum ((nextSwaps now a signer es.base es.swaps).getD es.swaps) t
          = swapDatum ((nextSwaps now a signer es'.base es'.swaps).getD es'.swaps) t := by
  have h_swap := fun t ht => swapDatum_of_cellDatum (h t ht)
  cases a with
  | swap a =>
    have key := swapDatum_apply_congr now signer (reserve := reserveOf es.base)
      (reserve' := reserveOf es'.base) (s := es.swaps) (s' := es'.swaps) a
      (fun t ht => h_swap t (List.mem_append_left _ (List.mem_append_left _ ht)))
      (fun r x hm hx => by
        subst hx
        refine CellDatum.amount.inj (h (.balance r ammReserveActor) ?_)
        simp only [Action.writeCells, Action.readCells, List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with hm | hm
        · exact .inl (.inl hm)
        · exact .inr (.inr (.inr hm)))
    have h_some : (a.apply now signer (reserveOf es.base) es.swaps).isSome
        = (a.apply now signer (reserveOf es'.base) es'.swaps).isSome := by
      have hp : CellTag.swapPool ∈ SwapAction.writeCells signer a := by
        cases a <;> simp [SwapAction.writeCells]
      simpa using congrArg Option.isSome (key _ hp)
    refine ⟨h_some, fun t ht => ?_⟩
    simp only [nextSwaps]
    by_cases hw : t ∈ SwapAction.writeCells signer a
    · have := key t hw
      cases h₁ : a.apply now signer (reserveOf es.base) es.swaps <;>
        cases h₂ : a.apply now signer (reserveOf es'.base) es'.swaps <;>
        simp only [h₁, h₂, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq,
          Option.getD_none, Option.getD_some] at this ⊢
      · exact h_swap t (List.mem_append_left _ ht)
      · exact this
    · simp only [Action.writeCells, List.mem_append, hw, false_or, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> rfl
  | _ => exact ⟨rfl, fun t ht => h_swap t (List.mem_append_left _ ht)⟩

end FaultProof
end LegalKernel
