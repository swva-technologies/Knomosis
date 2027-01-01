-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.OrderLaw
import Knomosis.StepLaws.Swap
import Knomosis.StepLaws.Law

/-!
Knomosis.StepLaws.SwapRules: the rules that `KnomosisStepLaws` keeps to for a
swap action are the ledger's own function of it (MV.1e).
-/

namespace Knomosis.StepLaws

open LegalKernel LegalKernel.Encoding LegalKernel.Swaps LegalKernel.Bridge LegalKernel.Governance LegalKernel.Runtime
open Knomosis.StepVMRoot hiding prog code
open Knomosis.Opened hiding Holds mapM_some

/-- The pool that the contract starts from. -/
def poolOf (o : Option Pool) : Pool := o.getD ⟨0, .zero, 0, 0⟩

/-- The round's record that it starts from. -/
def recordOf (o : Option RoundRecord) : RoundRecord := o.getD ⟨.zero, 0⟩

/-- The amount that it starts from. -/
def paidOf (o : Option Order) : Nat := o.elim 0 (·.amount)

/-- An encoding that is never empty tells whether there was something. -/
theorem cell_none {α : Type} [Encodable α] (h : ∀ x : α, Encodable.encode x ≠ []) (o : Option α) : (cellBytes o).length = 0 ↔ o = none := by
  cases o with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some x => exact ⟨fun e => absurd (List.length_eq_zero_iff.1 e) (h x), nofun⟩

/-- A test that holds. -/
theorem guard_bind {α : Type} {c : Prop} [Decidable c] (h : c) (f : Unit → Option α) : (guard c : Option Unit).bind f = f () := by
  rw [guard, ite_eq_left h]; rfl

/-- What a test says. -/
theorem guard_iff {c : Prop} [Decidable c] {u : Unit} : (guard c : Option Unit) = some u ↔ c := by
  unfold guard; split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨nofun, fun e => absurd e h⟩

variable {v : Nat → List UInt8} {now : UInt64} {reserve : ResourceId → Amount} {s : SwapState}

/-- **The round that runs** is the ledger's. -/
theorem running_iff (h4 : v 4 = cellBytes s.pool) (hb : ∀ q, s.pool = some q → Encoding.Pool.fieldsBounded q) (p : Pool) :
    Running (Stale v (poolOf s.pool) now) now (reserve 0) (reserve 1) (poolOf s.pool) p ↔ s.runRound now reserve = some p ∧ p.fits := by
  have h0 := cell_none coded_pool.ne s.pool
  unfold Running Stale SwapState.runRound
  rw [h4, h0]
  cases hs : s.pool with
  | none =>
    have hf : (poolOf none).close.fits := by decide +kernel
    simp only [true_or, true_and, not_true, false_and, or_false, Option.some.injEq]
    constructor
    · rintro ⟨-, rfl⟩; exact ⟨rfl, hf⟩
    · rintro ⟨rfl, -⟩; exact ⟨hf, rfl⟩
  | some q =>
    have hq := hb q hs
    simp only [poolOf, Option.getD_some, reduceCtorEq, false_or, ← UInt64.lt_iff_toNat_lt]
    by_cases h1 : q.number = now
    · subst h1
      simp only [UInt64.lt_irrefl, false_and, not_false_eq_true, true_and, false_or, ite_true, Option.some.injEq]
      exact ⟨fun h => ⟨h.symm, h ▸ ⟨hq.2.1, hq.2.2⟩⟩, fun h => h.1.symm⟩
    · simp only [h1, false_and, and_false, or_false, ite_false]
      by_cases h2 : q.number < now
      · simp only [h2, true_and, ite_true, Option.some.injEq]
        exact ⟨fun ⟨a, b⟩ => ⟨b.symm, b ▸ a⟩, fun ⟨a, b⟩ => ⟨by subst a; exact b, a.symm⟩⟩
      · simp only [h2, false_and, ite_false, reduceCtorEq]

/-- **An order that the contract takes** is one that the ledger takes, with the same swaps after it. -/
theorem order_apply {t : Turn} {number : RoundId} {source : ResourceId} {signer : ActorId} {paid least : Amount} {q' : Pool}
    (h4 : v 4 = cellBytes s.pool) (hb : ∀ q, s.pool = some q → Encoding.Pool.fieldsBounded q)
    (h : Orders v (roundOf t) (reserve 0) (reserve 1) signer.toNat number.toNat source paid least (poolOf s.pool) (recordOf (s.round? number)).orders.toNat
      (paidOf (s.order? number source signer)) q') :
    SwapAction.apply t signer reserve s (.order number source paid least) = some {
      pool := some { q' with round := q'.round.payIn source paid }
      rounds := s.rounds.insert number ⟨q'.round.payIn source paid,
        if (s.order? number source signer).isSome then (recordOf (s.round? number)).orders else (recordOf (s.round? number)).orders + 1⟩
      orders := s.orders.insert ((number, source), signer) ⟨paidOf (s.order? number source signer) + paid⟩ } := by
  obtain ⟨h1, h2, h3, h5, h6, h7, h8, h9⟩ := h
  obtain rfl : number = roundOf t := UInt64.toNat_inj.1 h1
  obtain ⟨h5, hf⟩ := (running_iff h4 hb q').1 h5
  have h2' : source = 0 ∨ source = 1 := by
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl]; omega
  have h3' : signer ≠ ammReserveActor := fun e => h3 (e ▸ rfl)
  have h8' : ((s.round? (roundOf t)).elim (0 : UInt64) (·.orders)).toNat + 1 < 2 ^ 64 := by
    revert h8; unfold recordOf; cases s.round? (roundOf t) <;> exact id
  have e : (s.round? (roundOf t)).elim (0 : UInt64) (·.orders) = (recordOf (s.round? (roundOf t))).orders := by
    unfold recordOf; cases s.round? (roundOf t) <;> rfl
  rw [e] at h8'
  have e' : (s.order? (roundOf t) source signer).elim 0 (·.amount) = paidOf (s.order? (roundOf t) source signer) := rfl
  simp only [SwapAction.apply, Option.bind_eq_bind, e, e']
  rw [guard_bind ⟨trivial, h2', h3'⟩, h5, Option.bind_some, guard_bind ⟨hf, h6, h7⟩, guard_bind ⟨h8', h9⟩]
  rfl

/-- And the ledger takes no other. -/
theorem order_apply_none {t : Turn} {number : RoundId} {source : ResourceId} {signer : ActorId} {paid least : Amount}
    (h4 : v 4 = cellBytes s.pool) (hb : ∀ q, s.pool = some q → Encoding.Pool.fieldsBounded q)
    (h : ∀ q', ¬ Orders v (roundOf t) (reserve 0) (reserve 1) signer.toNat number.toNat source paid least (poolOf s.pool) (recordOf (s.round? number)).orders.toNat
      (paidOf (s.order? number source signer)) q') :
    SwapAction.apply t signer reserve s (.order number source paid least) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun s' hs => ?_
  simp only [SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_iff] at hs
  obtain ⟨-, ⟨rfl, h2, h3⟩, p, h5, -, ⟨hf, h6, h7⟩, -, ⟨h8, h9⟩, -⟩ := hs
  refine h p ⟨rfl, ?_, fun e => h3 (UInt64.toNat_inj.1 e), (running_iff h4 hb p).2 ⟨h5, hf⟩, h6, h7, ?_, h9⟩
  · rcases h2 with rfl | rfl <;> decide
  · revert h8; unfold recordOf; cases s.round? (roundOf t) <;> exact id

/-- **A settlement that the contract makes** is one that the ledger makes, with the same swaps after it. -/
theorem settle_apply {t : Turn} {number : RoundId} {source : ResourceId} {signer account : ActorId} {out : Amount} {q' : Pool}
    (h4 : v 4 = cellBytes s.pool) (h5 : v 5 = cellBytes (s.round? number)) (h6 : v 6 = cellBytes (s.order? number source account)) :
    Settles v (roundOf t) number.toNat source account.toNat out (poolOf s.pool) (recordOf (s.round? number)).round (paidOf (s.order? number source account)) q' ↔
      SwapAction.apply t signer reserve s (.settle number source account out) = some {
        pool := some q'
        rounds := if (recordOf (s.round? number)).orders = 1 then s.rounds.erase number
          else s.rounds.insert number { recordOf (s.round? number) with orders := (recordOf (s.round? number)).orders - 1 }
        orders := s.orders.erase ((number, source), account) } := by
  have e3 : account.toNat ≠ 3 ↔ account ≠ ammReserveActor := by rw [ne_eq, ne_eq, ← UInt64.toNat_inj]; rfl
  have over (p : Pool) : Pool.over p number.toNat = if p.number = number then p.close else p := by
    unfold Pool.over; simp only [UInt64.toNat_inj]
  simp only [SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_iff]
  constructor
  · rintro ⟨h1, h2, h3, h7, h8, h9, h10, h11⟩
    rw [h4, ne_eq, cell_none coded_pool.ne] at h3
    rw [h5, ne_eq, cell_none coded_round.ne] at h7
    rw [h6, ne_eq, cell_none coded_order.ne] at h8
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 h3
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h7
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 h8
    simp only [hp, hr, ho, poolOf, recordOf, paidOf, Option.getD_some, Option.elim_some, over] at h9 h10 h11 ⊢
    exact ⟨(), ⟨UInt64.lt_iff_toNat_lt.2 h1, e3.1 h2⟩, r, rfl, o, rfl, p, rfl, (), ⟨h9, h10⟩, q', h11, rfl⟩
  · rintro ⟨-, ⟨h1, h2⟩, r, hr, o, ho, p, hp, -, ⟨h9, h10⟩, q, h11, h⟩
    obtain rfl : q = q' := by
      have := congrArg SwapState.pool (Option.some.inj h)
      exact Option.some.inj this
    refine ⟨UInt64.lt_iff_toNat_lt.1 h1, e3.2 h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h4, ne_eq, cell_none coded_pool.ne, hp]; exact nofun
    · rw [h5, ne_eq, cell_none coded_round.ne, hr]; exact nofun
    · rw [h6, ne_eq, cell_none coded_order.ne, ho]; exact nofun
    · rw [hp]; simpa only [poolOf, Option.getD_some, over] using h9
    · rw [hr, ho]; exact h10
    · rw [hp]; simpa only [poolOf, Option.getD_some, over] using h11

/-- And the ledger makes no other. -/
theorem settle_apply_none {t : Turn} {number : RoundId} {source : ResourceId} {signer account : ActorId} {out : Amount}
    (h4 : v 4 = cellBytes s.pool) (h5 : v 5 = cellBytes (s.round? number)) (h6 : v 6 = cellBytes (s.order? number source account))
    (h : ∀ q', ¬ Settles v (roundOf t) number.toNat source account.toNat out (poolOf s.pool) (recordOf (s.round? number)).round (paidOf (s.order? number source account)) q') :
    SwapAction.apply t signer reserve s (.settle number source account out) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun s' hs => ?_
  have hs' := hs
  simp only [SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_iff] at hs
  obtain ⟨-, -, r, hr, o, ho, p, hp, -, -, q, h11, hq⟩ := hs
  refine h q ((settle_apply (reserve := reserve) (signer := signer) h4 h5 h6).2 ?_)
  rw [hs', ← hq, hr]
  rfl

end Knomosis.StepLaws
