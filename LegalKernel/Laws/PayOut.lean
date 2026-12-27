-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Conservation
import LegalKernel.Laws.AmountBound

/-!
# LegalKernel.Laws.PayOut — one account pays several

Genesis Plan §8.13.  Every payment of a deal runs this law: one account
pays a list of others.  A deal that ends pays up to three, and an account
may be named twice, so each credit reads the balance that the one before
it left.

An amount of zero moves nothing and is allowed, because a split may give
one side nothing.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Laws

/-- A list of payments, by receiver. -/
abbrev Credits := List (ActorId × Amount)

/-- What a list of payments adds up to. -/
def Credits.total : Credits → Nat
  | [] => 0
  | (_, x) :: cs => x + Credits.total cs

/-- The state after each credit in turn. -/
def creditAll (r : ResourceId) : Credits → State → State
  | [], s => s
  | (a, x) :: cs, s => creditAll r cs (setBalance s r a (getBalance s r a + x))

/-- Every credit stays under the ceiling, read in the state that it finds. -/
def CreditsBounded (r : ResourceId) : Credits → State → Prop
  | [], _ => True
  | (a, x) :: cs, s =>
    AmountBounded s r a x ∧ CreditsBounded r cs (setBalance s r a (getBalance s r a + x))

/-- `CreditsBounded` is decidable. -/
instance CreditsBounded.decidable (r : ResourceId) :
    (cs : Credits) → (s : State) → Decidable (CreditsBounded r cs s)
  | [], _ => isTrue trivial
  | (_, _) :: cs, _ => @instDecidableAnd _ _ _ (CreditsBounded.decidable r cs _)

/-- `payer` with its balance less `total`. -/
def debited (r : ResourceId) (payer : ActorId) (total : Amount) (s : State) : State :=
  setBalance s r payer (getBalance s r payer - total)

/-- **`payer` pays everybody on the list.** -/
def payOut (r : ResourceId) (payer : ActorId) (cs : Credits) : Transition where
  pre s := cs.total ≤ getBalance s r payer ∧ CreditsBounded r cs (debited r payer cs.total s)
  decPre _ := inferInstance
  apply_impl s := creditAll r cs (debited r payer cs.total s)

/-- Credits touch one resource. -/
theorem creditAll_other (r r' : ResourceId) (h : r ≠ r') (cs : Credits) (s : State) :
    (creditAll r cs s).balances[r']? = s.balances[r']? := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [creditAll, ih]
    exact RBMap.find?_insert_other _ r r' _ h

/-- Credits add their total to the supply. -/
theorem totalSupply_creditAll (r : ResourceId) (cs : Credits) (s : State) :
    TotalSupply (creditAll r cs s) r = TotalSupply s r + cs.total := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    have := totalSupply_setBalance s r c.1 (getBalance s r c.1 + c.2)
    simp only [creditAll, Credits.total, ih]
    omega

/-- A credit lowers no balance. -/
theorem getBalance_le_creditAll (r r' : ResourceId) (a : ActorId) (cs : Credits) (s : State) :
    getBalance s r' a ≤ getBalance (creditAll r cs s) r' a := by
  induction cs generalizing s with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    refine Nat.le_trans ?_ (ih _)
    by_cases h : r = r' ∧ c.1 = a
    · obtain ⟨rfl, rfl⟩ := h
      rw [getBalance_setBalance_same]; exact Nat.le_add_right _ _
    · rw [getBalance_setBalance_other _ _ _ _ _ _ (by
        by_cases hr : r = r'
        · exact .inr fun ha => h ⟨hr, ha⟩
        · exact .inl hr)]
      exact Nat.le_refl _

/-- Nobody who is not on the list is credited. -/
theorem getBalance_creditAll_of_not_mem (r r' : ResourceId) (a : ActorId) (cs : Credits)
    (s : State) (h : r ≠ r' ∨ a ∉ cs.map Prod.fst) :
    getBalance (creditAll r cs s) r' a = getBalance s r' a := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [creditAll, ih _ (h.imp_right fun h hm => h (List.mem_cons_of_mem _ hm))]
    exact getBalance_setBalance_other _ _ _ _ _ _
      (h.imp_right fun h he => h (he ▸ List.mem_cons_self ..))

/-- Balances that agree at some accounts still do after one more write
    there. -/
private theorem agree_setBalance {r : ResourceId} {W : ActorId → Prop} {s s' : State}
    (h : ∀ a, W a → getBalance s r a = getBalance s' r a) (a : ActorId) {v v' : Amount}
    (hv : v = v') :
    ∀ b, W b → getBalance (setBalance s r a v) r b = getBalance (setBalance s' r a v') r b := by
  intro b hb
  subst hv
  by_cases hab : a = b
  · subst hab; rw [getBalance_setBalance_same, getBalance_setBalance_same]
  · rw [getBalance_setBalance_other _ _ _ _ _ _ (.inr hab),
      getBalance_setBalance_other _ _ _ _ _ _ (.inr hab), h b hb]

/-- Credits are a function of the balances they touch. -/
theorem creditAll_congr {r : ResourceId} {W : ActorId → Prop} (cs : Credits)
    (hcs : ∀ c ∈ cs, W c.1) {s s' : State}
    (h : ∀ a, W a → getBalance s r a = getBalance s' r a) :
    (CreditsBounded r cs s ↔ CreditsBounded r cs s') ∧
      ∀ a, W a → getBalance (creditAll r cs s) r a = getBalance (creditAll r cs s') r a := by
  induction cs generalizing s s' with
  | nil => exact ⟨Iff.rfl, h⟩
  | cons c cs ih =>
    have hc := h c.1 (hcs c List.mem_cons_self)
    have := ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc))
      (agree_setBalance h c.1 (congrArg (· + c.2) hc))
    exact ⟨and_congr (by unfold AmountBounded; rw [hc]) this.1, this.2⟩

/-- **The law is a function of the balances it names**: from states that
    agree there it applies or not together, and they agree there
    afterwards. -/
theorem payOut_congr {r : ResourceId} {W : ActorId → Prop} (payer : ActorId) (cs : Credits)
    (hp : W payer) (hcs : ∀ c ∈ cs, W c.1) {s s' : State}
    (h : ∀ a, W a → getBalance s r a = getBalance s' r a) :
    ((payOut r payer cs).pre s ↔ (payOut r payer cs).pre s') ∧
      ∀ a, W a → getBalance (step_impl s (payOut r payer cs)) r a
        = getBalance (step_impl s' (payOut r payer cs)) r a := by
  have key := creditAll_congr cs hcs (agree_setBalance h payer
    (congrArg (· - cs.total) (h payer hp)))
  have h_pre : (payOut r payer cs).pre s ↔ (payOut r payer cs).pre s' := by
    simp only [payOut]; rw [h payer hp]; exact and_congr Iff.rfl key.1
  refine ⟨h_pre, fun a ha => ?_⟩
  unfold step_impl
  by_cases hs : (payOut r payer cs).pre s
  · rw [ite_eq_left hs, ite_eq_left (h_pre.mp hs)]; exact key.2 a ha
  · rw [ite_eq_right hs, ite_eq_right (mt h_pre.mpr hs)]; exact h a ha

/-- The law moves no balance that it does not name. -/
theorem getBalance_payOut_of_not_named (r r' : ResourceId) (payer a : ActorId) (cs : Credits)
    (s : State) (h : r ≠ r' ∨ a ∉ payer :: cs.map Prod.fst) :
    getBalance ((payOut r payer cs).apply_impl s) r' a = getBalance s r' a := by
  show getBalance (creditAll r cs (debited r payer cs.total s)) r' a = _
  rw [getBalance_creditAll_of_not_mem _ _ _ _ _
    (h.imp_right fun h hm => h (List.mem_cons_of_mem _ hm))]
  exact getBalance_setBalance_other _ _ _ _ _ _
    (h.imp_right fun h he => h (he ▸ List.mem_cons_self))

/-- **What is paid out was there**: the supply stays as it was. -/
instance payOut_isConservative (r : ResourceId) (payer : ActorId) (cs : Credits) :
    IsConservative (payOut r payer cs) where
  conserves := by
    intro r' s hpre
    rw [step_impl, ite_eq_left hpre]
    show TotalSupply (creditAll r cs (debited r payer cs.total s)) r' = _
    by_cases hr : r = r'
    · subst hr
      have := totalSupply_setBalance s r payer (getBalance s r payer - cs.total)
      rw [totalSupply_creditAll]
      have : cs.total ≤ getBalance s r payer := hpre.1
      unfold debited; omega
    · unfold TotalSupply
      rw [creditAll_other r r' hr, debited, setBalance]
      dsimp only
      rw [RBMap.find?_insert_other _ r r' _ hr]

end Laws
end LegalKernel
