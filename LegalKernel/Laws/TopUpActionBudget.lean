-- SPDX-License-Identifier: GPL-3.0-or-later
import LegalKernel.Kernel
import LegalKernel.Conservation
import LegalKernel.Laws.AmountBound

namespace LegalKernel
namespace Laws

/-- Kernel-level transfer leg of action-budget top-up.

    `transfer`-shaped, ceiling conjunct included: the credit reads the
    POST-DEBIT state, so a top-up by the pool actor itself (`a =
    poolActor`, which the reserved-actor policy does not forbid) is
    bounded by its own balance rather than by twice it.  See
    `Laws/AmountBound.lean` for why the bound is a precondition. -/
def topUpActionBudget (a : ActorId) (gasResource : ResourceId)
    (gasAmount : Amount) (_budgetIncrement : Nat) (poolActor : ActorId) : Transition where
  pre := fun s =>
    getBalance s gasResource a ≥ gasAmount ∧
    AmountBounded (setBalance s gasResource a (getBalance s gasResource a - gasAmount))
      gasResource poolActor gasAmount
  decPre := fun _ => inferInstance
  apply_impl := fun s =>
    let s1 := setBalance s gasResource a (getBalance s gasResource a - gasAmount)
    setBalance s1 gasResource poolActor (getBalance s1 gasResource poolActor + gasAmount)

/-- Decidability sanity check: `topUpActionBudget`'s precondition is
    decidable on every state. -/
example (a : ActorId) (gasResource : ResourceId) (gasAmount : Amount)
    (budgetIncrement : Nat) (poolActor : ActorId) (s : State) :
    Decidable ((topUpActionBudget a gasResource gasAmount budgetIncrement
      poolActor).pre s) :=
  inferInstance

/-- `topUpActionBudget` conserves total supply at every resource: at the
    gas resource the debit and the credit cancel (the credit reads the
    post-debit balance, so a self-pool top-up conserves too), and every
    other resource's map is untouched.  Strategy: open `step_impl` under
    the precondition; at the gas resource chain two
    `totalSupply_setBalance` equations and close with `omega` over
    generalised atoms; elsewhere both writes miss the lookup. -/
instance topUpActionBudget_isConservative (a : ActorId) (gasResource : ResourceId)
    (gasAmount : Amount) (budgetIncrement : Nat) (poolActor : ActorId) :
    IsConservative (topUpActionBudget a gasResource gasAmount budgetIncrement poolActor) where
  conserves := by
    intro r' s hpre
    rw [step_impl, if_pos hpre]
    show TotalSupply ((topUpActionBudget a gasResource gasAmount budgetIncrement
      poolActor).apply_impl s) r' = TotalSupply s r'
    simp only [topUpActionBudget]
    by_cases hr : gasResource = r'
    · subst hr
      have key : ∀ (T0 T1 T2 B R1 amount : Nat), T1 + B = T0 + (B - amount) →
          T2 + R1 = T1 + (R1 + amount) → amount ≤ B → T2 = T0 := by omega
      exact key _ _ _ _ _ gasAmount
        (totalSupply_setBalance s gasResource a (getBalance s gasResource a - gasAmount))
        (totalSupply_setBalance
          (setBalance s gasResource a (getBalance s gasResource a - gasAmount)) gasResource
          poolActor
          (getBalance (setBalance s gasResource a (getBalance s gasResource a - gasAmount))
            gasResource poolActor + gasAmount))
        hpre.1
    · unfold TotalSupply setBalance
      rw [RBMap.find?_insert_other _ gasResource r' _ hr,
        RBMap.find?_insert_other _ gasResource r' _ hr]

end Laws
end LegalKernel
