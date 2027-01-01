<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Economic invariants (design note)

How Knomosis classifies laws by their effect on the supply of a resource.
Everything here is outside the trusted core: it is stated against the
kernel's definitions, and a mistake in it can only invalidate a claim about
supply, not the kernel.

## The accounting lemma

Every argument about one law goes through one lemma of
`LegalKernel/Conservation.lean`:

```lean
theorem totalSupply_setBalance
    (s : State) (r : ResourceId) (a : ActorId) (v : Nat) :
    TotalSupply (setBalance s r a v) r + getBalance s r a =
    TotalSupply s r + v
```

Writing a balance moves the supply by exactly the change, said with a sum
because subtraction of `Nat` stops at zero.  Two writes, a debit and a credit
that reads the state after the debit (Genesis Plan §4.11), leave it alone,
also where somebody pays themselves.  The proof splits on whether the
resource and the actor are present, and leaves the rest to the
`RBMap.sumValues_insert_*` lemmas (§8.3).

## Two classes of laws

```lean
class IsConservative (t : Transition) : Prop where
  conserves : ∀ (r : ResourceId) (s : State), t.pre s →
              TotalSupply (step_impl s t) r = TotalSupply s r
```

`IsMonotonic` is the same with `TotalSupply s r ≤ TotalSupply (step_impl s t) r`:
the law never destroys supply.  Every conservative law is monotonic, by the
instance `monotonic_of_conservative`.

They are typeclasses for two reasons.  A list of laws whose elements all have
an instance (`ConservativeLawSet`, `MonotonicLawSet`) is checked by instance
search, so a deployment composes laws without repeating a proof.  And a law
that has no instance cannot be put in the list: the refusal is a type error,
with the negative theorem saying why.

| Law | `IsConservative` | `IsMonotonic` |
|---|---|---|
| `transfer` | yes | yes |
| `noop`, what an action denotes that moves no money | yes | yes |
| `deposit` | no (`deposit_not_conservative`) | yes |
| `withdraw` | no (`withdraw_not_conservative`) | no (`withdraw_not_monotonic`) |

Only the bridge changes supply: a deposit brings in what L1 locked, and a
withdrawal takes out what L1 pays.  No law mints, burns or hands out a
reward.  Those laws existed and were deleted (Genesis Plan, amendment 1.83),
because nothing on L1 would have backed what they created.

## From one step to every reachable state

`total_supply_global` (§5.3) says that if every law of a list conserves a
resource, its supply is the same in every state the list can reach.  Its
proof is one use of `invariant_preservation_via_laws`.  It takes the
hypothesis directly, so it applies also where laws conserve one resource and
not another.

Over the real runtime, with deposits and withdrawals, the statement that
matters is the bridge's: withdrawn plus supply is deposited
(`Bridge.chain_conserves`), which holds along every run under every policy.

## `transfer_arithmetic`

`omega` does not see nested `TotalSupply (setBalance (setBalance …))` terms as
variables.  So `transfer_conserves` hands its three equations to a private
lemma over six plain numbers, which `omega` solves.

## See also

- Genesis Plan §4.11 (the transfer), §5.3 and §5.6 (conservation), §8.1
  (`TotalSupply`), §8.3 (the map library), §15D (the bridge).
- [`decidability_discipline.md`](decidability_discipline.md): how
  preconditions are kept decidable.
