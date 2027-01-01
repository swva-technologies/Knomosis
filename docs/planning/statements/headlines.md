# Headline statements

Generated and checked by `lake exe statement_check` (remediation plan
QG.10).  Each block is the elaborated statement of one `@[headline]` or
`@[headline_owed]` theorem, binders renamed by position.  CI fails when a
theorem's statement and its block differ, so a statement changes only by
a reviewed edit here.  `status:` is `approved` (signed off by a statement
reviewer), `baseline` (as it stood when the check began, not yet
reviewed) or `proposed`; `--write` resets a changed entry to `proposed`.

## LegalKernel.total_supply_global
status: baseline
```lean
∀ (x0 : LegalKernel.ResourceId) (x1 : Nat) (x2 : LegalKernel.State),
  LegalKernel.TotalSupplyEquals x0 x1 x2 →
    ∀ (x4 : List LegalKernel.Transition),
      (∀ (x5 : LegalKernel.Transition),
          x5 ∈ x4 →
            ∀ (x7 : LegalKernel.State),
              x5.pre x7 →
                LegalKernel.TotalSupply (LegalKernel.step_impl x7 x5) x0 =
                  LegalKernel.TotalSupply x7 x0) →
        ∀ (x6 : LegalKernel.State),
          LegalKernel.ReachableViaLaws x4 x2 x6 → LegalKernel.TotalSupplyEquals x0 x1 x6
```

## LegalKernel.Laws.transfer_conserves
status: baseline
```lean
∀ (x0 : LegalKernel.ResourceId) (x1 x2 : LegalKernel.ActorId) (x3 : LegalKernel.Amount)
  (x4 : LegalKernel.State),
  (LegalKernel.Laws.transfer x0 x1 x2 x3).pre x4 →
    LegalKernel.TotalSupply (LegalKernel.step_impl x4 (LegalKernel.Laws.transfer x0 x1 x2 x3)) x0 =
      LegalKernel.TotalSupply x4 x0
```

## LegalKernel.Encoding.action_roundtrip
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.Action) (x1 : LegalKernel.Encoding.Stream),
  LegalKernel.Encoding.Action.fieldsBounded x0 →
    LegalKernel.Encoding.Encodable.decode (LegalKernel.Encoding.Encodable.encode x0 ++ x1) =
      Except.ok (x0, x1)
```

## LegalKernel.Encoding.action_encode_injective
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Authority.Action),
  LegalKernel.Encoding.Action.fieldsBounded x0 →
    LegalKernel.Encoding.Action.fieldsBounded x1 →
      LegalKernel.Encoding.Encodable.encode x0 = LegalKernel.Encoding.Encodable.encode x1 → x0 = x1
```

## LegalKernel.Authority.signingInputWith_injective
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 x3 : LegalKernel.Authority.Action) (x4 x5 : LegalKernel.ActorId)
      (x6 x7 : LegalKernel.Authority.Nonce) (x8 x9 : LegalKernel.Authority.Limits)
      (x10 x11 : ByteArray),
      LegalKernel.Encoding.Action.fieldsBounded x2 →
        LegalKernel.Encoding.Action.fieldsBounded x3 →
          x6 < 256 ^ 8 →
            x7 < 256 ^ 8 →
              LegalKernel.Bridge.CollisionFreeOn
                  (LegalKernel.Authority.signingPreimages x0 x2 x4 x6 x8 x10 ++
                    LegalKernel.Authority.signingPreimages x0 x3 x5 x7 x9 x11)
                  x0 →
                LegalKernel.Authority.signingInputWith x0 x2 x4 x6 x8 x10 =
                    LegalKernel.Authority.signingInputWith x0 x3 x5 x7 x9 x11 →
                  x2 = x3 ∧ x4 = x5 ∧ x6 = x7 ∧ x8 = x9 ∧ x10 = x11
```

## LegalKernel.Authority.localPolicy_meta_action_independent
status: approved
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.ActorId)
  (x2 : LegalKernel.Authority.Action),
  LegalKernel.Authority.isMetaPolicyAction x2 = Bool.true →
    ∀ (x4 x5 : LegalKernel.Authority.LocalPolicies),
      LegalKernel.Authority.localPolicyPermits
          { base := x0.base, nonces := x0.nonces, registry := x0.registry, bridge := x0.bridge,
            localPolicies := x4, budgets := x0.budgets, governance := x0.governance,
            swaps := x0.swaps, deals := x0.deals, laws := x0.laws }
          x1 x2 ↔
        LegalKernel.Authority.localPolicyPermits
          { base := x0.base, nonces := x0.nonces, registry := x0.registry, bridge := x0.bridge,
            localPolicies := x5, budgets := x0.budgets, governance := x0.governance,
            swaps := x0.swaps, deals := x0.deals, laws := x0.laws }
          x1 x2
```

## LegalKernel.Encoding.signedAction_roundtrip
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.SignedAction) (x1 : LegalKernel.Encoding.Stream),
  LegalKernel.Encoding.SignedAction.fieldsBounded x0 →
    LegalKernel.Encoding.Encodable.decode (LegalKernel.Encoding.Encodable.encode x0 ++ x1) =
      Except.ok (x0, x1)
```

## LegalKernel.Encoding.signedAction_encode_injective
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Authority.SignedAction),
  LegalKernel.Encoding.SignedAction.fieldsBounded x0 →
    LegalKernel.Encoding.SignedAction.fieldsBounded x1 →
      LegalKernel.Encoding.Encodable.encode x0 = LegalKernel.Encoding.Encodable.encode x1 → x0 = x1
```

## LegalKernel.Encoding.BalanceMap.encode_injective
status: baseline
```lean
∀ (x0 x1 : LegalKernel.BalanceMap),
  (Std.TreeMap.toList x0).length < 256 ^ 8 →
    (Std.TreeMap.toList x1).length < 256 ^ 8 →
      (∀ (x4 : LegalKernel.ActorId × LegalKernel.Amount),
          x4 ∈ Std.TreeMap.toList x0 → x4.snd < 256 ^ 32) →
        (∀ (x5 : LegalKernel.ActorId × LegalKernel.Amount),
            x5 ∈ Std.TreeMap.toList x1 → x5.snd < 256 ^ 32) →
          LegalKernel.Encoding.BalanceMap.encode x0 = LegalKernel.Encoding.BalanceMap.encode x1 →
            Std.TreeMap.Equiv x0 x1
```

## LegalKernel.Encoding.State.encode_injective
status: baseline
```lean
∀ (x0 x1 : LegalKernel.State),
  x0.balances.toList.length < 256 ^ 8 →
    x1.balances.toList.length < 256 ^ 8 →
      (∀ (x4 : LegalKernel.ResourceId × LegalKernel.BalanceMap),
          x4 ∈ x0.balances.toList → (Std.TreeMap.toList x4.snd).length < 256 ^ 8) →
        (∀ (x5 : LegalKernel.ResourceId × LegalKernel.BalanceMap),
            x5 ∈ x1.balances.toList → (Std.TreeMap.toList x5.snd).length < 256 ^ 8) →
          (∀ (x6 : LegalKernel.ResourceId × LegalKernel.BalanceMap),
              x6 ∈ x0.balances.toList →
                ∀ (x8 : LegalKernel.ActorId × LegalKernel.Amount),
                  x8 ∈ Std.TreeMap.toList x6.snd → x8.snd < 256 ^ 32) →
            (∀ (x7 : LegalKernel.ResourceId × LegalKernel.BalanceMap),
                x7 ∈ x1.balances.toList →
                  ∀ (x9 : LegalKernel.ActorId × LegalKernel.Amount),
                    x9 ∈ Std.TreeMap.toList x7.snd → x9.snd < 256 ^ 32) →
              (∀ (x8 : LegalKernel.ResourceId × LegalKernel.BalanceMap),
                  x8 ∈ x0.balances.toList →
                    (LegalKernel.Encoding.BalanceMap.encodeAsBytes x8.snd).size < 256 ^ 8) →
                (∀ (x9 : LegalKernel.ResourceId × LegalKernel.BalanceMap),
                    x9 ∈ x1.balances.toList →
                      (LegalKernel.Encoding.BalanceMap.encodeAsBytes x9.snd).size < 256 ^ 8) →
                  LegalKernel.Encoding.State.encode x0 = LegalKernel.Encoding.State.encode x1 →
                    LegalKernel.Encoding.State.Equiv x0 x1
```

## LegalKernel.Encoding.NonceState.encode_injective
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Authority.NonceState),
  x0.next.toList.length < 256 ^ 8 →
    x1.next.toList.length < 256 ^ 8 →
      (∀ (x4 : LegalKernel.ActorId × LegalKernel.Authority.Nonce),
          x4 ∈ x0.next.toList → x4.snd < 256 ^ 8) →
        (∀ (x5 : LegalKernel.ActorId × LegalKernel.Authority.Nonce),
            x5 ∈ x1.next.toList → x5.snd < 256 ^ 8) →
          LegalKernel.Encoding.NonceState.encode x0 = LegalKernel.Encoding.NonceState.encode x1 →
            x0.next.Equiv x1.next
```

## LegalKernel.Encoding.Bridge.DepositRecord.encode_injective
status: approved
```lean
∀ (x0 x1 : LegalKernel.Bridge.DepositRecord),
  UInt64.toNat x0.resource < 256 ^ 8 ∧ x0.amount < 256 ^ 32 →
    UInt64.toNat x1.resource < 256 ^ 8 ∧ x1.amount < 256 ^ 32 →
      LegalKernel.Encoding.Bridge.DepositRecord.encode x0 =
          LegalKernel.Encoding.Bridge.DepositRecord.encode x1 →
        x0 = x1
```

## LegalKernel.Encoding.Bridge.PendingWithdrawal.encode_injective
status: approved
```lean
∀ (x0 x1 : LegalKernel.Bridge.PendingWithdrawal),
  UInt64.toNat x0.resource < 256 ^ 8 →
    x0.amount < 256 ^ 32 →
      x0.maxFee < 256 ^ 32 →
        x0.position < 256 ^ 8 →
          x0.wdId < 256 ^ 8 →
            UInt64.toNat x1.resource < 256 ^ 8 →
              x1.amount < 256 ^ 32 →
                x1.maxFee < 256 ^ 32 →
                  x1.position < 256 ^ 8 →
                    x1.wdId < 256 ^ 8 →
                      LegalKernel.Encoding.Bridge.PendingWithdrawal.encode x0 =
                          LegalKernel.Encoding.Bridge.PendingWithdrawal.encode x1 →
                        x0 = x1
```

## LegalKernel.Encoding.Bridge.BridgeState.encode_injective
status: approved
```lean
∀ (x0 x1 : LegalKernel.Bridge.BridgeState),
  x0.consumed.toList.length < 256 ^ 8 →
    x1.consumed.toList.length < 256 ^ 8 →
      (∀ (x4 : LegalKernel.Bridge.DepositId × LegalKernel.Bridge.DepositRecord),
          x4 ∈ x0.consumed.toList → x4.fst < 256 ^ 8) →
        (∀ (x5 : LegalKernel.Bridge.DepositId × LegalKernel.Bridge.DepositRecord),
            x5 ∈ x1.consumed.toList → x5.fst < 256 ^ 8) →
          (∀ (x6 : LegalKernel.Bridge.DepositId × LegalKernel.Bridge.DepositRecord),
              x6 ∈ x0.consumed.toList →
                (LegalKernel.Encoding.Bridge.DepositRecord.encodeAsBytes x6.snd).size < 256 ^ 8) →
            (∀ (x7 : LegalKernel.Bridge.DepositId × LegalKernel.Bridge.DepositRecord),
                x7 ∈ x1.consumed.toList →
                  (LegalKernel.Encoding.Bridge.DepositRecord.encodeAsBytes x7.snd).size < 256 ^ 8) →
              (∀ (x8 : LegalKernel.Bridge.DepositId × LegalKernel.Bridge.DepositRecord),
                  x8 ∈ x0.consumed.toList →
                    UInt64.toNat x8.snd.resource < 256 ^ 8 ∧ x8.snd.amount < 256 ^ 32) →
                (∀ (x9 : LegalKernel.Bridge.DepositId × LegalKernel.Bridge.DepositRecord),
                    x9 ∈ x1.consumed.toList →
                      UInt64.toNat x9.snd.resource < 256 ^ 8 ∧ x9.snd.amount < 256 ^ 32) →
                  x0.pending.toList.length < 256 ^ 8 →
                    x1.pending.toList.length < 256 ^ 8 →
                      (∀
                          (x12 :
                            LegalKernel.Bridge.WithdrawalId × LegalKernel.Bridge.PendingWithdrawal),
                          x12 ∈ x0.pending.toList → x12.fst < 256 ^ 8) →
                        (∀
                            (x13 :
                              LegalKernel.Bridge.WithdrawalId ×
                                LegalKernel.Bridge.PendingWithdrawal),
                            x13 ∈ x1.pending.toList → x13.fst < 256 ^ 8) →
                          (∀
                              (x14 :
                                LegalKernel.Bridge.WithdrawalId ×
                                  LegalKernel.Bridge.PendingWithdrawal),
                              x14 ∈ x0.pending.toList →
                                (LegalKernel.Encoding.Bridge.PendingWithdrawal.encodeAsBytes
                                      x14.snd).size <
                                  256 ^ 8) →
                            (∀
                                (x15 :
                                  LegalKernel.Bridge.WithdrawalId ×
                                    LegalKernel.Bridge.PendingWithdrawal),
                                x15 ∈ x1.pending.toList →
                                  (LegalKernel.Encoding.Bridge.PendingWithdrawal.encodeAsBytes
                                        x15.snd).size <
                                    256 ^ 8) →
                              (∀
                                  (x16 :
                                    LegalKernel.Bridge.WithdrawalId ×
                                      LegalKernel.Bridge.PendingWithdrawal),
                                  x16 ∈ x0.pending.toList →
                                    UInt64.toNat x16.snd.resource < 256 ^ 8 ∧
                                      x16.snd.amount < 256 ^ 32 ∧
                                        x16.snd.maxFee < 256 ^ 32 ∧
                                          x16.snd.position < 256 ^ 8 ∧ x16.snd.wdId < 256 ^ 8) →
                                (∀
                                    (x17 :
                                      LegalKernel.Bridge.WithdrawalId ×
                                        LegalKernel.Bridge.PendingWithdrawal),
                                    x17 ∈ x1.pending.toList →
                                      UInt64.toNat x17.snd.resource < 256 ^ 8 ∧
                                        x17.snd.amount < 256 ^ 32 ∧
                                          x17.snd.maxFee < 256 ^ 32 ∧
                                            x17.snd.position < 256 ^ 8 ∧ x17.snd.wdId < 256 ^ 8) →
                                  x0.nextWdId < 256 ^ 8 →
                                    x1.nextWdId < 256 ^ 8 →
                                      LegalKernel.Encoding.Bridge.BridgeState.encode x0 =
                                          LegalKernel.Encoding.Bridge.BridgeState.encode x1 →
                                        x0.consumed.Equiv x1.consumed ∧
                                          x0.pending.Equiv x1.pending ∧ x0.nextWdId = x1.nextWdId
```

## LegalKernel.FaultProof.balancesBounded_apply_impl
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.Action) (x1 : LegalKernel.ActorId) (x2 : LegalKernel.State),
  (∀ (x3 : LegalKernel.ResourceId) (x4 : LegalKernel.ActorId),
      LegalKernel.getBalance x2 x3 x4 < LegalKernel.Laws.maxAmount) →
    (x0.toTransition x1).pre x2 →
      ∀ (x5 : LegalKernel.ResourceId) (x6 : LegalKernel.ActorId),
        LegalKernel.getBalance ((x0.toTransition x1).apply_impl x2) x5 x6 <
          LegalKernel.Laws.maxAmount
```

## LegalKernel.FaultProof.expectsNonce_le_of_reachableIn
status: baseline
```lean
∀ {x0 : LegalKernel.Authority.PublicKey → ByteArray → LegalKernel.Authority.Signature → Bool}
  {x1 : LegalKernel.Authority.AuthorityPolicy} {x2 : ByteArray} {x3 : Nat}
  {x4 x5 : LegalKernel.Authority.ExtendedState},
  LegalKernel.FaultProof.AdmissibleReachableIn x0 x1 x2 x3 x4 x5 →
    ∀ (x7 : LegalKernel.ActorId),
      LegalKernel.Authority.expectsNonce x5 x7 ≤ LegalKernel.Authority.expectsNonce x4 x7 + x3
```

## LegalKernel.FaultProof.canonicalBounds_base_amt_of_reachable
status: baseline
```lean
∀ {x0 : LegalKernel.Authority.PublicKey → ByteArray → LegalKernel.Authority.Signature → Bool}
  {x1 : LegalKernel.Authority.AuthorityPolicy} {x2 : ByteArray}
  {x3 x4 : LegalKernel.Authority.ExtendedState},
  LegalKernel.FaultProof.BalancesBounded x3 →
    LegalKernel.FaultProof.AdmissibleReachable x0 x1 x2 x3 x4 →
      ∀ (x7 : LegalKernel.ResourceId × LegalKernel.BalanceMap),
        x7 ∈ x4.base.balances.toList →
          ∀ (x9 : LegalKernel.ActorId × LegalKernel.Amount),
            x9 ∈ Std.TreeMap.toList x7.snd → x9.snd < 256 ^ 32
```

## LegalKernel.FaultProof.apply_bridge_admissible_with_budget_eq
status: approved
```lean
∀ (x0 : LegalKernel.Authority.PublicKey → ByteArray → LegalKernel.Authority.Signature → Bool)
  (x1 : LegalKernel.Authority.AuthorityPolicy) (x2 : ByteArray)
  (x3 : LegalKernel.Authority.ExtendedState) (x4 : LegalKernel.Authority.LedgerAction) (x5 : Nat)
  (x6 : LegalKernel.Bridge.BridgeAdmissibleWith x0 x1 x2 x3 x4),
  LegalKernel.Bridge.apply_bridge_admissible_with_budget x0 x1 x2 x3 x4 x5 x6 =
    if LegalKernel.FaultProof.stepGatesAdmit x3 x4 x5 = Bool.true then
      Option.some (LegalKernel.FaultProof.productionApplyBudget x3 x4 x5)
    else Option.none
```

## LegalKernel.Bridge.pool_covers_unspent_budget
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig),
  LegalKernel.Bridge.PoolGuardedPolicy x0.policy →
    ∀ (x2 : LegalKernel.Runtime.ReplayPoint) (x3 : List (Nat × LegalKernel.Authority.LedgerAction)),
      (∀ (x4 : LegalKernel.Authority.LedgerAction),
          x4 ∈ LegalKernel.Runtime.runtimeFoldLogged x0 x2 x3 → x4.terms.pay ≤ x4.terms.charge) →
        LegalKernel.Authority.weiPerBudgetUnit * x2.state.budgets.total ≤
            LegalKernel.getBalance x2.state.base 0 LegalKernel.Bridge.gasPoolActor →
          have x6 := (LegalKernel.Runtime.runtimeFold x0 x2 x3).state;
          LegalKernel.Authority.weiPerBudgetUnit * x6.budgets.total ≤
            LegalKernel.getBalance x6.base 0 LegalKernel.Bridge.gasPoolActor
```

## LegalKernel.Runtime.ext_impl_noop_if_not_pre
status: approved
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.Runtime.ExtTransition),
  ¬x1.pre x0 → LegalKernel.Runtime.ext_step_impl x0 x1 = x0
```

## LegalKernel.Runtime.ext_impl_refines_spec
status: approved
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.Runtime.ExtTransition),
  x1.pre x0 → LegalKernel.Runtime.ext_step_impl x0 x1 = x1.apply_impl x0
```

## LegalKernel.Runtime.ext_invariant_preservation
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.ExtTransition → Prop) (x1 : LegalKernel.Authority.ExtendedState → Prop)
  (x2 : LegalKernel.Authority.ExtendedState),
  x1 x2 →
    (∀ (x4 : LegalKernel.Authority.ExtendedState) (x5 : LegalKernel.Runtime.ExtTransition),
        x0 x5 → x1 x4 → x5.pre x4 → x1 (LegalKernel.Runtime.ext_step_impl x4 x5)) →
      ∀ (x5 : LegalKernel.Authority.ExtendedState),
        LegalKernel.Runtime.ExtReachable x0 x2 x5 → x1 x5
```

## LegalKernel.Runtime.runtimeStep_ext
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 x2 : LegalKernel.Authority.ExtendedState) (x3 : Nat)
  (x4 : LegalKernel.Authority.LedgerAction),
  LegalKernel.Runtime.runtimeStep x0 x1 x3 x4 = Except.ok x2 →
    ∃ x6, x6.pre x1 ∧ x2 = LegalKernel.Runtime.ext_step_impl x1 x6
```

## LegalKernel.Runtime.queued_ignores_nonce
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Authority.ExtendedState) (x2 : Nat)
  (x3 : LegalKernel.Authority.Action) (x4 : LegalKernel.ActorId)
  (x5 : LegalKernel.Authority.NonceState),
  LegalKernel.Runtime.runtimeStep x0
      { base := x1.base, nonces := x5, registry := x1.registry, bridge := x1.bridge,
        localPolicies := x1.localPolicies, budgets := x1.budgets, governance := x1.governance,
        swaps := x1.swaps, deals := x1.deals, laws := x1.laws }
      x2 { action := x3, signer := x4, origin := LegalKernel.Authority.Origin.queued } =
    Except.map
      (fun x6 =>
        { base := x6.base, nonces := x5, registry := x6.registry, bridge := x6.bridge,
          localPolicies := x6.localPolicies, budgets := x6.budgets, governance := x6.governance,
          swaps := x6.swaps, deals := x6.deals, laws := x6.laws })
      (LegalKernel.Runtime.runtimeStep x0 x1 x2
        { action := x3, signer := x4, origin := LegalKernel.Authority.Origin.queued })
```

## LegalKernel.Runtime.queued_needs_no_budget
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 x2 : LegalKernel.Authority.ExtendedState) (x3 : Nat)
  (x4 : LegalKernel.Authority.Action) (x5 : LegalKernel.ActorId),
  LegalKernel.Runtime.runtimeStep x0 x1 x3
        { action := x4, signer := x5, origin := LegalKernel.Authority.Origin.queued } =
      Except.ok x2 →
    (∀ (x7 : LegalKernel.ActorId),
        x2.budgets.balance x7 +
            LegalKernel.Authority.budgetChargeTo (LegalKernel.Authority.budgetSold x4) x5 x7 =
          x1.budgets.balance x7 + LegalKernel.Authority.budgetCreditTo x4 x7) ∧
      ∀ (x7 : LegalKernel.Authority.BudgetState),
        (∀ (x8 : LegalKernel.ActorId), x7.balance x8 ≤ x1.budgets.balance x8) →
          LegalKernel.Authority.budgetSold x4 ≤ x7.balance x5 →
            ∃ x10,
              LegalKernel.Runtime.runtimeStep x0
                  { base := x1.base, nonces := x1.nonces, registry := x1.registry,
                    bridge := x1.bridge, localPolicies := x1.localPolicies, budgets := x7,
                    governance := x1.governance, swaps := x1.swaps, deals := x1.deals,
                    laws := x1.laws }
                  x3 { action := x4, signer := x5, origin := LegalKernel.Authority.Origin.queued } =
                Except.ok x10
```

## LegalKernel.Runtime.disabled_key_never_signs
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Authority.ExtendedState) (x2 : Nat)
  (x3 : LegalKernel.Authority.SignedAction) (x4 : LegalKernel.Authority.Terms)
  (x5 : LegalKernel.Authority.PublicKey),
  x1.registry[x3.signer]? = Option.some x5 →
    ByteArray.size x5 = 0 →
      LegalKernel.Runtime.runtimeStep x0 x1 x2 (↑x3 x4) =
        Except.error LegalKernel.Runtime.ProcessError.notAdmissible
```

## LegalKernel.Runtime.key_changes_only_by_owner
status: approved
```lean
∀ {x0 : LegalKernel.Runtime.RuntimeConfig},
  LegalKernel.Runtime.KeysOwnerBound x0.policy →
    ∀ {x2 x3 : LegalKernel.Authority.ExtendedState} {x4 : Nat}
      {x5 : LegalKernel.Authority.LedgerAction},
      LegalKernel.Runtime.runtimeStep x0 x2 x4 x5 = Except.ok x3 →
        ∀ {x7 : LegalKernel.ActorId},
          x3.registry[x7]? ≠ x2.registry[x7]? →
            x5.signer = x7 ∧
              (x5.origin = LegalKernel.Authority.Origin.queued ∨
                ∃ x9 x10 x11 x12 x13,
                  x5.origin = LegalKernel.Authority.Origin.signed x9 x10 x11 x12 ∧
                    x2.registry[x7]? = Option.some x13 ∧
                      ByteArray.size x13 ≠ 0 ∧
                        x0.verify x13
                            (LegalKernel.Authority.signingInput x5.action x7 x9 x12 x0.deploymentId)
                            x10 =
                          Bool.true)
```

## LegalKernel.Bridge.chain_conserves
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : List LegalKernel.ResourceId)
  (x2 x3 : LegalKernel.Runtime.ReplayPoint),
  LegalKernel.Runtime.RuntimeReachable x0 x2 x3 →
    LegalKernel.Bridge.BridgeGenesisOk x1 x2.state → LegalKernel.Bridge.BridgeGenesisOk x1 x3.state
```

## LegalKernel.Bridge.chain_solvent
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : List LegalKernel.ResourceId)
  (x2 : LegalKernel.Authority.ExtendedState),
  LegalKernel.Bridge.BridgeGenesisOk x1 x2 →
    ∀ (x4 : List (Nat × LegalKernel.Authority.LedgerAction)) (x5 : LegalKernel.ResourceId),
      x5 ∈ x1 →
        LegalKernel.Bridge.totalWithdrawn (LegalKernel.Runtime.runtimeReplay x0 x2 x4) x5 ≤
          LegalKernel.Bridge.totalDeposited (LegalKernel.Runtime.runtimeReplay x0 x2 x4) x5
```

## LegalKernel.Bridge.chain_accounting_equation
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : List LegalKernel.ResourceId)
  (x2 : LegalKernel.Authority.ExtendedState),
  LegalKernel.Bridge.BridgeGenesisOk x1 x2 →
    ∀ (x4 : List (Nat × LegalKernel.Authority.LedgerAction)) (x5 : LegalKernel.ResourceId),
      x5 ∈ x1 →
        have x7 := LegalKernel.Runtime.runtimeReplay x0 x2 x4;
        LegalKernel.Bridge.totalDeposited x7 x5 =
          LegalKernel.Bridge.totalWithdrawn x7 x5 + LegalKernel.Bridge.bridgeEscrowBalance x7 x5
```

## LegalKernel.Bridge.Lane.batch_slots_disjoint
status: approved
```lean
∀ (x0 : LegalKernel.Bridge.Lane) (x1 : List LegalKernel.Bridge.InboxEntry),
  List.Pairwise (fun x2 x3 => x3.turn = x2.turn → x3.first + x3.slots ≤ x2.first) (x0.schedule x1) ∧
    ∀ (x2 : Nat),
      LegalKernel.Bridge.usedIn x2 (x0.schedule x1) ≤ x0.capacity ∧
        ∀ (x3 : Nat),
          x3 < LegalKernel.Bridge.usedIn x2 (x0.schedule x1) ↔
            ∃ x4, x4 ∈ x0.schedule x1 ∧ x4.turn = x2 ∧ x4.first ≤ x3 ∧ x3 < x4.first + x4.slots
```

## LegalKernel.Bridge.Lane.forced_included
status: approved
```lean
∀ (x0 : LegalKernel.Bridge.Lane) (x1 : List LegalKernel.Bridge.InboxEntry)
  (x2 : LegalKernel.Bridge.InboxEntry),
  List.Pairwise (fun x3 x4 => x3.block ≤ x4.block) (x1 ++ [x2]) →
    x2.slots ≤ x0.largest →
      have x5 := x0.place (x0.schedule x1) x2;
      x2.block + LegalKernel.Bridge.delayBlocks ≤ x5.turn * LegalKernel.Bridge.turnBlocks ∧
        x5.turn ≤
            x2.due +
              LegalKernel.Bridge.backlog x2.due (x0.schedule x1) / (x0.capacity - x0.largest + 1) ∧
          (x0.accepts (x0.schedule x1) x2 →
            ∀ (x7 : List LegalKernel.Bridge.InboxEntry), x5 ∈ x0.schedule (x1 ++ x2 :: x7))
```

## LegalKernel.FaultProof.smtRoot_perm
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : Nat) (x3 x4 : LegalKernel.FaultProof.SmtEntries),
      List.Perm x3 x4 →
        LegalKernel.FaultProof.BitsDistinctBelow x2 x3 →
          LegalKernel.FaultProof.smtRoot x0 x2 x3 = LegalKernel.FaultProof.smtRoot x0 x2 x4
```

## LegalKernel.FaultProof.adjacent_divBelow_ne
status: approved
```lean
∀ (x0 x1 x2 : ByteArray) (x3 : Nat),
  LegalKernel.FaultProof.pathLess x0 x1 = Bool.true →
    LegalKernel.FaultProof.pathLess x1 x2 = Bool.true →
      LegalKernel.FaultProof.divBelow LegalKernel.FaultProof.smtDepth x0 x1 = Option.some x3 →
        LegalKernel.FaultProof.divBelow LegalKernel.FaultProof.smtDepth x1 x2 ≠ Option.some x3
```

## LegalKernel.FaultProof.pathLess_total
status: baseline
```lean
∀ (x0 x1 : ByteArray),
  LegalKernel.FaultProof.divBelow LegalKernel.FaultProof.smtDepth x0 x1 ≠ Option.none →
    LegalKernel.FaultProof.pathLess x0 x1 = Bool.false →
      LegalKernel.FaultProof.pathLess x1 x0 = Bool.true
```

## LegalKernel.FaultProof.pathLess_trans
status: baseline
```lean
∀ (x0 x1 x2 : ByteArray),
  LegalKernel.FaultProof.pathLess x0 x1 = Bool.true →
    LegalKernel.FaultProof.pathLess x1 x2 = Bool.true →
      LegalKernel.FaultProof.pathLess x0 x2 = Bool.true
```

## LegalKernel.FaultProof.frontierShapeOk_nil_of_cons
status: approved
```lean
∀ {x0 : ByteArray → ByteArray} (x1 : LegalKernel.FaultProof.CellTag)
  (x2 : List LegalKernel.FaultProof.CellTag),
  LegalKernel.FaultProof.frontierShapeOk x0 (x1 :: x2) [] = Bool.false
```

## LegalKernel.FaultProof.keysSeparated_cellTags
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : List LegalKernel.FaultProof.CellTag), LegalKernel.FaultProof.KeysSeparated x0 x2
```

## LegalKernel.FaultProof.pathSorted_frontierOf
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : List LegalKernel.FaultProof.CellTag),
      LegalKernel.FaultProof.pathSorted x0 (LegalKernel.FaultProof.frontierOf x0 x2) = Bool.true
```

## LegalKernel.FaultProof.frontierOf_keys_nodup
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : List LegalKernel.FaultProof.CellTag),
      (List.map (LegalKernel.FaultProof.smtCellKey x0)
          (LegalKernel.FaultProof.frontierOf x0 x2)).Nodup
```

## LegalKernel.FaultProof.smtRoot_perm_of_eq_under_collision_free
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : Nat) (x3 x4 : LegalKernel.FaultProof.SmtEntries),
      LegalKernel.FaultProof.BitsDistinctBelow x2 x3 →
        LegalKernel.FaultProof.BitsDistinctBelow x2 x4 →
          (∀ (x7 : ByteArray × ByteArray), x7 ∈ x3 → x7.fst.size = 32) →
            (∀ (x8 : ByteArray × ByteArray), x8 ∈ x4 → x8.fst.size = 32) →
              LegalKernel.Bridge.CollisionFreeOn
                  (LegalKernel.FaultProof.smtPreimages x0 x2 x3 ++
                    LegalKernel.FaultProof.smtPreimages x0 x2 x4)
                  (LegalKernel.FaultProof.cutHash x0) →
                LegalKernel.FaultProof.smtRoot x0 x2 x3 = LegalKernel.FaultProof.smtRoot x0 x2 x4 →
                  List.Perm x3 x4
```

## LegalKernel.FaultProof.multiSiblings_congr
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ {x2 : Type} (x3 : Nat) (x4 x5 : LegalKernel.FaultProof.SmtEntries)
      (x6 : List (ByteArray × x2)),
      LegalKernel.FaultProof.AgreeOffOpened x6 x4 x5 →
        LegalKernel.FaultProof.BitsDistinctBelow x3 x4 →
          LegalKernel.FaultProof.BitsDistinctBelow x3 x5 →
            LegalKernel.FaultProof.multiSiblings x0 x3 x4 x6 =
              LegalKernel.FaultProof.multiSiblings x0 x3 x5 x6
```

## LegalKernel.FaultProof.multiSiblings_key_congr
status: approved
```lean
∀ {x0 : ByteArray → ByteArray} {x1 x2 : Type} (x3 : Nat) (x4 : LegalKernel.FaultProof.SmtEntries)
  (x5 : List (ByteArray × x1)) (x6 : List (ByteArray × x2)),
  List.map Prod.fst x5 = List.map Prod.fst x6 →
    LegalKernel.FaultProof.multiSiblings x0 x3 x4 x5 =
      LegalKernel.FaultProof.multiSiblings x0 x3 x4 x6
```

## LegalKernel.FaultProof.expandMultiProof_buildMultiProof
status: approved
```lean
∀ (x0 : List (ByteArray × ByteArray)) (x1 : List ByteArray),
  LegalKernel.FaultProof.expandMultiProof x1.length (LegalKernel.FaultProof.buildMultiProof x0 x1) =
    x1
```

## LegalKernel.FaultProof.isWellFormedFor_buildMultiProof
status: approved
```lean
∀ (x0 : List (ByteArray × ByteArray)) (x1 : List ByteArray),
  (∀ (x2 : Nat), x2 < x1.length → x1[x2]!.size = 32) →
    (∀ (x3 : ByteArray × ByteArray), x3 ∈ x0 → x3.fst.size = 32 ∧ x3.snd.size = 32) →
      (LegalKernel.FaultProof.buildMultiProof x0 x1).isWellFormedFor x1.length = Bool.true
```

## LegalKernel.FaultProof.SmtMultiProof.root_proveCells
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : Bool) (x3 : LegalKernel.FaultProof.SmtEntries)
      (x4 : List LegalKernel.FaultProof.OpenedCell),
      x4 ≠ [] →
        (∀ (x6 : LegalKernel.FaultProof.OpenedCell),
            x6 ∈ x4 → LegalKernel.FaultProof.Opens x0 x3 x6) →
          LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth x4 →
            LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth x3 →
              (∀ (x9 : LegalKernel.FaultProof.OpenedCell), x9 ∈ x4 → x9.fst.size = 32) →
                (∀ (x10 : ByteArray × ByteArray), x10 ∈ x3 → x10.fst.size = 32) →
                  LegalKernel.FaultProof.SmtMultiProof.root x0
                      (LegalKernel.FaultProof.proveCells x0 x3 x4) x2 x4 =
                    Option.some
                      (LegalKernel.FaultProof.smtRoot x0 LegalKernel.FaultProof.smtDepth x3)
```

## LegalKernel.FaultProof.SmtMultiProof.opens_of_root
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ {x2 : LegalKernel.FaultProof.SmtMultiProof} {x3 : LegalKernel.FaultProof.SmtEntries}
      {x4 : List LegalKernel.FaultProof.OpenedCell},
      LegalKernel.FaultProof.SmtMultiProof.root x0 x2 Bool.true x4 =
          Option.some (LegalKernel.FaultProof.smtRoot x0 LegalKernel.FaultProof.smtDepth x3) →
        LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth x3 →
          (∀ (x7 : LegalKernel.FaultProof.OpenedCell), x7 ∈ x4 → x7.fst.size = 32) →
            (∀ (x8 : ByteArray × ByteArray), x8 ∈ x3 → x8.fst.size = 32) →
              LegalKernel.Bridge.CollisionFreeOn
                  (LegalKernel.FaultProof.SmtMultiProof.preimages x0 x2 x4 ++
                    LegalKernel.FaultProof.smtPreimages x0 LegalKernel.FaultProof.smtDepth x3)
                  (LegalKernel.FaultProof.cutHash x0) →
                (∀ (x10 : LegalKernel.FaultProof.OpenedCell),
                    x10 ∈ x4 ++ x2.witnessCells → LegalKernel.FaultProof.Opens x0 x3 x10) ∧
                  LegalKernel.FaultProof.expandMultiProof
                      (LegalKernel.FaultProof.gapCount LegalKernel.FaultProof.smtDepth
                        (x4 ++ x2.witnessCells))
                      x2 =
                    LegalKernel.FaultProof.multiSiblings x0 LegalKernel.FaultProof.smtDepth x3
                      (x4 ++ x2.witnessCells)
```

## LegalKernel.FaultProof.SmtMultiProof.opened_unique
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ {x2 x3 : LegalKernel.FaultProof.SmtMultiProof} {x4 : ByteArray}
      {x5 x6 : List LegalKernel.FaultProof.OpenedCell},
      LegalKernel.FaultProof.SmtMultiProof.root x0 x2 Bool.true x5 = Option.some x4 →
        LegalKernel.FaultProof.SmtMultiProof.root x0 x3 Bool.true x6 = Option.some x4 →
          (∀ (x9 : LegalKernel.FaultProof.OpenedCell), x9 ∈ x5 → x9.fst.size = 32) →
            (∀ (x10 : LegalKernel.FaultProof.OpenedCell), x10 ∈ x6 → x10.fst.size = 32) →
              LegalKernel.Bridge.CollisionFreeOn
                  (LegalKernel.FaultProof.SmtMultiProof.preimages x0 x2 x5 ++
                    LegalKernel.FaultProof.SmtMultiProof.preimages x0 x3 x6)
                  (LegalKernel.FaultProof.cutHash x0) →
                ∀ {x12 : ByteArray} {x13 x14 : Option ByteArray},
                  (x12, x13) ∈ x5 → (x12, x14) ∈ x6 → x13 = x14
```

## LegalKernel.FaultProof.SmtMultiProof.root_of_agree
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ {x2 : LegalKernel.FaultProof.SmtMultiProof} {x3 x4 : LegalKernel.FaultProof.SmtEntries}
      {x5 x6 : List LegalKernel.FaultProof.OpenedCell},
      LegalKernel.FaultProof.SmtMultiProof.root x0 x2 Bool.true x5 =
          Option.some (LegalKernel.FaultProof.smtRoot x0 LegalKernel.FaultProof.smtDepth x3) →
        x5 ≠ [] →
          LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth x3 →
            LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth x4 →
              (∀ (x11 : LegalKernel.FaultProof.OpenedCell), x11 ∈ x5 → x11.fst.size = 32) →
                (∀ (x12 : ByteArray × ByteArray), x12 ∈ x3 → x12.fst.size = 32) →
                  (∀ (x13 : ByteArray × ByteArray), x13 ∈ x4 → x13.fst.size = 32) →
                    List.map Prod.fst x6 = List.map Prod.fst x5 →
                      (∀ (x15 : LegalKernel.FaultProof.OpenedCell),
                          x15 ∈ x6 → LegalKernel.FaultProof.Opens x0 x4 x15) →
                        LegalKernel.FaultProof.AgreeOffOpened x5 x3 x4 →
                          LegalKernel.Bridge.CollisionFreeOn
                              (LegalKernel.FaultProof.SmtMultiProof.preimages x0 x2 x5 ++
                                LegalKernel.FaultProof.smtPreimages x0
                                  LegalKernel.FaultProof.smtDepth x3)
                              (LegalKernel.FaultProof.cutHash x0) →
                            LegalKernel.FaultProof.SmtMultiProof.root x0 x2 Bool.false x6 =
                              Option.some
                                (LegalKernel.FaultProof.smtRoot x0 LegalKernel.FaultProof.smtDepth
                                  x4)
```

## LegalKernel.FaultProof.commitExtendedStateWith_determines_cells
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 x3 : LegalKernel.Authority.ExtendedState),
      LegalKernel.FaultProof.StateCellsWellFormed x2 →
        LegalKernel.FaultProof.StateCellsWellFormed x3 →
          LegalKernel.Bridge.CollisionFreeOn
              (LegalKernel.FaultProof.stateCommitSmtPreimages x0 x2 x3)
              (LegalKernel.FaultProof.cutHash x0) →
            LegalKernel.FaultProof.commitExtendedStateWith x0 x2 =
                LegalKernel.FaultProof.commitExtendedStateWith x0 x3 →
              ∀ (x8 : LegalKernel.FaultProof.CellTag),
                LegalKernel.FaultProof.getCellValue x2 x8 =
                  LegalKernel.FaultProof.getCellValue x3 x8
```

## LegalKernel.FaultProof.commitExtendedStateWith_eq_of_cells_agree
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 x3 : LegalKernel.Authority.ExtendedState),
      LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
          (LegalKernel.FaultProof.stateCellEntries x0 x2) →
        LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
            (LegalKernel.FaultProof.stateCellEntries x0 x3) →
          (∀ (x6 : LegalKernel.FaultProof.CellTag),
              LegalKernel.FaultProof.getCellValue x2 x6 =
                LegalKernel.FaultProof.getCellValue x3 x6) →
            LegalKernel.FaultProof.commitExtendedStateWith x0 x2 =
              LegalKernel.FaultProof.commitExtendedStateWith x0 x3
```

## LegalKernel.FaultProof.multiFold_eq_commit_pre
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Authority.ExtendedState) (x3 : List LegalKernel.FaultProof.CellTag),
      x3 ≠ [] →
        LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
            (LegalKernel.FaultProof.stateCellEntries x0 x2) →
          (∀ (x6 : LegalKernel.FaultProof.CellTag),
              x6 ∈ x3 →
                ∀ (x8 : LegalKernel.FaultProof.CellTag),
                  LegalKernel.FaultProof.getCellValue x2 x8 ≠
                      LegalKernel.FaultProof.canonicalAbsentValue x8 →
                    LegalKernel.FaultProof.smtCellKey x0 x8 =
                        LegalKernel.FaultProof.smtCellKey x0 x6 →
                      x8 = x6) →
            (List.map (LegalKernel.FaultProof.smtCellKey x0) x3).Nodup →
              LegalKernel.FaultProof.SmtMultiProof.root x0
                  (LegalKernel.FaultProof.proveStateCells x0 x2 x3) Bool.true
                  (LegalKernel.FaultProof.openedOf x0 x2 x3) =
                Option.some (LegalKernel.FaultProof.commitExtendedStateWith x0 x2)
```

## LegalKernel.FaultProof.multiFold_eq_commit_post
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 x3 : LegalKernel.Authority.ExtendedState) (x4 : List LegalKernel.FaultProof.CellTag),
      x4 ≠ [] →
        (∀ (x6 : LegalKernel.FaultProof.CellTag),
            ¬x6 ∈ x4 →
              LegalKernel.FaultProof.getCellValue x3 x6 =
                LegalKernel.FaultProof.getCellValue x2 x6) →
          LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
              (LegalKernel.FaultProof.stateCellEntries x0 x2) →
            LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
                (LegalKernel.FaultProof.stateCellEntries x0 x3) →
              (∀ (x9 : LegalKernel.FaultProof.CellTag),
                  x9 ∈ x4 →
                    ∀ (x11 : LegalKernel.FaultProof.CellTag),
                      LegalKernel.FaultProof.getCellValue x3 x11 ≠
                          LegalKernel.FaultProof.canonicalAbsentValue x11 →
                        LegalKernel.FaultProof.smtCellKey x0 x11 =
                            LegalKernel.FaultProof.smtCellKey x0 x9 →
                          x11 = x9) →
                (List.map (LegalKernel.FaultProof.smtCellKey x0) x4).Nodup →
                  LegalKernel.FaultProof.SmtMultiProof.root x0
                      (LegalKernel.FaultProof.proveStateCells x0 x2 x4) Bool.false
                      (LegalKernel.FaultProof.openedOf x0 x3 x4) =
                    Option.some (LegalKernel.FaultProof.commitExtendedStateWith x0 x3)
```

## LegalKernel.FaultProof.getCellValue_setCell_ne
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 x2 : LegalKernel.FaultProof.CellTag)
  (x3 : ByteArray),
  x1 ≠ x2 →
    LegalKernel.FaultProof.getCellValue (LegalKernel.FaultProof.setCell x0 x2 x3) x1 =
      LegalKernel.FaultProof.getCellValue x0 x1
```

## LegalKernel.FaultProof.getCellValue_setCell_getCellValue
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Authority.ExtendedState) (x2 : LegalKernel.FaultProof.CellTag),
  LegalKernel.FaultProof.ExtendedState.CanonicalBounds x1 →
    (x2.appendOnly = Bool.true →
        LegalKernel.FaultProof.getCellValue x1 x2 = LegalKernel.FaultProof.canonicalAbsentValue x2 →
          LegalKernel.FaultProof.getCellValue x0 x2 =
            LegalKernel.FaultProof.canonicalAbsentValue x2) →
      LegalKernel.FaultProof.getCellValue
          (LegalKernel.FaultProof.setCell x0 x2 (LegalKernel.FaultProof.getCellValue x1 x2)) x2 =
        LegalKernel.FaultProof.getCellValue x1 x2
```

## LegalKernel.FaultProof.writeSetComplete_stepFunction
status: approved
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.Authority.LedgerAction) (x2 : Nat),
  LegalKernel.FaultProof.WriteSetComplete x0 (LegalKernel.FaultProof.stepFunction x0 x1 x2) x1
```

## LegalKernel.FaultProof.plannedBalances_alias_consistent
status: baseline
```lean
∀ (x0 : LegalKernel.FaultProof.BalanceReader) (x1 : LegalKernel.Authority.Action)
  (x2 : LegalKernel.ActorId) (x3 : List ((LegalKernel.ResourceId × LegalKernel.ActorId) × Nat)),
  LegalKernel.FaultProof.plannedBalances x0 x1 x2 = Option.some x3 →
    LegalKernel.FaultProof.aliasConsistent x3 = Bool.true
```

## LegalKernel.FaultProof.verifierPostRootMulti_sound
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Authority.ExtendedState) (x3 : LegalKernel.Authority.LedgerAction)
      (x4 : Nat) (x5 : LegalKernel.FaultProof.MultiBundle)
      (x6 : LegalKernel.FaultProof.StateCommit),
      LegalKernel.FaultProof.StateCellsWellFormed x2 →
        LegalKernel.FaultProof.ExtendedState.CanonicalBounds x2 →
          LegalKernel.Bridge.CollisionFreeOn (LegalKernel.FaultProof.verifierPreimages x0 x2 x3 x5)
              (LegalKernel.FaultProof.cutHash x0) →
            LegalKernel.FaultProof.verifierPostRootMultiWith x0
                  (LegalKernel.FaultProof.commitExtendedStateWith x0 x2) x3 x4 x5 =
                Option.some x6 →
              x6 =
                LegalKernel.FaultProof.commitExtendedStateWith x0
                  (LegalKernel.FaultProof.stepFunction x2 x3 x4)
```

## LegalKernel.FaultProof.verifierPostRootMulti_eq_none_iff
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Authority.ExtendedState) (x3 : LegalKernel.Authority.LedgerAction)
      (x4 : Nat) (x5 : LegalKernel.FaultProof.MultiBundle),
      LegalKernel.FaultProof.StateCellsWellFormed x2 →
        LegalKernel.FaultProof.ExtendedState.CanonicalBounds x2 →
          LegalKernel.Encoding.Action.fieldsBounded x3.action →
            LegalKernel.Bridge.CollisionFreeOn
                (LegalKernel.FaultProof.verifierPreimages x0 x2 x3 x5)
                (LegalKernel.FaultProof.cutHash x0) →
              (LegalKernel.FaultProof.verifierPostRootMultiWith x0
                    (LegalKernel.FaultProof.commitExtendedStateWith x0 x2) x3 x4 x5 =
                  Option.none ↔
                LegalKernel.FaultProof.bundleShapeOk x0
                    (LegalKernel.FaultProof.commitExtendedStateWith x0 x2) x3 x5 =
                  Bool.false)
```

## LegalKernel.FaultProof.verifierPostRootMulti_complete
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Authority.ExtendedState) (x3 : LegalKernel.Authority.LedgerAction)
      (x4 : Nat),
      LegalKernel.FaultProof.StateCellsWellFormed x2 →
        LegalKernel.FaultProof.ExtendedState.CanonicalBounds x2 →
          LegalKernel.Encoding.Action.fieldsBounded x3.action →
            LegalKernel.Bridge.CollisionFreeOn
                (List.map LegalKernel.FaultProof.cellKeyPreimage
                  (LegalKernel.FaultProof.stepCells x2 x3 x2.bridge.nextWdId))
                x0 →
              LegalKernel.FaultProof.verifierPostRootMultiWith x0
                  (LegalKernel.FaultProof.commitExtendedStateWith x0 x2) x3 x4
                  (LegalKernel.FaultProof.stepMultiBundleWith x0 x2 x3) =
                Option.some
                  (LegalKernel.FaultProof.commitExtendedStateWith x0
                    (LegalKernel.FaultProof.stepFunction x2 x3 x4))
```

## LegalKernel.FaultProof.verifierAdmissible_iff
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Authority.PublicKey → ByteArray → LegalKernel.Authority.Signature → Bool)
      (x3 : LegalKernel.Authority.PolicyTable) (x4 : ByteArray)
      (x5 : LegalKernel.Authority.ExtendedState) (x6 : LegalKernel.Authority.LedgerAction)
      (x7 : Nat) (x8 : LegalKernel.FaultProof.MultiBundle),
      LegalKernel.FaultProof.StateCellsWellFormed x5 →
        LegalKernel.FaultProof.ExtendedState.CanonicalBounds x5 →
          LegalKernel.Bridge.CollisionFreeOn (LegalKernel.FaultProof.verifierPreimages x0 x5 x6 x8)
              (LegalKernel.FaultProof.cutHash x0) →
            LegalKernel.FaultProof.bundleShapeOk x0
                  (LegalKernel.FaultProof.commitExtendedStateWith x0 x5) x6 x8 =
                Bool.true →
              (LegalKernel.FaultProof.verifierAdmissible x2 x3 x4
                    (LegalKernel.FaultProof.bundleValueAt x8) x6 x7 =
                  Bool.true ↔
                LegalKernel.Bridge.BridgeAdmissibleWith x2 x3.toPolicy x4 x5 x6 ∧
                  LegalKernel.FaultProof.stepGatesAdmit x5 x6 x7 = Bool.true)
```

## LegalKernel.FaultProof.osp_adjudicates_runtimeStep
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Runtime.RuntimeConfig) (x3 : LegalKernel.Authority.PolicyTable),
      x2.policy = x3.toPolicy →
        ∀ (x5 : LegalKernel.Authority.ExtendedState) (x6 : Nat)
          (x7 : LegalKernel.Authority.SlotRates) (x8 : List LegalKernel.Encoding.Stream)
          (x9 : LegalKernel.FaultProof.MultiBundle) (x10 : LegalKernel.FaultProof.StateCommit),
          LegalKernel.FaultProof.StateCellsWellFormed x5 →
            LegalKernel.FaultProof.ExtendedState.CanonicalBounds x5 →
              LegalKernel.Bridge.CollisionFreeOn
                  (LegalKernel.FaultProof.slotPreimages x0 x5 x7 x8 x9)
                  (LegalKernel.FaultProof.cutHash x0) →
                LegalKernel.FaultProof.slotPostRoot x0 x2.verify x3 x2.deploymentId
                      (LegalKernel.FaultProof.commitExtendedStateWith x0 x5) x6 x7 x8 x9 =
                    Option.some x10 →
                  x10 =
                    LegalKernel.FaultProof.commitExtendedStateWith x0
                      (LegalKernel.FaultProof.slotStep x2 x5 x6 x7 x8)
```

## LegalKernel.FaultProof.slot_step_total
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Runtime.RuntimeConfig) (x3 : LegalKernel.Authority.PolicyTable),
      x2.policy = x3.toPolicy →
        ∀ (x5 : LegalKernel.Authority.ExtendedState) (x6 : Nat)
          (x7 : LegalKernel.Authority.SlotRates) (x8 : List LegalKernel.Encoding.Stream),
          LegalKernel.FaultProof.StateCellsWellFormed x5 →
            LegalKernel.FaultProof.ExtendedState.CanonicalBounds x5 →
              LegalKernel.Bridge.CollisionFreeOn (LegalKernel.FaultProof.slotKeyPreimages x5 x7 x8)
                  x0 →
                LegalKernel.FaultProof.slotPostRoot x0 x2.verify x3 x2.deploymentId
                    (LegalKernel.FaultProof.commitExtendedStateWith x0 x5) x6 x7 x8
                    (LegalKernel.FaultProof.slotBundle x0 x5 x7 x8) =
                  Option.some
                    (LegalKernel.FaultProof.commitExtendedStateWith x0
                      (LegalKernel.FaultProof.slotStep x2 x5 x6 x7 x8))
```

## LegalKernel.Runtime.only_recorded_deposits_credited
status: approved
```lean
∀ {x0 : LegalKernel.Runtime.RuntimeConfig} {x1 : List LegalKernel.ResourceId}
  {x2 : LegalKernel.Authority.ExtendedState} {x3 : List LegalKernel.Runtime.L1Deposit}
  {x4 : List (Nat × LegalKernel.Runtime.ListEntry)},
  LegalKernel.Runtime.DepositsFromL1 x1 x2 →
    LegalKernel.Runtime.BridgeAccepts x1 x3 →
      ∀ (x7 : LegalKernel.Bridge.DepositId) (x8 : LegalKernel.Bridge.DepositRecord),
        (LegalKernel.Runtime.runList x0 x3 x2 x4).bridge.consumed[x7]? = Option.some x8 →
          x7 ∈ LegalKernel.Runtime.depositIds x4 ∧
            Option.map LegalKernel.Runtime.L1Deposit.entry x3[x7]? = Option.some x8
```

## LegalKernel.Runtime.deposit_always_applies
status: approved
```lean
∀ {x0 : LegalKernel.Runtime.RuntimeConfig} {x1 : List LegalKernel.ResourceId}
  {x2 : LegalKernel.Authority.ExtendedState} {x3 : List LegalKernel.Runtime.L1Deposit}
  {x4 : List (Nat × LegalKernel.Runtime.ListEntry)},
  LegalKernel.Runtime.DepositsFromL1 x1 x2 →
    LegalKernel.Runtime.BridgeAccepts x1 x3 →
      (LegalKernel.Runtime.depositIds x4).Nodup →
        ∀ (x8 x9 : List (Nat × LegalKernel.Runtime.ListEntry)) (x10 : Nat)
          (x11 : LegalKernel.Bridge.DepositId) (x12 : LegalKernel.Runtime.L1Deposit),
          x4 = x8 ++ (x10, LegalKernel.Runtime.ListEntry.deposit x11) :: x9 →
            x3[x11]? = Option.some x12 →
              (LegalKernel.Runtime.runList x0 x3 x2 x8).budgets.balance x12.recipient + x12.units <
                  2 ^ 64 →
                ∃ x16,
                  LegalKernel.Runtime.runtimeStep x0 (LegalKernel.Runtime.runList x0 x3 x2 x8) x10
                      (x12.ledgerAction x11) =
                    Except.ok x16
```

## LegalKernel.Bridge.Inbox.queued_acts_only_as_caller
status: approved
```lean
∀ (x0 : LegalKernel.Bridge.Lane) (x1 : List LegalKernel.Bridge.InboxCall),
  4 + x1.length < 2 ^ 63 →
    ∀ (x3 : LegalKernel.Bridge.QueuedEntry),
      x3 ∈ (LegalKernel.Bridge.Inbox.ofCalls x0 x1).queue →
        ∃ x5,
          x5 ∈ x1 ∧
            x3.action =
                { action := x5.action, signer := x3.action.signer,
                  origin := LegalKernel.Authority.Origin.queued } ∧
              (∀ (x6 : LegalKernel.Bridge.EthAddress),
                  (LegalKernel.Bridge.Inbox.ofCalls x0 x1).book.lookup x6 =
                      Option.some x3.action.signer ↔
                    x6 = x5.caller) ∧
                4 ≤ UInt64.toNat x3.action.signer ∧ UInt64.toNat x3.action.signer < 2 ^ 63
```

## LegalKernel.Bridge.holder_fixed
status: approved
```lean
∀ (x0 : Nat → Nat → Nat → Nat) (x1 x2 : Nat)
  (x3 : List (LegalKernel.Bridge.EthAddress × Nat × LegalKernel.Bridge.SeatCall)),
  (∀ (x4 : LegalKernel.Bridge.EthAddress × Nat × LegalKernel.Bridge.SeatCall),
      x4 ∈ x3 →
        x2 / LegalKernel.Bridge.periodTurns ≤ x4.snd.fst + 1 ∧
          x4.snd.fst ≤ x2 / LegalKernel.Bridge.periodTurns + 1) →
    ∀ (x5 : List LegalKernel.Bridge.Seat),
      have x6 :=
        List.foldl (fun x6 x7 => LegalKernel.Bridge.changeSeats x6 x7.fst x7.snd.fst x7.snd.snd) x5
          x3;
      LegalKernel.Bridge.holder x0 x6 x1 x2 = LegalKernel.Bridge.holder x0 x5 x1 x2 ∨
        LegalKernel.Bridge.holder x0 x6 x1 x2 = Option.none
```

## LegalKernel.Runtime.L1Inbox.order_from_l1
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.InboxRules) (x1 x2 : List LegalKernel.Runtime.L1Call) (x3 : Nat),
  (∀ (x4 : LegalKernel.Runtime.L1Call), x4 ∈ x2 → LegalKernel.Bridge.turnCloses x3 ≤ x4.block) →
    (LegalKernel.Runtime.L1Inbox.ofCalls x0 (x1 ++ x2)).turnList x3 =
      (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).turnList x3
```

## LegalKernel.Runtime.L1Inbox.entries_ignore_sequencers
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.InboxRules) (x1 : List LegalKernel.Runtime.L1Call),
  have x2 := List.filter (fun x2 => !LegalKernel.Runtime.L1Inbox.L1Call.ofSequencer x2) x1;
  (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).queue =
      (LegalKernel.Runtime.L1Inbox.ofCalls x0 x2).queue ∧
    (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).deposits =
        (LegalKernel.Runtime.L1Inbox.ofCalls x0 x2).deposits ∧
      (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).relays =
        (LegalKernel.Runtime.L1Inbox.ofCalls x0 x2).relays
```

## LegalKernel.Runtime.L1Inbox.queued_runs
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.InboxRules) (x1 : List LegalKernel.Runtime.L1Call)
  (x2 : LegalKernel.Bridge.QueuedEntry),
  x2 ∈ (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).queue.queue →
    (x2.place.turn * LegalKernel.Governance.slotsPerTurn + x2.place.first,
        LegalKernel.Runtime.ListEntry.queued x2.action.signer x2.action.action) ∈
      (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).turnList x2.place.turn
```

## LegalKernel.Runtime.L1Inbox.deposit_runs
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.InboxRules) (x1 : List LegalKernel.Runtime.L1Call)
  (x2 : LegalKernel.Bridge.DepositId),
  x2 < (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).record.length →
    ∃ x4,
      x4 ∈ (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).depositPlaces ∧
        (x4.turn * LegalKernel.Governance.slotsPerTurn +
                (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).queueEnd x4.turn +
              x4.first,
            LegalKernel.Runtime.ListEntry.deposit x2) ∈
          (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).turnList x4.turn
```

## LegalKernel.Runtime.L1Inbox.relayed_included
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.InboxRules) (x1 : List LegalKernel.Runtime.L1Call)
  (x2 : LegalKernel.Runtime.RelayEntry),
  x2 ∈ (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).relays →
    ∀ (x4 : Nat),
      x4 < x2.slots.length →
        (x2.place.turn * LegalKernel.Governance.slotsPerTurn +
                  (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).depositsEnd x2.place.turn +
                x2.place.first +
              x4,
            LegalKernel.Runtime.ListEntry.posted x2.rates
              (LegalKernel.Encoding.blobRest x2.slots x4)) ∈
          (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).turnList x2.place.turn
```

## LegalKernel.Runtime.L1Inbox.posted_by_holder
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.InboxRules) (x1 : List LegalKernel.Runtime.L1Call),
  (∀ (x2 : LegalKernel.Runtime.Posting),
      x2 ∈ (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).postings →
        ∃ x4 x5 x6,
          x1 = x4 ++ x5 :: x6 ∧
            x5.msg = LegalKernel.Runtime.L1Msg.post x2.turn x2.slots ∧
              x2 = (LegalKernel.Runtime.L1Inbox.ofCalls x0 x4).postingOf x5 x2.turn x2.slots ∧
                LegalKernel.Runtime.L1Inbox.holderOf x0 (LegalKernel.Runtime.L1Inbox.ofCalls x0 x4)
                      x2.turn =
                    Option.some x5.caller ∧
                  LegalKernel.Bridge.turnOpens x2.turn < x5.block ∧
                    x5.block < LegalKernel.Bridge.turnCloses x2.turn) ∧
    (List.map LegalKernel.Runtime.Posting.turn
        (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).postings).Nodup
```

## LegalKernel.Runtime.L1Inbox.draw_from_fixed_block
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.InboxRules) (x1 : List LegalKernel.Runtime.L1Call) {x2 x3 : Nat},
  (x2, x3) ∈ (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).draws →
    ∃ x5,
      x2 = x5 + 1 ∧
        x3 = x0.random (LegalKernel.Runtime.L1Inbox.drawBlock x5) ∧
          ∃ x6,
            x6 ∈ x1 ∧
              LegalKernel.Runtime.L1Inbox.drawBlock x5 < x6.block ∧
                x6.block < LegalKernel.Bridge.turnOpens (x2 * LegalKernel.Bridge.periodTurns)
```

## LegalKernel.Runtime.L1Inbox.poster_pay_le_charges
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.InboxRules) (x1 : List LegalKernel.Runtime.L1Call) (x2 : Nat)
  (x3 : Nat × LegalKernel.Runtime.ListEntry),
  x3 ∈ (LegalKernel.Runtime.L1Inbox.ofCalls x0 x1).turnList x2 →
    x3.snd.terms.pay ≤ x3.snd.terms.charge
```

## LegalKernel.Runtime.L1Inbox.poster_pay_le_cost_plus_margin
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.InboxRules) (x1 : List LegalKernel.Runtime.L1Call),
  have x2 := LegalKernel.Runtime.L1Inbox.ofCalls x0 x1;
  (∀ (x3 : LegalKernel.Runtime.Posting),
      x3 ∈ x2.postings →
        ∃ x5 x6 x7,
          x1 = x5 ++ x6 :: x7 ∧
            x6.msg = LegalKernel.Runtime.L1Msg.post x3.turn x3.slots ∧
              10 * (10 ^ 9 * x2.paidIn x3.turn (x2.entriesEnd x3.turn) x3.slots.length) ≤
                11 *
                  (((LegalKernel.Runtime.L1Inbox.ofCalls x0 x5).feesOf x6).cost
                      x3.slots.length).wei) ∧
    ∀ (x3 : LegalKernel.Runtime.RelayEntry),
      x3 ∈ x2.relays →
        ∃ x5 x6 x7 x8,
          x1 = x5 ++ x6 :: x7 ∧
            x6.msg = LegalKernel.Runtime.L1Msg.relay x3.slots x8 ∧
              10 *
                  (10 ^ 9 *
                    x2.paidIn x3.place.turn (x2.depositsEnd x3.place.turn + x3.place.first)
                      x3.slots.length) ≤
                11 *
                  (((LegalKernel.Runtime.L1Inbox.ofCalls x0 x5).relayFees x6 x3.slots x8).cost
                      x3.slots.length).wei
```

## LegalKernel.Runtime.charge_le_signed_max
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 x2 : LegalKernel.Authority.ExtendedState) (x3 : Nat)
  (x4 : LegalKernel.Authority.SignedAction) (x5 : LegalKernel.Authority.Terms),
  LegalKernel.Runtime.runtimeStep x0 x1 x3 (↑x4 x5) = Except.ok x2 →
    x1.budgets.balance x4.signer + LegalKernel.Authority.budgetCreditTo x4.action x4.signer ≤
      x2.budgets.balance x4.signer + x4.limits.maxCharge.toNat +
        LegalKernel.Authority.budgetSold x4.action
```

## LegalKernel.Runtime.past_limits_is_noop
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Authority.ExtendedState) (x2 : Nat)
  (x3 : LegalKernel.Authority.SignedAction) (x4 : LegalKernel.Authority.Terms),
  x3.limits.maxCharge.toNat < x4.charge ∨ x3.limits.lastTurn < LegalKernel.Governance.turnOf x2 →
    LegalKernel.FaultProof.runOrSkip x0 x1 x2 (↑x3 x4) = x1
```

## LegalKernel.Runtime.stateCellsWellFormed_of_runtimeReachable
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 x2 : LegalKernel.Runtime.ReplayPoint),
  LegalKernel.FaultProof.StateCellsWellFormed x1.state →
    LegalKernel.Runtime.RuntimeReachable x0 x1 x2 →
      LegalKernel.FaultProof.StateCellsWellFormed x2.state
```

## LegalKernel.Runtime.canonicalBounds_of_runtimeReachable
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 x2 : LegalKernel.Runtime.ReplayPoint),
  LegalKernel.FaultProof.ExtendedState.CanonicalBounds x1.state →
    LegalKernel.Runtime.HeadRoom x1 (x2.idx - x1.idx) →
      LegalKernel.Runtime.RuntimeReachable x0 x1 x2 →
        LegalKernel.FaultProof.ExtendedState.CanonicalBounds x2.state
```

## LegalKernel.Runtime.nonce_never_reused
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  (List.filterMap LegalKernel.Authority.LedgerAction.usedNonce?
      (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2)).Nodup
```

## LegalKernel.Runtime.deposit_never_reapplied
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  (List.filterMap LegalKernel.Authority.LedgerAction.depositId?
        (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2)).Nodup ∧
    ∀ (x3 : LegalKernel.Bridge.DepositId),
      x3 ∈
          List.filterMap LegalKernel.Authority.LedgerAction.depositId?
            (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2) →
        x1.state.bridge.consumed.contains x3 = Bool.false
```

## LegalKernel.Runtime.vote_counted_once
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  (List.filterMap LegalKernel.Runtime.ballotKey
      (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2)).Nodup
```

## LegalKernel.Runtime.tally_eq_votes_cast
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  x1.state.governance = LegalKernel.Governance.GovernanceState.empty →
    ∀ {x4 : LegalKernel.Governance.RoomId} {x5 : LegalKernel.Governance.ProposalId}
      {x6 : LegalKernel.Governance.Proposal},
      (LegalKernel.Runtime.runtimeFold x0 x1 x2).state.governance.proposal? x4 x5 = Option.some x6 →
        ∀ (x8 : LegalKernel.Governance.Choice),
          x6.count x8 =
            (List.filter (LegalKernel.Runtime.isBallot x4 x5 x8)
                (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2)).length
```

## LegalKernel.Runtime.enacted_requires_quorum
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  x1.state.governance = LegalKernel.Governance.GovernanceState.empty →
    ∀ {x4 : LegalKernel.Governance.RoomId} {x5 : LegalKernel.Governance.ProposalId}
      {x6 : LegalKernel.Governance.Proposal},
      (LegalKernel.Runtime.runtimeFold x0 x1 x2).state.governance.proposal? x4 x5 = Option.some x6 →
        x6.outcome = LegalKernel.Governance.Outcome.enacted →
          x6.rule.quorumBps.toNat * x6.electorate.toNat ≤
              10000 *
                (x6.count LegalKernel.Governance.Choice.approve +
                    x6.count LegalKernel.Governance.Choice.reject +
                  x6.count LegalKernel.Governance.Choice.abstain) ∧
            x6.rule.thresholdBps.toNat *
                  (x6.count LegalKernel.Governance.Choice.approve +
                    x6.count LegalKernel.Governance.Choice.reject) <
                10000 * x6.count LegalKernel.Governance.Choice.approve ∧
              x6.rule.minApprovals.toNat ≤ x6.count LegalKernel.Governance.Choice.approve
```

## LegalKernel.Runtime.treasury_outflow_requires_enactment
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  x1.state.governance = LegalKernel.Governance.GovernanceState.empty →
    ∀ (x4 : LegalKernel.Governance.RoomId),
      x4 < LegalKernel.Governance.firstTreasury →
        ∀ (x6 : LegalKernel.ResourceId),
          have x7 :=
            List.filterMap (LegalKernel.Runtime.payoutFrom x4 x6)
              (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2);
          have x8 :=
            List.filterMap (LegalKernel.Runtime.agentTakes x4 x6)
              (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2);
          LegalKernel.getBalance x1.state.base x6 (LegalKernel.Governance.treasuryOf x4) ≤
              LegalKernel.getBalance (LegalKernel.Runtime.runtimeFold x0 x1 x2).state.base x6
                  (LegalKernel.Governance.treasuryOf x4) +
                ((List.map Prod.snd x7).sum + x8.sum) ∧
            (List.map Prod.fst x7).Nodup ∧
              ∀ (x9 : LegalKernel.Governance.ProposalId × LegalKernel.Amount),
                x9 ∈ x7 →
                  ∃ x11,
                    (LegalKernel.Runtime.runtimeFold x0 x1 x2).state.governance.proposal? x4
                          x9.fst =
                        Option.some x11 ∧
                      x11.outcome = LegalKernel.Governance.Outcome.enacted
```

## LegalKernel.Runtime.round_price_uniform
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig),
  LegalKernel.Runtime.ReserveGuardedPolicy x0.policy →
    ∀ (x2 : LegalKernel.Runtime.ReplayPoint) (x3 : List (Nat × LegalKernel.Authority.LedgerAction)),
      x2.state.swaps = LegalKernel.Swaps.SwapState.empty →
        ∀ (x5 : LegalKernel.Swaps.RoundId),
          have x6 := LegalKernel.Runtime.swapLog (LegalKernel.Runtime.runtimeFoldLogged x0 x2 x3);
          ∃ x7,
            x7.tx = x6.taken x5 0 ∧
              x7.ty = x6.taken x5 1 ∧
                (∀ (x8 : LegalKernel.ResourceId) (x9 : LegalKernel.ActorId),
                    x6.Ordered ((x5, x8), x9) → x7.sound) ∧
                  ∀ (x8 : LegalKernel.ResourceId) (x9 : LegalKernel.ActorId)
                    (x10 : LegalKernel.Amount),
                    (((x5, x8), x9), x10) ∈ x6.settled →
                      x10 = x7.out x8 (x6.paidInto ((x5, x8), x9))
```

## LegalKernel.Runtime.order_gets_its_minimum
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig),
  LegalKernel.Runtime.ReserveGuardedPolicy x0.policy →
    ∀ (x2 : LegalKernel.Runtime.ReplayPoint) (x3 : List (Nat × LegalKernel.Authority.LedgerAction)),
      x2.state.swaps = LegalKernel.Swaps.SwapState.empty →
        have x5 := LegalKernel.Runtime.swapLog (LegalKernel.Runtime.runtimeFoldLogged x0 x2 x3);
        ∀ (x6 : LegalKernel.Swaps.OrderKey) (x7 : LegalKernel.Amount),
          (x6, x7) ∈ x5.settled → x5.asked x6 ≤ x7
```

## LegalKernel.Runtime.accepted_order_settles
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig),
  LegalKernel.Runtime.ReserveGuardedPolicy x0.policy →
    ∀ (x2 : LegalKernel.Runtime.ReplayPoint) (x3 : List (Nat × LegalKernel.Authority.LedgerAction)),
      x2.state.swaps = LegalKernel.Swaps.SwapState.empty →
        LegalKernel.FaultProof.BalancesBounded x2.state →
          have x6 := LegalKernel.Runtime.swapLog (LegalKernel.Runtime.runtimeFoldLogged x0 x2 x3);
          have x7 := (LegalKernel.Runtime.runtimeFold x0 x2 x3).state;
          (List.map Prod.fst x6.settled).Nodup ∧
            ∀ (x8 : LegalKernel.Swaps.OrderKey),
              x6.Ordered x8 →
                (∀ (x10 : LegalKernel.Amount), ¬(x8, x10) ∈ x6.settled) →
                  ∀ (x11 : LegalKernel.Governance.Turn) (x12 : LegalKernel.ActorId),
                    x8.fst.fst < LegalKernel.Swaps.roundOf x11 →
                      ∃ x14,
                        (LegalKernel.Authority.nextSwaps x11
                                (LegalKernel.Authority.Action.swap
                                  (LegalKernel.Swaps.SwapAction.settle x8.fst.fst x8.fst.snd x8.snd
                                    x14))
                                x12 x7.base x7.swaps).isSome =
                            Bool.true ∧
                          0 < x14 ∧
                            x14 ≤
                              LegalKernel.Authority.reserveOf x7.base
                                (LegalKernel.Swaps.paidIn x8.fst.snd)
```

## LegalKernel.Runtime.round_conserves
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig),
  LegalKernel.Runtime.ReserveGuardedPolicy x0.policy →
    ∀ (x2 : LegalKernel.Runtime.ReplayPoint) (x3 : List (Nat × LegalKernel.Authority.LedgerAction)),
      x2.state.swaps = LegalKernel.Swaps.SwapState.empty →
        have x5 := (LegalKernel.Runtime.runtimeFold x0 x2 x3).state;
        x5.swaps.owes 0 ≤ LegalKernel.Authority.reserveOf x5.base 0 ∧
          x5.swaps.owes 1 ≤ LegalKernel.Authority.reserveOf x5.base 1 ∧
            LegalKernel.Authority.reserveOf x2.state.base 0 *
                LegalKernel.Authority.reserveOf x2.state.base 1 ≤
              (LegalKernel.Authority.reserveOf x5.base 0 - x5.swaps.owes 0) *
                (LegalKernel.Authority.reserveOf x5.base 1 - x5.swaps.owes 1)
```

## LegalKernel.Deals.Deal.ruling_is_an_offer
status: approved
```lean
∀ {x0 : LegalKernel.Deals.Deal} {x1 : Nat},
  x0.Good x1 →
    ∀ {x3 : LegalKernel.Governance.Turn} {x4 : LegalKernel.Deals.Deal.Result}
      {x5 : LegalKernel.Deals.Side},
      x0.result x3 = Option.some x4 →
        x4.loser = Option.some x5 → x0.offer x5.other = Option.some x4.share
```

## LegalKernel.Deals.Deal.result_final
status: approved
```lean
∀ {x0 : LegalKernel.Deals.Deal} {x1 x2 : LegalKernel.Governance.Turn}
  {x3 : LegalKernel.Deals.Deal.Result},
  x0.result x1 = Option.some x3 → x1 ≤ x2 → x0.result x2 = Option.some x3
```

## LegalKernel.Deals.Deal.loser_pays
status: approved
```lean
∀ {x0 : LegalKernel.Deals.Deal} {x1 : LegalKernel.Deals.Deal.Result},
  (x1.loser = Option.some LegalKernel.Deals.Side.payee →
      (x0.split x1).fst = x0.terms.amount - x1.share + x0.terms.deposit) ∧
    (x1.loser = Option.some LegalKernel.Deals.Side.payer →
      x0.byPayee.isSome = Bool.true → (x0.split x1).snd.fst = x1.share + x0.terms.deposit)
```

## LegalKernel.Runtime.court_holds_what_it_owes
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig),
  LegalKernel.Runtime.CourtGuardedPolicy x0.policy →
    ∀ (x2 : LegalKernel.Runtime.ReplayPoint) (x3 : List (Nat × LegalKernel.Authority.LedgerAction)),
      x2.state.deals = LegalKernel.Deals.DealState.empty →
        (LegalKernel.Runtime.runtimeFold x0 x2 x3).idx ≤ 2 ^ 64 →
          ∀ (x6 : LegalKernel.ResourceId),
            (LegalKernel.Runtime.runtimeFold x0 x2 x3).state.deals.owed x6 ≤
              LegalKernel.getBalance (LegalKernel.Runtime.runtimeFold x0 x2 x3).state.base x6
                LegalKernel.Bridge.courtActor
```

## LegalKernel.Runtime.deal_always_closes
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig),
  LegalKernel.Runtime.CourtGuardedPolicy x0.policy →
    ∀ (x2 : LegalKernel.Runtime.ReplayPoint) (x3 : List (Nat × LegalKernel.Authority.LedgerAction)),
      x2.state.deals = LegalKernel.Deals.DealState.empty →
        (LegalKernel.Runtime.runtimeFold x0 x2 x3).idx ≤ 2 ^ 64 →
          ∀ {x6 : LegalKernel.Deals.DealId} {x7 : LegalKernel.Deals.Deal},
            (LegalKernel.Runtime.runtimeFold x0 x2 x3).state.deals.deal? x6 = Option.some x7 →
              ∀ {x9 : LegalKernel.Governance.Turn},
                (LegalKernel.Runtime.runtimeFold x0 x2 x3).idx /
                      LegalKernel.Governance.slotsPerTurn ≤
                    UInt64.toNat x9 →
                  x7.terms.last.toNat + 24 * LegalKernel.Deals.dayTurns ≤ UInt64.toNat x9 →
                    ∀ (x12 : LegalKernel.ActorId),
                      ∃ x13 x14 x15 x16,
                        (LegalKernel.Authority.nextDeals x9
                                (LegalKernel.Authority.Action.deal
                                  (LegalKernel.Deals.DealAction.close x6 x7.terms.resource
                                    x7.terms.payee x13 x14 x15 x16))
                                x12 (LegalKernel.Runtime.runtimeFold x0 x2 x3).state.deals).isSome =
                            Bool.true ∧
                          x14 + x15 + x16 ≤
                            LegalKernel.getBalance
                              (LegalKernel.Runtime.runtimeFold x0 x2 x3).state.base
                              x7.terms.resource LegalKernel.Bridge.courtActor
```

## LegalKernel.Runtime.close_pays_what_is_held
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig),
  LegalKernel.Runtime.CourtGuardedPolicy x0.policy →
    ∀ (x2 : LegalKernel.Runtime.ReplayPoint) (x3 : List (Nat × LegalKernel.Authority.LedgerAction)),
      x2.state.deals = LegalKernel.Deals.DealState.empty →
        (LegalKernel.Runtime.runtimeFold x0 x2 x3).idx ≤ 2 ^ 64 →
          ∀ {x6 : LegalKernel.Deals.DealId} {x7 : LegalKernel.Deals.Deal},
            (LegalKernel.Runtime.runtimeFold x0 x2 x3).state.deals.deal? x6 = Option.some x7 →
              ∀ {x9 : LegalKernel.Governance.Turn} {x10 : LegalKernel.ActorId}
                {x11 : LegalKernel.ResourceId} {x12 x13 : LegalKernel.ActorId}
                {x14 x15 x16 : LegalKernel.Amount},
                (LegalKernel.Authority.nextDeals x9
                        (LegalKernel.Authority.Action.deal
                          (LegalKernel.Deals.DealAction.close x6 x11 x12 x13 x14 x15 x16))
                        x10 (LegalKernel.Runtime.runtimeFold x0 x2 x3).state.deals).isSome =
                    Bool.true →
                  x11 = x7.terms.resource ∧ x14 + x15 + x16 = x7.held
```

## LegalKernel.Runtime.jury_fixed_at_opening
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig),
  LegalKernel.Runtime.CourtGuardedPolicy x0.policy →
    ∀ (x2 : LegalKernel.Runtime.ReplayPoint)
      (x3 x4 : List (Nat × LegalKernel.Authority.LedgerAction)),
      x2.state.deals = LegalKernel.Deals.DealState.empty →
        ∀ {x6 : LegalKernel.Runtime.ReplayPoint},
          x6 = LegalKernel.Runtime.runtimeFold x0 x2 x3 →
            (LegalKernel.Runtime.runtimeFold x0 x6 x4).idx ≤ 2 ^ 64 →
              ∀ {x9 : LegalKernel.Deals.DealId} {x10 : LegalKernel.Deals.Deal},
                x6.state.deals.deal? x9 = Option.some x10 →
                  ∀ (x12 : UInt64) (x13 : LegalKernel.Governance.Turn),
                    (∀ (x14 : LegalKernel.Deals.Place),
                        (LegalKernel.Runtime.runtimeFold x0 x6 x4).state.deals.place? x10.terms.pool
                              x12 =
                            Option.some x14 →
                          x14.sits x10.opened x13 = Bool.true →
                            ∃ x17,
                              x6.state.deals.place? x10.terms.pool x12 = Option.some x17 ∧
                                x17.actor = x14.actor ∧ x17.sits x10.opened x13 = Bool.true) ∧
                      ∀ (x14 : LegalKernel.Deals.Place),
                        x6.state.deals.place? x10.terms.pool x12 = Option.some x14 →
                          x14.sits x10.opened x13 = Bool.true →
                            ∃ x17,
                              (LegalKernel.Runtime.runtimeFold x0 x6 x4).state.deals.place?
                                    x10.terms.pool x12 =
                                  Option.some x17 ∧
                                x17.actor = x14.actor ∧
                                  (x17.sits x10.opened x13 = Bool.true ∨
                                    ∃ x18,
                                      x18 ∈ LegalKernel.Runtime.runtimeFoldLogged x0 x6 x4 ∧
                                        x18.signer = x14.actor ∧
                                          x18.action =
                                            LegalKernel.Authority.Action.deal
                                              (LegalKernel.Deals.DealAction.setPlace x10.terms.pool
                                                x12 0))
```

## LegalKernel.Runtime.juror_is_drawn
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 x2 : LegalKernel.Authority.ExtendedState) (x3 : Nat)
  (x4 : LegalKernel.Authority.LedgerAction) {x5 : LegalKernel.Deals.DealId}
  {x6 : LegalKernel.Deals.PoolId} {x7 : Bool} {x8 x9 x10 x11 : UInt64}
  {x12 : LegalKernel.Deals.Side} {x13 : LegalKernel.ResourceId} {x14 : LegalKernel.Amount},
  x4.action =
      LegalKernel.Authority.Action.deal
        (LegalKernel.Deals.DealAction.ballot x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) →
    LegalKernel.Runtime.runtimeStep x0 x1 x3 x4 = Except.ok x2 →
      ∃ x17 x18 x19,
        x1.deals.deal? x5 = Option.some x17 ∧
          x17.round x7 = Option.some x18 ∧
            x1.deals.place? x17.terms.pool x9 = Option.some x19 ∧
              x19.actor = x4.signer ∧
                UInt64.toNat x19.since + LegalKernel.Deals.standingTurns ≤ UInt64.toNat x17.opened ∧
                  LegalKernel.Deals.pick x11 x5 x7 x8 % x17.places.toNat = x9.toNat ∧
                    UInt64.toNat x18.start / LegalKernel.Deals.drawTurns + 1 < x10.toNat ∧
                      x4.signer ≠ x17.terms.payer ∧
                        x4.signer ≠ x17.terms.agent ∧
                          x4.signer ≠ x17.terms.payee ∧
                            x1.deals.ballot? x5 x4.signer = Option.none ∧
                              x2.deals.ballot? x5 x4.signer = Option.some x12
```

## LegalKernel.Runtime.juror_votes_once
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  (List.filterMap LegalKernel.Runtime.dealBallot
      (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2)).Nodup
```

## LegalKernel.Runtime.tally_is_ballots
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig),
  LegalKernel.Runtime.CourtGuardedPolicy x0.policy →
    ∀ (x2 : LegalKernel.Runtime.ReplayPoint) (x3 : List (Nat × LegalKernel.Authority.LedgerAction)),
      x2.state.deals = LegalKernel.Deals.DealState.empty →
        x2.state.governance = LegalKernel.Governance.GovernanceState.empty →
          (LegalKernel.Runtime.runtimeFold x0 x2 x3).idx ≤ 2 ^ 64 →
            ∀ {x7 : LegalKernel.Deals.DealId} {x8 : LegalKernel.Deals.Deal},
              (LegalKernel.Runtime.runtimeFold x0 x2 x3).state.deals.deal? x7 = Option.some x8 →
                ((x8.first.elim 0 fun x10 => x10.cast) + x8.appeal.elim 0 fun x10 => x10.fst.cast) =
                  (List.filter (fun x10 => Decidable.decide (x10.fst = x7))
                      (List.filterMap LegalKernel.Runtime.dealBallot
                        (LegalKernel.Runtime.runtimeFoldLogged x0 x2 x3))).length
```

## LegalKernel.Runtime.agent_limits_only_by_vote
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  x1.state.laws = ∅ →
    ∀ (x4 : LegalKernel.Governance.RoomId),
      have x5 := LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2;
      have x6 := (LegalKernel.Runtime.runtimeFold x0 x1 x2).state;
      Option.map (fun x7 => (x7.account, x7.trades))
            (Std.DTreeMap.get? x6.laws (LegalKernel.Authority.LawKey.agent x4)) =
          (List.filterMap (LegalKernel.Runtime.agentVote x4) x5).getLast? ∧
        (∀ (x7 : UInt64),
            Option.map (fun x8 => x8.terms)
                (Std.DTreeMap.get? x6.laws (LegalKernel.Authority.LawKey.allowance x4 x7)) =
              Option.filter (fun x8 => Decidable.decide (x8.perPeriod ≠ 0))
                (List.filterMap (LegalKernel.Runtime.budgetVote x4 x7) x5).getLast?) ∧
          ∀ (x7 : LegalKernel.Authority.LedgerAction),
            x7 ∈ x5 →
              ∀ (x9 : LegalKernel.Governance.ProposalId) (x10 : LegalKernel.Governance.Effect),
                x7.action =
                    LegalKernel.Authority.Action.room
                      (LegalKernel.Governance.RoomAction.enact x4 x9 x10) →
                  ∃ x12,
                    x6.governance.proposal? x4 x9 = Option.some x12 ∧
                      x12.effect = x10 ∧ x12.outcome = LegalKernel.Governance.Outcome.enacted
```

## LegalKernel.Runtime.agent_spends_within_budget
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  (LegalKernel.Runtime.runtimeFold x0 x1 x2).idx ≤ 2 ^ 64 →
    ∀ {x4 : LegalKernel.Governance.RoomId} {x5 : UInt64}
      {x6 x7 : List (Nat × LegalKernel.Authority.LedgerAction)} {x8 : Nat}
      {x9 : LegalKernel.Authority.LedgerAction} {x10 : LegalKernel.Agents.AllowanceTerms},
      LegalKernel.Runtime.runtimeFoldPlaced x0 x1 x2 = x6 ++ (x8, x9) :: x7 →
        LegalKernel.Runtime.budgetVote x4 x5 x9 = Option.some x10 →
          (∀ (x13 : Nat × LegalKernel.Authority.LedgerAction),
              x13 ∈ x7 → LegalKernel.Runtime.budgetVote x4 x5 x13.snd = Option.none) →
            (∀ (x14 : Nat × LegalKernel.Authority.LedgerAction),
                x14 ∈ x7 →
                  ∀ (x16 : LegalKernel.ResourceId) (x17 : LegalKernel.ActorId)
                    (x18 : LegalKernel.Amount),
                    LegalKernel.Runtime.budgetPayment x4 x5 x14.snd = Option.some (x16, x17, x18) →
                      x16 = x10.resource ∧
                        (x10.recipient = 0 ∨ x17 = x10.recipient) ∧
                          x18 ≤ x10.perPayment ∧
                            x14.fst / LegalKernel.Governance.slotsPerTurn ≤ x10.last.toNat) ∧
              ∀ (x14 : Nat), LegalKernel.Runtime.paidInPeriod x4 x5 x8 x10 x14 x7 ≤ x10.perPeriod
```

## LegalKernel.Runtime.agent_trades_within_limits
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  x1.state.laws = ∅ →
    ∀ {x4 : LegalKernel.Governance.RoomId} {x5 : Nat},
      (LegalKernel.Runtime.runtimeFold x0 x1 x2).idx ≤ x5 →
        x5 < 2 ^ 64 →
          ∀ {x8 : LegalKernel.Authority.LedgerAction} {x9 : LegalKernel.Authority.ExtendedState},
            LegalKernel.Runtime.runtimeStep x0 (LegalKernel.Runtime.runtimeFold x0 x1 x2).state x5
                  x8 =
                Except.ok x9 →
              ∀ {x11 : LegalKernel.Swaps.RoundId} {x12 : LegalKernel.ResourceId}
                {x13 x14 : LegalKernel.Amount},
                x8.action =
                    LegalKernel.Authority.Action.agent
                      (LegalKernel.Agents.AgentAction.trade x4 x11 x12 x13 x14) →
                  ∃ x16,
                    (List.filterMap (LegalKernel.Runtime.agentVote x4)
                            (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2)).getLast? =
                        Option.some (x8.signer, x16) ∧
                      x13 ≤ (x16.of x12).fst ∧
                        (x16.of x12).snd ≤
                            LegalKernel.getBalance x9.base x12
                              (LegalKernel.Governance.treasuryOf x4) ∧
                          ∀ (x17 : Nat × LegalKernel.Authority.LedgerAction),
                            x17 ∈ LegalKernel.Runtime.runtimeFoldPlaced x0 x1 x2 →
                              LegalKernel.Runtime.isTrade x4 x17.snd = Bool.true →
                                x17.fst / LegalKernel.Governance.slotsPerTurn + x16.interval.toNat ≤
                                  x5 / LegalKernel.Governance.slotsPerTurn
```

## LegalKernel.Runtime.paused_agent_moves_nothing
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  x1.state.laws = ∅ →
    ∀ {x4 : LegalKernel.Governance.RoomId},
      (List.filterMap (LegalKernel.Runtime.pauseOf x4)
              (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2)).getLast? =
          Option.some Bool.true →
        ∀ {x6 : Nat} {x7 : LegalKernel.Authority.LedgerAction}
          {x8 : LegalKernel.Authority.ExtendedState},
          LegalKernel.Runtime.runtimeStep x0 (LegalKernel.Runtime.runtimeFold x0 x1 x2).state x6
                x7 =
              Except.ok x8 →
            LegalKernel.Runtime.isTrade x4 x7 = Bool.false ∧
              ∀ (x10 : UInt64), LegalKernel.Runtime.budgetPayment x4 x10 x7 = Option.none
```

## LegalKernel.Runtime.share_paid_once
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)) {x3 : LegalKernel.Governance.RoomId}
  {x4 x5 : List (Nat × LegalKernel.Authority.LedgerAction)} {x6 : Nat}
  {x7 : LegalKernel.Authority.LedgerAction},
  LegalKernel.Runtime.runtimeFoldPlaced x0 x1 x2 = x4 ++ (x6, x7) :: x5 →
    (LegalKernel.Runtime.sharesVote x3 x7).isSome = Bool.true →
      (∀ (x10 : Nat × LegalKernel.Authority.LedgerAction),
          x10 ∈ x5 → LegalKernel.Runtime.sharesVote x3 x10.snd = Option.none) →
        (List.filterMap (fun x11 => LegalKernel.Runtime.sharePaid x3 x11.snd) x5).Nodup
```

## LegalKernel.Runtime.share_always_paid
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List (Nat × LegalKernel.Authority.LedgerAction)),
  (LegalKernel.Runtime.runtimeFold x0 x1 x2).idx ≤ 2 ^ 64 →
    x1.state.laws = ∅ →
      x1.state.governance = LegalKernel.Governance.GovernanceState.empty →
        ∀ {x6 : LegalKernel.Governance.RoomId}
          {x7 x8 : List (Nat × LegalKernel.Authority.LedgerAction)} {x9 : Nat}
          {x10 : LegalKernel.Authority.LedgerAction} {x11 : LegalKernel.Governance.ProposalId}
          {x12 : LegalKernel.ResourceId} {x13 : LegalKernel.Amount} {x14 x15 : UInt64},
          LegalKernel.Runtime.runtimeFoldPlaced x0 x1 x2 = x7 ++ (x9, x10) :: x8 →
            LegalKernel.Runtime.sharesVote x6 x10 = Option.some (x11, x12, x13, x14, x15) →
              (∀ (x18 : Nat × LegalKernel.Authority.LedgerAction),
                  x18 ∈ x8 → LegalKernel.Runtime.sharesVote x6 x18.snd = Option.none) →
                have x19 := (LegalKernel.Runtime.runtimeFold x0 x1 x2).state;
                ∃ x20,
                  x19.governance.proposal? x6 x11 = Option.some x20 ∧
                    ∀ (x21 : LegalKernel.ActorId),
                      LegalKernel.Runtime.JoinedBefore x19.governance x6 x20.opened x21 →
                        ¬x21 ∈
                              List.filterMap (fun x23 => LegalKernel.Runtime.sharePaid x6 x23.snd)
                                x8 →
                          ∀ (x24 : LegalKernel.Governance.Turn),
                            (LegalKernel.Runtime.runtimeFold x0 x1 x2).idx /
                                  LegalKernel.Governance.slotsPerTurn ≤
                                UInt64.toNat x24 →
                              UInt64.toNat x24 ≤
                                  x9 / LegalKernel.Governance.slotsPerTurn + x15.toNat →
                                ∀ (x27 : LegalKernel.ActorId),
                                  (LegalKernel.Authority.nextLaws x24
                                          (LegalKernel.Authority.Action.agent
                                            (LegalKernel.Agents.AgentAction.payShare x6 x21 x12
                                              x13))
                                          x27 x19.base x19.records).isSome =
                                      Bool.true ∧
                                    0 < x13 ∧
                                      x13 ≤
                                        LegalKernel.getBalance x19.base x12
                                          (LegalKernel.Governance.setAsideOf x6)
```

## LegalKernel.FaultProof.incrementalRoot_eq_commitExtendedState
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Authority.ExtendedState) (x3 : LegalKernel.Authority.LedgerAction)
      (x4 : Nat),
      LegalKernel.FaultProof.KeyInjectiveOn x0
          (LegalKernel.Authority.LedgerAction.writeCellsAt x2 x3 ++
            LegalKernel.FaultProof.stateCellTags x2) →
        LegalKernel.FaultProof.SmtTree.hash x0
            (LegalKernel.FaultProof.stepTree x0 x2 (LegalKernel.FaultProof.stepFunction x2 x3 x4) x3
              (LegalKernel.FaultProof.stateTree x0 x2)) =
          LegalKernel.FaultProof.commitExtendedStateWith x0
            (LegalKernel.FaultProof.stepFunction x2 x3 x4)
```

## LegalKernel.FaultProof.refute_sound
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Runtime.RuntimeConfig) (x3 : LegalKernel.Authority.PolicyTable),
      x2.policy = x3.toPolicy →
        ∀ (x5 : List LegalKernel.Runtime.L1Deposit) (x6 : LegalKernel.Authority.ExtendedState)
          (x7 : List (Nat × LegalKernel.Runtime.ListEntry)) (x8 : ByteArray)
          (x9 : List LegalKernel.FaultProof.MultiBundle),
          LegalKernel.FaultProof.SegmentReady x6 x7 →
            LegalKernel.Bridge.CollisionFreeOn
                (LegalKernel.FaultProof.segmentPreimages x0 x2 x5 x6 x7 x9)
                (LegalKernel.FaultProof.cutHash x0) →
              LegalKernel.FaultProof.refuteSegment x0 x2.verify x3 x2.deploymentId x5 x7
                    (LegalKernel.FaultProof.l1Root
                      (LegalKernel.FaultProof.commitExtendedStateWith x0 x6))
                    x8 x9 ≠
                  LegalKernel.FaultProof.Verdict.badWitness →
                (LegalKernel.FaultProof.refuteSegment x0 x2.verify x3 x2.deploymentId x5 x7
                      (LegalKernel.FaultProof.l1Root
                        (LegalKernel.FaultProof.commitExtendedStateWith x0 x6))
                      x8 x9 =
                    LegalKernel.FaultProof.Verdict.refuted ↔
                  x8 ≠
                    LegalKernel.FaultProof.l1Root
                      (LegalKernel.FaultProof.commitExtendedStateWith x0
                        (LegalKernel.Runtime.runList x2 x5 x6 x7)))
```

## LegalKernel.FaultProof.refute_complete
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Runtime.RuntimeConfig) (x3 : LegalKernel.Authority.PolicyTable),
      x2.policy = x3.toPolicy →
        ∀ (x5 : List LegalKernel.Runtime.L1Deposit) (x6 : LegalKernel.Authority.ExtendedState)
          (x7 : List (Nat × LegalKernel.Runtime.ListEntry)) (x8 : ByteArray),
          LegalKernel.FaultProof.SegmentReady x6 x7 →
            (∀ (x10 : Nat × LegalKernel.Runtime.ListEntry),
                x10 ∈ x7 → LegalKernel.Runtime.ListEntry.Fits x5 x10.snd) →
              LegalKernel.Bridge.CollisionFreeOn
                  (LegalKernel.FaultProof.segmentKeyPreimages x2 x5 x6 x7) x0 →
                LegalKernel.FaultProof.refuteSegment x0 x2.verify x3 x2.deploymentId x5 x7
                    (LegalKernel.FaultProof.l1Root
                      (LegalKernel.FaultProof.commitExtendedStateWith x0 x6))
                    x8 (LegalKernel.FaultProof.segmentBundles x0 x2 x5 x6 x7) =
                  if
                      x8 =
                        LegalKernel.FaultProof.l1Root
                          (LegalKernel.FaultProof.commitExtendedStateWith x0
                            (LegalKernel.Runtime.runList x2 x5 x6 x7)) then
                    LegalKernel.FaultProof.Verdict.upheld
                  else LegalKernel.FaultProof.Verdict.refuted
```

## LegalKernel.Runtime.question_right
status: approved
```lean
∀ (x0 : LegalKernel.Authority.PublicKey → ByteArray → LegalKernel.Authority.Signature → Bool)
  (x1 : LegalKernel.Runtime.RuntimeState) (x2 : Nat → Option UInt64)
  (x3 : LegalKernel.Authority.SignedAction),
  x3.limits.relayOnly = Bool.false →
    ((LegalKernel.Runtime.trueDraw x2 (x1.placeOf ↑x3 / LegalKernel.Governance.slotsPerTurn)
            x3.action =
          Bool.true ∧
        ∃ x5, LegalKernel.Runtime.processPureWith x0 x1.deploymentId x1 x3 = Except.ok x5) ↔
      (x1.outlook x2 x3).runs = Bool.true ∧
        LegalKernel.Checks.SignatureGood (x1.config x0) x1.state ↑x3)
```

## LegalKernel.FaultProof.withdrawal_claim_sound
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Authority.ExtendedState) (x3 : LegalKernel.Bridge.PendingWithdrawal)
      (x4 : LegalKernel.FaultProof.SmtMultiProof),
      LegalKernel.FaultProof.StateCellsWellFormed x2 →
        LegalKernel.FaultProof.ExtendedState.CanonicalBounds x2 →
          LegalKernel.FaultProof.WithdrawalFits x3 →
            LegalKernel.Bridge.CollisionFreeOn
                (LegalKernel.FaultProof.withdrawalPreimages x0 x2 x3 x4)
                (LegalKernel.FaultProof.cutHash x0) →
              LegalKernel.FaultProof.withdrawalOpens x0
                    (LegalKernel.FaultProof.commitExtendedStateWith x0 x2) x3 x4 =
                  Bool.true →
                x2.bridge.pending[x3.wdId]? = Option.some x3
```

## LegalKernel.FaultProof.withdrawal_claim_complete
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Authority.ExtendedState) (x3 : LegalKernel.Bridge.PendingWithdrawal),
      LegalKernel.FaultProof.StateCellsWellFormed x2 →
        x3.wdId < 256 ^ 8 →
          LegalKernel.Bridge.CollisionFreeOn
              (List.map LegalKernel.FaultProof.cellKeyPreimage
                (LegalKernel.FaultProof.withdrawalCells x2 x3))
              x0 →
            x2.bridge.pending[x3.wdId]? = Option.some x3 →
              LegalKernel.FaultProof.withdrawalOpens x0
                  (LegalKernel.FaultProof.commitExtendedStateWith x0 x2) x3
                  (LegalKernel.FaultProof.proveStateCells x0 x2
                    [LegalKernel.FaultProof.CellTag.bridgePending x3.wdId]) =
                Bool.true
```

## LegalKernel.FaultProof.PayoutBook.withdrawal_paid_once
status: approved
```lean
∀ {x0 : ByteArray → ByteArray} {x1 : LegalKernel.Authority.ExtendedState}
  (x2 : List LegalKernel.FaultProof.PayoutBook.Call),
  (∀ (x3 : LegalKernel.FaultProof.PayoutBook.Call),
      x3 ∈ x2 → LegalKernel.FaultProof.PayoutBook.Call.OfLedger x0 x1 x3) →
    (List.map (fun x4 => x4.wd.wdId) (LegalKernel.FaultProof.PayoutBook.run x0 { } x2).paid).Nodup ∧
      ∀ (x4 : LegalKernel.FaultProof.Payout),
        x4 ∈ (LegalKernel.FaultProof.PayoutBook.run x0 { } x2).paid →
          x1.bridge.pending[x4.wd.wdId]? = Option.some x4.wd ∧
            x4.to = (LegalKernel.FaultProof.PayoutBook.run x0 { } x2).ownerOf x4.wd
```

## LegalKernel.FaultProof.PayoutBook.sale_price_fair
status: approved
```lean
∀ (x0 : ByteArray → ByteArray) (x1 : List LegalKernel.FaultProof.PayoutBook.Call)
  (x2 : LegalKernel.FaultProof.Sale),
  x2 ∈ (LegalKernel.FaultProof.PayoutBook.run x0 { } x1).sold →
    x2.wd.amount ≤ x2.price + x2.wd.maxFee
```

## LegalKernel.FaultProof.PayoutBook.sale_leaves_escrow
status: approved
```lean
∀ {x0 : ByteArray → ByteArray} {x1 : LegalKernel.Authority.ExtendedState}
  (x2 : List LegalKernel.FaultProof.PayoutBook.Call),
  (∀ (x3 : LegalKernel.FaultProof.PayoutBook.Call),
      x3 ∈ x2 → LegalKernel.FaultProof.PayoutBook.Call.OfLedger x0 x1 x3) →
    List.map (fun x4 => x4.wd) (LegalKernel.FaultProof.PayoutBook.run x0 { } x2).paid =
        List.map (fun x4 => x4.wd)
          (LegalKernel.FaultProof.PayoutBook.run x0 { }
              (List.filter (fun x4 => !x4.isBuy) x2)).paid ∧
      ∀ (x4 : LegalKernel.ResourceId),
        (LegalKernel.FaultProof.PayoutBook.run x0 { } x2).paidOut x4 ≤
          LegalKernel.Bridge.totalWithdrawn x1 x4
```

## LegalKernel.Runtime.ExitClaim.exit_claim_sound
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Bridge.AddressBook) (x3 : List LegalKernel.Runtime.L1Deposit)
      (x4 : LegalKernel.Authority.ExtendedState) (x5 : LegalKernel.Governance.Turn)
      (x6 : LegalKernel.Runtime.ExitClaim) (x7 : List LegalKernel.Runtime.ExitClaim.Opening),
      LegalKernel.FaultProof.StateCellsWellFormed x4 →
        LegalKernel.FaultProof.ExtendedState.CanonicalBounds x4 →
          x3.length ≤ 2 ^ 64 →
            LegalKernel.Bridge.CollisionFreeOn
                (LegalKernel.Runtime.ExitClaim.preimages x0 x3 x4 x6 x7)
                (LegalKernel.FaultProof.cutHash x0) →
              ∀ (x12 : LegalKernel.Runtime.Payment),
                LegalKernel.Runtime.ExitClaim.shown x0 x2 x3
                      (LegalKernel.FaultProof.commitExtendedStateWith x0 x4) x5 x6 x7 =
                    Option.some x12 →
                  LegalKernel.Runtime.ExitClaim.payment x2 x3 x4 x5 x6 = Option.some x12
```

## LegalKernel.Runtime.ExitClaim.exit_claim_complete
status: approved
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.Hash32 x0 →
    ∀ (x2 : LegalKernel.Bridge.AddressBook) (x3 : List LegalKernel.Runtime.L1Deposit)
      (x4 : LegalKernel.Authority.ExtendedState) (x5 : LegalKernel.Governance.Turn)
      (x6 : LegalKernel.Runtime.ExitClaim),
      LegalKernel.FaultProof.StateCellsWellFormed x4 →
        LegalKernel.FaultProof.ExtendedState.CanonicalBounds x4 →
          x3.length ≤ 2 ^ 64 →
            LegalKernel.Bridge.CollisionFreeOn
                (List.map LegalKernel.FaultProof.cellKeyPreimage
                  (LegalKernel.Runtime.ExitClaim.keyCells x3 x4 x6))
                x0 →
              LegalKernel.Runtime.ExitClaim.shown x0 x2 x3
                  (LegalKernel.FaultProof.commitExtendedStateWith x0 x4) x5 x6
                  (LegalKernel.Runtime.ExitClaim.openings x0 x3 x4 x6) =
                LegalKernel.Runtime.ExitClaim.payment x2 x3 x4 x5 x6
```

## LegalKernel.Runtime.ExitBook.exit_paid_once
status: approved
```lean
∀ {x0 : ByteArray → ByteArray} (x1 : LegalKernel.Bridge.AddressBook)
  (x2 : List LegalKernel.Runtime.L1Deposit) (x3 : LegalKernel.Authority.ExtendedState)
  (x4 : LegalKernel.FaultProof.StateCommit) (x5 : LegalKernel.Governance.Turn)
  (x6 : List LegalKernel.Runtime.ExitBook.Call),
  (∀ (x7 : LegalKernel.Runtime.ExitBook.Call),
      x7 ∈ x6 → LegalKernel.Runtime.ExitBook.Call.OfLedger x0 x1 x2 x3 x4 x5 x7) →
    have x8 := LegalKernel.Runtime.ExitBook.run x0 x1 x2 { } x6;
    (List.map (fun x9 => x9.wd.wdId) x8.withdrawals.paid).Nodup ∧
      (List.map (fun x9 => x9.fst) x8.paid).Nodup ∧
        (∀ (x9 : LegalKernel.FaultProof.Payout),
            x9 ∈ x8.withdrawals.paid →
              x3.bridge.pending[x9.wd.wdId]? = Option.some x9.wd ∧
                x9.to = x8.withdrawals.ownerOf x9.wd) ∧
          ∀ (x9 : LegalKernel.Runtime.ExitClaim × LegalKernel.Runtime.Payment),
            x9 ∈ x8.paid →
              LegalKernel.Runtime.ExitClaim.payment x1 x2 x3 x5 x9.fst = Option.some x9.snd
```

## LegalKernel.FaultProof.ClaimChain.settled_root_true
status: approved
```lean
∀ {x0 : Type} [x1 : DecidableEq x0] (x2 : LegalKernel.FaultProof.ClaimChain.Refuter x0)
  (x3 : LegalKernel.FaultProof.ClaimChain.Ledger x0) (x4 : x0)
  (x5 : List (Nat × LegalKernel.FaultProof.ClaimChain.Transaction x0)),
  x2.Decides x3
      (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4) x5) →
    x3.Idle
        (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4) x5) →
      LegalKernel.FaultProof.ClaimChain.Watched x2 (LegalKernel.FaultProof.ClaimChain.init x4) x5 →
        ∀ (x9 : Nat) (x10 : LegalKernel.FaultProof.ClaimChain.Settled x0),
          (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4)
                    x5).settled[x9]? =
              Option.some x10 →
            x10.root =
              x3.rootAt
                (LegalKernel.FaultProof.ClaimChain.run x2
                  (LegalKernel.FaultProof.ClaimChain.init x4) x5)
                (x9 + 1)
```

## LegalKernel.FaultProof.ClaimChain.honest_bond_safe
status: approved
```lean
∀ {x0 : Type} [x1 : DecidableEq x0] (x2 : LegalKernel.FaultProof.ClaimChain.Refuter x0)
  (x3 : LegalKernel.FaultProof.ClaimChain.Ledger x0) (x4 : x0)
  (x5 x6 : List (Nat × LegalKernel.FaultProof.ClaimChain.Transaction x0)) (x7 : Nat),
  x2.Decides x3
      (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4)
        (x5 ++ x6)) →
    x3.Idle
        (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4)
          (x5 ++ x6)) →
      LegalKernel.FaultProof.ClaimChain.Watched x2 (LegalKernel.FaultProof.ClaimChain.init x4)
          (x5 ++ x6) →
        x7 ∈
            (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4)
                x5).bonds →
          LegalKernel.FaultProof.ClaimChain.Honest x2 x3
              (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4)
                (x5 ++ x6))
              x7
              (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4)
                x5)
              x6 →
            (∀ (x13 : Nat), ¬(x13, LegalKernel.FaultProof.ClaimChain.Transaction.release x7) ∈ x6) →
              x7 ∈
                  (LegalKernel.FaultProof.ClaimChain.run x2
                      (LegalKernel.FaultProof.ClaimChain.init x4) (x5 ++ x6)).bonds ∧
                ∀ (x14 : LegalKernel.FaultProof.ClaimChain.Claim x0),
                  x14 ∈
                      (LegalKernel.FaultProof.ClaimChain.run x2
                          (LegalKernel.FaultProof.ClaimChain.init x4) x5).claims →
                    x14.bond = x7 →
                      x14.since.isSome = Bool.true →
                        (LegalKernel.FaultProof.ClaimChain.run x2
                                (LegalKernel.FaultProof.ClaimChain.init x4) (x5 ++ x6)).marker ≤
                            x14.period →
                          ∃ x19,
                            { bond := x14.bond, period := x14.period, start := x14.start,
                                elements := x14.elements, oldest := x14.oldest, since := x14.since,
                                rivals := x19 } ∈
                              (LegalKernel.FaultProof.ClaimChain.run x2
                                  (LegalKernel.FaultProof.ClaimChain.init x4) (x5 ++ x6)).claims
```

## LegalKernel.FaultProof.ClaimChain.true_claim_settles
status: approved
```lean
∀ {x0 : Type} [x1 : DecidableEq x0] (x2 : LegalKernel.FaultProof.ClaimChain.Refuter x0)
  (x3 : LegalKernel.FaultProof.ClaimChain.Ledger x0) (x4 : x0)
  (x5 : List (Nat × LegalKernel.FaultProof.ClaimChain.Transaction x0)),
  x2.Decides x3
      (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4) x5) →
    x3.Idle
        (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4) x5) →
      LegalKernel.FaultProof.ClaimChain.Watched x2 (LegalKernel.FaultProof.ClaimChain.init x4) x5 →
        (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4)
                x5).closed =
            Option.none →
          ∀ (x10 : LegalKernel.FaultProof.ClaimChain.Claim x0),
            x10 ∈
                (LegalKernel.FaultProof.ClaimChain.run x2
                    (LegalKernel.FaultProof.ClaimChain.init x4) x5).claims →
              x10.period =
                  (LegalKernel.FaultProof.ClaimChain.run x2
                      (LegalKernel.FaultProof.ClaimChain.init x4) x5).marker →
                LegalKernel.FaultProof.ClaimChain.Claim.IsTrue x3
                    (LegalKernel.FaultProof.ClaimChain.run x2
                      (LegalKernel.FaultProof.ClaimChain.init x4) x5)
                    x10 →
                  ∀ (x14 : Nat),
                    (LegalKernel.FaultProof.ClaimChain.run x2
                            (LegalKernel.FaultProof.ClaimChain.init x4) x5).block ≤
                        x14 →
                      Option.any
                            (fun x16 =>
                              Decidable.decide
                                (x16 + LegalKernel.FaultProof.ClaimChain.standBlocks ≤ x14))
                            x10.since =
                          Bool.true →
                        (∃ x17,
                            LegalKernel.FaultProof.ClaimChain.step x2
                                  (LegalKernel.FaultProof.ClaimChain.run x2
                                    (LegalKernel.FaultProof.ClaimChain.init x4) x5)
                                  x14
                                  (LegalKernel.FaultProof.ClaimChain.Transaction.settle
                                    (Option.some x10.bond)) =
                                Option.some x17 ∧
                              x17.settled =
                                (LegalKernel.FaultProof.ClaimChain.run x2
                                      (LegalKernel.FaultProof.ClaimChain.init x4) x5).settled ++
                                  [{
                                      root :=
                                        x3.rootAt
                                          (LegalKernel.FaultProof.ClaimChain.run x2
                                            (LegalKernel.FaultProof.ClaimChain.init x4) x5)
                                          (x10.period + 1),
                                      block := x14, elements := x10.elements }]) ∨
                          ∃ x17,
                            x17 ∈ x10.rivals ∧
                              x17 ∈
                                  (LegalKernel.FaultProof.ClaimChain.run x2
                                      (LegalKernel.FaultProof.ClaimChain.init x4) x5).bonds ∧
                                ∃ x18 x19,
                                  LegalKernel.FaultProof.ClaimChain.step x2
                                        (LegalKernel.FaultProof.ClaimChain.run x2
                                          (LegalKernel.FaultProof.ClaimChain.init x4) x5)
                                        x14
                                        (LegalKernel.FaultProof.ClaimChain.Transaction.refute x17
                                          x18) =
                                      Option.some x19 ∧
                                    ¬x17 ∈ x19.bonds
```

## LegalKernel.FaultProof.ClaimChain.exit_only_when_stuck
status: approved
```lean
∀ {x0 : Type} [x1 : DecidableEq x0] (x2 : LegalKernel.FaultProof.ClaimChain.Refuter x0)
  (x3 : LegalKernel.FaultProof.ClaimChain.Ledger x0) (x4 : x0)
  (x5 : List (Nat × LegalKernel.FaultProof.ClaimChain.Transaction x0)) (x6 : Nat),
  x2.Decides x3
      (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4) x5) →
    x3.Idle
        (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4) x5) →
      LegalKernel.FaultProof.ClaimChain.Honest x2 x3
          (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4) x5)
          x6 (LegalKernel.FaultProof.ClaimChain.init x4) x5 →
        LegalKernel.FaultProof.ClaimChain.Attended x2 x6 (LegalKernel.FaultProof.ClaimChain.init x4)
            x5 →
          (LegalKernel.FaultProof.ClaimChain.run x2 (LegalKernel.FaultProof.ClaimChain.init x4)
                x5).closed =
            Option.none
```

## LegalKernel.Runtime.exit_covered
status: approved
```lean
∀ {x0 : ByteArray → ByteArray} {x1 : LegalKernel.Runtime.RuntimeConfig}
  {x2 : List LegalKernel.ResourceId} {x3 : LegalKernel.Authority.ExtendedState}
  {x4 : List LegalKernel.Runtime.L1Deposit} {x5 : List (Nat × LegalKernel.Runtime.ListEntry)},
  LegalKernel.Runtime.DepositsFromL1 x2 x3 →
    LegalKernel.Runtime.BridgeAccepts x2 x4 →
      LegalKernel.Bridge.PoolGuardedPolicy x1.policy →
        LegalKernel.Runtime.ReserveGuardedPolicy x1.policy →
          LegalKernel.Runtime.CourtGuardedPolicy x1.policy →
            LegalKernel.Authority.weiPerBudgetUnit * x3.budgets.total ≤
                LegalKernel.getBalance x3.base 0 LegalKernel.Bridge.gasPoolActor →
              x3.swaps = LegalKernel.Swaps.SwapState.empty →
                x3.deals = LegalKernel.Deals.DealState.empty →
                  List.Pairwise (fun x14 x15 => x14.fst < x15.fst) x5 →
                    (∀ (x15 : Nat × LegalKernel.Runtime.ListEntry), x15 ∈ x5 → x15.fst < 2 ^ 64) →
                      (∀ (x16 : Nat × LegalKernel.Runtime.ListEntry),
                          x16 ∈ x5 → x16.snd.terms.pay ≤ x16.snd.terms.charge) →
                        ∀ (x17 : LegalKernel.Bridge.AddressBook)
                          (x18 : LegalKernel.FaultProof.StateCommit)
                          (x19 : LegalKernel.Governance.Turn)
                          (x20 : List LegalKernel.Runtime.ExitBook.Call),
                          (∀ (x21 : LegalKernel.Runtime.ExitBook.Call),
                              x21 ∈ x20 →
                                LegalKernel.Runtime.ExitBook.Call.OfLedger x0 x17 x4
                                  (LegalKernel.Runtime.runList x1 x4 x3 x5) x18 x19 x21) →
                            have x22 := LegalKernel.Runtime.ExitBook.run x0 x17 x4 { } x20;
                            ∀ (x23 : LegalKernel.ResourceId),
                              x23 ∈ x2 →
                                x22.withdrawals.paidOut x23 + x22.paidOut x23 ≤
                                  LegalKernel.Runtime.depositedOnL1 x4 x23
```

## LegalKernel.FaultProof.ClaimChain.Setting.refuter_decides
status: approved
```lean
∀ {x0 : ByteArray → ByteArray} (x1 : LegalKernel.FaultProof.ClaimChain.Setting)
  (x2 : LegalKernel.FaultProof.ClaimChain ByteArray)
  {x3 :
    LegalKernel.FaultProof.ClaimChain.SegmentId → List (List LegalKernel.FaultProof.MultiBundle)},
  x1.Sound x2 x0 x3 → (x1.refuter x0 x3).Decides (x1.ledger x2 x0) x2
```

## LegalKernel.impl_refines_spec
status: baseline
```lean
∀ (x0 : LegalKernel.State) (x1 : LegalKernel.Transition),
  x1.pre x0 → LegalKernel.step_spec x0 (LegalKernel.step_impl x0 x1) x1
```

## LegalKernel.impl_noop_if_not_pre
status: baseline
```lean
∀ (x0 : LegalKernel.State) (x1 : LegalKernel.Transition),
  ¬x1.pre x0 → LegalKernel.step_impl x0 x1 = x0
```

## LegalKernel.apply_certified_eq_step_impl
status: baseline
```lean
∀ (x0 : LegalKernel.State) (x1 : LegalKernel.CertifiedTransition x0),
  LegalKernel.apply_certified x0 x1 = LegalKernel.step_impl x0 x1.t
```

## LegalKernel.invariant_preservation
status: baseline
```lean
∀ (x0 : LegalKernel.State → Prop) (x1 : LegalKernel.State),
  x0 x1 →
    (∀ (x3 : LegalKernel.State) (x4 : LegalKernel.Transition),
        x0 x3 → x4.pre x3 → x0 (LegalKernel.step_impl x3 x4)) →
      ∀ (x4 : LegalKernel.State), LegalKernel.Reachable x1 x4 → x0 x4
```

## LegalKernel.invariants_compose
status: baseline
```lean
∀ (x0 x1 : LegalKernel.State → Prop) (x2 : LegalKernel.State),
  x0 x2 →
    x1 x2 →
      (∀ (x5 : LegalKernel.State) (x6 : LegalKernel.Transition),
          x0 x5 → x6.pre x5 → x0 (LegalKernel.step_impl x5 x6)) →
        (∀ (x6 : LegalKernel.State) (x7 : LegalKernel.Transition),
            x1 x6 → x7.pre x6 → x1 (LegalKernel.step_impl x6 x7)) →
          ∀ (x7 : LegalKernel.State), LegalKernel.Reachable x2 x7 → x0 x7 ∧ x1 x7
```

## LegalKernel.Reachable.refl
status: baseline
```lean
∀ (x0 : LegalKernel.State), LegalKernel.Reachable x0 x0
```

## LegalKernel.Reachable.trans
status: baseline
```lean
∀ {x0 x1 x2 : LegalKernel.State},
  LegalKernel.Reachable x0 x1 → LegalKernel.Reachable x1 x2 → LegalKernel.Reachable x0 x2
```

## LegalKernel.invariant_preservation_via_laws
status: baseline
```lean
∀ (x0 : LegalKernel.State → Prop) (x1 : List LegalKernel.Transition) (x2 : LegalKernel.State),
  x0 x2 →
    (∀ (x4 : LegalKernel.Transition),
        x4 ∈ x1 →
          ∀ (x6 : LegalKernel.State), x0 x6 → x4.pre x6 → x0 (LegalKernel.step_impl x6 x4)) →
      ∀ (x5 : LegalKernel.State), LegalKernel.ReachableViaLaws x1 x2 x5 → x0 x5
```

## LegalKernel.RBMap.find?_insert_self
status: baseline
```lean
∀ {x0 : Type u} {x1 : Type v} {x2 : x0 → x0 → Ordering} [x3 : Std.TransCmp x2]
  (x4 : Std.TreeMap x0 x1 x2) (x5 : x0) (x6 : x1), (x4.insert x5 x6)[x5]? = Option.some x6
```

## LegalKernel.RBMap.find?_insert_other
status: baseline
```lean
∀ {x0 : Type u} {x1 : Type v} {x2 : x0 → x0 → Ordering} [x3 : Std.TransCmp x2]
  [x4 : Std.LawfulEqCmp x2] (x5 : Std.TreeMap x0 x1 x2) (x6 x7 : x0) (x8 : x1),
  x6 ≠ x7 → (x5.insert x6 x8)[x7]? = x5[x7]?
```

## LegalKernel.RBMap.sumValues_insert_absent
status: baseline
```lean
∀ {x0 : Type u} {x1 : x0 → x0 → Ordering} [x2 : BEq x0] [x3 : LawfulBEq x0] [x4 : Std.TransCmp x1]
  [x5 : Std.LawfulEqCmp x1] (x6 : Std.TreeMap x0 Nat x1) (x7 : x0) (x8 : Nat),
  ¬x7 ∈ x6 → LegalKernel.RBMap.sumValues (x6.insert x7 x8) = LegalKernel.RBMap.sumValues x6 + x8
```

## LegalKernel.RBMap.sumValues_insert_present
status: baseline
```lean
∀ {x0 : Type u} {x1 : x0 → x0 → Ordering} [x2 : BEq x0] [x3 : LawfulBEq x0] [x4 : Std.TransCmp x1]
  [x5 : Std.LawfulEqCmp x1] (x6 : Std.TreeMap x0 Nat x1) (x7 : x0) (x8 x9 : Nat),
  x6[x7]? = Option.some x8 →
    LegalKernel.RBMap.sumValues (x6.insert x7 x9) + x8 = LegalKernel.RBMap.sumValues x6 + x9
```
