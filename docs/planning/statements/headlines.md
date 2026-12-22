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

## LegalKernel.Bridge.bridgeAuthorizedAction_eq_true_iff
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.Action),
  LegalKernel.Bridge.bridgeAuthorizedAction x0 = Bool.true ↔
    (∃ x1 x2, x0 = LegalKernel.Authority.Action.replaceKey x1 x2) ∨
      (∃ x1 x2, x0 = LegalKernel.Authority.Action.registerIdentity x1 x2) ∨
        (∃ x1 x2 x3 x4, x0 = LegalKernel.Authority.Action.deposit x1 x2 x3 x4) ∨
          (∃ x1 x2 x3 x4 x5 x6 x7 x8,
              x0 = LegalKernel.Authority.Action.depositWithFee x1 x2 x3 x4 x5 x6 x7 x8) ∨
            ∃ x1 x2 x3 x4, x0 = LegalKernel.Authority.Action.reclaimAmmReserves x1 x2 x3 x4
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

## LegalKernel.Authority.localPolicy_meta_action_independent
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.ActorId)
  (x2 : LegalKernel.Authority.Action),
  LegalKernel.Authority.isMetaPolicyAction x2 = Bool.true →
    ∀ (x4 x5 : LegalKernel.Authority.LocalPolicies),
      LegalKernel.Authority.localPolicyPermits
          { base := x0.base, nonces := x0.nonces, registry := x0.registry, bridge := x0.bridge,
            localPolicies := x4, epochBudgets := x0.epochBudgets, budgetPolicy := x0.budgetPolicy }
          x1 x2 ↔
        LegalKernel.Authority.localPolicyPermits
          { base := x0.base, nonces := x0.nonces, registry := x0.registry, bridge := x0.bridge,
            localPolicies := x5, epochBudgets := x0.epochBudgets, budgetPolicy := x0.budgetPolicy }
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

## LegalKernel.Disputes.fileDispute_rejects_unknown_challenger
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : List LegalKernel.Runtime.LogEntry)
  (x2 : LegalKernel.Disputes.Dispute),
  x0.registry[x2.challenger]? = Option.none →
    LegalKernel.Disputes.fileDispute x0 x1 x2 =
      Except.error LegalKernel.Disputes.FilingError.unknownChallenger
```

## LegalKernel.Disputes.fileDispute_rejects_indexOutOfRange
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : List LegalKernel.Runtime.LogEntry)
  (x2 : LegalKernel.Disputes.Dispute) (x3 : LegalKernel.Authority.PublicKey),
  x0.registry[x2.challenger]? = Option.some x3 →
    LegalKernel.Disputes.claimImpugnedIdx x2.claim ≥ x1.length →
      LegalKernel.Disputes.fileDispute x0 x1 x2 =
        Except.error
          (LegalKernel.Disputes.FilingError.indexOutOfRange
            (LegalKernel.Disputes.claimImpugnedIdx x2.claim) x1.length)
```

## LegalKernel.Disputes.fileDispute_rejects_duplicateDispute
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : List LegalKernel.Runtime.LogEntry)
  (x2 : LegalKernel.Disputes.Dispute) (x3 : LegalKernel.Authority.PublicKey)
  (x4 : LegalKernel.Disputes.LogIndex),
  x0.registry[x2.challenger]? = Option.some x3 →
    LegalKernel.Disputes.claimImpugnedIdx x2.claim < x1.length →
      (∀ (x7 : LegalKernel.Disputes.LogIndex),
          LegalKernel.Disputes.claimSecondaryIdx x2.claim = Option.some x7 → x7 < x1.length) →
        LegalKernel.Disputes.findPriorDisputeIdx x2 x1 = Option.some x4 →
          LegalKernel.Disputes.fileDispute x0 x1 x2 =
            Except.error (LegalKernel.Disputes.FilingError.duplicateDispute x4)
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
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Bridge.DepositRecord),
  UInt64.toNat x0.resource < 256 ^ 8 ∧
      x0.userAmount < 256 ^ 32 ∧ x0.poolAmount < 256 ^ 32 ∧ x0.budgetGrant < 256 ^ 8 →
    UInt64.toNat x1.resource < 256 ^ 8 ∧
        x1.userAmount < 256 ^ 32 ∧ x1.poolAmount < 256 ^ 32 ∧ x1.budgetGrant < 256 ^ 8 →
      LegalKernel.Encoding.Bridge.DepositRecord.encode x0 =
          LegalKernel.Encoding.Bridge.DepositRecord.encode x1 →
        x0 = x1
```

## LegalKernel.Encoding.Bridge.PendingWithdrawal.encode_injective
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Bridge.PendingWithdrawal),
  UInt64.toNat x0.resource < 256 ^ 8 →
    x0.amount < 256 ^ 32 →
      x0.l2LogIndex < 256 ^ 8 →
        x0.wdId < 256 ^ 8 →
          UInt64.toNat x1.resource < 256 ^ 8 →
            x1.amount < 256 ^ 32 →
              x1.l2LogIndex < 256 ^ 8 →
                x1.wdId < 256 ^ 8 →
                  LegalKernel.Encoding.Bridge.PendingWithdrawal.encode x0 =
                      LegalKernel.Encoding.Bridge.PendingWithdrawal.encode x1 →
                    x0 = x1
```

## LegalKernel.Encoding.Bridge.BridgeState.encode_injective
status: baseline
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
                    UInt64.toNat x8.snd.resource < 256 ^ 8 ∧
                      x8.snd.userAmount < 256 ^ 32 ∧
                        x8.snd.poolAmount < 256 ^ 32 ∧ x8.snd.budgetGrant < 256 ^ 8) →
                (∀ (x9 : LegalKernel.Bridge.DepositId × LegalKernel.Bridge.DepositRecord),
                    x9 ∈ x1.consumed.toList →
                      UInt64.toNat x9.snd.resource < 256 ^ 8 ∧
                        x9.snd.userAmount < 256 ^ 32 ∧
                          x9.snd.poolAmount < 256 ^ 32 ∧ x9.snd.budgetGrant < 256 ^ 8) →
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
                                        x16.snd.l2LogIndex < 256 ^ 8 ∧ x16.snd.wdId < 256 ^ 8) →
                                (∀
                                    (x17 :
                                      LegalKernel.Bridge.WithdrawalId ×
                                        LegalKernel.Bridge.PendingWithdrawal),
                                    x17 ∈ x1.pending.toList →
                                      UInt64.toNat x17.snd.resource < 256 ^ 8 ∧
                                        x17.snd.amount < 256 ^ 32 ∧
                                          x17.snd.l2LogIndex < 256 ^ 8 ∧ x17.snd.wdId < 256 ^ 8) →
                                  x0.nextWdId < 256 ^ 8 →
                                    x1.nextWdId < 256 ^ 8 →
                                      x0.boldTvlCap < 256 ^ 32 →
                                        x1.boldTvlCap < 256 ^ 32 →
                                          x0.boldTotalLockedValue < 256 ^ 32 →
                                            x1.boldTotalLockedValue < 256 ^ 32 →
                                              LegalKernel.Encoding.Bridge.BridgeState.encode x0 =
                                                  LegalKernel.Encoding.Bridge.BridgeState.encode
                                                    x1 →
                                                x0.consumed.Equiv x1.consumed ∧
                                                  x0.pending.Equiv x1.pending ∧
                                                    x0.nextWdId = x1.nextWdId ∧
                                                      x0.boldCircuitClosed = x1.boldCircuitClosed ∧
                                                        x0.boldTvlCap = x1.boldTvlCap ∧
                                                          x0.boldTotalLockedValue =
                                                              x1.boldTotalLockedValue ∧
                                                            x0.ammDisabled = x1.ammDisabled
```

## LegalKernel.Bridge.gasPoolPolicy_permits_transfer_iff
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Amount) (x2 : LegalKernel.ResourceId) (x3 x4 : LegalKernel.ActorId)
  (x5 : LegalKernel.Amount),
  LegalKernel.Authority.LocalPolicy.permits LegalKernel.Bridge.gasPoolActor
      (LegalKernel.Authority.Action.transfer x2 x3 x4 x5) (LegalKernel.Bridge.gasPoolPolicy x0 x1) ↔
    (x2 ≠ 0 ∨ x4 = LegalKernel.Bridge.sequencerActor ∧ x5 ≤ x0) ∧
      (x2 ≠ 1 ∨ x4 = LegalKernel.Bridge.sequencerActor ∧ x5 ≤ x1)
```

## LegalKernel.Bridge.ammReservePolicy_permits_iff
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.Action),
  LegalKernel.Authority.LocalPolicy.permits LegalKernel.Bridge.ammReserveActor x0
      LegalKernel.Bridge.ammReservePolicy ↔
    False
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
  (x4 : LegalKernel.Authority.SignedAction),
  LegalKernel.Runtime.runtimeStep x0 x1 x3 x4 = Except.ok x2 →
    ∃ x6,
      x6.pre (x0.effectiveState x1 x3) ∧
        x2 = LegalKernel.Runtime.ext_step_impl (x0.effectiveState x1 x3) x6
```

## LegalKernel.FaultProof.apply_bridge_admissible_with_budget_eq
status: proposed
```lean
∀ (x0 : LegalKernel.Authority.PublicKey → ByteArray → LegalKernel.Authority.Signature → Bool)
  (x1 : LegalKernel.Authority.AuthorityPolicy) (x2 : ByteArray)
  (x3 : LegalKernel.Authority.ExtendedState) (x4 : LegalKernel.Authority.SignedAction) (x5 : Nat)
  (x6 : LegalKernel.Bridge.BridgeAdmissibleWith x0 x1 x2 x3 x4)
  (x7 : LegalKernel.Authority.BudgetPricing),
  LegalKernel.Bridge.apply_bridge_admissible_with_budget x0 x1 x2 x3 x4 x5 x6 x7 =
    if LegalKernel.FaultProof.budgetGateAdmits x3 x4 x7 = Bool.true then
      Option.some (LegalKernel.FaultProof.productionApplyBudget x3 x4 x5)
    else Option.none
```

## LegalKernel.Bridge.eip712Wrap_injective
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Bridge.Eip712Message) (x2 : ByteArray),
  LegalKernel.Bridge.CollisionFreeOn (LegalKernel.Bridge.eip712WrapPreimages x0 x1)
      LegalKernel.Runtime.hashBytes →
    LegalKernel.Bridge.eip712Wrap x0 x2 = LegalKernel.Bridge.eip712Wrap x1 x2 →
      x0.signInput = x1.signInput
```

## LegalKernel.FaultProof.smtCellProof_sound_under_collision_free
status: baseline
```lean
∀ {x0 x1 : Type} [x2 : LegalKernel.FaultProof.BitsKey x0] [x3 : LegalKernel.Encoding.Encodable x0]
  [x4 : LegalKernel.Encoding.Encodable x1],
  Function.Injective LegalKernel.Encoding.Encodable.encode →
    ∀ (x6 : ByteArray) (x7 : x0) (x8 x9 : x1) (x10 x11 : LegalKernel.FaultProof.SmtCellProof),
      LegalKernel.Bridge.CollisionFreeOn
          (LegalKernel.FaultProof.smtCellProofPreimages x7 x8 x9 x10 x11)
          LegalKernel.Runtime.hashBytes →
        LegalKernel.FaultProof.verifySmtCellProof x6 x7 x8 x10 = Bool.true →
          LegalKernel.FaultProof.verifySmtCellProof x6 x7 x9 x11 = Bool.true → x8 = x9
```

## LegalKernel.Bridge.verifyProof_complete
status: baseline
```lean
∀ (x0 : ByteArray → ByteArray) (x1 : LegalKernel.Bridge.BridgeState)
  (x2 : LegalKernel.Bridge.WithdrawalId) (x3 : LegalKernel.Bridge.PendingWithdrawal),
  x1.pending[x2]? = Option.some x3 →
    LegalKernel.Bridge.verifyProof x0 (LegalKernel.Bridge.constructProof x0 x1 x2)
        (LegalKernel.Bridge.withdrawalRoot x0 x1) =
      Bool.true
```

## LegalKernel.Bridge.verifyProof_sound
status: baseline
```lean
∀ {x0 : ByteArray → ByteArray},
  LegalKernel.Bridge.UniformOutputSize x0 32 →
    ∀ (x2 : LegalKernel.Bridge.BridgeState) (x3 : LegalKernel.Bridge.WithdrawalProof),
      LegalKernel.Bridge.CollisionFreeOn
          (LegalKernel.Bridge.verifyProofPreimages x0 x3.index x3.leaf x3.siblings.toList
              LegalKernel.Bridge.smtHeight ++
            LegalKernel.Bridge.verifyProofPreimages x0 x3.index
              (LegalKernel.Bridge.constructProof x0 x2 x3.index).leaf
              (LegalKernel.Bridge.constructProof x0 x2 x3.index).siblings.toList
              LegalKernel.Bridge.smtHeight)
          x0 →
        x3.leaf.size = (LegalKernel.Bridge.constructProof x0 x2 x3.index).leaf.size →
          LegalKernel.Bridge.siblingsHaveMatchingSizes x3.siblings.toList
              (LegalKernel.Bridge.constructProof x0 x2 x3.index).siblings.toList →
            LegalKernel.Bridge.verifyProof x0 x3 (LegalKernel.Bridge.withdrawalRoot x0 x2) =
                Bool.true →
              x3.leaf = (LegalKernel.Bridge.constructProof x0 x2 x3.index).leaf ∧
                x3.siblings = (LegalKernel.Bridge.constructProof x0 x2 x3.index).siblings
```

## LegalKernel.FaultProof.commitExtendedStateConcat_subcommits_extensional_eq_under_collision_free
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Authority.ExtendedState),
  LegalKernel.Bridge.CollisionFreeOn (LegalKernel.FaultProof.extendedStateCommitPreimages x0 x1)
      LegalKernel.Runtime.hashBytes →
    LegalKernel.FaultProof.ExtendedState.CanonicalBounds x0 →
      LegalKernel.FaultProof.ExtendedState.CanonicalBounds x1 →
        LegalKernel.FaultProof.commitExtendedStateConcat x0 =
            LegalKernel.FaultProof.commitExtendedStateConcat x1 →
          LegalKernel.FaultProof.ExtendedState.extEq x0 x1
```

## LegalKernel.FaultProof.bridgeState_commit_includes_mirrorState
status: baseline
```lean
∀ (x0 : LegalKernel.Bridge.BridgeState),
  LegalKernel.Encoding.Bridge.BridgeState.encode x0 =
    LegalKernel.Encoding.Bridge.BridgeState.encodeConsumed x0 ++
                LegalKernel.Encoding.Bridge.BridgeState.encodePending x0 ++
              LegalKernel.Encoding.Encodable.encode x0.nextWdId ++
            LegalKernel.Encoding.Encodable.encode
              (if x0.boldCircuitClosed = Bool.true then 1 else 0) ++
          LegalKernel.Encoding.encodeAmount x0.boldTvlCap ++
        LegalKernel.Encoding.encodeAmount x0.boldTotalLockedValue ++
      LegalKernel.Encoding.Encodable.encode (if x0.ammDisabled = Bool.true then 1 else 0)
```

## LegalKernel.FaultProof.bridgeState_encode_factored
status: baseline
```lean
∀ (x0 : LegalKernel.Bridge.BridgeState),
  LegalKernel.Encoding.Bridge.BridgeState.encode x0 =
    LegalKernel.FaultProof.bridgeStateEncodeBase x0 ++
      LegalKernel.FaultProof.bridgeStateEncodeMirrorSuffix x0
```

## LegalKernel.FaultProof.bridgeState_mirror_genesis_suffix_const
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Bridge.BridgeState),
  x0.boldCircuitClosed = Bool.false ∧
      x0.boldTvlCap = 0 ∧ x0.boldTotalLockedValue = 0 ∧ x0.ammDisabled = Bool.false →
    x1.boldCircuitClosed = Bool.false ∧
        x1.boldTvlCap = 0 ∧ x1.boldTotalLockedValue = 0 ∧ x1.ammDisabled = Bool.false →
      LegalKernel.FaultProof.bridgeStateEncodeMirrorSuffix x0 =
        LegalKernel.FaultProof.bridgeStateEncodeMirrorSuffix x1
```

## LegalKernel.FaultProof.bridgeState_commit_extends_v1_2
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Bridge.BridgeState),
  x0.consumed = x1.consumed →
    x0.pending = x1.pending →
      x0.nextWdId = x1.nextWdId →
        x0.boldCircuitClosed = Bool.false ∧
            x0.boldTvlCap = 0 ∧ x0.boldTotalLockedValue = 0 ∧ x0.ammDisabled = Bool.false →
          x1.boldCircuitClosed = Bool.false ∧
              x1.boldTvlCap = 0 ∧ x1.boldTotalLockedValue = 0 ∧ x1.ammDisabled = Bool.false →
            LegalKernel.FaultProof.commitBridgeState x0 =
              LegalKernel.FaultProof.commitBridgeState x1
```

## LegalKernel.FaultProof.smtRootListAux_perm_of_eq_under_collision_free
status: baseline
```lean
∀ (x0 : Nat),
  x0 ≤ 256 →
    ∀ (x2 x3 : LegalKernel.FaultProof.SmtEntries),
      LegalKernel.FaultProof.BitsDistinctBelow x0 x2 →
        LegalKernel.FaultProof.BitsDistinctBelow x0 x3 →
          LegalKernel.FaultProof.EntriesEncodable x2 →
            LegalKernel.FaultProof.EntriesEncodable x3 →
              LegalKernel.Bridge.CollisionFreeOn
                  (LegalKernel.FaultProof.smtRootPreimages x0 x2 ++
                      LegalKernel.FaultProof.smtRootPreimages x0 x3 ++
                    LegalKernel.FaultProof.emptyRootPreimages x0)
                  LegalKernel.Runtime.hashBytes →
                LegalKernel.FaultProof.smtRootListAux x0 x2 =
                    LegalKernel.FaultProof.smtRootListAux x0 x3 →
                  List.Perm x2 x3
```

## LegalKernel.FaultProof.smtUpdateRoot_proof_independent
status: baseline
```lean
∀ {x0 x1 : Type} [x2 : LegalKernel.FaultProof.BitsKey x0] [x3 : LegalKernel.Encoding.Encodable x0]
  [x4 : LegalKernel.Encoding.Encodable x1] (x5 : ByteArray) (x6 : x0) (x7 x8 : x1)
  (x9 x10 : LegalKernel.FaultProof.SmtCellProof),
  LegalKernel.Bridge.CollisionFreeOn (LegalKernel.FaultProof.smtCellProofPreimages x6 x7 x7 x9 x10)
      LegalKernel.Runtime.hashBytes →
    LegalKernel.FaultProof.verifySmtCellProof x5 x6 x7 x9 = Bool.true →
      LegalKernel.FaultProof.verifySmtCellProof x5 x6 x7 x10 = Bool.true →
        LegalKernel.FaultProof.smtUpdateRoot x6 x8 x9 =
          LegalKernel.FaultProof.smtUpdateRoot x6 x8 x10
```

## LegalKernel.FaultProof.canonicalSiblings_walks_to_root
status: baseline
```lean
∀ (x0 : Nat) (x1 : LegalKernel.FaultProof.SmtEntries) (x2 x3 : ByteArray),
  (x2, x3) ∈ x1 →
    LegalKernel.FaultProof.BitsDistinctBelow x0 x1 →
      List.foldl LegalKernel.FaultProof.stepPair (LegalKernel.FaultProof.leafHash x2 x3)
          ((LegalKernel.FaultProof.canonicalSiblings x0 x1 x2).zip
            (LegalKernel.FaultProof.keyBitsUpTo x0 x2)) =
        LegalKernel.FaultProof.smtRootListAux x0 x1
```

## LegalKernel.FaultProof.smtRootListAux_perm
status: baseline
```lean
∀ (x0 : Nat) (x1 x2 : LegalKernel.FaultProof.SmtEntries),
  List.Perm x1 x2 →
    LegalKernel.FaultProof.BitsDistinctBelow x0 x1 →
      LegalKernel.FaultProof.smtRootListAux x0 x1 = LegalKernel.FaultProof.smtRootListAux x0 x2
```

## LegalKernel.FaultProof.commitExtendedState_determines_cells
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Authority.ExtendedState),
  LegalKernel.FaultProof.StateCellsWellFormed x0 →
    LegalKernel.FaultProof.StateCellsWellFormed x1 →
      LegalKernel.Bridge.CollisionFreeOn (LegalKernel.FaultProof.stateCommitSmtPreimages x0 x1)
          LegalKernel.Runtime.hashBytes →
        LegalKernel.FaultProof.commitExtendedState x0 =
            LegalKernel.FaultProof.commitExtendedState x1 →
          ∀ (x6 : LegalKernel.FaultProof.CellTag),
            LegalKernel.FaultProof.getCellValue x0 x6 = LegalKernel.FaultProof.getCellValue x1 x6
```

## LegalKernel.FaultProof.canonicalSiblings_verifies_absent
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.FaultProof.CellTag),
  LegalKernel.FaultProof.getCellValue x0 x1 = LegalKernel.FaultProof.canonicalAbsentValue x1 →
    (∀ (x3 : LegalKernel.FaultProof.CellTag),
        x3 ∈ LegalKernel.FaultProof.stateCellTags x0 →
          LegalKernel.FaultProof.getCellValue x0 x3 ≠
              LegalKernel.FaultProof.canonicalAbsentValue x3 →
            LegalKernel.FaultProof.smtCellKey x3 ≠ LegalKernel.FaultProof.smtCellKey x1) →
      List.foldl LegalKernel.FaultProof.stepPair
          (LegalKernel.FaultProof.cellLeaf x1 (LegalKernel.FaultProof.getCellValue x0 x1))
          ((LegalKernel.FaultProof.canonicalSiblings LegalKernel.FaultProof.smtDepth
                (LegalKernel.FaultProof.stateCellEntries x0)
                (LegalKernel.FaultProof.smtCellKey x1)).zip
            (LegalKernel.FaultProof.keyBits (LegalKernel.FaultProof.smtCellKey x1))) =
        LegalKernel.FaultProof.commitExtendedState x0
```

## LegalKernel.FaultProof.updateStateCellRoot_eq_commit_of_canonical
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Authority.ExtendedState) (x2 : LegalKernel.FaultProof.CellTag)
  (x3 : LegalKernel.FaultProof.SmtCellProof),
  LegalKernel.FaultProof.expandSiblings x3 =
      LegalKernel.FaultProof.canonicalSiblings LegalKernel.FaultProof.smtDepth
        (LegalKernel.FaultProof.stateCellEntries x0) (LegalKernel.FaultProof.smtCellKey x2) →
    List.Perm
        (LegalKernel.FaultProof.dropKey (LegalKernel.FaultProof.stateCellEntries x0)
          (LegalKernel.FaultProof.smtCellKey x2))
        (LegalKernel.FaultProof.dropKey (LegalKernel.FaultProof.stateCellEntries x1)
          (LegalKernel.FaultProof.smtCellKey x2)) →
      LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
          (LegalKernel.FaultProof.stateCellEntries x0) →
        LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
            (LegalKernel.FaultProof.stateCellEntries x1) →
          (∀ (x8 : LegalKernel.FaultProof.CellTag),
              x8 ∈ LegalKernel.FaultProof.stateCellTags x1 →
                LegalKernel.FaultProof.getCellValue x1 x8 ≠
                    LegalKernel.FaultProof.canonicalAbsentValue x8 →
                  LegalKernel.FaultProof.smtCellKey x8 ≠ LegalKernel.FaultProof.smtCellKey x2) →
            LegalKernel.FaultProof.updateStateCellRoot x2
                (LegalKernel.FaultProof.getCellValue x1 x2) x3 =
              LegalKernel.FaultProof.commitExtendedState x1
```

## LegalKernel.FaultProof.commitExtendedState_eq_of_cells_agree
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Authority.ExtendedState),
  LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
      (LegalKernel.FaultProof.stateCellEntries x0) →
    LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
        (LegalKernel.FaultProof.stateCellEntries x1) →
      (∀ (x4 : LegalKernel.FaultProof.CellTag),
          LegalKernel.FaultProof.getCellValue x0 x4 = LegalKernel.FaultProof.getCellValue x1 x4) →
        LegalKernel.FaultProof.commitExtendedState x0 =
          LegalKernel.FaultProof.commitExtendedState x1
```

## LegalKernel.FaultProof.dropKey_stateCellEntries_perm_of_agree_off
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Authority.ExtendedState) (x2 : LegalKernel.FaultProof.CellTag),
  LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
      (LegalKernel.FaultProof.stateCellEntries x0) →
    LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
        (LegalKernel.FaultProof.stateCellEntries x1) →
      (∀ (x5 : LegalKernel.FaultProof.CellTag),
          LegalKernel.FaultProof.smtCellKey x5 ≠ LegalKernel.FaultProof.smtCellKey x2 →
            LegalKernel.FaultProof.getCellValue x0 x5 = LegalKernel.FaultProof.getCellValue x1 x5) →
        List.Perm
          (LegalKernel.FaultProof.dropKey (LegalKernel.FaultProof.stateCellEntries x0)
            (LegalKernel.FaultProof.smtCellKey x2))
          (LegalKernel.FaultProof.dropKey (LegalKernel.FaultProof.stateCellEntries x1)
            (LegalKernel.FaultProof.smtCellKey x2))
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
  (x2 : List LegalKernel.Authority.SignedAction),
  (List.map (fun x3 => (x3.signer, x3.nonce))
      (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2)).Nodup
```

## LegalKernel.Runtime.deposit_never_reapplied
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : LegalKernel.Runtime.ReplayPoint)
  (x2 : List LegalKernel.Authority.SignedAction),
  (List.filterMap LegalKernel.Authority.SignedAction.depositId?
        (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2)).Nodup ∧
    ∀ (x3 : LegalKernel.Bridge.DepositId),
      x3 ∈
          List.filterMap LegalKernel.Authority.SignedAction.depositId?
            (LegalKernel.Runtime.runtimeFoldLogged x0 x1 x2) →
        x1.state.bridge.consumed.contains x3 = Bool.false
```

## LegalKernel.Bridge.chain_conserves
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : List LegalKernel.ResourceId)
  (x2 : LegalKernel.Authority.PolicyTable),
  x0.policy = x2.toPolicy →
    LegalKernel.Authority.BridgeBackedPolicy x1 x2 →
      ∀ (x5 x6 : LegalKernel.Runtime.ReplayPoint),
        LegalKernel.Runtime.RuntimeReachable x0 x5 x6 →
          LegalKernel.Bridge.BridgeGenesisOk x1 x5.state →
            LegalKernel.Bridge.BridgeGenesisOk x1 x6.state
```

## LegalKernel.Bridge.chain_solvent
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : List LegalKernel.ResourceId)
  (x2 : LegalKernel.Authority.PolicyTable),
  x0.policy = x2.toPolicy →
    LegalKernel.Authority.BridgeBackedPolicy x1 x2 →
      ∀ (x5 : LegalKernel.Authority.ExtendedState),
        LegalKernel.Bridge.BridgeGenesisOk x1 x5 →
          ∀ (x7 : List LegalKernel.Authority.SignedAction) (x8 : LegalKernel.ResourceId),
            x8 ∈ x1 →
              LegalKernel.Bridge.totalWithdrawn (LegalKernel.Runtime.runtimeReplay x0 x5 x7) x8 ≤
                LegalKernel.Bridge.totalDeposited (LegalKernel.Runtime.runtimeReplay x0 x5 x7) x8
```

## LegalKernel.Bridge.chain_accounting_equation
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 : List LegalKernel.ResourceId)
  (x2 : LegalKernel.Authority.PolicyTable),
  x0.policy = x2.toPolicy →
    LegalKernel.Authority.BridgeBackedPolicy x1 x2 →
      ∀ (x5 : LegalKernel.Authority.ExtendedState),
        LegalKernel.Bridge.BridgeGenesisOk x1 x5 →
          ∀ (x7 : List LegalKernel.Authority.SignedAction) (x8 : LegalKernel.ResourceId),
            x8 ∈ x1 →
              have x10 := LegalKernel.Runtime.runtimeReplay x0 x5 x7;
              LegalKernel.Bridge.totalDeposited x10 x8 =
                LegalKernel.Bridge.totalWithdrawn x10 x8 +
                  LegalKernel.Bridge.bridgeEscrowBalance x10 x8
```

## LegalKernel.Bridge.pool_drain_bounded_on_runtime_trace
status: approved
```lean
∀ (x0 : LegalKernel.Runtime.RuntimeConfig) (x1 x2 : LegalKernel.Amount)
  (x3 : LegalKernel.ResourceId),
  (∀ (x4 : LegalKernel.Authority.Action),
      x0.policy.authorized LegalKernel.Bridge.gasPoolActor x4 →
        LegalKernel.Bridge.gasPoolActorAuthorized x1 x2 LegalKernel.Bridge.gasPoolActor x4) →
    LegalKernel.Bridge.PoolPricedPolicy x0.policy x3 →
      ∀ (x6 x7 : LegalKernel.Runtime.ReplayPoint),
        LegalKernel.Runtime.RuntimeReachable x0 x6 x7 →
          LegalKernel.getBalance x6.state.base x3 LegalKernel.Bridge.gasPoolActor ≤
            LegalKernel.getBalance x7.state.base x3 LegalKernel.Bridge.gasPoolActor +
              (x7.idx - x6.idx) * LegalKernel.Bridge.pricedDrainCap x1 x2 x0.pricing x3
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

## LegalKernel.FaultProof.verifyStateCellProof_buildStateCellProof
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.FaultProof.CellTag),
  LegalKernel.FaultProof.CellWriteReady x0 x1 →
    LegalKernel.FaultProof.verifyStateCellProof (LegalKernel.FaultProof.commitExtendedState x0) x1
        (LegalKernel.FaultProof.getCellValue x0 x1)
        (LegalKernel.FaultProof.buildStateCellProof x0 x1) =
      Bool.true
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

## LegalKernel.FaultProof.writeSetComplete_productionApplyBudget
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.Authority.SignedAction) (x2 : Nat),
  LegalKernel.FaultProof.WriteSetComplete x0 (LegalKernel.FaultProof.productionApplyBudget x0 x1 x2)
    x1.action x1.signer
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
status: baseline
```lean
∀ (x0 : LegalKernel.FaultProof.CellTag) (x1 : List LegalKernel.FaultProof.CellTag),
  LegalKernel.FaultProof.frontierShapeOk (x0 :: x1) [] = Bool.false
```

## LegalKernel.FaultProof.keysSeparated_cellTags
status: baseline
```lean
∀ (x0 : List LegalKernel.FaultProof.CellTag), LegalKernel.FaultProof.KeysSeparated x0
```

## LegalKernel.FaultProof.pathSorted_frontierOf
status: baseline
```lean
∀ (x0 : List LegalKernel.FaultProof.CellTag),
  LegalKernel.FaultProof.pathSorted (LegalKernel.FaultProof.frontierOf x0) = Bool.true
```

## LegalKernel.FaultProof.frontierOf_keys_nodup
status: baseline
```lean
∀ (x0 : List LegalKernel.FaultProof.CellTag),
  (List.map LegalKernel.FaultProof.smtCellKey (LegalKernel.FaultProof.frontierOf x0)).Nodup
```

## LegalKernel.FaultProof.multiWalk_eq_smtRootListAux
status: baseline
```lean
∀ (x0 : LegalKernel.FaultProof.SmtEntries) (x1 : List LegalKernel.FaultProof.OpenedLeaf),
  x1 ≠ [] →
    LegalKernel.FaultProof.LeavesCoherent LegalKernel.FaultProof.smtDepth x0 x1 →
      LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth x1 →
        LegalKernel.FaultProof.multiWalk LegalKernel.FaultProof.smtDepth x1
            (LegalKernel.FaultProof.multiSiblings LegalKernel.FaultProof.smtDepth x0 x1) =
          Option.some (LegalKernel.FaultProof.smtRootListAux LegalKernel.FaultProof.smtDepth x0, [])
```

## LegalKernel.FaultProof.multiSiblings_congr
status: baseline
```lean
∀ (x0 : Nat) (x1 x2 : LegalKernel.FaultProof.SmtEntries)
  (x3 : List LegalKernel.FaultProof.OpenedLeaf),
  LegalKernel.FaultProof.AgreeOffOpened x3 x1 x2 →
    LegalKernel.FaultProof.BitsDistinctBelow x0 x1 →
      LegalKernel.FaultProof.BitsDistinctBelow x0 x2 →
        LegalKernel.FaultProof.multiSiblings x0 x1 x3 =
          LegalKernel.FaultProof.multiSiblings x0 x2 x3
```

## LegalKernel.FaultProof.multiSiblings_key_congr
status: baseline
```lean
∀ (x0 : Nat) (x1 : LegalKernel.FaultProof.SmtEntries)
  (x2 x3 : List LegalKernel.FaultProof.OpenedLeaf),
  List.map Prod.fst x2 = List.map Prod.fst x3 →
    LegalKernel.FaultProof.multiSiblings x0 x1 x2 = LegalKernel.FaultProof.multiSiblings x0 x1 x3
```

## LegalKernel.FaultProof.multiFold_eq_commit_post
status: baseline
```lean
∀ (x0 x1 : LegalKernel.Authority.ExtendedState) (x2 : List LegalKernel.FaultProof.CellTag),
  LegalKernel.FaultProof.openedOf x1 x2 ≠ [] →
    LegalKernel.FaultProof.AgreeOffOpened (LegalKernel.FaultProof.openedOf x1 x2)
        (LegalKernel.FaultProof.stateCellEntries x0) (LegalKernel.FaultProof.stateCellEntries x1) →
      LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
          (LegalKernel.FaultProof.stateCellEntries x0) →
        LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
            (LegalKernel.FaultProof.stateCellEntries x1) →
          LegalKernel.FaultProof.LeavesCoherent LegalKernel.FaultProof.smtDepth
              (LegalKernel.FaultProof.stateCellEntries x1) (LegalKernel.FaultProof.openedOf x1 x2) →
            LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
                (LegalKernel.FaultProof.openedOf x1 x2) →
              LegalKernel.FaultProof.multiWalk LegalKernel.FaultProof.smtDepth
                  (LegalKernel.FaultProof.openedOf x1 x2)
                  (LegalKernel.FaultProof.multiSiblings LegalKernel.FaultProof.smtDepth
                    (LegalKernel.FaultProof.stateCellEntries x0)
                    (LegalKernel.FaultProof.openedOf x0 x2)) =
                Option.some (LegalKernel.FaultProof.commitExtendedState x1, [])
```

## LegalKernel.FaultProof.multiFold_eq_commit_pre
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : List LegalKernel.FaultProof.CellTag),
  LegalKernel.FaultProof.openedOf x0 x1 ≠ [] →
    LegalKernel.FaultProof.LeavesCoherent LegalKernel.FaultProof.smtDepth
        (LegalKernel.FaultProof.stateCellEntries x0) (LegalKernel.FaultProof.openedOf x0 x1) →
      LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
          (LegalKernel.FaultProof.openedOf x0 x1) →
        LegalKernel.FaultProof.multiWalk LegalKernel.FaultProof.smtDepth
            (LegalKernel.FaultProof.openedOf x0 x1)
            (LegalKernel.FaultProof.multiSiblings LegalKernel.FaultProof.smtDepth
              (LegalKernel.FaultProof.stateCellEntries x0)
              (LegalKernel.FaultProof.openedOf x0 x1)) =
          Option.some (LegalKernel.FaultProof.commitExtendedState x0, [])
```

## LegalKernel.FaultProof.expandMultiProof_buildMultiProof
status: baseline
```lean
∀ (x0 : List Nat) (x1 : List ByteArray),
  x1.length = x0.length →
    LegalKernel.FaultProof.expandMultiProof x0 (LegalKernel.FaultProof.buildMultiProof x0 x1) = x1
```

## LegalKernel.FaultProof.isWellFormedFor_buildMultiProof
status: baseline
```lean
∀ (x0 : List Nat) (x1 : List ByteArray),
  (∀ (x2 : Nat), x2 < x0.length → x1[x2]!.size = 32) →
    (LegalKernel.FaultProof.buildMultiProof x0 x1).isWellFormedFor x0 = Bool.true
```

## LegalKernel.FaultProof.plannedBalances_alias_consistent
status: baseline
```lean
∀ (x0 : LegalKernel.FaultProof.BalanceReader) (x1 : LegalKernel.Authority.Action)
  (x2 : LegalKernel.ActorId) (x3 : List ((LegalKernel.ResourceId × LegalKernel.ActorId) × Nat)),
  LegalKernel.FaultProof.plannedBalances x0 x1 x2 = Option.some x3 →
    LegalKernel.FaultProof.aliasConsistent x3 = Bool.true
```

## LegalKernel.FaultProof.bundleValueAt_stepMultiBundle
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.Authority.SignedAction)
  (x2 : LegalKernel.FaultProof.CellTag),
  x2 ∈ LegalKernel.FaultProof.multiFrontierOf x1.action x1.signer x0.bridge.nextWdId →
    LegalKernel.FaultProof.bundleValueAt (LegalKernel.FaultProof.stepMultiBundle x0 x1) x2 =
      Option.some (LegalKernel.FaultProof.getCellValue x0 x2)
```

## LegalKernel.FaultProof.plannedBalances_stepMultiBundle
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.Authority.SignedAction),
  LegalKernel.FaultProof.ExtendedState.CanonicalBounds x0 →
    LegalKernel.FaultProof.KeyInjectiveOn
        (LegalKernel.FaultProof.CellTag.budgetPolicy ::
          LegalKernel.FaultProof.verifierWriteCells x1.action x1.signer x0.bridge.nextWdId) →
      LegalKernel.FaultProof.plannedBalances
          (LegalKernel.FaultProof.bundleBalanceReader
            (LegalKernel.FaultProof.stepMultiBundle x0 x1))
          x1.action x1.signer =
        LegalKernel.FaultProof.plannedBalances (LegalKernel.FaultProof.stateBalanceReader x0)
          x1.action x1.signer
```

## LegalKernel.FaultProof.derivedCellValue_correct
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.Authority.SignedAction) (x2 : Nat),
  LegalKernel.FaultProof.ExtendedState.CanonicalBounds x0 →
    LegalKernel.FaultProof.KeyInjectiveOn
        (LegalKernel.FaultProof.CellTag.budgetPolicy ::
          LegalKernel.FaultProof.verifierWriteCells x1.action x1.signer x0.bridge.nextWdId) →
      ∀ (x5 : LegalKernel.FaultProof.CellTag),
        x5 ∈ LegalKernel.FaultProof.multiFrontierOf x1.action x1.signer x0.bridge.nextWdId →
          x5 ≠ LegalKernel.FaultProof.CellTag.budgetPolicy →
            ∀ (x8 : List ((LegalKernel.ResourceId × LegalKernel.ActorId) × Nat)),
              LegalKernel.FaultProof.plannedBalances (LegalKernel.FaultProof.stateBalanceReader x0)
                    x1.action x1.signer =
                  Option.some x8 →
                LegalKernel.FaultProof.derivedCellValue
                    (LegalKernel.FaultProof.bundleValueAt
                      (LegalKernel.FaultProof.stepMultiBundle x0 x1))
                    (LegalKernel.FaultProof.getCellValue x0
                      LegalKernel.FaultProof.CellTag.budgetPolicy)
                    x1.action x1.signer x2 x8 x5 =
                  Option.some
                    (LegalKernel.FaultProof.getCellValue
                      (LegalKernel.FaultProof.productionApplyBudget x0 x1 x2) x5)
```

## LegalKernel.FaultProof.stepMultiFold_eq_commit_post
status: baseline
```lean
∀ (x0 : LegalKernel.Authority.ExtendedState) (x1 : LegalKernel.Authority.SignedAction) (x2 : Nat),
  LegalKernel.FaultProof.FaultProofAdjudicable x1.action = Bool.true →
    LegalKernel.FaultProof.KeyInjectiveOn
        (LegalKernel.FaultProof.CellTag.budgetPolicy ::
          LegalKernel.FaultProof.verifierWriteCells x1.action x1.signer x0.bridge.nextWdId) →
      LegalKernel.FaultProof.WriteSetComplete x0
          (LegalKernel.FaultProof.productionApplyBudget x0 x1 x2) x1.action x1.signer →
        LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
            (LegalKernel.FaultProof.stateCellEntries x0) →
          LegalKernel.FaultProof.BitsDistinctBelow LegalKernel.FaultProof.smtDepth
              (LegalKernel.FaultProof.stateCellEntries
                (LegalKernel.FaultProof.productionApplyBudget x0 x1 x2)) →
            (∀ (x8 : LegalKernel.FaultProof.CellTag),
                x8 ∈ LegalKernel.FaultProof.multiFrontierOf x1.action x1.signer x0.bridge.nextWdId →
                  ∀ (x10 : LegalKernel.FaultProof.CellTag),
                    x10 ∈
                        LegalKernel.FaultProof.stateCellTags
                          (LegalKernel.FaultProof.productionApplyBudget x0 x1 x2) →
                      LegalKernel.FaultProof.smtCellKey x10 = LegalKernel.FaultProof.smtCellKey x8 →
                        x10 = x8) →
              LegalKernel.FaultProof.multiWalk LegalKernel.FaultProof.smtDepth
                  (LegalKernel.FaultProof.openedOf
                    (LegalKernel.FaultProof.productionApplyBudget x0 x1 x2)
                    (LegalKernel.FaultProof.multiFrontierOf x1.action x1.signer x0.bridge.nextWdId))
                  (LegalKernel.FaultProof.multiSiblings LegalKernel.FaultProof.smtDepth
                    (LegalKernel.FaultProof.stateCellEntries x0)
                    (LegalKernel.FaultProof.openedOf x0
                      (LegalKernel.FaultProof.multiFrontierOf x1.action x1.signer
                        x0.bridge.nextWdId))) =
                Option.some
                  (LegalKernel.FaultProof.commitExtendedState
                      (LegalKernel.FaultProof.productionApplyBudget x0 x1 x2),
                    [])
```

## LegalKernel.FaultProof.range_halves_on_response_agree
status: baseline
```lean
∀ (x0 x1 : LegalKernel.FaultProof.GameState) (x2 : LegalKernel.FaultProof.Claim),
  x0.pendingMidpoint = Option.some x2 →
    x2.idx = x0.range.midpointIdx →
      x0.status = LegalKernel.FaultProof.GameStatus.inProgress →
        LegalKernel.FaultProof.applyTransition x0
              LegalKernel.FaultProof.GameTransition.respondAgree =
            Except.ok x1 →
          x1.range.high.idx - x1.range.low.idx ≤ (x0.range.high.idx - x0.range.low.idx + 1) / 2
```

## LegalKernel.FaultProof.range_halves_on_response_disagree
status: baseline
```lean
∀ (x0 x1 : LegalKernel.FaultProof.GameState) (x2 : LegalKernel.FaultProof.Claim),
  x0.pendingMidpoint = Option.some x2 →
    x2.idx = x0.range.midpointIdx →
      x0.status = LegalKernel.FaultProof.GameStatus.inProgress →
        LegalKernel.FaultProof.applyTransition x0
              LegalKernel.FaultProof.GameTransition.respondDisagree =
            Except.ok x1 →
          x1.range.high.idx - x1.range.low.idx ≤ (x0.range.high.idx - x0.range.low.idx + 1) / 2
```

## LegalKernel.FaultProof.honest_challenger_wins_against_invalid_state_root
status: baseline
```lean
∀ (x0 : LegalKernel.Disputes.LogIndex → LegalKernel.FaultProof.StateCommit)
  (x1 : LegalKernel.Authority.PublicKey → ByteArray → LegalKernel.Authority.Signature → Bool)
  (x2 x3 : LegalKernel.FaultProof.GameState) (x4 : LegalKernel.FaultProof.KernelStep)
  (x5 : LegalKernel.FaultProof.SmtCellProof) (x6 : ByteArray)
  (x7 : LegalKernel.FaultProof.SmtCellProof),
  x2.status = LegalKernel.FaultProof.GameStatus.inProgress →
    x2.range.isSingleStep →
      x2.pendingMidpoint = Option.none →
        ByteArray.size x4.signedAction.sig = 65 →
          LegalKernel.FaultProof.verifyActionProof x2.actionsRoot x2.range.low.idx
                (LegalKernel.FaultProof.actionLeafValue x4.signedAction) x5 =
              Bool.true →
            x4.preStateCommit = x2.range.low.commit →
              x4.l2LogIndex = x2.range.high.idx →
                x2.turn = LegalKernel.FaultProof.TurnSide.sequencer →
                  LegalKernel.FaultProof.settlementDisagreement x0 x2 →
                    LegalKernel.FaultProof.kernelStepApply x4 = Option.some (x0 x2.range.high.idx) →
                      LegalKernel.FaultProof.verifyStateCellProof x2.range.low.commit
                            (LegalKernel.FaultProof.CellTag.registry x4.signedAction.signer) x6 x7 =
                          Bool.true →
                        LegalKernel.FaultProof.signatureAdmissible x1 x2.deploymentId x4 x6 =
                            Bool.true →
                          LegalKernel.FaultProof.applyTransitionWith x1 x2
                                (LegalKernel.FaultProof.GameTransition.terminateOnSingleStep x4 x5
                                  x6 x7) =
                              Except.ok x3 →
                            x3.status = LegalKernel.FaultProof.GameStatus.challengerWon
```

## LegalKernel.FaultProof.terminate_ok_requires_authentication
status: baseline
```lean
∀ {x0 : LegalKernel.Authority.PublicKey → ByteArray → LegalKernel.Authority.Signature → Bool}
  {x1 x2 : LegalKernel.FaultProof.GameState} {x3 : LegalKernel.FaultProof.KernelStep}
  {x4 : LegalKernel.FaultProof.SmtCellProof} {x5 : ByteArray}
  {x6 : LegalKernel.FaultProof.SmtCellProof},
  LegalKernel.FaultProof.applyTransitionWith x0 x1
        (LegalKernel.FaultProof.GameTransition.terminateOnSingleStep x3 x4 x5 x6) =
      Except.ok x2 →
    ByteArray.size x3.signedAction.sig = 65 ∧
      LegalKernel.FaultProof.verifyActionProof x1.actionsRoot x1.range.low.idx
          (LegalKernel.FaultProof.actionLeafValue x3.signedAction) x4 =
        Bool.true
```

## LegalKernel.FaultProof.anchored_challenger_wins
status: baseline
```lean
∀ (x0 : LegalKernel.Disputes.LogIndex → LegalKernel.FaultProof.StateCommit)
  (x1 : LegalKernel.Authority.PublicKey → ByteArray → LegalKernel.Authority.Signature → Bool)
  (x2 x3 : LegalKernel.FaultProof.GameState) (x4 : LegalKernel.FaultProof.KernelStep)
  (x5 x6 : LegalKernel.FaultProof.SmtCellProof) (x7 : ByteArray)
  (x8 : LegalKernel.FaultProof.SmtCellProof) (x9 : UInt8) (x10 : Nat) (x11 x12 : ByteArray),
  x2.turn = LegalKernel.FaultProof.TurnSide.sequencer →
    LegalKernel.FaultProof.settlementDisagreement x0 x2 →
      x10 < 2 ^ 64 →
        x12.size = 65 →
          LegalKernel.FaultProof.verifyActionProof x2.actionsRoot x2.range.low.idx
                (LegalKernel.Runtime.hashBytes
                  (LegalKernel.FaultProof.actionLeafPreimage x9 x10 x11 x12))
                x6 =
              Bool.true →
            LegalKernel.Bridge.CollisionFreeOn
                (LegalKernel.FaultProof.smtCellProofPreimages
                    (LegalKernel.FaultProof.actionKey x2.range.low.idx)
                    (LegalKernel.Runtime.hashBytes
                      (LegalKernel.FaultProof.actionLeafPreimage
                        (LegalKernel.FaultProof.StepVMCoherence.actionKindByte
                          x4.signedAction.action)
                        (UInt64.toNat x4.signedAction.signer)
                        (LegalKernel.FaultProof.StepVMCoherence.actionFieldsForL1
                          x4.signedAction.action)
                        x4.signedAction.sig))
                    (LegalKernel.Runtime.hashBytes
                      (LegalKernel.FaultProof.actionLeafPreimage x9 x10 x11 x12))
                    x5 x6 ++
                  [LegalKernel.FaultProof.actionLeafPreimage
                      (LegalKernel.FaultProof.StepVMCoherence.actionKindByte x4.signedAction.action)
                      (UInt64.toNat x4.signedAction.signer)
                      (LegalKernel.FaultProof.StepVMCoherence.actionFieldsForL1
                        x4.signedAction.action)
                      x4.signedAction.sig,
                    LegalKernel.FaultProof.actionLeafPreimage x9 x10 x11 x12])
                LegalKernel.Runtime.hashBytes →
              (∀ (x19 : LegalKernel.Authority.SignedAction)
                  (x20 : LegalKernel.FaultProof.MultiBundle),
                  LegalKernel.FaultProof.StepVMCoherence.actionKindByte x19.action = x9 →
                    UInt64.toNat x19.signer = x10 →
                      LegalKernel.FaultProof.StepVMCoherence.actionFieldsForL1 x19.action = x11 →
                        x19.sig = x12 →
                          ∀ (x25 : LegalKernel.FaultProof.StateCommit),
                            LegalKernel.FaultProof.verifierPostRootMulti x2.range.low.commit
                                  x19.action x19.signer x2.range.high.idx x20 =
                                Option.some x25 →
                              x25 = x0 x2.range.high.idx) →
                LegalKernel.FaultProof.signatureAdmissible x1 x2.deploymentId x4 x7 = Bool.true →
                  LegalKernel.FaultProof.applyTransitionWith x1 x2
                        (LegalKernel.FaultProof.GameTransition.terminateOnSingleStep x4 x5 x7 x8) =
                      Except.ok x3 →
                    x3.status = LegalKernel.FaultProof.GameStatus.challengerWon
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
