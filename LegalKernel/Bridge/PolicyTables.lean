-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.PolicyTable
import LegalKernel.Bridge.GasPoolPolicy
import LegalKernel.Bridge.AmmReservePolicy

/-!
# The shipped authority policies as `PolicyTable`s (remediation plan PT.1)

Each hand-written `AuthorityPolicy` the deployments use is re-expressed
as a `PolicyTable`, and `toPolicy` of the table is proved to authorise
exactly what the hand-written policy authorises:

* `unrestrictedTable` ↔ `AuthorityPolicy.unrestricted` (the base policy
  of the shipped examples and of replay);
* `gasPoolTable mEth mBold` ↔ `gasPoolAuthorityPolicy mEth mBold`
  (GP.7.4: the gas-pool actor signs only a capped transfer of its own
  funds to the sequencer, on ETH or BOLD);
* `ammReserveTable` ↔ `ammReserveAuthorityPolicy` (GP.11.6: the AMM
  reserve actor signs nothing).

* `deploymentTable gas amm` ↔ `deploymentPolicy gas amm` (PT.2): the
  policy the `knomosis` binary and the `knomosis-replay` auditor admit
  against, the composition of the two above with the AMM swap binding
  (`reserveSwapBindingPolicy`), which constrains every signer and so
  sits in the table's default rule.
* `deploymentTableFor gas amm allowBulk` (AD.5): the table the binary
  actually runs, `deploymentTable` with `faultProofOnly` set unless the
  deployment opts out with `--allow-bulk-actions`;
  `deploymentTableFor_agrees` is `deploymentPolicy` minus the two bulk
  kinds.

So the policy a deployment runs is data, and its manifest records
`PolicyTable.hash` of it (`knomosis policy-table`).  Genesis Plan §8.2.
-/

namespace LegalKernel.Bridge

open LegalKernel.Authority

/-- The table that authorises everything. -/
def unrestrictedTable : PolicyTable where
  rows := []
  default := .allowAll

/-- The gas-pool actor's grant: a `transfer` (kind 0) of ETH or BOLD of
    its own funds to `sequencerActor`, capped per resource. -/
def gasPoolGrant (mEth mBold : Amount) : KindGrant where
  kind := 0
  resources := some [0, 1]
  selfBound := true
  counterparties := some [sequencerActor]
  amountCaps := [(0, mEth), (1, mBold)]

/-- The gas-pool restriction as a table: `gasPoolActor` may sign only
    `gasPoolGrant`; every other signer unlimited. -/
def gasPoolTable (mEth mBold : Amount) : PolicyTable where
  rows := [{ signer := gasPoolActor
           , rule := { grants := [gasPoolGrant mEth mBold], otherKinds := false } }]
  default := .allowAll

/-- The AMM-reserve restriction as a table: `ammReserveActor` may sign no
    kind at all; every other signer unlimited. -/
def ammReserveTable : PolicyTable where
  rows := [{ signer := ammReserveActor, rule := .deny }]
  default := .allowAll

/-- `unrestrictedTable` is `AuthorityPolicy.unrestricted`. -/
@[api] theorem unrestrictedTable_agrees (a : ActorId) (act : Action) :
    unrestrictedTable.toPolicy.authorized a act ↔
      AuthorityPolicy.unrestricted.authorized a act := by
  simp [PolicyTable.toPolicy, PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor, unrestrictedTable,
    PolicyRule.allows, PolicyRule.grantFor, PolicyRule.allowAll, AuthorityPolicy.unrestricted]

/-- **`gasPoolTable` is `gasPoolAuthorityPolicy`.**  Strategy: off the
    pool actor both sides allow everything (the table's lookup misses
    and the default allows; the hand-written policy's `else` branch is
    `True`).  On the pool actor, every non-transfer kind has no grant and
    `otherKinds` is off, matching the policy's `False` arm; a transfer
    reduces on both sides to "resource 0 or 1, sender the pool,
    receiver the sequencer, amount under that resource's cap", split
    by the resource. -/
@[api] theorem gasPoolTable_agrees (mEth mBold : Amount) (a : ActorId) (act : Action) :
    (gasPoolTable mEth mBold).toPolicy.authorized a act ↔
      (gasPoolAuthorityPolicy mEth mBold).authorized a act := by
  show (gasPoolTable mEth mBold).permits a act = true ↔ gasPoolActorAuthorized mEth mBold a act
  by_cases h : a = gasPoolActor
  · subst h
    unfold gasPoolActorAuthorized
    simp only [if_true]
    cases act with
    | transfer r sender receiver amount =>
      simp only [PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor, gasPoolTable, List.find?,
        beq_self_eq_true, PolicyRule.allows, PolicyRule.grantFor, Action.tag, gasPoolGrant,
        KindGrant.allows, Action.resource?, Action.principal?, Action.counterparty?,
        Action.amount?]
      by_cases h0 : r = 0
      · subst h0
        simp [List.lookup, sequencerActor, gasPoolActor, and_assoc]
      · by_cases h1 : r = 1
        · subst h1
          simp [List.lookup, sequencerActor, gasPoolActor, and_assoc]
        · simp [h0, h1]
    | _ =>
      simp [PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor, gasPoolTable, PolicyRule.allows,
        PolicyRule.grantFor, gasPoolGrant, Action.tag]
  · unfold gasPoolActorAuthorized
    simp only [h, if_false, iff_true]
    have hne : (gasPoolActor == a) = false := by
      simpa [beq_iff_eq] using fun e => h e.symm
    simp [PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor, gasPoolTable, List.find?, hne,
      PolicyRule.allows, PolicyRule.grantFor, PolicyRule.allowAll]

/-- **`ammReserveTable` is `ammReserveAuthorityPolicy`.** -/
@[api] theorem ammReserveTable_agrees (a : ActorId) (act : Action) :
    ammReserveTable.toPolicy.authorized a act ↔
      ammReserveAuthorityPolicy.authorized a act := by
  show ammReserveTable.permits a act = true ↔ ammReserveActorAuthorized a act
  unfold ammReserveActorAuthorized
  by_cases h : a = ammReserveActor
  · subst h
    simp [PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor, ammReserveTable, PolicyRule.allows,
      PolicyRule.grantFor, PolicyRule.deny]
  · have hne : (ammReserveActor == a) = false := by
      simpa [beq_iff_eq] using fun e => h e.symm
    simp [PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor, ammReserveTable, List.find?, hne, h,
      PolicyRule.allows, PolicyRule.grantFor, PolicyRule.allowAll]

/-! ## The binary's deployment policy (PT.2) -/

/-- The deployment policy the `knomosis` binary composes from its
    genesis flags: the unrestricted base narrowed by the gas-pool
    restriction when the gas pool is on, and by the AMM-reserve
    restriction and the swap binding when the AMM reserve is on. -/
def deploymentPolicy (gas : Option GasPoolConfig) (amm : Option AmmReserveConfig) :
    AuthorityPolicy :=
  let base := gasPoolGenesisPolicyOfConfig AuthorityPolicy.unrestricted gas
  match amm with
  | none => base
  | some cfg => (ammReserveGenesisPolicyOfConfig base (some cfg)).intersect
      reserveSwapBindingPolicy

/-- The swap binding as a grant: a `reserveSwap` (kind 25) must name its
    signer as the user and `ammReserveActor` as the reserve. -/
def reserveSwapBindingGrant : KindGrant where
  kind := 25
  selfBound := true
  counterparties := some [ammReserveActor]

/-- The default rule of an AMM deployment: every kind, with
    `reserveSwap` bound. -/
def reserveSwapBindingRule : PolicyRule where
  grants := [reserveSwapBindingGrant]
  otherKinds := true

/-- The gas-pool actor's row. -/
def gasPoolRow (cfg : GasPoolConfig) : PolicyRow where
  signer := gasPoolActor
  rule := { grants := [gasPoolGrant cfg.maxDrainPerActionEth cfg.maxDrainPerActionBold]
          , otherKinds := false }

/-- **The binary's deployment policy as a table.**  Rows ascend by
    signer (`gasPoolActor = 1 < ammReserveActor = 3`). -/
def deploymentTable (gas : Option GasPoolConfig) (amm : Option AmmReserveConfig) :
    PolicyTable where
  rows := (match gas with | some cfg => [gasPoolRow cfg] | none => []) ++
          (match amm with | some _ => [{ signer := ammReserveActor, rule := .deny }] | none => [])
  default := match amm with | some _ => reserveSwapBindingRule | none => .allowAll

/-- The binding rule allows exactly what the swap binding authorises. -/
theorem reserveSwapBindingRule_allows (a : ActorId) (act : Action) :
    reserveSwapBindingRule.allows a act = true ↔ reserveSwapUserBinding a act := by
  cases act with
  | reserveSwap fr tr user amountIn minOut ra =>
    simp only [reserveSwapBindingRule, reserveSwapBindingGrant, reserveSwapUserBinding,
      PolicyRule.allows, PolicyRule.grantFor, Action.tag, List.find?, KindGrant.allows,
      Action.resource?, Action.principal?, Action.counterparty?, Action.amount?]
    have h25 : ((25 : Nat) == 25) = true := rfl
    rw [h25]
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.and_true,
      Bool.true_and, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq]
  | _ =>
    simp [reserveSwapBindingRule, reserveSwapBindingGrant, reserveSwapUserBinding,
      PolicyRule.allows, PolicyRule.grantFor, Action.tag]

/-- **`deploymentTable` is `deploymentPolicy`.**  Strategy: split on the
    two options and on the signer (the pool actor, the reserve actor,
    anyone else).  The pool actor's row decides exactly as in
    `gasPoolTable` (`gasPoolTable_agrees`), and the swap binding adds
    nothing there since that row grants only transfers; the reserve
    actor's row denies, as `ammReserveAuthorityPolicy` does; for anyone
    else the default rule decides, `allowAll` or the binding rule
    (`reserveSwapBindingRule_allows`). -/
@[api] theorem deploymentTable_agrees (gas : Option GasPoolConfig)
    (amm : Option AmmReserveConfig) (a : ActorId) (act : Action) :
    (deploymentTable gas amm).toPolicy.authorized a act ↔
      (deploymentPolicy gas amm).authorized a act := by
  show (deploymentTable gas amm).permits a act = true ↔ _
  have hgas := fun (cfg : GasPoolConfig) =>
    gasPoolTable_agrees cfg.maxDrainPerActionEth cfg.maxDrainPerActionBold a act
  simp only [PolicyTable.toPolicy] at hgas
  cases gas with
  | none =>
    cases amm with
    | none =>
      simp [deploymentTable, deploymentPolicy, gasPoolGenesisPolicyOfConfig,
        AuthorityPolicy.unrestricted, PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor,
        PolicyRule.allows, PolicyRule.grantFor, PolicyRule.allowAll]
    | some c =>
      show _ ↔ (True ∧ ammReserveActorAuthorized a act) ∧ reserveSwapUserBinding a act
      unfold ammReserveActorAuthorized
      by_cases h : a = ammReserveActor
      · subst h
        simp [deploymentTable, PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor, PolicyRule.allows,
          PolicyRule.grantFor, PolicyRule.deny]
      · have hne : (ammReserveActor == a) = false := by
          simpa [beq_iff_eq] using fun e => h e.symm
        simp only [h, if_false, true_and]
        rw [← reserveSwapBindingRule_allows]
        simp [deploymentTable, PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor, List.find?, hne]
  | some cfg =>
    cases amm with
    | none =>
      show _ ↔ True ∧ gasPoolActorAuthorized cfg.maxDrainPerActionEth
        cfg.maxDrainPerActionBold a act
      rw [true_and]
      exact hgas cfg
    | some c =>
      show _ ↔ ((True ∧ gasPoolActorAuthorized cfg.maxDrainPerActionEth
          cfg.maxDrainPerActionBold a act) ∧ ammReserveActorAuthorized a act) ∧
          reserveSwapUserBinding a act
      by_cases h1 : a = gasPoolActor
      · subst h1
        have heq : (deploymentTable (some cfg) (some c)).permits gasPoolActor act =
            (gasPoolTable cfg.maxDrainPerActionEth cfg.maxDrainPerActionBold).permits
              gasPoolActor act := rfl
        rw [heq, hgas cfg]
        show gasPoolActorAuthorized _ _ gasPoolActor act ↔ _
        constructor
        · intro hg
          refine ⟨⟨⟨trivial, hg⟩, by simp [ammReserveActorAuthorized, gasPoolActor,
            ammReserveActor]⟩, ?_⟩
          cases act <;> simp_all [gasPoolActorAuthorized, reserveSwapUserBinding]
        · exact fun h => h.1.1.2
      · have hne1 : (gasPoolActor == a) = false := by
          simpa [beq_iff_eq] using fun e => h1 e.symm
        unfold gasPoolActorAuthorized ammReserveActorAuthorized
        by_cases h3 : a = ammReserveActor
        · subst h3
          simp [deploymentTable, gasPoolRow, PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor,
            List.find?, hne1, PolicyRule.allows, PolicyRule.grantFor, PolicyRule.deny]
        · have hne3 : (ammReserveActor == a) = false := by
            simpa [beq_iff_eq] using fun e => h3 e.symm
          simp only [h1, h3, if_false, true_and]
          rw [← reserveSwapBindingRule_allows]
          simp [deploymentTable, gasPoolRow, PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor,
            List.find?, hne1, hne3]

/-! ## The binary's fault-proof-only table (AD.5) -/

/-- **The table the `knomosis` binary runs.**  `deploymentTable` with
    `faultProofOnly` set, so neither bulk action the one-step fault proof
    cannot adjudicate is ever admitted, unless the deployment opts out
    (`allowBulk`, the `--allow-bulk-actions` flag, for a deployment that
    does not settle by fault proof). -/
def deploymentTableFor (gas : Option GasPoolConfig) (amm : Option AmmReserveConfig)
    (allowBulk : Bool) : PolicyTable :=
  { deploymentTable gas amm with faultProofOnly := !allowBulk }

/-- **`deploymentTableFor` is `deploymentPolicy` without the bulk kinds**
    (unless opted out).  Strategy: the table differs from
    `deploymentTable` only in `faultProofOnly`, which `permits` reads
    first; the rest is `deploymentTable_agrees`. -/
@[api] theorem deploymentTableFor_agrees (gas : Option GasPoolConfig)
    (amm : Option AmmReserveConfig) (allowBulk : Bool) (a : ActorId) (act : Action) :
    (deploymentTableFor gas amm allowBulk).toPolicy.authorized a act ↔
      (deploymentPolicy gas amm).authorized a act ∧
        (allowBulk = false → act.tag ∉ bulkTags) := by
  rw [← deploymentTable_agrees]
  show (deploymentTableFor gas amm allowBulk).permits a act = true ↔
    (deploymentTable gas amm).permits a act = true ∧ _
  have hbase : (deploymentTable gas amm).faultProofOnly = false := rfl
  have hrule : (deploymentTableFor gas amm allowBulk).ruleFor a =
      (deploymentTable gas amm).ruleFor a := rfl
  rw [PolicyTable.permits_eq_true_iff, hrule,
    PolicyTable.permits_of_not_faultProofOnly _ hbase]
  cases allowBulk <;>
    simp [PolicyTable.kindAdmitted, deploymentTableFor, and_comm]

/-- The binary's table carries the fault-proof-only setting to the
    admission gate exactly when the deployment has not opted out. -/
@[api] theorem deploymentTableFor_faultProofOnly (gas : Option GasPoolConfig)
    (amm : Option AmmReserveConfig) (allowBulk : Bool) :
    (deploymentTableFor gas amm allowBulk).toPolicy.faultProofOnly = !allowBulk := rfl

end LegalKernel.Bridge
