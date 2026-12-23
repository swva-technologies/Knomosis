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
* `binaryTable gas amm` (AD.5, CB.2): the table the binary actually
  runs, `deploymentTable` with `faultProofOnly` set and every unbacked
  supply mover refused in the default rule; `binaryTable_agrees` is
  `deploymentPolicy` minus those kinds, and `binaryTable_bridgeBacked`
  makes it a `BridgeBackedPolicy` for ETH and BOLD.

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
    | room ra =>
      cases ra <;>
        simp [PolicyTable.permits, PolicyTable.kindAdmitted, PolicyTable.ruleFor, gasPoolTable,
          PolicyRule.allows, PolicyRule.grantFor, gasPoolGrant, Action.tag,
          Governance.RoomAction.tag]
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
  | room ra =>
    cases ra <;>
      simp [reserveSwapBindingRule, reserveSwapBindingGrant, reserveSwapUserBinding,
        PolicyRule.allows, PolicyRule.grantFor, Action.tag, Governance.RoomAction.tag]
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

/-! ## Bridge backing (plan CB.2) -/

/-- The resources the bridge carries: ETH (`0`) and BOLD (`1`). -/
def bridgedResources : List ResourceId := [0, 1]

/-! ## The binary's table (AD.5, CB.2, CB.5) -/

/-- What every signer of the binary is held to: an action that names a
    principal (the party whose balance it debits or whose key it
    replaces, `Action.principal?`) names the signer, and a `reserveSwap`
    trades against `ammReserveActor`.  The laws do not bind their
    principal to the signer (`Laws.transfer` debits whichever sender the
    action names), so without this any registered key could move any
    actor's balance or replace any actor's key. -/
def signerBinding (a : ActorId) (act : Action) : Prop :=
  reserveSwapUserBinding a act ∧ act.principal?.all (· == a) = true

instance (a : ActorId) (act : Action) : Decidable (signerBinding a act) := by
  unfold signerBinding; infer_instance

/-- A grant that binds kind `k`'s principal to the signer. -/
def selfBoundGrant (k : Nat) : KindGrant := { kind := k, selfBound := true }

/-- The room actions' kinds (26 to 31). -/
def roomTags : List Nat := (List.range 6).map (· + 26)

/-- A grant that refuses kind `k` whatever it names: no party is allowed. -/
def refuseGrant (k : Nat) : KindGrant := { kind := k, counterparties := some [] }

/-- The default rule of the binary: every principal-bearing kind bound
    to its signer (`transfer` 0, `replaceKey` 4, `withdraw` 14), the
    swap bound to its signer and the reserve (25), and every unbacked
    supply mover refused (1, 2, 5, 6, 7).  The room actions (26 to 31) are
    refused until the L1 step verifier can settle one (plan GL.5a).  Grants
    ascend by kind. -/
def binaryRule : PolicyRule where
  grants := [selfBoundGrant 0, refuseKindGrant 1, refuseKindGrant 2, selfBoundGrant 4,
    refuseKindGrant 5, refuseKindGrant 6, refuseKindGrant 7, selfBoundGrant 14,
    reserveSwapBindingGrant] ++ roomTags.map refuseGrant
  otherKinds := true

/-- The binary's default rule allows exactly the bound actions that move
    no unbacked supply and touch no room.  Strategy: by action; each kind reads one grant,
    or none. -/
@[api] theorem binaryRule_allows (a : ActorId) (act : Action) :
    binaryRule.allows a act = true ↔
      act.tag ∉ unbackedMoverTags ∧ act.tag ∉ roomTags ∧ signerBinding a act := by
  cases act
  case room ra =>
    cases ra <;> simp [binaryRule, PolicyRule.allows, PolicyRule.grantFor, selfBoundGrant,
      refuseKindGrant, reserveSwapBindingGrant, refuseGrant, roomTags, KindGrant.allows,
      Action.tag, Governance.RoomAction.tag, List.range, List.range.loop,
      Action.counterparty?]
  all_goals
    simp [binaryRule, refuseGrant, roomTags, List.range, List.range.loop, PolicyRule.allows, PolicyRule.grantFor, selfBoundGrant, refuseKindGrant,
      reserveSwapBindingGrant, KindGrant.allows, Action.tag, Action.resource?,
      Action.principal?, Action.counterparty?, Action.amount?, unbackedMoverTags, signerBinding,
      reserveSwapUserBinding, Option.all]
  all_goals exact fun h _ => h

/-- The restricted rows of `deploymentTable` (the gas pool's and the
    reserve's) allow only bound actions that move no unbacked supply and
    touch no room.
    Strategy: each row grants only the pool's own capped transfer, or
    nothing. -/
private theorem deploymentTable_row_binds (gas : Option GasPoolConfig)
    (amm : Option AmmReserveConfig) (row : PolicyRow)
    (hrow : row ∈ (deploymentTable gas amm).rows) (a : ActorId) (act : Action)
    (hallow : row.rule.allows a act = true) :
    act.tag ∉ unbackedMoverTags ∧ act.tag ∉ roomTags ∧ signerBinding a act := by
  cases gas <;> cases amm <;> simp [deploymentTable] at hrow <;>
    first
    | (rcases hrow with rfl | rfl)
    | subst hrow <;> skip
  all_goals
    cases act <;> (try rename_i ra; cases ra) <;>
      simp_all [Governance.RoomAction.tag, PolicyRule.allows, PolicyRule.grantFor, PolicyRule.deny, gasPoolRow, gasPoolGrant,
        unbackedMoverTags, roomTags, List.range, List.range.loop, Action.tag, KindGrant.allows,
        Action.resource?, Action.principal?, Action.counterparty?, Action.amount?, signerBinding, reserveSwapUserBinding, Option.all]

/-- **The table the `knomosis` binary runs.**  The rows of
    `deploymentTable` (the gas pool's and the reserve's), with
    `binaryRule` for every other signer and `faultProofOnly` set, so
    neither bulk action the one-step fault proof cannot adjudicate is
    admitted.  Every signer is held to `signerBinding`, and no signer
    may mint, burn, reward or bulk-move supply, so the deployment is
    bridge-backed (`binaryTable_bridgeBacked`). -/
def binaryTable (gas : Option GasPoolConfig) (amm : Option AmmReserveConfig) : PolicyTable :=
  { rows := (deploymentTable gas amm).rows
    default := binaryRule
    faultProofOnly := true }

/-- **`binaryTable` is `deploymentPolicy` held to `signerBinding`,
    without the unbacked supply movers and the room actions.**  Strategy: the bulk setting
    refuses a subset of those kinds; a signer with a row gets that row's
    rule, which allows only bound, backed actions already
    (`deploymentTable_row_binds`); any other signer gets `binaryRule`
    (`binaryRule_allows`), and the deployment's default rule allows
    every bound action. -/
@[api] theorem binaryTable_agrees (gas : Option GasPoolConfig)
    (amm : Option AmmReserveConfig) (a : ActorId) (act : Action) :
    (binaryTable gas amm).toPolicy.authorized a act ↔
      (deploymentPolicy gas amm).authorized a act ∧ act.tag ∉ unbackedMoverTags ∧
        act.tag ∉ roomTags ∧ signerBinding a act := by
  rw [← deploymentTable_agrees]
  show (binaryTable gas amm).permits a act = true ↔
    (deploymentTable gas amm).permits a act = true ∧ _
  have hbase : (deploymentTable gas amm).faultProofOnly = false := by
    cases gas <;> cases amm <;> rfl
  have hkind : act.tag ∉ unbackedMoverTags →
      (binaryTable gas amm).kindAdmitted act = true := by
    intro hu
    have hb : act.tag ∉ bulkTags := fun hb => hu (by
      simp only [bulkTags, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with h | h <;> simp [h, unbackedMoverTags])
    simpa [PolicyTable.kindAdmitted, binaryTable] using hb
  rw [PolicyTable.permits_eq_true_iff, PolicyTable.permits_of_not_faultProofOnly _ hbase]
  unfold PolicyTable.ruleFor
  have hrows : (binaryTable gas amm).rows = (deploymentTable gas amm).rows := rfl
  rw [hrows]
  cases hfind : (deploymentTable gas amm).rows.find? (fun row => row.signer == a) with
  | some row =>
    have hmem := List.mem_of_find?_eq_some hfind
    constructor
    · rintro ⟨_, hallow⟩
      exact ⟨hallow, deploymentTable_row_binds gas amm row hmem a act hallow⟩
    · rintro ⟨hallow, hu, _⟩
      exact ⟨hkind hu, hallow⟩
  | none =>
    show _ ∧ binaryRule.allows a act = true ↔ (deploymentTable gas amm).default.allows a act = true ∧ _
    rw [binaryRule_allows]
    have hdef : signerBinding a act → (deploymentTable gas amm).default.allows a act = true := by
      intro hb
      cases amm with
      | none => rfl
      | some _ => exact (reserveSwapBindingRule_allows a act).2 hb.1
    exact ⟨fun ⟨_, hu, hb⟩ => ⟨hdef hb.2, hu, hb⟩, fun ⟨_, hu, hb⟩ => ⟨hkind hu, hu, hb⟩⟩

/-- **The binary's table is bridge-backed** (plan CB.2): no signer may
    mint, burn, reward or bulk-move ETH or BOLD, so the chain-accounting
    headlines (`chain_conserves`) hold of every deployment the binary
    runs.  Strategy: every rule of the table is `binaryRule` or one of
    the two restricted rows, each checked kind by kind. -/
@[api] theorem binaryTable_bridgeBacked (gas : Option GasPoolConfig)
    (amm : Option AmmReserveConfig) :
    BridgeBackedPolicy bridgedResources (binaryTable gas amm) := by
  cases gas <;> cases amm <;>
    simp [BridgeBackedPolicy, PolicyTable.rules, binaryTable, deploymentTable, binaryRule,
      PolicyRule.bridgeBacked, PolicyRule.grantFor, unbackedMoverTags, selfBoundGrant,
      refuseKindGrant, bridgedResources, gasPoolRow, gasPoolGrant, PolicyRule.deny,
      reserveSwapBindingGrant]

/-- The binary's table carries the fault-proof-only setting to the
    admission gate. -/
@[api] theorem binaryTable_faultProofOnly (gas : Option GasPoolConfig)
    (amm : Option AmmReserveConfig) : (binaryTable gas amm).toPolicy.faultProofOnly = true := rfl

end LegalKernel.Bridge
