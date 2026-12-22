-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.Identity
import LegalKernel.Authority.LocalPolicySemantics
import LegalKernel.Meta.Attributes

/-!
# Policy as data: `PolicyTable` (remediation plan PT.1)

Genesis Plan §8.2 makes the deployment's `AuthorityPolicy` an arbitrary
decidable predicate.  That is the right shape for the kernel and the
wrong shape for everything around it: a predicate cannot be hashed into
a genesis manifest, pinned as an L1 immutable, encoded for another
stack, or inspected for a property such as "nobody may mint a bridged
resource".  `PolicyTable` is the same authority expressed as data, and
`PolicyTable.toPolicy` turns it back into the `AuthorityPolicy` the
kernel consults.

**Shape.**  A table is a list of rows, one per restricted signer, and a
default rule for every signer without a row.  A rule is a list of
per-kind grants plus whether kinds with no grant are allowed.  A grant
for kind `k` (an `Action.tag`) may scope the resource, bind the
action's principal (the party whose balance it debits) to the signer,
limit its counterparty, and cap its amount per resource.  So the
default rule can carry a constraint that binds every signer, such as
the AMM's "a `reserveSwap` names its own signer as the user and the
canonical reserve as the counterparty".  The first row whose `signer`
matches decides, and within a rule the first grant for the kind;
`WellFormed` asks for distinct signers so the order never matters.

**Properties.**  Two predicates on tables are decidable by evaluation:

* `BridgeBackedPolicy bridged t`: no rule lets anyone sign an action
  that creates or destroys supply outside the bridge (`mint`, `burn`,
  `reward`, `distributeOthers`, `proportionalDilute`) on a bridged
  resource, so every unit of a bridged resource on L2 came in through
  the bridge and leaves only through it (plan CB.2).
  `bridgeBacked_forbids_unbacked_mover` is what it buys.
* `faultProofOnly`: a table that sets it refuses the two bulk actions
  the fault proof cannot adjudicate (`distributeOthers`,
  `proportionalDilute`; plan AD.5) for every signer, whatever its rules
  grant (`faultProofOnly_forbids_bulk`), and `toPolicy` carries the
  flag to `AuthorityPolicy.faultProofOnly`, which bridge-aware admission
  enforces on any policy composed from it.

The shipped hand-written policies are re-expressed as tables in
`Bridge/PolicyTables.lean`, which proves each table's `toPolicy` agrees
with the policy it replaces.  Non-TCB: a table can only narrow or
widen who may sign; it cannot bypass any law's precondition.
-/

namespace LegalKernel.Authority

/-! ## Action projections -/

/-- The resource an action names, for the kinds that name exactly one.
    Kinds with no resource, or more than one (the fee-split and budget
    kinds name a gas resource beside the deposited one), answer `none`,
    and a row's resource scope does not constrain them: scope those by
    `kinds`. -/
def Action.resource? : Action → Option ResourceId
  | .transfer r _ _ _          => some r
  | .mint r _ _                => some r
  | .burn r _ _                => some r
  | .freezeResource r          => some r
  | .reward r _ _              => some r
  | .distributeOthers r _ _    => some r
  | .proportionalDilute r _ _  => some r
  | .deposit r _ _ _           => some r
  | .withdraw r _ _ _          => some r
  | _                          => none

/-- The party the action acts for, for the kinds that have one: the
    party whose balance it debits (a `transfer`'s sender, a `burn`'s
    holder, a `withdraw`'s sender, a `reserveSwap`'s user) or whose key
    it replaces (a `replaceKey`'s actor).  A grant that binds the
    principal to the signer refuses a kind with none. -/
def Action.principal? : Action → Option ActorId
  | .transfer _ sender _ _          => some sender
  | .replaceKey actor _             => some actor
  | .burn _ holder _                => some holder
  | .withdraw _ sender _ _          => some sender
  | .reserveSwap _ _ user _ _ _     => some user
  | _                               => none

/-- The other party of a two-party kind: a `transfer`'s receiver and a
    `reserveSwap`'s reserve.  A grant that limits counterparties refuses
    a kind with none. -/
def Action.counterparty? : Action → Option ActorId
  | .transfer _ _ receiver _        => some receiver
  | .reserveSwap _ _ _ _ _ reserve  => some reserve
  | _                               => none

/-- The amount an action moves on its one resource (`Action.resource?`),
    for the kinds an amount cap applies to. -/
def Action.amount? : Action → Option Amount
  | .transfer _ _ _ amount          => some amount
  | .mint _ _ amount                => some amount
  | .burn _ _ amount                => some amount
  | .reward _ _ amount              => some amount
  | .withdraw _ _ amount _          => some amount
  | _                               => none

/-- The action kinds that move supply on their resource with no
    matching bridge flow (plan CB.1's unbacked supply movers): `mint`
    (1), `reward` (5), `distributeOthers` (6) and `proportionalDilute`
    (7) create it, and `burn` (2) destroys it.  A `deposit` (13) also
    credits supply, but against an L1 deposit, and a `withdraw` debits
    it against an L1 release, which is what "backed" means.  A burn on
    a bridged resource would leave escrow the L2 supply no longer
    claims, so `totalWithdrawn + TotalSupply = totalDeposited` fails as
    surely as after a mint. -/
def unbackedMoverTags : List Nat := [1, 2, 5, 6, 7]

/-- The two bulk kinds the fault proof cannot adjudicate, `distributeOthers`
    (6) and `proportionalDilute` (7): their write set grows with the
    state.  `FaultProof.faultProofAdjudicable_eq_true_iff_tag` ties this
    list to `FaultProof.FaultProofAdjudicable`. -/
def bulkTags : List Nat := [6, 7]

/-! ## Grants, rules, rows and tables -/

/-- What a rule allows for one action kind. -/
structure KindGrant where
  /-- The kind (`Action.tag`) granted. -/
  kind : Nat
  /-- The resources the kind may touch (`Action.resource?`); `none`
      places no limit, and a kind naming no single resource is not
      constrained by it. -/
  resources : Option (List ResourceId) := none
  /-- The action's principal (`Action.principal?`) must be the signer. -/
  selfBound : Bool := false
  /-- The allowed counterparties (`Action.counterparty?`); `none` places
      no limit. -/
  counterparties : Option (List ActorId) := none
  /-- A per-resource cap on the amount (`Action.amount?`); a resource
      with no entry is uncapped. -/
  amountCaps : List (ResourceId × Amount) := []
  deriving Repr

/-- What a signer may sign: grants per kind, and whether a kind with no
    grant is allowed. -/
structure PolicyRule where
  /-- One grant per allowed (and constrained) kind. -/
  grants : List KindGrant
  /-- Whether a kind with no grant is allowed. -/
  otherKinds : Bool
  deriving Repr

/-- The rule that allows everything. -/
def PolicyRule.allowAll : PolicyRule := { grants := [], otherKinds := true }

/-- The rule that allows nothing. -/
def PolicyRule.deny : PolicyRule := { grants := [], otherKinds := false }

/-- One restricted signer. -/
structure PolicyRow where
  /-- The signer this row restricts. -/
  signer : ActorId
  /-- What the signer may sign. -/
  rule : PolicyRule
  deriving Repr

/-- A deployment's authority as data. -/
structure PolicyTable where
  /-- One row per restricted signer. -/
  rows : List PolicyRow
  /-- The rule for every signer without a row. -/
  default : PolicyRule
  /-- Whether the deployment settles every step by the one-step fault
      proof, and so admits no bulk action (plan AD.5;
      `faultProofOnly_forbids_bulk`). -/
  faultProofOnly : Bool := false
  deriving Repr

/-- Whether `g` allows `signer` to sign `act` (whose kind is `g.kind`).
    Every check is a `Bool`, so decisions evaluate by `decide`. -/
def KindGrant.allows (g : KindGrant) (signer : ActorId) (act : Action) : Bool :=
  (match g.resources, act.resource? with
   | some rs, some r => rs.contains r
   | _, _ => true) &&
  (!g.selfBound ||
    (match act.principal? with
     | some p => p == signer
     | none => false)) &&
  (match g.counterparties, act.counterparty? with
   | some cs, some c => cs.contains c
   | some _, none => false
   | none, _ => true) &&
  (match act.resource?, act.amount? with
   | some r, some a =>
     (match g.amountCaps.lookup r with
      | some cap => decide (a ≤ cap)
      | none => true)
   | _, _ => true)

/-- The grant a rule holds for a kind: the first one naming it. -/
def PolicyRule.grantFor (rule : PolicyRule) (kind : Nat) : Option KindGrant :=
  rule.grants.find? (fun g => g.kind == kind)

/-- Whether `rule` lets `signer` sign `act`. -/
def PolicyRule.allows (rule : PolicyRule) (signer : ActorId) (act : Action) : Bool :=
  match rule.grantFor act.tag with
  | some g => g.allows signer act
  | none => rule.otherKinds

/-- The rule that decides for `signer`: its row's, else the default. -/
def PolicyTable.ruleFor (t : PolicyTable) (signer : ActorId) : PolicyRule :=
  match t.rows.find? (fun row => row.signer == signer) with
  | some row => row.rule
  | none => t.default

/-- Every rule in the table: the default and each row's. -/
def PolicyTable.rules (t : PolicyTable) : List PolicyRule :=
  t.default :: t.rows.map PolicyRow.rule

/-- Whether the table's kind-level setting admits `act`: a
    fault-proof-only table refuses the bulk kinds for every signer. -/
def PolicyTable.kindAdmitted (t : PolicyTable) (act : Action) : Bool :=
  !(t.faultProofOnly && bulkTags.contains act.tag)

/-- The table's decision. -/
def PolicyTable.permits (t : PolicyTable) (signer : ActorId) (act : Action) : Bool :=
  t.kindAdmitted act && (t.ruleFor signer).allows signer act

/-- The table as the kernel's `AuthorityPolicy`, carrying the
    `faultProofOnly` setting to the admission gate. -/
def PolicyTable.toPolicy (t : PolicyTable) : AuthorityPolicy where
  authorized := fun a act => t.permits a act = true
  decAuth    := fun _ _ => inferInstance
  faultProofOnly := t.faultProofOnly

/-- `toPolicy` keeps the table's fault-proof-only setting. -/
@[simp, api] theorem PolicyTable.toPolicy_faultProofOnly (t : PolicyTable) :
    t.toPolicy.faultProofOnly = t.faultProofOnly := rfl

/-- Without the fault-proof-only setting, the table decides by its rules
    alone. -/
@[simp, api] theorem PolicyTable.permits_of_not_faultProofOnly (t : PolicyTable)
    (h : t.faultProofOnly = false) (signer : ActorId) (act : Action) :
    t.permits signer act = (t.ruleFor signer).allows signer act := by
  simp [PolicyTable.permits, PolicyTable.kindAdmitted, h]

/-- A permitted action passes the kind-level setting and the deciding
    rule. -/
@[api] theorem PolicyTable.permits_eq_true_iff (t : PolicyTable) (signer : ActorId)
    (act : Action) :
    t.permits signer act = true ↔
      t.kindAdmitted act = true ∧ (t.ruleFor signer).allows signer act = true := by
  simp [PolicyTable.permits]

/-- A table whose rows name distinct signers, so no row shadows another. -/
def PolicyTable.WellFormed (t : PolicyTable) : Prop :=
  (t.rows.map PolicyRow.signer).Nodup

instance (t : PolicyTable) : Decidable t.WellFormed := by
  unfold PolicyTable.WellFormed; infer_instance

/-- `toPolicy` authorises exactly what `permits` returns `true` for. -/
@[api] theorem PolicyTable.toPolicy_authorized_iff (t : PolicyTable) (a : ActorId)
    (act : Action) : t.toPolicy.authorized a act ↔ t.permits a act = true :=
  Iff.rfl

/-- The deciding rule is one of the table's rules. -/
theorem PolicyTable.ruleFor_mem (t : PolicyTable) (a : ActorId) : t.ruleFor a ∈ t.rules := by
  unfold PolicyTable.ruleFor PolicyTable.rules
  cases hfind : t.rows.find? (fun row => row.signer == a) with
  | none => exact List.mem_cons_self
  | some row =>
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hfind))

/-- A signer with no row gets the default rule. -/
@[api] theorem PolicyTable.permits_of_no_row (t : PolicyTable) (a : ActorId) (act : Action)
    (h : ∀ row ∈ t.rows, row.signer ≠ a) :
    t.permits a act = (t.kindAdmitted act && t.default.allows a act) := by
  unfold PolicyTable.permits PolicyTable.ruleFor
  rw [List.find?_eq_none.mpr]
  intro row hrow
  simpa using h row hrow

/-- A rule allows an action only through a grant for its kind, or
    through `otherKinds` when it holds none. -/
theorem PolicyRule.allows_cases (rule : PolicyRule) (a : ActorId) (act : Action)
    (h : rule.allows a act = true) :
    (∃ g, rule.grantFor act.tag = some g ∧ g.allows a act = true) ∨
      (rule.grantFor act.tag = none ∧ rule.otherKinds = true) := by
  unfold PolicyRule.allows at h
  cases hg : rule.grantFor act.tag with
  | none => rw [hg] at h; exact Or.inr ⟨rfl, h⟩
  | some g => rw [hg] at h; exact Or.inl ⟨g, rfl, h⟩

/-! ## Refusing the unbacked supply movers -/

/-- A grant that refuses kind `k` on every resource: its scope is empty. -/
def refuseKindGrant (k : Nat) : KindGrant := { kind := k, resources := some [] }

/-- `rule` with every unbacked supply mover refused.  The refusals come
    first, so they decide those kinds, and ascend by kind ahead of any
    grant for a later kind. -/
def PolicyRule.refuseUnbacked (rule : PolicyRule) : PolicyRule :=
  { rule with grants := unbackedMoverTags.map refuseKindGrant ++ rule.grants }

/-- A refusing rule allows exactly what the rule allows, minus the
    unbacked supply movers.  Strategy: by action; every unbacked mover
    names a resource, which the empty scope refuses, and every other
    kind skips the refusals. -/
@[api] theorem PolicyRule.refuseUnbacked_allows (rule : PolicyRule) (a : ActorId) (act : Action) :
    rule.refuseUnbacked.allows a act =
      (!(unbackedMoverTags.contains act.tag) && rule.allows a act) := by
  cases act <;>
    simp [PolicyRule.allows, PolicyRule.grantFor, PolicyRule.refuseUnbacked, unbackedMoverTags,
      refuseKindGrant, KindGrant.allows, Action.tag, Action.resource?]

/-! ## `BridgeBackedPolicy` -/

/-- Whether `rule` keeps every unbacked supply mover off the bridged
    resources: such a kind needs a grant scoped to an explicit resource
    list naming no bridged resource, or, with no grant, `otherKinds`
    off. -/
def PolicyRule.bridgeBacked (bridged : List ResourceId) (rule : PolicyRule) : Bool :=
  unbackedMoverTags.all fun k =>
    match rule.grantFor k with
    | some g =>
      (match g.resources with
       | some rs => bridged.all fun r => !rs.contains r
       | none => false)
    | none => !rule.otherKinds

/-- **No unbacked supply mover on a bridged resource** (plan CB.2):
    every rule of the table, the default included, is bridge-backed. -/
def BridgeBackedPolicy (bridged : List ResourceId) (t : PolicyTable) : Prop :=
  t.rules.all (PolicyRule.bridgeBacked bridged) = true

instance (bridged : List ResourceId) (t : PolicyTable) :
    Decidable (BridgeBackedPolicy bridged t) := by
  unfold BridgeBackedPolicy; infer_instance

/-- **A bridge-backed table authorises no unbacked supply mover on a
    bridged resource.**  Strategy: the deciding rule is bridge-backed.  If it
    holds a grant for the action's (unbacked-mover) kind, the grant's
    scope is explicit and excludes every bridged resource, and the
    action's own resource is bridged, so the scope check fails; if it
    holds none, `otherKinds` is off. -/
@[api] theorem bridgeBacked_forbids_unbacked_mover (bridged : List ResourceId)
    (t : PolicyTable) (hb : BridgeBackedPolicy bridged t) (a : ActorId) (act : Action)
    (r : ResourceId) (hr : r ∈ bridged) (hres : act.resource? = some r)
    (htag : act.tag ∈ unbackedMoverTags) : ¬ t.toPolicy.authorized a act := by
  intro hauth
  have hrule : (t.ruleFor a).bridgeBacked bridged = true :=
    List.all_eq_true.mp hb _ (t.ruleFor_mem a)
  have hk := List.all_eq_true.mp hrule act.tag htag
  have hallow' := ((t.permits_eq_true_iff a act).mp hauth).2
  rcases PolicyRule.allows_cases _ a act hallow' with ⟨g, hg, hallow⟩ | ⟨hg, hother⟩
  · rw [hg] at hk
    dsimp only at hk
    unfold KindGrant.allows at hallow
    rw [hres] at hallow
    cases hscope : g.resources with
    | none => rw [hscope] at hk; simp at hk
    | some rs =>
      rw [hscope] at hk hallow
      have hnot : r ∉ rs := by simp at hk; exact hk r hr
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hallow
      exact hnot hallow.1.1.1
  · rw [hg, hother] at hk
    exact Bool.false_ne_true hk

/-! ## Fault-proof-only tables -/

/-- **A fault-proof-only table authorises no bulk action** (plan AD.5),
    whatever its rules grant.  Strategy: `permits` opens with the
    fault-proof-only refusal, which a bulk tag trips. -/
@[api] theorem faultProofOnly_forbids_bulk (t : PolicyTable)
    (hfp : t.faultProofOnly = true) (a : ActorId) (act : Action)
    (htag : act.tag ∈ bulkTags) : ¬ t.toPolicy.authorized a act := by
  show ¬ t.permits a act = true
  rw [t.permits_eq_true_iff]
  rintro ⟨hk, _⟩
  simp [PolicyTable.kindAdmitted, hfp] at hk
  exact hk htag

end LegalKernel.Authority
