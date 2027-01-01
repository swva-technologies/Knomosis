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
stack.  `PolicyTable` is the same authority expressed as data, and
`PolicyTable.toPolicy` turns it back into the `AuthorityPolicy` the
kernel consults.

**Shape.**  A table is a list of rows, one per restricted signer, and a
default rule for every signer without a row.  A rule is a list of
per-kind grants plus whether kinds with no grant are allowed.  A grant
for kind `k` (an `Action.tag`) may scope the resource, bind the
action's principal (the party whose balance it debits) to the signer,
limit its counterparty, and cap its amount per resource.  So the
default rule can carry a constraint that binds every signer, such as
"a `transfer` names its own signer as the sender".  The first row whose `signer`
matches decides, and within a rule the first grant for the kind;
`WellFormed` asks for distinct signers so the order never matters.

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
  | .deposit r _ _ _           => some r
  | .withdraw r _ _ _ _          => some r
  | _                          => none

/-- The party the action acts for, for the kinds that have one: the
    party whose balance it debits (a `transfer`'s or a `withdraw`'s sender) or whose key
    it replaces (a `replaceKey`'s actor).  A grant that binds the
    principal to the signer refuses a kind with none. -/
def Action.principal? : Action → Option ActorId
  | .transfer _ sender _ _          => some sender
  | .replaceKey actor _             => some actor
  | .withdraw _ sender _ _ _          => some sender
  | _                               => none

/-- The other party of a two-party kind: a `transfer`'s receiver.  A grant that limits counterparties refuses
    a kind with none. -/
def Action.counterparty? : Action → Option ActorId
  | .transfer _ _ receiver _        => some receiver
  | _                               => none

/-- The amount an action moves on its one resource (`Action.resource?`),
    for the kinds an amount cap applies to. -/
def Action.amount? : Action → Option Amount
  | .transfer _ _ _ amount          => some amount
  | .withdraw _ _ amount _ _          => some amount
  | _                               => none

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

/-- The table's decision. -/
def PolicyTable.permits (t : PolicyTable) (signer : ActorId) (act : Action) : Bool :=
  (t.ruleFor signer).allows signer act

/-- The table as the kernel's `AuthorityPolicy`. -/
def PolicyTable.toPolicy (t : PolicyTable) : AuthorityPolicy where
  authorized := fun a act => t.permits a act = true
  decAuth    := fun _ _ => inferInstance

/-- A table whose rows name distinct signers, so no row shadows another. -/
def PolicyTable.WellFormed (t : PolicyTable) : Prop :=
  (t.rows.map PolicyRow.signer).Nodup

instance (t : PolicyTable) : Decidable t.WellFormed := by
  unfold PolicyTable.WellFormed; infer_instance

/-- `toPolicy` authorises exactly what `permits` returns `true` for. -/
@[api] theorem PolicyTable.toPolicy_authorized_iff (t : PolicyTable) (a : ActorId)
    (act : Action) : t.toPolicy.authorized a act ↔ t.permits a act = true :=
  Iff.rfl

/-- A signer with no row gets the default rule. -/
@[api] theorem PolicyTable.permits_of_no_row (t : PolicyTable) (a : ActorId) (act : Action)
    (h : ∀ row ∈ t.rows, row.signer ≠ a) :
    t.permits a act = t.default.allows a act := by
  unfold PolicyTable.permits PolicyTable.ruleFor
  rw [List.find?_eq_none.mpr]
  intro row hrow
  simpa using h row hrow

end LegalKernel.Authority
