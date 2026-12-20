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
default for every signer without a row.  A row lists the action kinds
(`Action.tag`) its signer may sign and, optionally, the resources they
may touch; for a `transfer` it can also bind the sender to the signer,
limit the receivers, and cap the amount per resource.  The first row
whose `signer` matches decides; `WellFormed` asks for distinct signers
so the order never matters.

**Properties.**  Two predicates on tables are decidable by evaluation:

* `BridgeBackedPolicy bridged t`: nobody may sign an action that creates
  supply (`mint`, `reward`, `distributeOthers`, `proportionalDilute`)
  on a bridged resource, so every unit of a bridged resource on L2 came
  in through the bridge (plan CB.2).
  `bridgeBacked_forbids_supply_creation` is what it buys.
* `AdjudicableOnly t`: when the table sets `faultProofOnly`, nobody may
  sign one of the two bulk actions the fault proof cannot adjudicate
  (`distributeOthers`, `proportionalDilute`; plan AD.5).
  `adjudicableOnly_forbids_bulk` is what it buys.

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

/-- The action kinds that create supply on their resource with no
    matching inflow: `mint` (1), `reward` (5), `distributeOthers` (6)
    and `proportionalDilute` (7).  A `deposit` (13) also credits supply,
    but against an L1 deposit, which is what "backed" means. -/
def supplyCreatingTags : List Nat := [1, 5, 6, 7]

/-- The two bulk kinds the fault proof cannot adjudicate, `distributeOthers`
    (6) and `proportionalDilute` (7): their write set grows with the
    state.  `FaultProof.faultProofAdjudicable_eq_true_iff_tag` ties this
    list to `FaultProof.FaultProofAdjudicable`. -/
def bulkTags : List Nat := [6, 7]

/-! ## Rows and tables -/

/-- What one signer may sign. -/
structure PolicyRow where
  /-- The signer this row restricts. -/
  signer : ActorId
  /-- The action kinds (`Action.tag`) the signer may sign. -/
  kinds : List Nat
  /-- The resources the signer may touch, for kinds that name one
      (`Action.resource?`); `none` places no limit. -/
  resources : Option (List ResourceId) := none
  /-- For a `transfer`: the sender must be the signer itself. -/
  senderIsSigner : Bool := false
  /-- For a `transfer`: the allowed receivers; `none` places no limit. -/
  receivers : Option (List ActorId) := none
  /-- For a `transfer`: a per-resource cap on the amount; a resource
      with no entry is uncapped. -/
  amountCaps : List (ResourceId × Amount) := []
  deriving Repr

/-- A deployment's authority as data. -/
structure PolicyTable where
  /-- One row per restricted signer. -/
  rows : List PolicyRow
  /-- Whether a signer with no row may sign anything. -/
  defaultAllow : Bool
  /-- Whether the deployment admits only fault-proof-adjudicable actions
      (plan AD.5; `AdjudicableOnly`). -/
  faultProofOnly : Bool := false
  deriving Repr

/-- Whether `row` lets `signer` sign `act`.  Every check is a `Bool`, so
    the table's decisions evaluate by `decide`. -/
def PolicyRow.allows (row : PolicyRow) (signer : ActorId) (act : Action) : Bool :=
  row.kinds.contains act.tag &&
  (match row.resources, act.resource? with
   | some rs, some r => rs.contains r
   | _, _ => true) &&
  (match act with
   | .transfer r sender receiver amount =>
       (!row.senderIsSigner || sender == signer) &&
       (match row.receivers with
        | some rs => rs.contains receiver
        | none => true) &&
       (match row.amountCaps.lookup r with
        | some cap => decide (amount ≤ cap)
        | none => true)
   | _ => true)

/-- The table's decision: the first row for `signer` decides, else the
    default. -/
def PolicyTable.permits (t : PolicyTable) (signer : ActorId) (act : Action) : Bool :=
  match t.rows.find? (fun row => row.signer == signer) with
  | some row => row.allows signer act
  | none => t.defaultAllow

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

/-- A signer with no row gets the default. -/
@[api] theorem PolicyTable.permits_of_no_row (t : PolicyTable) (a : ActorId) (act : Action)
    (h : ∀ row ∈ t.rows, row.signer ≠ a) : t.permits a act = t.defaultAllow := by
  unfold PolicyTable.permits
  rw [List.find?_eq_none.mpr]
  intro row hrow
  simpa using h row hrow

/-- Whatever a table permits, some row (or the default) permits it, and a
    row permits only its listed kinds. -/
theorem PolicyTable.permits_kind (t : PolicyTable) (a : ActorId) (act : Action)
    (h : t.permits a act = true) :
    (∃ row ∈ t.rows, act.tag ∈ row.kinds ∧ row.allows a act = true) ∨
      t.defaultAllow = true := by
  unfold PolicyTable.permits at h
  cases hfind : t.rows.find? (fun row => row.signer == a) with
  | none => rw [hfind] at h; exact Or.inr h
  | some row =>
    rw [hfind] at h
    refine Or.inl ⟨row, List.mem_of_find?_eq_some hfind, ?_, h⟩
    unfold PolicyRow.allows at h
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact h.1.1

/-! ## `BridgeBackedPolicy` -/

/-- Whether `row` keeps every supply-creating kind it allows off the
    bridged resources: it must scope such a kind to an explicit resource
    list that names no bridged resource. -/
def PolicyRow.bridgeBacked (bridged : List ResourceId) (row : PolicyRow) : Bool :=
  supplyCreatingTags.all fun k =>
    !row.kinds.contains k ||
    (match row.resources with
     | some rs => bridged.all fun r => !rs.contains r
     | none => false)

/-- **No unbacked supply creation on a bridged resource** (plan CB.2):
    the default denies, and every row keeps the supply-creating kinds off
    the bridged resources. -/
def BridgeBackedPolicy (bridged : List ResourceId) (t : PolicyTable) : Prop :=
  t.defaultAllow = false ∧ t.rows.all (PolicyRow.bridgeBacked bridged) = true

instance (bridged : List ResourceId) (t : PolicyTable) :
    Decidable (BridgeBackedPolicy bridged t) := by
  unfold BridgeBackedPolicy; infer_instance

/-- **A bridge-backed table authorises no supply creation on a bridged
    resource.**  Strategy: the permitting row lists the action's kind,
    which is supply-creating, so the row's resource scope is explicit and
    excludes every bridged resource; the action's own resource is bridged
    and named by `Action.resource?`, so the scope check fails. -/
@[api] theorem bridgeBacked_forbids_supply_creation (bridged : List ResourceId)
    (t : PolicyTable) (hb : BridgeBackedPolicy bridged t) (a : ActorId) (act : Action)
    (r : ResourceId) (hr : r ∈ bridged) (hres : act.resource? = some r)
    (htag : act.tag ∈ supplyCreatingTags) : ¬ t.toPolicy.authorized a act := by
  intro hauth
  rcases PolicyTable.permits_kind t a act hauth with ⟨row, hrow, hkind, hallow⟩ | hdef
  · have hrowb : row.bridgeBacked bridged = true := List.all_eq_true.mp hb.2 row hrow
    have hk := List.all_eq_true.mp hrowb act.tag htag
    have hkc : row.kinds.contains act.tag = true := List.contains_iff_mem.mpr hkind
    rw [hkc] at hk
    unfold PolicyRow.allows at hallow
    rw [hres] at hallow
    cases hscope : row.resources with
    | none => rw [hscope] at hk; simp at hk
    | some rs =>
      rw [hscope] at hk hallow
      have hnot : r ∉ rs := by simp at hk; exact hk r hr
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hallow
      exact hnot hallow.1.2
  · rw [hb.1] at hdef; exact Bool.false_ne_true hdef

/-! ## `AdjudicableOnly` -/

/-- **Only adjudicable actions** (plan AD.5): a table that sets
    `faultProofOnly` denies by default and lists no bulk kind in any row. -/
def AdjudicableOnly (t : PolicyTable) : Prop :=
  t.faultProofOnly = true →
    t.defaultAllow = false ∧ t.rows.all (fun row => bulkTags.all fun k => !row.kinds.contains k) = true

instance (t : PolicyTable) : Decidable (AdjudicableOnly t) := by
  unfold AdjudicableOnly; infer_instance

/-- **An adjudicable-only table authorises no bulk action.**  Strategy:
    the permitting row lists the action's kind, and no row lists a bulk
    kind. -/
@[api] theorem adjudicableOnly_forbids_bulk (t : PolicyTable) (ht : AdjudicableOnly t)
    (hfp : t.faultProofOnly = true) (a : ActorId) (act : Action)
    (htag : act.tag ∈ bulkTags) : ¬ t.toPolicy.authorized a act := by
  intro hauth
  obtain ⟨hdefault, hrows⟩ := ht hfp
  rcases PolicyTable.permits_kind t a act hauth with ⟨row, hrow, hkind, _⟩ | hdef
  · have hk := List.all_eq_true.mp (List.all_eq_true.mp hrows row hrow) act.tag htag
    rw [List.contains_iff_mem.mpr hkind] at hk
    simp at hk
  · rw [hdefault] at hdef; exact Bool.false_ne_true hdef

end LegalKernel.Authority
