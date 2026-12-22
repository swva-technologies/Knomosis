-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.Terminate — the OPENINGS-ONLY verifier: the
Lean mirror of `KnomosisStepVMRoot.executeStepToRootMulti`.

`stepMultiBundle` below is the SEQUENCER's computation.
It takes the pre-state and reads its `newValue` column off
`productionApplyBudget`, so its guarantee — the fold lands on the root
the sequencer published — says nothing about a bundle an arbitrary
party supplies.  A verifier holds a pre-root and a bundle and nothing
else, so it has to derive both halves itself:

  * the cell LIST, from `(action, signer)` plus the proven
    `.bridgeNextWdId` — `verifierWriteCells`, whose FRONTIER is checked
    against the submitted one as a set, which is what stops a responder
    omitting a write and folding to a root where that cell never moved;
  * each cell's VALUE, from the proven pre-values —
    `VerifierWrites`, which is `productionApplyBudget` re-expressed
    cell-locally with a `*_correct` theorem per cell kind.

This module assembles those into one function, so the Lean model of
`terminateOnSingleStep` computes what the contract computes rather
than what the sequencer does.

The bundle is a DEDUPLICATING PRE-ROOT MULTIPROOF: every cell opened
once against the pre-root, sharing one sibling list, with the aggregate
compared to the pre-root once.

Two properties run through it, both inherited from `VerifierWrites`:

  * **the precondition is EVALUATED, not asserted** — `step_impl` is
    `if pre then apply_impl else id`, so an action whose precondition
    fails advances nothing but the nonce and the budget, and the fold
    still has to land on that root.  Refusing instead would not be a
    verdict: the terminal step is callable only by whoever's turn it
    is, so any refusing input costs the responsible party the game by
    timeout;
  * **the reader is PARTIAL** — an omitted opening derives `none`
    rather than a value of the responder's choosing.

`docs/dev_history/state_root_merkleisation_plan.md` §4 step 3.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.FaultProof.Frontier
import LegalKernel.FaultProof.MultiProof
import LegalKernel.FaultProof.StepWriteSets
import LegalKernel.FaultProof.VerifierWrites
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Runtime

/-! ## The cell list

The verifier's counterpart to `Action.writeCellsAt`, which it cannot
call: that takes the state, and the only state-keyed cell an
adjudicable action writes is `withdraw`'s pending entry, keyed by the
PRE-state's counter — which is itself a proven cell. -/

/-- The cells an action writes, as a function of the action, the signer
    and the proven `.bridgeNextWdId` pre-value. -/
def verifierWriteCells (a : Action) (signer : ActorId) (nextWdIdPre : Nat) :
    List CellTag :=
  a.writeCells signer ++
    (match a with
     | .withdraw _ _ _ _ => [.bridgePending nextWdIdPre]
     | _                 => [])

/-- **The verifier's cell list is the complete one.**  For every
    adjudicable action, the budget policy and the cells derived from
    the proven counter are exactly `Action.writeCellsAt` — so the check against the submitted
    bundle is a check against completeness, not against a weaker
    static declaration.

    False for the two bulk variants, whose set is the actor set at a
    resource; that is what `FaultProofAdjudicable` excludes. -/
theorem verifierWriteCells_eq_writeCellsAt
    (es : ExtendedState) (a : Action) (signer : ActorId)
    (h : FaultProofAdjudicable a = true) :
    .budgetPolicy :: verifierWriteCells a signer es.bridge.nextWdId = a.writeCellsAt es signer := by
  unfold verifierWriteCells Action.writeCellsAt Action.stateWriteCells
  cases a with
  | withdraw r sender amount rcp => rfl
  | distributeOthers r e amt => exact absurd h (by simp [FaultProofAdjudicable])
  | proportionalDilute r e amt => exact absurd h (by simp [FaultProofAdjudicable])
  | _ => rfl

/-! ## The per-variant balance plan

The balance cells cannot be derived one at a time.  Five variants
write two that are CHAINED — the second read sees the first write —
and the coinciding case is reachable in every one of them, cheaply, by
anyone.  So the pair is planned once from BOTH pre-values, which is
what `VerifierWrites`' `derive*Balances` family already does: each
returns the per-cell post-values as an association list. -/

/-- The balance cells' post-values, as `((resource, actor), value)`
    pairs.  `none` when the bundle does not open a cell the variant
    needs. -/
def plannedBalances (read : BalanceReader)
    (a : Action) (signer : ActorId) :
    Option (List ((ResourceId × ActorId) × Nat)) :=
  match a with
  | .transfer r sender receiver amount =>
      deriveTransferBalances read r sender receiver amount
  | .mint r to amount   => deriveCreditBalance read r to amount
  | .reward r to amount => deriveCreditBalance read r to amount
  | .burn r from_ amount => deriveBurnBalance read r from_ amount
  | .deposit r recipient amount _ =>
      deriveDepositBalance read r recipient amount
  | .withdraw r sender amount _ =>
      deriveWithdrawBalance read r sender amount
  | .depositWithFee r recipient poolActor userAmount poolAmount _ _ seedAmount =>
      deriveDepositWithFeeBalances read r recipient poolActor
        userAmount poolAmount seedAmount Bridge.ammReserveActor
  | .topUpActionBudget gr gasAmount _ pa =>
      deriveTopUpBalances read gr signer pa gasAmount
  | .topUpActionBudgetFor recipient gr gasAmount _ pa =>
      deriveDelegatedTopUpBalances read gr signer pa recipient gasAmount
  | .claimBudgetRefund gr budgetUnits weiPerBudgetUnit pa =>
      deriveRefundBalances read gr pa signer
        (budgetUnits * weiPerBudgetUnit)
  | .reclaimAmmReserves r amount reserveActor poolActor =>
      deriveReclaimBalances read r reserveActor poolActor amount
  | .reserveSwap fromResource toResource user amountIn minAmountOut reserveActor =>
      deriveReserveSwapBalances read fromResource toResource user amountIn
        minAmountOut reserveActor
  -- The thirteen variants that write no balance cell at all.
  | _ => some []

/-- Look one balance cell up in the plan, refusing a disagreeing
    duplicate rather than resolving one.

    Routes through `plannedBalanceAt?` rather than taking the first
    match.  `plannedBalances_alias_consistent` proves the refusal
    unreachable from any action, so this changes no behaviour any step
    can reach; what it buys is that a derivation bug not yet written
    fails closed instead of silently picking whichever entry the search
    finds first.  Under the chained fold that could not matter — a cell
    was read per OCCURRENCE, against the running state — and under a
    multiproof it is read per CELL, which is what makes the question
    real. -/
def plannedBalanceAt (plan : List ((ResourceId × ActorId) × Nat))
    (r : ResourceId) (a : ActorId) : Option Nat :=
  plannedBalanceAt? plan r a

/-! ## The per-cell value -/

/-- A partial reader of a bundle's proven pre-values, keyed by cell.

    PARTIAL is the load-bearing half: a derivation reading a cell the
    bundle does not open must produce nothing rather than a default, so
    an omitted opening cannot be passed off as a zero. -/
abbrev CellValueReader := CellTag → Option ByteArray

/-- Cell `t`'s post-value, derived from the bundle's proven
    pre-values and the action's own fields.  `none` when a needed
    opening is missing or malformed.

    Parameterised by the READER rather than by a bundle: all the
    derivation wants is a proven pre-value for a cell. -/
def derivedCellValue (read : CellValueReader) (policyValue : ByteArray)
    (a : Action) (signer : ActorId) (l2LogIndex : Nat)
    (plan : List ((ResourceId × ActorId) × Nat)) (t : CellTag) :
    Option ByteArray :=
  match t with
  | .balance r actor =>
    (plannedBalanceAt plan r actor).map
      (fun v => ByteArray.mk (Encoding.encodeAmount v).toArray)
  | .nonce _ =>
    match read t with
    | none   => none
    | some v => deriveNonceCellValue v
  | .epochBudget target =>
    match read (.epochBudget signer), read t with
    | some signerValue, some targetValue =>
      deriveEpochBudgetCellValue policyValue signerValue targetValue a signer l2LogIndex target
    | _, _ => none
  | .registry _ =>
    match a with
    | .replaceKey _ key       => some (deriveRegistryCellValue key)
    | .registerIdentity _ pk  => some (deriveRegistryCellValue pk)
    | _                       => none
  | .localPolicy _ =>
    match a with
    | .declareLocalPolicy p => some (deriveDeclaredPolicyCellValue p)
    | .revokeLocalPolicy    => some deriveRevokedPolicyCellValue
    | _                     => none
  | .bridgeConsumed _ =>
    match a with
    | .deposit r _ amount _ =>
      some (deriveConsumedCellValue
        { resource := r, userAmount := amount
        , poolAmount := 0, budgetGrant := 0 })
    | .depositWithFee r _ _ userAmount poolAmount bg _ _ =>
      some (deriveConsumedCellValue
        { resource := r, userAmount := userAmount
        , poolAmount := poolAmount, budgetGrant := bg })
    | _ => none
  | .bridgePending wid =>
    match a with
    | .withdraw r _ amount rcp =>
      -- `wid` is the verifier's OWN cell key, re-derived from the
      -- proven `.bridgeNextWdId` cell by `Action.writeCellsAt` — not
      -- something the responder supplies — so taking the leaf's
      -- claimed id from it makes "the leaf sits where it says it
      -- does" true by construction on this side too.
      some (derivePendingCellValue
        { resource := r, recipient := rcp, amount := amount
        , l2LogIndex := l2LogIndex, wdId := wid })
    | _ => none
  | .bridgeNextWdId =>
    match read t with
    | none   => none
    | some v => deriveNextWdIdCellValue v
  | .budgetPolicy => deriveBudgetPolicyCellValue policyValue l2LogIndex
  -- No adjudicable action writes any other cell kind; a bundle
  -- naming one fails the shape check before reaching here.
  | _ => none

/-! ## Alias consistency

The multiproof reads a balance BY CELL, so a plan naming one cell twice
with different values would be a fork in the derivation.  `plannedBalanceAt?`
refuses that rather than resolving it, and this theorem says the refusal
is unreachable from any action. -/

@[headline "M" "An alias cannot fork the plan"]
theorem plannedBalances_alias_consistent (read : BalanceReader) (a : Action)
    (signer : ActorId) (plan : List ((ResourceId × ActorId) × Nat))
    (h : plannedBalances read a signer = some plan) :
    aliasConsistent plan = true := by
  unfold plannedBalances at h
  cases a with
  | transfer r sender receiver amount =>
      exact deriveTransferBalances_alias_consistent read r sender receiver amount plan h
  | mint r to amount => exact deriveCreditBalance_alias_consistent read r to amount plan h
  | reward r to amount => exact deriveCreditBalance_alias_consistent read r to amount plan h
  | burn r from_ amount =>
      exact deriveBurnBalance_alias_consistent read r from_ amount plan h
  | deposit r recipient amount _ =>
      exact deriveDepositBalance_alias_consistent read r recipient amount plan h
  | withdraw r sender amount _ =>
      exact deriveWithdrawBalance_alias_consistent read r sender amount plan h
  | depositWithFee r recipient poolActor userAmount poolAmount _ _ seedAmount =>
      exact deriveDepositWithFeeBalances_alias_consistent read r recipient poolActor
        userAmount poolAmount seedAmount Bridge.ammReserveActor plan h
  | topUpActionBudget gr gasAmount _ pa =>
      exact deriveTopUpBalances_alias_consistent read gr signer pa gasAmount plan h
  | topUpActionBudgetFor recipient gr gasAmount _ pa =>
      exact deriveDelegatedTopUpBalances_alias_consistent read gr signer pa recipient
        gasAmount plan h
  | claimBudgetRefund gr budgetUnits weiPerBudgetUnit pa =>
      exact deriveRefundBalances_alias_consistent read gr pa signer
        (budgetUnits * weiPerBudgetUnit) plan h
  | reclaimAmmReserves r amount reserveActor poolActor =>
      exact deriveReclaimBalances_alias_consistent read r reserveActor poolActor
        amount plan h
  | reserveSwap fromResource toResource user amountIn minAmountOut reserveActor =>
      exact deriveReserveSwapBalances_alias_consistent read fromResource toResource
        user amountIn minAmountOut reserveActor plan h
  -- The thirteen variants that write no balance cell at all.
  | _ => simp only [Option.some.injEq] at h; subst h; exact aliasConsistent_nil

/-! ## The multiproof verifier

The bundle is a SET of cells, so the shape check normalises its order
and refuses a duplicate, and a cell's pre-value is read by cell.  The
budget-policy cell is one more written cell: every step may advance its
epoch, so it joins the frontier with a derived value like the rest.
-/

/-- A multiproof bundle: the cells it opens with their PRE-state
    values, in any order, and the single sibling list serving both
    roots.

    One sibling list rather than one per opening is the whole
    difference on the wire, and `multiSiblings_congr` is why it is
    sound: every sibling is the root of a sub-tree holding no opened
    cell, so the writes cannot move it. -/
structure MultiBundle where
  /-- The opened cells with their pre-state values, in any order. -/
  cells : List (CellTag × ByteArray)
  /-- The shared proof: a gap mask, the siblings it marks, and a
      witness leaf for each opened cell that is absent from a non-empty
      sub-tree.  A gap whose sibling is empty costs a cleared bit. -/
  proof : SmtMultiProof
  deriving Repr

/-- A cell's proven pre-value, looked up by tag, which is what
    `KnomosisStepVMRoot._findOpened` does.  The shape check refuses a
    duplicate, so the first entry naming a cell is the only one. -/
def bundleValueAt (b : MultiBundle) (t : CellTag) : Option ByteArray :=
  (b.cells.find? (fun c => c.1 == t)).map Prod.snd

/-- The balance reader a multiproof bundle induces.  PARTIAL: a
    derivation reading a cell the bundle does
    not open produces nothing rather than a default, so an omitted
    opening cannot be passed off as a zero balance. -/
def bundleBalanceReader (b : MultiBundle) : BalanceReader :=
  fun r a =>
    match bundleValueAt b (.balance r a) with
    | none   => none
    | some v =>
      match Encoding.decodeAmount v.data.toList with
      | .ok (n, []) => some n
      | _           => none

/-- The proven `.bridgeNextWdId` pre-value, or `0` when unopened. -/
def bundleNextWdId (b : MultiBundle) : Nat :=
  match bundleValueAt b .bridgeNextWdId with
  | none   => 0
  | some v =>
    match Encodable.decode (T := Nat) v.data.toList with
    | .ok (n, []) => n
    | _           => 0

/-- The cells a step's bundle must open under a hash `H`, in the path
    order of `H`'s keys (remediation plan HP.4a). -/
def multiFrontierOfWith (H : ByteArray → ByteArray) (a : Action) (signer : ActorId)
    (nextWdIdPre : Nat) : List CellTag :=
  frontierOfWith H (.budgetPolicy :: verifierWriteCells a signer nextWdIdPre)

/-- The cells a step's bundle must open: the budget policy, whose epoch
    the step may advance, and the cells the action writes,
    deduplicated and in path order. -/
def multiFrontierOf (a : Action) (signer : ActorId) (nextWdIdPre : Nat) :
    List CellTag :=
  multiFrontierOfWith hashBytes a signer nextWdIdPre

/-- The generic frontier at `hashBytes` is `multiFrontierOf`. -/
@[simp, api] theorem multiFrontierOfWith_hashBytes (a : Action) (signer : ActorId)
    (nextWdIdPre : Nat) :
    multiFrontierOfWith hashBytes a signer nextWdIdPre = multiFrontierOf a signer nextWdIdPre :=
  rfl

/-- **The multiproof post-state root under a hash `H`** (remediation
    plan HP.4a); see `verifierPostRootMulti`. -/
def verifierPostRootMultiWith (H : ByteArray → ByteArray) (preRoot : StateCommit) (a : Action)
    (signer : ActorId) (l2LogIndex : Nat) (b : MultiBundle) : Option StateCommit :=
  let nextWdId := bundleNextWdId b
  let cells := multiFrontierOfWith H a signer nextWdId
  if FaultProofAdjudicable a
      && frontierShapeOkWith H (.budgetPolicy :: verifierWriteCells a signer nextWdId)
          (b.cells.map Prod.fst) then do
    let policyValue ← bundleValueAt b .budgetPolicy
    let plan ← plannedBalances (bundleBalanceReader b) a signer
    -- The values the bundle claims, which must reproduce the pre-root,
    -- and the values the verifier derives for the same cells.
    let pre ← cells.mapM fun t => (bundleValueAt b t).map (openedAtWith H t)
    let post ← cells.mapM fun t =>
      (derivedCellValue (bundleValueAt b) policyValue a signer l2LogIndex plan t).map
        (openedAtWith H t)
    let proven ← b.proof.root H true pre
    if proven = preRoot then b.proof.root H false post else none
  else none

/-- **The multiproof post-state root** — what an L1 holding a pre-root
    and ONE bundle computes.

    `none` on any refusal, and each refusal is a submission failure
    rather than a state-transition outcome: a non-adjudicable action, a
    bundle whose cells are not the ones the step opens (a duplicate, a
    missing cell, an extra cell — order is free), a missing or
    malformed pre-value, a wire of the wrong shape, a wire that does
    not reproduce the submitted pre-root, or a wire the walk cannot
    consume exactly.

    The pre-root walk is STRICT, which is what makes it an opening of
    each cell; the post walk reuses the siblings that walk proved.

    A failing law precondition is a NO-OP here, not a refusal: the
    derivations evaluate the precondition and return the pre-values
    when it fails, because `step_impl` is
    `if pre then apply_impl else id`. -/
def verifierPostRootMulti (preRoot : StateCommit) (a : Action) (signer : ActorId)
    (l2LogIndex : Nat) (b : MultiBundle) : Option StateCommit :=
  verifierPostRootMultiWith hashBytes preRoot a signer l2LogIndex b

/-- The generic verifier at `hashBytes` is `verifierPostRootMulti`. -/
@[simp, api] theorem verifierPostRootMultiWith_hashBytes (preRoot : StateCommit) (a : Action)
    (signer : ActorId) (l2LogIndex : Nat) (b : MultiBundle) :
    verifierPostRootMultiWith hashBytes preRoot a signer l2LogIndex b =
      verifierPostRootMulti preRoot a signer l2LogIndex b := rfl

/-! ## The honest sequencer's side

`verifierPostRootMulti` is what an L1 computes.  These are what a
defender publishes so it can: the bundle, the wire, and the root the
verifier will reach — each a function of `(pre-state, signed action,
log index)` alone, which is what lets the observer emit them and the
game recompute them.
-/

/-- **The multiproof bundle an honest sequencer publishes for a step.**

    Emitted in path order — which is the order the walk consumes, so a
    caller who does not want to sort need not.  The verifier sorts
    anyway: order carries no information here, because every opening is
    against the same root. -/
def stepMultiBundle (es : ExtendedState) (st : SignedAction) : MultiBundle :=
  let ts := multiFrontierOf st.action st.signer es.bridge.nextWdId
  { cells := ts.map (fun t => (t, getCellValue es t)), proof := proveStateCells es ts }

/-- `stepMultiBundle` under a hash `H`: the frontier in `H`'s path
    order and the proof over `H`'s tree, so `verifierPostRootMultiWith H`
    accepts it. -/
def stepMultiBundleWith (H : ByteArray → ByteArray) (es : ExtendedState) (st : SignedAction) :
    MultiBundle :=
  let ts := multiFrontierOfWith H st.action st.signer es.bridge.nextWdId
  { cells := ts.map (fun t => (t, getCellValue es t)), proof := proveStateCellsWith H es ts }

/-- The generic bundle at `hashBytes` is `stepMultiBundle`. -/
@[simp, api] theorem stepMultiBundleWith_hashBytes (es : ExtendedState) (st : SignedAction) :
    stepMultiBundleWith hashBytes es st = stepMultiBundle es st := rfl

/-- **The honest bundle reads back what the state holds**, at every
    cell the frontier opens.

    The bridge between `bundleValueAt` — a lookup BY KEY over a
    submitted list — and `getCellValue`, which is what every
    `VerifierWrites` correctness theorem is stated against.  It is not
    a `rfl`: the lookup finds the FIRST entry whose key matches, and
    "first entry with a matching key" is only "this entry" because the
    frontier's keys are distinct.  `frontierOf_keys_nodup` is what
    supplies that. -/
@[headline_owed "M" "The bundle reads back the state" "VS.10"]
theorem bundleValueAt_stepMultiBundle (es : ExtendedState) (st : SignedAction)
    (t : CellTag)
    (h_mem : t ∈ multiFrontierOf st.action st.signer es.bridge.nextWdId) :
    bundleValueAt (stepMultiBundle es st) t = some (getCellValue es t) := by
  unfold bundleValueAt stepMultiBundle
  simp only []
  generalize multiFrontierOf st.action st.signer es.bridge.nextWdId = ts at h_mem
  induction ts with
  | nil => simp at h_mem
  | cons u rest ih =>
    rw [List.map_cons, List.find?_cons]
    cases h_eq : (u == t) with
    | true =>
      have h_tag : u = t := by simpa using h_eq
      subst h_tag
      simp only []
      rfl
    | false =>
      simp only []
      refine ih ?_
      rcases List.mem_cons.mp h_mem with h' | h'
      · exact absurd h_eq (by simp [h'])
      · exact h'

/-! ## The honest bundle's reader is the state's

`bundleValueAt_stepMultiBundle` says the bundle reads back the state at
every cell the frontier opens.  The derivations do not read cells; they
read a `BalanceReader`, which is a decoded view.  These lemmas cross
that gap, and then lift it from a single cell to a whole plan.

Two hypotheses run through the section and neither is decoration:

  * `KeyInjectiveOn` — the tree can tell the step's cells apart.
    Without it the frontier may collapse two genuinely different cells,
    and a write to the collapsed one becomes invisible to the bundle.
  * `CanonicalBounds` — the state's balances fit the amount head.
    Without it a balance past `2^256` encodes to bytes that decode to
    something else, so the reader would disagree with the state at a
    cell the bundle opened honestly.

Both are the project's standing state-well-formedness obligations, not
new ones.
-/

/-- Every cell the action declares it writes is a cell the frontier
    opens. -/
theorem mem_multiFrontierOf_of_writeCells (es : ExtendedState) (st : SignedAction)
    (h_inj : KeyInjectiveOn (.budgetPolicy ::
      verifierWriteCells st.action st.signer es.bridge.nextWdId))
    (t : CellTag) (h : t ∈ st.action.writeCells st.signer) :
    t ∈ multiFrontierOf st.action st.signer es.bridge.nextWdId :=
  mem_frontierOf_of_mem _ h_inj t
    (List.mem_cons_of_mem _ (List.mem_append_left _ h))

/-- The budget-policy cell is always opened — it leads the
    frontier's source list, which is what makes an empty bundle a
    shape failure rather than a vacuous success. -/
theorem budgetPolicy_mem_multiFrontierOf (es : ExtendedState) (st : SignedAction)
    (h_inj : KeyInjectiveOn (.budgetPolicy ::
      verifierWriteCells st.action st.signer es.bridge.nextWdId)) :
    CellTag.budgetPolicy ∈ multiFrontierOf st.action st.signer es.bridge.nextWdId :=
  mem_frontierOf_of_mem _ h_inj _ List.mem_cons_self

/-- **The honest bundle's balance reader is the state's**, at every
    balance cell the frontier opens.

    The decode is where `CanonicalBounds` enters: `getCellValue` writes
    the balance through the 33-byte amount head, and that round-trips
    only inside `2^256`.  Off the frontier the two readers genuinely
    differ — the bundle's is `none` — which is the partiality the
    derivations rely on, so the membership hypothesis is not
    removable. -/
theorem bundleBalanceReader_stepMultiBundle (es : ExtendedState) (st : SignedAction)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (r : ResourceId) (a : ActorId)
    (h_mem : CellTag.balance r a ∈
      multiFrontierOf st.action st.signer es.bridge.nextWdId) :
    bundleBalanceReader (stepMultiBundle es st) r a = stateBalanceReader es r a := by
  unfold bundleBalanceReader
  rw [bundleValueAt_stepMultiBundle es st _ h_mem]
  show (match Encoding.decodeAmount (getCellValue es (.balance r a)).data.toList with
        | .ok (n, []) => some n
        | _           => none) = stateBalanceReader es r a
  have h_bytes : (getCellValue es (.balance r a)).data.toList
      = Encoding.encodeAmount (LegalKernel.getBalance es.base r a) := by
    show (Encoding.encodeAmount (LegalKernel.getBalance es.base r a)).toArray.toList = _
    simp
  rw [h_bytes,
    Encoding.amount_roundtrip_empty _ (getBalance_lt_of_canonicalBounds es r a h_bounds)]
  rfl

/-- **The honest bundle plans what the state plans.**

    The reader congruence lifted from one cell to a whole step: for
    every action, the cells the derivation reads are cells the action
    declares it writes, hence cells the frontier opens, hence cells
    where the two readers agree.

    Twenty-five branches because the read set is per-variant and naming
    it is the point — a single lemma quantified over "the cells it
    reads" would have to compute that set, and computing it is what
    `Action.writeCells` already does. -/
@[headline_owed "M" "The bundle plans what the state plans" "VS.10"]
theorem plannedBalances_stepMultiBundle (es : ExtendedState) (st : SignedAction)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn (.budgetPolicy ::
      verifierWriteCells st.action st.signer es.bridge.nextWdId)) :
    plannedBalances (bundleBalanceReader (stepMultiBundle es st)) st.action st.signer
      = plannedBalances (stateBalanceReader es) st.action st.signer := by
  have key : ∀ (r : ResourceId) (x : ActorId),
      CellTag.balance r x ∈ st.action.writeCells st.signer →
      bundleBalanceReader (stepMultiBundle es st) r x = stateBalanceReader es r x :=
    fun r x hx => bundleBalanceReader_stepMultiBundle es st h_bounds r x
      (mem_multiFrontierOf_of_writeCells es st h_inj _ hx)
  unfold plannedBalances
  cases h_act : st.action with
  | transfer r sender receiver amount =>
      exact deriveTransferBalances_congr _ _ r sender receiver amount
        (key r sender (by rw [h_act]; simp [Action.writeCells]))
        (key r receiver (by rw [h_act]; simp [Action.writeCells]))
  | mint r to amount =>
      exact deriveCreditBalance_congr _ _ r to amount
        (key r to (by rw [h_act]; simp [Action.writeCells]))
  | reward r to amount =>
      exact deriveCreditBalance_congr _ _ r to amount
        (key r to (by rw [h_act]; simp [Action.writeCells]))
  | burn r from_ amount =>
      exact deriveBurnBalance_congr _ _ r from_ amount
        (key r from_ (by rw [h_act]; simp [Action.writeCells]))
  | deposit r recipient amount d =>
      exact deriveDepositBalance_congr _ _ r recipient amount
        (key r recipient (by rw [h_act]; simp [Action.writeCells]))
  | withdraw r sender amount rcp =>
      exact deriveWithdrawBalance_congr _ _ r sender amount
        (key r sender (by rw [h_act]; simp [Action.writeCells]))
  | depositWithFee r recipient poolActor userAmount poolAmount bg d seedAmount =>
      exact deriveDepositWithFeeBalances_congr _ _ r recipient poolActor
        userAmount poolAmount seedAmount Bridge.ammReserveActor
        (key r recipient (by rw [h_act]; simp [Action.writeCells]))
        (key r poolActor (by rw [h_act]; simp [Action.writeCells]))
        (key r Bridge.ammReserveActor (by rw [h_act]; simp [Action.writeCells]))
  | topUpActionBudget gr gasAmount bi pa =>
      exact deriveTopUpBalances_congr _ _ gr st.signer pa gasAmount
        (key gr st.signer (by rw [h_act]; simp [Action.writeCells]))
        (key gr pa (by rw [h_act]; simp [Action.writeCells]))
  | topUpActionBudgetFor recipient gr gasAmount bi pa =>
      exact deriveDelegatedTopUpBalances_congr _ _ gr st.signer pa recipient gasAmount
        (key gr st.signer (by rw [h_act]; simp [Action.writeCells]))
        (key gr pa (by rw [h_act]; simp [Action.writeCells]))
  | claimBudgetRefund gr budgetUnits weiPerBudgetUnit pa =>
      exact deriveRefundBalances_congr _ _ gr pa st.signer
        (budgetUnits * weiPerBudgetUnit)
        (key gr pa (by rw [h_act]; simp [Action.writeCells]))
        (key gr st.signer (by rw [h_act]; simp [Action.writeCells]))
  | reclaimAmmReserves r amount reserveActor poolActor =>
      exact deriveReclaimBalances_congr _ _ r reserveActor poolActor amount
        (key r reserveActor (by rw [h_act]; simp [Action.writeCells]))
        (key r poolActor (by rw [h_act]; simp [Action.writeCells]))
  | reserveSwap fromResource toResource user amountIn minAmountOut reserveActor =>
      exact deriveReserveSwapBalances_congr _ _ fromResource toResource user
        amountIn minAmountOut reserveActor
        (key fromResource user (by rw [h_act]; simp [Action.writeCells]))
        (key fromResource reserveActor (by rw [h_act]; simp [Action.writeCells]))
        (key toResource reserveActor (by rw [h_act]; simp [Action.writeCells]))
        (key toResource user (by rw [h_act]; simp [Action.writeCells]))
  -- The thirteen variants that write no balance cell at all.
  | _ => rfl

/-! ## The derived value is the post-state's

`bundleValueAt_stepMultiBundle` and `plannedBalances_stepMultiBundle`
say the honest bundle presents the state faithfully.  This section is
the other half: what the verifier DERIVES from that presentation is
what the step actually leaves in the cell.

Every ingredient is already proved — `VerifierWrites`' `*_correct`
family covers all fifteen cell kinds across all twenty-five variants.
What is missing is the composition, and the obstacle is not arithmetic
but ADDRESSING: the `*_correct` theorems are stated for a NAMED cell
("`transfer`'s sender balance"), while the verifier holds an arbitrary
tag off the frontier and must discover which one it is.  The inversion
lemmas below are that discovery, and they are what makes the dispatch
finite: a tag on the frontier is a declared write or `withdraw`'s
state-keyed pending entry, and each cell kind pins the action down far
enough to name the theorem that applies.
-/

/-- **What frontier membership says about a cell.**

    The policy cell aside, a tag the frontier
    opens is either a cell the action DECLARES it writes or
    `withdraw`'s state-keyed pending entry — the one cell whose key is
    a function of the pre-state rather than of the action.

    This is the inversion the whole dispatch below runs on.  Going the
    other way (`mem_multiFrontierOf_of_writeCells`) needs
    `KeyInjectiveOn`; this direction needs nothing, because dropping
    cells is what a frontier is allowed to do and inventing them is
    not. -/
theorem mem_vwc_of_mem_frontier (a : Action) (signer : ActorId) (n : Nat) (t : CellTag)
    (h_mem : t ∈ multiFrontierOf a signer n) (h_ne : t ≠ .budgetPolicy) :
    t ∈ a.writeCells signer ∨
      (t = .bridgePending n ∧ ∃ r s amt rcp, a = .withdraw r s amt rcp) := by
  have h := mem_frontierOf _ t h_mem
  rcases List.mem_cons.mp h with h' | h'
  · exact absurd h' h_ne
  · unfold verifierWriteCells at h'
    rcases List.mem_append.mp h' with h'' | h''
    · exact Or.inl h''
    · cases a <;> simp_all

/-- **The plan answers every balance cell the step writes**, with the
    value the step leaves there.

    The balance half of the dispatch, and the one that needs a plan
    rather than a per-cell derivation: five variants write two balance
    cells that are CHAINED, so the pair is planned once from both
    pre-values.  Composing `VerifierWrites`' twelve `*_correct`
    theorems with `plannedBalanceAt?_of_mem` turns that plan back into
    a per-cell answer.

    `plannedBalances_alias_consistent` is what licenses the lookup:
    without it a plan naming one cell twice could disagree with itself
    and `plannedBalanceAt?` would refuse. -/
theorem plannedBalanceAt_correct (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (r : ResourceId) (x : ActorId)
    (h_mem : CellTag.balance r x ∈ st.action.writeCells st.signer)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h_plan : plannedBalances (stateBalanceReader es) st.action st.signer = some plan) :
    plannedBalanceAt plan r x
      = some (LegalKernel.getBalance (productionApplyBudget es st idx).base r x) := by
  have h_cons : aliasConsistent plan = true :=
    plannedBalances_alias_consistent _ _ _ _ h_plan
  unfold plannedBalanceAt
  cases h_act : st.action with
  | transfer r' sender receiver amount =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveTransferBalances_correct es st idx r' sender receiver amount h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      rcases h_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ List.mem_cons_self) h_cons
  | mint r' to amount =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveCreditBalance_correct_mint es st idx r' to amount h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      obtain ⟨rfl, rfl⟩ := h_mem
      exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
  | reward r' to amount =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveCreditBalance_correct_reward es st idx r' to amount h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      obtain ⟨rfl, rfl⟩ := h_mem
      exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
  | burn r' from_ amount =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveBurnBalance_correct es st idx r' from_ amount h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      obtain ⟨rfl, rfl⟩ := h_mem
      exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
  | deposit r' recipient amount d =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveDepositBalance_correct es st idx r' recipient amount d h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      obtain ⟨rfl, rfl⟩ := h_mem
      exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
  | withdraw r' sender amount rcp =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveWithdrawBalance_correct es st idx r' sender amount rcp h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      obtain ⟨rfl, rfl⟩ := h_mem
      exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
  | depositWithFee r' recipient poolActor userAmount poolAmount bg d seedAmount =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveDepositWithFeeBalances_correct es st idx r' recipient poolActor
        userAmount poolAmount bg d seedAmount h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      rcases h_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ List.mem_cons_self) h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          h_cons
  | topUpActionBudget gr gasAmount bi pa =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveTopUpBalances_correct es st idx gr gasAmount bi pa h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      rcases h_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ List.mem_cons_self) h_cons
  | topUpActionBudgetFor recipient gr gasAmount bi pa =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveDelegatedTopUpBalances_correct es st idx recipient gr gasAmount
        bi pa h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      rcases h_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ List.mem_cons_self) h_cons
  | claimBudgetRefund gr budgetUnits weiPerBudgetUnit pa =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveRefundBalances_correct es st idx gr budgetUnits weiPerBudgetUnit
        pa h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      -- The plan runs POOL first while the write set leads with the
      -- claimant, so the two positions are swapped here.
      rcases h_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ List.mem_cons_self) h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
  | reclaimAmmReserves r' amount reserveActor poolActor =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveReclaimBalances_correct es st idx r' amount reserveActor
        poolActor h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      rcases h_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ List.mem_cons_self) h_cons
  | reserveSwap fromResource toResource user amountIn minAmountOut reserveActor =>
      -- Workstream SB: the four-cell plan, in the write set's own
      -- order (user@from, reserve@from, reserve@to, user@to).
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveReserveSwapBalances_correct es st idx fromResource toResource
        user amountIn minAmountOut reserveActor h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      rcases h_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ List.mem_cons_self) h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))) h_cons
  -- The thirteen variants that write no balance cell at all: the
  -- membership hypothesis is false.
  | _ => rw [h_act] at h_mem; simp [Action.writeCells] at h_mem

/-- **The verifier's derived value is the post-state's value**, at
    every cell a step's frontier opens.

    §4 step 3's statement for the whole cell space: what an L1 computes
    from PROVEN pre-values and the action's own fields is byte-for-byte
    what `stepFunction` leaves in the cell — with no access to
    the post-state anywhere in the derivation.

    The budget-policy cell is among them: the step advances its epoch
    before anything reads it, so its post-value is
    `deriveBudgetPolicyCellValue` and the epoch-budget derivation
    starts from the advanced policy.

    Two hypotheses carry the state's well-formedness.
    `CanonicalBounds` supplies every CBE width bound the decoders need
    (and the policy's anti-spam floor, which is not a width bound and
    is not decoration — a zero-cost policy is one no deployment can
    hold).  `KeyInjectiveOn` is needed for exactly one step: reading
    the SIGNER's epoch-budget cell when the tag names someone else's,
    which requires knowing the signer's is on the frontier too. -/
@[headline_owed "M" "Derived value = the post-state's" "VS.10"]
theorem derivedCellValue_correct (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn (.budgetPolicy ::
      verifierWriteCells st.action st.signer es.bridge.nextWdId))
    (t : CellTag)
    (h_mem : t ∈ multiFrontierOf st.action st.signer es.bridge.nextWdId)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h_plan : plannedBalances (stateBalanceReader es) st.action st.signer = some plan) :
    derivedCellValue (bundleValueAt (stepMultiBundle es st))
        (getCellValue es .budgetPolicy) st.action st.signer idx plan t
      = some (getCellValue (stepFunction es st idx) t) := by
  -- The advance changes the policy alone, so every other derivation is
  -- the production advance's, read from the advanced state.
  let es₀ := es.withAdvancedEpoch idx
  cases t with
  | balance r x =>
      rcases mem_vwc_of_mem_frontier _ _ _ _ h_mem (by simp) with h | ⟨h_eq, _⟩
      · show (plannedBalanceAt plan r x).map
              (fun v => ByteArray.mk (Encoding.encodeAmount v).toArray) = _
        rw [plannedBalanceAt_correct es₀ st idx r x h plan h_plan]
        rfl
      · exact absurd h_eq (by simp)
  | nonce x =>
      rcases mem_vwc_of_mem_frontier _ _ _ _ h_mem (by simp) with h | ⟨h_eq, _⟩
      · have hx : x = st.signer := nonce_eq_signer _ _ _ h
        subst hx
        show (match bundleValueAt (stepMultiBundle es st) (.nonce st.signer) with
              | none   => none
              | some v => deriveNonceCellValue v) = _
        rw [bundleValueAt_stepMultiBundle es st _ h_mem]
        exact deriveNonceCellValue_correct es₀ st idx
          (expectsNonce_lt_of_canonicalBounds es st.signer h_bounds)
      · exact absurd h_eq (by simp)
  | epochBudget target =>
      show (match bundleValueAt (stepMultiBundle es st) (.epochBudget st.signer),
                  bundleValueAt (stepMultiBundle es st) (.epochBudget target) with
            | some signerValue, some targetValue =>
              deriveEpochBudgetCellValue (getCellValue es .budgetPolicy)
                signerValue targetValue st.action st.signer idx target
            | _, _ => none) = _
      rw [bundleValueAt_stepMultiBundle es st (.epochBudget st.signer)
            (mem_multiFrontierOf_of_writeCells es st h_inj _
              (epochBudget_signer_mem _ _)),
          bundleValueAt_stepMultiBundle es st (.epochBudget target) h_mem]
      obtain ⟨h_se, h_sb⟩ := actorBudget_bounded_of_canonicalBounds es st.signer h_bounds
      obtain ⟨h_te, h_tb⟩ := actorBudget_bounded_of_canonicalBounds es target h_bounds
      exact deriveEpochBudgetCellValue_correct es st idx target h_bounds.bp_val
        h_se h_sb h_te h_tb
  | registry x =>
      rcases mem_vwc_of_mem_frontier _ _ _ _ h_mem (by simp) with h | ⟨h_eq, _⟩
      · rcases registry_cases _ _ _ h with ⟨k, h_act⟩ | ⟨pk, h_act⟩
        · show (match st.action with
                | .replaceKey _ key      => some (deriveRegistryCellValue key)
                | .registerIdentity _ p  => some (deriveRegistryCellValue p)
                | _                      => none) = _
          rw [h_act]
          exact congrArg some
            (deriveRegistryCellValue_correct_replaceKey es₀ st idx x k h_act)
        · show (match st.action with
                | .replaceKey _ key      => some (deriveRegistryCellValue key)
                | .registerIdentity _ p  => some (deriveRegistryCellValue p)
                | _                      => none) = _
          rw [h_act]
          exact congrArg some
            (deriveRegistryCellValue_correct_registerIdentity es₀ st idx x pk h_act)
      · exact absurd h_eq (by simp)
  | localPolicy x =>
      rcases mem_vwc_of_mem_frontier _ _ _ _ h_mem (by simp) with h | ⟨h_eq, _⟩
      · obtain ⟨hx, hcase⟩ := localPolicy_cases _ _ _ h
        subst hx
        rcases hcase with ⟨p, h_act⟩ | h_act
        · show (match st.action with
                | .declareLocalPolicy q => some (deriveDeclaredPolicyCellValue q)
                | .revokeLocalPolicy    => some deriveRevokedPolicyCellValue
                | _                     => none) = _
          rw [h_act]
          exact congrArg some (deriveDeclaredPolicyCellValue_correct es₀ st idx p h_act)
        · show (match st.action with
                | .declareLocalPolicy q => some (deriveDeclaredPolicyCellValue q)
                | .revokeLocalPolicy    => some deriveRevokedPolicyCellValue
                | _                     => none) = _
          rw [h_act]
          exact congrArg some (deriveRevokedPolicyCellValue_correct es₀ st idx h_act)
      · exact absurd h_eq (by simp)
  | bridgeConsumed d =>
      rcases mem_vwc_of_mem_frontier _ _ _ _ h_mem (by simp) with h | ⟨h_eq, _⟩
      · rcases bridgeConsumed_cases _ _ _ h with ⟨r, rcp, amt, h_act⟩ |
          ⟨r, rcp, pa, ua, pam, bg, sa, h_act⟩
        · show (match st.action with
                | .deposit r' _ amount _ =>
                  some (deriveConsumedCellValue
                    { resource := r', userAmount := amount
                    , poolAmount := 0, budgetGrant := 0 })
                | .depositWithFee r' _ _ ua' pa' bg' _ _ =>
                  some (deriveConsumedCellValue
                    { resource := r', userAmount := ua'
                    , poolAmount := pa', budgetGrant := bg' })
                | _ => none) = _
          rw [h_act]
          exact congrArg some
            (deriveConsumedCellValue_correct_deposit es₀ st idx r rcp amt d h_act)
        · show (match st.action with
                | .deposit r' _ amount _ =>
                  some (deriveConsumedCellValue
                    { resource := r', userAmount := amount
                    , poolAmount := 0, budgetGrant := 0 })
                | .depositWithFee r' _ _ ua' pa' bg' _ _ =>
                  some (deriveConsumedCellValue
                    { resource := r', userAmount := ua'
                    , poolAmount := pa', budgetGrant := bg' })
                | _ => none) = _
          rw [h_act]
          exact congrArg some
            (deriveConsumedCellValue_correct_depositWithFee es₀ st idx r rcp pa ua pam
              bg d sa h_act)
      · exact absurd h_eq (by simp)
  | bridgePending w =>
      rcases mem_vwc_of_mem_frontier _ _ _ _ h_mem (by simp) with h | ⟨h_eq, r, s, amt, rcp, h_act⟩
      · exact absurd h (by cases st.action <;> simp [Action.writeCells])
      · injection h_eq with hw
        subst hw
        show (match st.action with
              | .withdraw r' _ amount rcp' =>
                some (derivePendingCellValue
                  { resource := r', recipient := rcp', amount := amount
                  , l2LogIndex := idx, wdId := es.bridge.nextWdId })
              | _ => none) = _
        rw [h_act]
        exact congrArg some (derivePendingCellValue_correct es₀ st idx r s amt rcp h_act)
  | bridgeNextWdId =>
      rcases mem_vwc_of_mem_frontier _ _ _ _ h_mem (by simp) with h | ⟨h_eq, _⟩
      · obtain ⟨r, s, amt, rcp, h_act⟩ := bridgeNextWdId_cases _ _ h
        show (match bundleValueAt (stepMultiBundle es st) .bridgeNextWdId with
              | none   => none
              | some v => deriveNextWdIdCellValue v) = _
        rw [bundleValueAt_stepMultiBundle es st _ h_mem]
        exact deriveNextWdIdCellValue_correct es₀ st idx r s amt rcp h_act h_bounds.bs_nxt
      · exact absurd h_eq (by simp)
  | budgetPolicy => exact deriveBudgetPolicyCellValue_correct es st idx h_bounds.bp_val
  | _ =>
      rcases mem_vwc_of_mem_frontier _ _ _ _ h_mem (by simp) with h | ⟨h_eq, _⟩
      · exact absurd h (by cases st.action <;> simp [Action.writeCells])
      · exact absurd h_eq (by simp)

/-! ## The honest bundle lands on the published root -/

/-- **A state always yields a plan.**  `stateBalanceReader` is total,
    and the derivations refuse only on a missing read, so an honest
    sequencer's plan exists for every action.

    Worth stating because `verifierPostRootMulti` refuses on `none`
    and that refusal must be unreachable for an honest step — an
    adjudication that could not run would let a correct defender lose
    by default. -/
theorem plannedBalances_stateBalanceReader_isSome (es : ExtendedState)
    (a : Action) (signer : ActorId) :
    ∃ plan, plannedBalances (stateBalanceReader es) a signer = some plan := by
  cases a
  -- The three-leg chained triple's guard is too wide for the sweep's
  -- `repeat' split` (its branch count is combinatorial in the alias
  -- conditions), so the `depositWithFee` arm splits ONCE on the guard
  -- and closes each side definitionally.
  case depositWithFee r recipient poolActor userAmount poolAmount bg d sa =>
    show ∃ plan, deriveDepositWithFeeBalances (stateBalanceReader es) r recipient
        poolActor userAmount poolAmount sa Bridge.ammReserveActor = some plan
    unfold deriveDepositWithFeeBalances
    dsimp only [stateBalanceReader]
    -- Split the guard (and the alias branches nested in its
    -- condition); every leaf is a literal `some`, chained-triple or
    -- refusal alike.
    repeat' split
    all_goals exact ⟨_, rfl⟩
  all_goals
    simp [plannedBalances, stateBalanceReader, deriveTransferBalances,
      deriveCreditBalance, deriveBurnBalance, deriveDepositBalance,
      deriveWithdrawBalance, deriveChainPair, deriveTopUpBalances,
      deriveDelegatedTopUpBalances, deriveRefundBalances,
      deriveReclaimBalances,
      deriveReserveSwapBalances] <;>
    (repeat' split) <;> simp_all

/-- A list whose every cell has an answer maps to the answers. -/
private theorem mapM_eq_openedOf (f : CellTag → Option ByteArray) (es : ExtendedState)
    (ts : List CellTag) (h : ∀ t ∈ ts, f t = some (getCellValue es t)) :
    ts.mapM (fun t => (f t).map (openedAtWith hashBytes t)) = some (openedOf es ts) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rw [List.mapM_cons, h t List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    rfl

/-- The honest bundle's counter names the cells the state's does: a
    `withdraw` opens the counter cell, and no other action reads it. -/
theorem verifierWriteCells_bundleNextWdId (es : ExtendedState) (st : SignedAction)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn (.budgetPolicy ::
      verifierWriteCells st.action st.signer es.bridge.nextWdId)) :
    verifierWriteCells st.action st.signer (bundleNextWdId (stepMultiBundle es st))
      = verifierWriteCells st.action st.signer es.bridge.nextWdId := by
  have h_wd : ∀ r s amt rcp, st.action = .withdraw r s amt rcp →
      bundleNextWdId (stepMultiBundle es st) = es.bridge.nextWdId := by
    intro r s amt rcp h_act
    unfold bundleNextWdId
    rw [bundleValueAt_stepMultiBundle es st _
      (mem_multiFrontierOf_of_writeCells es st h_inj _ (by rw [h_act]; simp [Action.writeCells]))]
    show (match Encodable.decode (T := Nat)
        (Encodable.encode (T := Nat) es.bridge.nextWdId).toArray.toList with
      | .ok (n, []) => n
      | _           => 0) = _
    have h_rt := Encoding.nat_roundtrip es.bridge.nextWdId [] h_bounds.bs_nxt
    rw [List.append_nil] at h_rt
    rw [List.toList_toArray, h_rt]
  cases h_act : st.action with
  | withdraw r s amt rcp => rw [h_wd r s amt rcp h_act]
  | _ => rfl

/-- The post-state root the multiproof verifier reaches for an honest
    step; `none` if it refuses. -/
def stepMultiPostRoot (es : ExtendedState) (st : SignedAction) (idx : Nat) :
    Option StateCommit :=
  verifierPostRootMulti (commitExtendedState es) st.action st.signer idx
    (stepMultiBundle es st)

/-- **An honest bundle is accepted, at the root the sequencer
    published.**

    Hand a verifier the pre-state's root and the honest bundle, and the
    whole check runs: the cells are the ones the step opens, the claimed
    values reproduce the pre-root, and the derived ones land on
    `commitExtendedState` of the state the step produces.

    Every hypothesis is discharged elsewhere rather than assumed here.
    `WriteSetComplete` is proved per variant in `StepWriteSets`;
    `BitsDistinctBelow` on the entries comes from
    `stateCellEntries_bitsDistinct`; `KeyInjectiveOn` and the key
    hypotheses come from `CollisionFreeOn` over the step's own
    pre-images (`keyInjectiveOn_of_collisionFree`). -/
@[headline_owed "M" "Honest bundle = the published post root" "VS.10"]
theorem stepMultiPostRoot_eq_commit_post (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (h_adj : FaultProofAdjudicable st.action = true)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn (.budgetPolicy ::
      verifierWriteCells st.action st.signer es.bridge.nextWdId))
    (h_complete : WriteSetComplete es (stepFunction es st idx) st.action st.signer)
    (h_bd : BitsDistinctBelow smtDepth (stateCellEntries es))
    (h_bd' : BitsDistinctBelow smtDepth (stateCellEntries (stepFunction es st idx)))
    (h_key : ∀ t ∈ multiFrontierOf st.action st.signer es.bridge.nextWdId,
      ∀ u ∈ stateCellTags es, smtCellKey u = smtCellKey t → u = t)
    (h_key' : ∀ t ∈ multiFrontierOf st.action st.signer es.bridge.nextWdId,
      ∀ u ∈ stateCellTags (stepFunction es st idx), smtCellKey u = smtCellKey t → u = t) :
    stepMultiPostRoot es st idx = some (commitExtendedState (stepFunction es st idx)) := by
  obtain ⟨plan, h_plan⟩ := plannedBalances_stateBalanceReader_isSome es st.action st.signer
  have h_cells := verifierWriteCells_bundleNextWdId es st h_bounds h_inj
  have h_ts : multiFrontierOf st.action st.signer (bundleNextWdId (stepMultiBundle es st))
      = multiFrontierOf st.action st.signer es.bridge.nextWdId :=
    congrArg (fun ts => frontierOf (.budgetPolicy :: ts)) h_cells
  have h_shape : frontierShapeOk
      (.budgetPolicy :: verifierWriteCells st.action st.signer es.bridge.nextWdId)
      ((stepMultiBundle es st).cells.map Prod.fst) = true := by
    have h_fst : (stepMultiBundle es st).cells.map Prod.fst
        = multiFrontierOf st.action st.signer es.bridge.nextWdId := by
      simp [stepMultiBundle, Function.comp_def]
    rw [h_fst]
    exact frontierShapeOk_frontierOf _
  have h_ne : multiFrontierOf st.action st.signer es.bridge.nextWdId ≠ [] :=
    frontierOf_cons_ne_nil _ _
  have h_nodup := frontierOf_keys_nodup
    (.budgetPolicy :: verifierWriteCells st.action st.signer es.bridge.nextWdId)
  -- The step moves no cell the frontier does not open.
  have h_agree : ∀ t : CellTag, t ∉ multiFrontierOf st.action st.signer es.bridge.nextWdId →
      getCellValue (stepFunction es st idx) t = getCellValue es t := by
    refine fun t ht => h_complete t (fun h_w => ht (mem_frontierOf_of_mem _ h_inj t ?_))
    rw [verifierWriteCells_eq_writeCellsAt es st.action st.signer h_adj]
    exact h_w
  unfold stepMultiPostRoot verifierPostRootMulti verifierPostRootMultiWith
  simp only [multiFrontierOfWith_hashBytes, frontierShapeOkWith_hashBytes, h_cells, h_ts, h_adj, h_shape, Bool.and_self, if_true,
    bundleValueAt_stepMultiBundle es st _ (budgetPolicy_mem_multiFrontierOf es st h_inj),
    plannedBalances_stepMultiBundle es st h_bounds h_inj, h_plan,
    mapM_eq_openedOf _ es _ (fun t ht => bundleValueAt_stepMultiBundle es st t ht),
    mapM_eq_openedOf _ (stepFunction es st idx) _
      (fun t ht => derivedCellValue_correct es st idx h_bounds h_inj t ht plan h_plan),
    Option.bind_eq_bind, Option.bind_some]
  show (((proveStateCells es _).root hashBytes true _).bind _) = _
  rw [multiFold_eq_commit_pre es _ h_ne h_bd h_key h_nodup]
  exact (if_pos rfl).trans (multiFold_eq_commit_post es _ _ h_ne h_agree h_bd h_bd' h_key'
    h_nodup)

end FaultProof
end LegalKernel
