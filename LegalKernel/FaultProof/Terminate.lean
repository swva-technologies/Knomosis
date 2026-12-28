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
`KnomosisStepVMRoot` computes what the contract computes rather than
what the sequencer does.

The bundle is a DEDUPLICATING PRE-ROOT MULTIPROOF: every cell opened
once against the pre-root, sharing one sibling list, with the aggregate
compared to the pre-root once.

Two properties run through it, both inherited from `VerifierWrites`:

  * **the precondition is EVALUATED, not asserted** — `step_impl` is
    `if pre then apply_impl else id`, so an action whose precondition
    fails advances nothing but the nonce and the budget, and the fold
    still has to land on that root.  Refusing instead would not be a
    verdict: a claim over such a slot could not be refuted;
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

The verifier's counterpart to `LedgerAction.writeCellsAt`, which it cannot
call: that takes the state, and the only state-keyed cell an
adjudicable action writes is `withdraw`'s pending entry, keyed by the
PRE-state's counter — which is itself a proven cell. -/

/-- The cells a step writes, as a function of the action and the proven
    `.bridgeNextWdId` pre-value: the budget of whoever posted the action,
    then what the action itself writes. -/
def verifierWriteCells (st : LedgerAction) (nextWdIdPre : Nat) : List CellTag :=
  .budget st.terms.poster :: st.action.writeCells st.signer ++
    (match st.action with
     | .withdraw _ _ _ _ _ => [.bridgePending nextWdIdPre]
     | _                 => [])

/-- **The verifier's cell list is the complete one.**  For every
    adjudicable action, the cells derived from
    the proven counter are exactly `LedgerAction.writeCellsAt` — so the check against the submitted
    bundle is a check against completeness, not against a weaker
    static declaration.

    False for the two bulk variants, whose set is the actor set at a
    resource; that is what `FaultProofAdjudicable` excludes. -/
theorem verifierWriteCells_eq_writeCellsAt
    (es : ExtendedState) (st : LedgerAction)
    (h : FaultProofAdjudicable st.action = true) :
    verifierWriteCells st es.bridge.nextWdId = st.writeCellsAt es := by
  unfold verifierWriteCells LedgerAction.writeCellsAt Action.stateWriteCells
  cases h_act : st.action with
  | distributeOthers r e amt => exact absurd h (by simp [h_act, FaultProofAdjudicable])
  | proportionalDilute r e amt => exact absurd h (by simp [h_act, FaultProofAdjudicable])
  | _ => rfl

/-- The cells a step opens: those it writes, and those that decide
    whether it is admissible (`Action.readCells`). -/
def verifierCells (st : LedgerAction) (nextWdIdPre : Nat) : List CellTag :=
  verifierWriteCells st nextWdIdPre ++ st.action.readCells st.signer

/-! ## The cells admission reads -/

/-- Every cell admission reads.  The nonce, the budgets, the balances, the
    consumed deposit, a registered actor's key and the withdrawal counter
    are cells the step writes. -/
def admissionCells (st : LedgerAction) : List CellTag :=
  .budget st.terms.poster :: st.action.writeCells st.signer ++ st.action.readCells st.signer

/-! ## The per-variant balance plan

The balance cells cannot be derived one at a time.  Several variants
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
  | .withdraw r sender amount _ _ =>
      deriveWithdrawBalance read r sender amount
  | .depositWithFee recipient userAmount poolAmount _ seedAmount =>
      deriveDepositWithFeeBalances read 0 recipient Bridge.gasPoolActor
        userAmount poolAmount seedAmount Bridge.ammReserveActor
  | .topUpActionBudget _ units =>
      deriveTransferBalances read 0 signer Bridge.gasPoolActor (weiPerBudgetUnit * units)
  | .sellBudget units =>
      deriveTransferBalances read 0 Bridge.gasPoolActor signer (weiPerBudgetUnit * units)
  | .room a =>
      match a.payment? with
      | some (r, treasury, recipient, amount) =>
        deriveTransferBalances read r treasury recipient amount
      | none => some []
  | .swap a =>
      let (r, payer, payee, amount) := a.payment signer
      deriveTransferBalances read r payer payee amount
  | .deal a =>
      match a.payment? signer with
      | some (r, payer, cs) => derivePayOutBalances read r payer cs
      | none => some []
  -- The variants that write no balance cell at all.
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

/-- Cell `t`'s post-value, derived from the bundle's proven
    pre-values and the action's own fields.  `none` when a needed
    opening is missing or malformed.

    Parameterised by the READER rather than by a bundle: all the
    derivation wants is a proven pre-value for a cell. -/
def derivedCellValue (read : CellValueReader)
    (st : LedgerAction) (position : Nat)
    (plan : List ((ResourceId × ActorId) × Nat)) (t : CellTag) :
    Option ByteArray :=
  match t with
  | .balance r actor =>
    (plannedBalanceAt plan r actor).map
      (fun v => ByteArray.mk (Encoding.encodeAmount v).toArray)
  | .nonce _ => (read t).bind (deriveNonceCellValue st)
  | .budget target => do
    deriveBudgetCellValue (← read (.budget st.signer)) (← read t) st target
  | .registry _ =>
    match st.action with
    | .replaceKey _ key       => some (deriveRegistryCellValue key)
    | _                       => none
  | .localPolicy _ =>
    match st.action with
    | .declareLocalPolicy p => some (deriveDeclaredPolicyCellValue p)
    | .revokeLocalPolicy    => some deriveRevokedPolicyCellValue
    | _                     => none
  | .bridgeConsumed _ =>
    match st.action with
    | .deposit r _ amount _ =>
      some (deriveConsumedCellValue { resource := r, amount := amount })
    | .depositWithFee _ userAmount poolAmount _ _ =>
      some (deriveConsumedCellValue { resource := 0, amount := userAmount + poolAmount })
    | _ => none
  | .bridgePending wid =>
    match st.action with
    | .withdraw r _ amount rcp maxFee =>
      -- `wid` is the verifier's OWN cell key, re-derived from the
      -- proven `.bridgeNextWdId` cell by `LedgerAction.writeCellsAt` — not
      -- something the responder supplies — so taking the leaf's
      -- claimed id from it makes "the leaf sits where it says it
      -- does" true by construction on this side too.
      some (derivePendingCellValue
        { resource := r, recipient := rcp, amount := amount
        , maxFee := maxFee, position := position, wdId := wid })
    | _ => none
  | .bridgeNextWdId => (read t).bind deriveCounterCellValue
  -- A room cell comes from the ledger's own rule, run on the opened cells.
  | .room _ | .role _ _ | .proposal _ _ | .vote _ _ _ =>
    (openedState read (admissionCells st)).map fun es =>
      getCellValue { es with
        governance := (nextGovernance (Governance.turnOf position) st.action st.signer
          es.governance).getD es.governance } t
  -- So does a swap cell.
  | .swapPool | .swapRound _ | .swapOrder _ _ _ =>
    (openedState read (admissionCells st)).map fun es =>
      getCellValue { es with
        swaps := (nextSwaps (Governance.turnOf position) st.action st.signer es.base
          es.swaps).getD es.swaps } t
  -- And a deal cell.
  | .juryPool _ | .juryPlace _ _ | .dealCount _ | .deal _ | .ballot _ _ =>
    (openedState read (admissionCells st)).map fun es =>
      getCellValue { es with
        deals := (nextDeals (Governance.turnOf position) st.action st.signer es.deals).getD
          es.deals } t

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
  | depositWithFee recipient userAmount poolAmount _ seedAmount =>
      exact deriveDepositWithFeeBalances_alias_consistent read 0 recipient Bridge.gasPoolActor
        userAmount poolAmount seedAmount Bridge.ammReserveActor plan h
  | sellBudget units =>
      exact deriveTransferBalances_alias_consistent read 0 Bridge.gasPoolActor signer
        (weiPerBudgetUnit * units) plan h
  | topUpActionBudget _ units =>
      exact deriveTransferBalances_alias_consistent read 0 signer Bridge.gasPoolActor
        (weiPerBudgetUnit * units) plan h
  | swap a => exact deriveTransferBalances_alias_consistent read _ _ _ _ plan h
  | deal a =>
      dsimp only at h
      split at h
      · exact derivePayOutBalances_alias_consistent read _ _ _ plan h
      · simp only [Option.some.injEq] at h; subst h; exact aliasConsistent_nil
  | room a =>
      dsimp only at h
      split at h
      · exact deriveTransferBalances_alias_consistent read _ _ _ _ plan h
      · simp only [Option.some.injEq] at h; subst h; exact aliasConsistent_nil
  -- The variants that write no balance cell at all.
  | _ => simp only [Option.some.injEq] at h; subst h; exact aliasConsistent_nil

/-! ## The multiproof verifier

The bundle is a SET of cells, so the shape check normalises its order
and refuses a duplicate, and a cell's pre-value is read by cell.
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
  ((bundleValueAt b .bridgeNextWdId).bind decodeNatCellValue).getD 0

/-- The cells a step's bundle must open under a hash `H`, in the path
    order of `H`'s keys. -/
def multiFrontierOf (H : ByteArray → ByteArray) (st : LedgerAction)
    (nextWdIdPre : Nat) : List CellTag :=
  frontierOf H (verifierCells st nextWdIdPre)

/-- **Does the bundle open the step's cells against the pre-root?**  Its
    cells are the step's, in any order and with no repeat, and the values
    it claims walk to `preRoot`. -/
def bundleShapeOk (H : ByteArray → ByteArray) (preRoot : StateCommit) (st : LedgerAction)
    (b : MultiBundle) : Bool :=
  let derived := verifierCells st (bundleNextWdId b)
  frontierShapeOk H derived (b.cells.map Prod.fst) &&
    match (frontierOf H derived).mapM (fun t => (bundleValueAt b t).map (openedAt H t)) with
    | none     => false
    | some pre => b.proof.root H true pre == some preRoot

/-- The width gate on the cells the bundle opens: a withdrawal opens the
    counter, a purchase the credited actor's budget, and every step its
    poster's. -/
def bundleWidthGate (st : LedgerAction) (b : MultiBundle) : Bool :=
  widthGateAt st (bundleNextWdId b) fun x =>
    ((bundleValueAt b (.budget x)).bind decodeNatCellValue).getD 0

/-- An opened cell's post-value: derived where the step writes it, and the
    value it was opened with where the step only reads it. -/
def postCellValue (read : CellValueReader) (st : LedgerAction) (position : Nat)
    (nextWdIdPre : Nat) (plan : List ((ResourceId × ActorId) × Nat)) (t : CellTag) :
    Option ByteArray :=
  if t ∈ verifierWriteCells st nextWdIdPre then
    derivedCellValue read st position plan t
  else read t

/-- **The multiproof post-state root under a hash `H`**; see `verifierPostRootMulti`. -/
def verifierPostRootMultiWith (H : ByteArray → ByteArray) (preRoot : StateCommit) (st : LedgerAction)
    (position : Nat) (b : MultiBundle) : Option StateCommit :=
  if FaultProofAdjudicable st.action && bundleShapeOk H preRoot st b then do
    if !bundleWidthGate st b then return preRoot
    let plan ← plannedBalances (bundleBalanceReader b) st.action st.signer
    -- The values the verifier derives for the same cells.
    let post ← (multiFrontierOf H st (bundleNextWdId b)).mapM fun t =>
      (postCellValue (bundleValueAt b) st position (bundleNextWdId b) plan t).map
        (openedAt H t)
    b.proof.root H false post
  else none

/-- The verifier reads neither the nonce nor the signature of a signed
    action: two with the same action and signer get the same root. -/
@[api] theorem verifierPostRootMultiWith_signed (H : ByteArray → ByteArray) (preRoot : StateCommit)
    {st st' : SignedAction} (h_action : st.action = st'.action) (h_signer : st.signer = st'.signer)
    (position : Nat) (b : MultiBundle) :
    verifierPostRootMultiWith H preRoot st position b
      = verifierPostRootMultiWith H preRoot st' position b := by
  cases st; cases st'; cases h_action; cases h_signer; rfl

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
    `if pre then apply_impl else id`.  An action the width gate refuses
    moves nothing at all, nonce and budget included: its post-root is
    the pre-root. -/
def verifierPostRootMulti (preRoot : StateCommit) (st : LedgerAction)
    (position : Nat) (b : MultiBundle) : Option StateCommit :=
  verifierPostRootMultiWith hashBytes preRoot st position b

/-! ## The honest sequencer's side

`verifierPostRootMulti` is what an L1 computes.  These are what a
refuter shows so it can: the bundle, the wire, and the root the
verifier will reach — each a function of `(pre-state, signed action,
log index)` alone.
-/

/-- **The multiproof bundle an honest sequencer publishes for a step**,
    under a hash `H`.

    Emitted in path order — which is the order the walk consumes, so a
    caller who does not want to sort need not.  The verifier sorts
    anyway: order carries no information here, because every opening is
    against the same root. -/
def stepMultiBundleWith (H : ByteArray → ByteArray) (es : ExtendedState) (st : LedgerAction) :
    MultiBundle :=
  let ts := multiFrontierOf H st es.bridge.nextWdId
  { cells := ts.map (fun t => (t, getCellValue es t)), proof := proveStateCells H es ts }

/-- `stepMultiBundleWith` at `hashBytes`. -/
def stepMultiBundle (es : ExtendedState) (st : LedgerAction) : MultiBundle :=
  stepMultiBundleWith hashBytes es st

variable {H : ByteArray → ByteArray}

/-- **Bundle `b` reads the state**: at every cell the step writes, the
    value it carries is the state's own.

    True of the honest bundle by construction
    (`bundleReads_stepMultiBundle`), and of any bundle whose claims walk
    to the state's root because the root determines them
    (`bundleReads_of_shapeOk`).  Everything the verifier derives follows
    from this alone. -/
def BundleReads (H : ByteArray → ByteArray) (es : ExtendedState) (st : LedgerAction)
    (b : MultiBundle) : Prop :=
  ∀ t ∈ multiFrontierOf H st es.bridge.nextWdId,
    bundleValueAt b t = some (getCellValue es t)

/-- **The honest bundle reads the state.** -/
theorem bundleReads_stepMultiBundle (es : ExtendedState) (st : LedgerAction) :
    BundleReads H es st (stepMultiBundleWith H es st) := by
  intro t h_mem
  unfold bundleValueAt stepMultiBundleWith
  simp only []
  generalize multiFrontierOf H st es.bridge.nextWdId = ts at h_mem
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

/-! ## A bundle that reads the state plans what the state plans

The derivations do not read cells; they read a `BalanceReader`, which is
a decoded view.  These lemmas cross that gap, and then lift it from a
single cell to a whole plan.

  * `KeyInjectiveOn` — the tree can tell the step's cells apart.
    Without it the frontier may collapse two genuinely different cells,
    and a write to the collapsed one becomes invisible to the bundle.
  * `CanonicalBounds` — the state's balances fit the amount head.
    Without it a balance past `2^256` encodes to bytes that decode to
    something else, so the reader would disagree with the state at a
    cell the bundle opened honestly.
-/

/-- Both sides of a room's payment are cells it writes. -/
theorem payment_cells {a : Governance.RoomAction} {r : ResourceId}
    {treasury recipient : ActorId} {amount : Amount}
    (h : a.payment? = some (r, treasury, recipient, amount)) (signer : ActorId) :
    CellTag.balance r treasury ∈ RoomAction.writeCells signer a ∧
      CellTag.balance r recipient ∈ RoomAction.writeCells signer a := by
  rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;>
    simp_all [Governance.RoomAction.payment?, RoomAction.writeCells]

/-- Every cell the action declares it writes is a cell the frontier
    opens. -/
theorem mem_multiFrontierOf_of_writeCells (es : ExtendedState) (st : LedgerAction)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId))
    (t : CellTag) (h : t ∈ st.action.writeCells st.signer) :
    t ∈ multiFrontierOf H st es.bridge.nextWdId :=
  mem_frontierOf_of_mem _ h_inj t
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))

/-- So is every cell admission reads. -/
theorem mem_multiFrontierOf_of_admissionCells (es : ExtendedState) (st : LedgerAction)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId))
    (t : CellTag) (h : t ∈ admissionCells st) :
    t ∈ multiFrontierOf H st es.bridge.nextWdId := by
  refine mem_frontierOf_of_mem _ h_inj t ?_
  simp only [admissionCells, verifierCells, verifierWriteCells, List.cons_append,
    List.mem_cons, List.mem_append] at h ⊢
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inr h)

/-- **Such a bundle's balance reader is the state's**, at every
    balance cell the frontier opens.

    The decode is where `CanonicalBounds` enters: `getCellValue` writes
    the balance through the 33-byte amount head, and that round-trips
    only inside `2^256`.  Off the frontier the two readers genuinely
    differ — the bundle's is `none` — which is the partiality the
    derivations rely on, so the membership hypothesis is not
    removable. -/
theorem bundleBalanceReader_of_reads (es : ExtendedState) (st : LedgerAction) (b : MultiBundle)
    (h_read : BundleReads H es st b) (h_bounds : ExtendedState.CanonicalBounds es)
    (r : ResourceId) (a : ActorId)
    (h_mem : CellTag.balance r a ∈
      multiFrontierOf H st es.bridge.nextWdId) :
    bundleBalanceReader b r a = stateBalanceReader es r a := by
  unfold bundleBalanceReader
  rw [h_read _ h_mem]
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

/-- **Such a bundle plans what the state plans.**

    The reader congruence lifted from one cell to a whole step: for
    every action, the cells the derivation reads are cells the action
    declares it writes, hence cells the frontier opens, hence cells
    where the two readers agree.

    Twenty-five branches because the read set is per-variant and naming
    it is the point — a single lemma quantified over "the cells it
    reads" would have to compute that set, and computing it is what
    `Action.writeCells` already does. -/
theorem plannedBalances_of_reads (es : ExtendedState) (st : LedgerAction) (b : MultiBundle)
    (h_read : BundleReads H es st b) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId)) :
    plannedBalances (bundleBalanceReader b) st.action st.signer
      = plannedBalances (stateBalanceReader es) st.action st.signer := by
  have key : ∀ (r : ResourceId) (x : ActorId),
      CellTag.balance r x ∈ st.action.writeCells st.signer →
      bundleBalanceReader b r x = stateBalanceReader es r x :=
    fun r x hx => bundleBalanceReader_of_reads es st b h_read h_bounds r x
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
  | withdraw r sender amount rcp maxFee =>
      exact deriveWithdrawBalance_congr _ _ r sender amount
        (key r sender (by rw [h_act]; simp [Action.writeCells]))
  | depositWithFee recipient userAmount poolAmount d seedAmount =>
      exact deriveDepositWithFeeBalances_congr _ _ 0 recipient Bridge.gasPoolActor
        userAmount poolAmount seedAmount Bridge.ammReserveActor
        (key 0 recipient (by rw [h_act]; simp [Action.writeCells]))
        (key 0 Bridge.gasPoolActor (by rw [h_act]; simp [Action.writeCells]))
        (key 0 Bridge.ammReserveActor (by rw [h_act]; simp [Action.writeCells]))
  | sellBudget units =>
      exact deriveTransferBalances_congr _ _ 0 Bridge.gasPoolActor st.signer
        (weiPerBudgetUnit * units)
        (key 0 Bridge.gasPoolActor (by rw [h_act]; simp [Action.writeCells]))
        (key 0 st.signer (by rw [h_act]; simp [Action.writeCells]))
  | topUpActionBudget recipient units =>
      exact deriveTransferBalances_congr _ _ 0 st.signer Bridge.gasPoolActor
        (weiPerBudgetUnit * units)
        (key 0 st.signer (by rw [h_act]; simp [Action.writeCells]))
        (key 0 Bridge.gasPoolActor (by rw [h_act]; simp [Action.writeCells]))
  | swap a =>
      exact deriveTransferBalances_congr _ _ _ _ _ _
        (key _ _ (by rw [h_act]; cases a <;> simp [Action.writeCells, SwapAction.writeCells]))
        (key _ _ (by rw [h_act]; cases a <;> simp [Action.writeCells, SwapAction.writeCells]))
  | deal a =>
      dsimp only
      cases h_pay : a.payment? st.signer with
      | none => rfl
      | some p =>
        obtain ⟨r, payer, cs⟩ := p
        exact derivePayOutBalances_congr _ _ r payer cs fun x hx => key r x (by
          rw [h_act]
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          rw [h_pay]; exact List.mem_map_of_mem hx)
  | room a =>
      dsimp only
      cases h_pay : a.payment? with
      | none => rfl
      | some p =>
        obtain ⟨r, treasury, recipient, amount⟩ := p
        have h_cells := payment_cells h_pay st.signer
        exact deriveTransferBalances_congr _ _ r treasury recipient amount
          (key _ _ (by rw [h_act]; exact List.mem_append_left _ h_cells.1))
          (key _ _ (by rw [h_act]; exact List.mem_append_left _ h_cells.2))
  -- The variants that write no balance cell at all.
  | _ => rfl

/-! ## The derived value is the post-state's

`BundleReads` and `plannedBalances_of_reads` say the bundle presents
the state faithfully.  This section is
the other half: what the verifier DERIVES from that presentation is
what the step actually leaves in the cell.

Every ingredient is already proved — `VerifierWrites`' `*_correct`
family covers all fifteen cell kinds across all variants.
What is missing is the composition, and the obstacle is not arithmetic
but ADDRESSING: the `*_correct` theorems are stated for a NAMED cell
("`transfer`'s sender balance"), while the verifier holds an arbitrary
tag off the frontier and must discover which one it is.  The inversion
lemmas below are that discovery, and they are what makes the dispatch
finite: a tag in the write list is a declared write or `withdraw`'s
state-keyed pending entry, and each cell kind pins the action down far
enough to name the theorem that applies.
-/

/-- **What it means for a step to write a cell.**

    The poster's budget aside, a tag in the verifier's write list is either
    a cell the action DECLARES it writes or `withdraw`'s state-keyed pending
    entry — the one cell whose key is a function of the pre-state rather
    than of the action.  This is the inversion the whole dispatch below
    runs on. -/
theorem writeCells_of_mem_verifierWriteCells (st : LedgerAction) (n : Nat)
    (t : CellTag) (h_mem : t ∈ verifierWriteCells st n) (h_ne : ∀ x, t ≠ .budget x) :
    t ∈ st.action.writeCells st.signer ∨
      (t = .bridgePending n ∧ ∃ r s amt rcp maxFee, st.action = .withdraw r s amt rcp maxFee) := by
  rcases List.mem_cons.mp h_mem with h' | h'
  · exact absurd h' (h_ne _)
  · rcases List.mem_append.mp h' with h'' | h''
    · exact Or.inl h''
    · cases h_act : st.action <;> simp_all

/-- A room action that writes a balance makes a payment, and the balance is
    one side of it. -/
private theorem balance_mem_room_writeCells {a : Governance.RoomAction} {signer x : ActorId}
    {r : ResourceId} (h : CellTag.balance r x ∈ (Action.room a).writeCells signer) :
    ∃ treasury recipient amount, a.payment? = some (r, treasury, recipient, amount) ∧
      (x = treasury ∨ x = recipient) := by
  rcases a with _ | _ | _ | _ | _ | ⟨room, n, _ | _ | _ | _⟩ <;>
    simp [Action.writeCells, RoomAction.writeCells] at h <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact ⟨_, _, _, rfl, .inl rfl⟩ | exact ⟨_, _, _, rfl, .inr rfl⟩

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
theorem plannedBalanceAt_correct (es : ExtendedState) (st : LedgerAction) (idx : Nat)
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
      rw [deriveTransferBalances_correct es st idx r' sender receiver amount
        (by rw [h_act]; rfl)] at h_plan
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
  | withdraw r' sender amount rcp maxFee =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveWithdrawBalance_correct es st idx r' sender amount rcp maxFee h_act] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      obtain ⟨rfl, rfl⟩ := h_mem
      exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
  | depositWithFee recipient userAmount poolAmount d seedAmount =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveDepositWithFeeBalances_correct es st idx recipient
        userAmount poolAmount d seedAmount h_act] at h_plan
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
  | sellBudget units =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveTransferBalances_correct es st idx 0 Bridge.gasPoolActor st.signer
        (weiPerBudgetUnit * units) (by rw [h_act]; rfl)] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      rcases h_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ List.mem_cons_self) h_cons
  | topUpActionBudget recipient units =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveTransferBalances_correct es st idx 0 st.signer Bridge.gasPoolActor
        (weiPerBudgetUnit * units) (by rw [h_act]; rfl)] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      simp only [Action.writeCells, List.mem_cons, List.not_mem_nil, or_false,
        CellTag.balance.injEq, reduceCtorEq] at h_mem
      rcases h_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ List.mem_cons_self) h_cons
  | swap a =>
      rw [h_act] at h_plan h_mem
      dsimp only [plannedBalances] at h_plan
      rw [deriveTransferBalances_correct es st idx _ _ _ _ (by rw [h_act]; rfl)] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      have h_cell : (r = (a.payment st.signer).1 ∧ x = (a.payment st.signer).2.1) ∨
          (r = (a.payment st.signer).1 ∧ x = (a.payment st.signer).2.2.1) := by
        cases a <;> simpa [Action.writeCells, SwapAction.writeCells, Swaps.SwapAction.payment] using h_mem
      rcases h_cell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ List.mem_cons_self) h_cons
  | room a =>
      rw [h_act] at h_plan h_mem
      obtain ⟨treasury, recipient, amount, h_pay, h_cell⟩ := balance_mem_room_writeCells h_mem
      dsimp only [plannedBalances] at h_plan
      rw [h_pay] at h_plan
      dsimp only at h_plan
      rw [deriveTransferBalances_correct es st idx r treasury recipient amount
        (by rw [h_act]; simp only [Action.toTransition, h_pay])] at h_plan
      simp only [Option.some.injEq] at h_plan; subst h_plan
      rcases h_cell with rfl | rfl
      · exact plannedBalanceAt?_of_mem _ _ _ _ List.mem_cons_self h_cons
      · exact plannedBalanceAt?_of_mem _ _ _ _
          (List.mem_cons_of_mem _ List.mem_cons_self) h_cons
  | deal a =>
      rw [h_act] at h_plan h_mem
      have h_pays : CellTag.balance r x ∈ paymentCells (a.payment? st.signer) := by
        rcases List.mem_append.mp h_mem with h | h
        · refine (List.mem_append.mp h).resolve_right ?_
          cases a <;> simp [DealAction.dealCells]
        · simp at h
      dsimp only [plannedBalances] at h_plan
      cases h_pay : a.payment? st.signer with
      | none => rw [h_pay] at h_pays; exact absurd h_pays List.not_mem_nil
      | some p =>
        obtain ⟨r', payer, cs⟩ := p
        rw [h_pay] at h_plan h_pays
        obtain ⟨_, hx, he⟩ := List.mem_map.mp h_pays
        cases he
        dsimp only at h_plan
        rw [derivePayOutBalances_correct] at h_plan
        simp only [Option.some.injEq] at h_plan; subst h_plan
        rw [productionApplyBudget_base, h_act]
        simp only [Action.toTransition, h_pay]
        exact plannedBalanceAt?_of_mem _ _ _ _ (List.mem_map_of_mem hx) h_cons
  -- The variants that write no balance cell at all: the
  -- membership hypothesis is false.
  | _ => rw [h_act] at h_mem; simp [Action.writeCells] at h_mem

/-- **A room cell comes out as the ledger leaves it**: the opened cells
    hold what the state holds, and the rule depends on nothing else. -/
private theorem derivedRoomCell_of_reads (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (b : MultiBundle) (h_read : BundleReads H es st b)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId))
    (t : CellTag) (h_room : t.isRoom = true) (h : t ∈ st.action.writeCells st.signer)
    (plan : List ((ResourceId × ActorId) × Nat)) :
    derivedCellValue (bundleValueAt b) st idx plan t
      = some (getCellValue (productionApplyBudget es st idx) t) := by
  obtain ⟨es', h_opened, h_cells⟩ := openedState_of_reads es h_bounds (bundleValueAt b)
    (admissionCells st) fun u hu =>
      h_read u (mem_multiFrontierOf_of_admissionCells es st h_inj u hu)
  have h_next := (nextGovernance_congr (Governance.turnOf idx) st.action st.signer
    fun u hu => roomDatum_of_cellDatum (h_cells u (List.mem_cons_of_mem _ hu))).2 t h
  have h_unfold : derivedCellValue (bundleValueAt b) st idx plan t =
      (openedState (bundleValueAt b) (admissionCells st)).map fun es =>
        getCellValue { es with
          governance := (nextGovernance (Governance.turnOf idx) st.action st.signer
            es.governance).getD es.governance } t := by
    cases t <;> first | rfl | cases h_room
  rw [h_unfold, h_opened, Option.map_some, getCellValue_eq_value, getCellValue_eq_value,
    cellDatum_eq_roomDatum _ h_room, cellDatum_eq_roomDatum _ h_room]
  exact congrArg (some ·.value) h_next

/-- **And so does a swap cell.** -/
private theorem derivedSwapCell_of_reads (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (b : MultiBundle) (h_read : BundleReads H es st b)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId))
    (t : CellTag) (h_swap : t.isSwap = true) (h : t ∈ st.action.writeCells st.signer)
    (plan : List ((ResourceId × ActorId) × Nat)) :
    derivedCellValue (bundleValueAt b) st idx plan t
      = some (getCellValue (productionApplyBudget es st idx) t) := by
  obtain ⟨es', h_opened, h_cells⟩ := openedState_of_reads es h_bounds (bundleValueAt b)
    (admissionCells st) fun u hu =>
      h_read u (mem_multiFrontierOf_of_admissionCells es st h_inj u hu)
  have h_next := (nextSwaps_congr (Governance.turnOf idx) st.action st.signer
    fun u hu => h_cells u (List.mem_cons_of_mem _ hu)).2 t h
  have h_unfold : derivedCellValue (bundleValueAt b) st idx plan t =
      (openedState (bundleValueAt b) (admissionCells st)).map fun es =>
        getCellValue { es with
          swaps := (nextSwaps (Governance.turnOf idx) st.action st.signer es.base
            es.swaps).getD es.swaps } t := by
    cases t <;> first | rfl | cases h_swap
  rw [h_unfold, h_opened, Option.map_some, getCellValue_eq_value, getCellValue_eq_value,
    cellDatum_eq_swapDatum _ h_swap, cellDatum_eq_swapDatum _ h_swap]
  exact congrArg (some ·.value) h_next

/-- **And a deal's.** -/
private theorem derivedDealCell_of_reads (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (b : MultiBundle) (h_read : BundleReads H es st b)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId))
    (t : CellTag) (h_deal : t.isDeal = true) (h : t ∈ st.action.writeCells st.signer)
    (plan : List ((ResourceId × ActorId) × Nat)) :
    derivedCellValue (bundleValueAt b) st idx plan t
      = some (getCellValue (productionApplyBudget es st idx) t) := by
  obtain ⟨es', h_opened, h_cells⟩ := openedState_of_reads es h_bounds (bundleValueAt b)
    (admissionCells st) fun u hu =>
      h_read u (mem_multiFrontierOf_of_admissionCells es st h_inj u hu)
  have h_next := (nextDeals_congr (Governance.turnOf idx) st.action st.signer
    fun u hu => dealDatum_of_cellDatum (h_cells u (List.mem_cons_of_mem _ hu))).2 t h
  have h_unfold : derivedCellValue (bundleValueAt b) st idx plan t =
      (openedState (bundleValueAt b) (admissionCells st)).map fun es =>
        getCellValue { es with
          deals := (nextDeals (Governance.turnOf idx) st.action st.signer es.deals).getD
            es.deals } t := by
    cases t <;> first | rfl | cases h_deal
  rw [h_unfold, h_opened, Option.map_some, getCellValue_eq_value, getCellValue_eq_value,
    cellDatum_eq_dealDatum _ h_deal, cellDatum_eq_dealDatum _ h_deal]
  exact congrArg (some ·.value) h_next

/-- **The verifier's derived value is the post-state's value**, at
    every cell the step writes.

    §4 step 3's statement for the whole cell space: what an L1 computes
    from PROVEN pre-values and the action's own fields is byte-for-byte
    what the production advance leaves in the cell — with no access to
    the post-state anywhere in the derivation.

    `CanonicalBounds` supplies every width bound the decoders need.
    `KeyInjectiveOn` is needed to read the SIGNER's budget when the tag names
    someone else's, which requires knowing that it is on the frontier. -/
theorem derivedCellValue_of_reads (es : ExtendedState) (st : LedgerAction) (idx : Nat) (b : MultiBundle)
    (h_read : BundleReads H es st b) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId))
    (t : CellTag)
    (h_mem : t ∈ multiFrontierOf H st es.bridge.nextWdId)
    (h_w : t ∈ verifierWriteCells st es.bridge.nextWdId)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h_plan : plannedBalances (stateBalanceReader es) st.action st.signer = some plan) :
    derivedCellValue (bundleValueAt b) st idx plan t
      = some (getCellValue (productionApplyBudget es st idx) t) := by
  cases t with
  | balance r x =>
      rcases writeCells_of_mem_verifierWriteCells _ _ _ h_w (by simp) with h | ⟨h_eq, _⟩
      · show (plannedBalanceAt plan r x).map
              (fun v => ByteArray.mk (Encoding.encodeAmount v).toArray) = _
        rw [plannedBalanceAt_correct es st idx r x h plan h_plan]
        rfl
      · exact absurd h_eq (by simp)
  | nonce x =>
      rcases writeCells_of_mem_verifierWriteCells _ _ _ h_w (by simp) with h | ⟨h_eq, _⟩
      · have hx : x = st.signer := nonce_eq_signer _ _ _ h
        subst hx
        show (bundleValueAt b (.nonce st.signer)).bind (deriveNonceCellValue st) = _
        rw [h_read _ h_mem]
        exact deriveNonceCellValue_correct es st idx
          (expectsNonce_lt_of_canonicalBounds es st.signer h_bounds)
      · exact absurd h_eq (by simp)
  | budget target =>
      show ((bundleValueAt b (.budget st.signer)).bind fun signerValue =>
        (bundleValueAt b (.budget target)).bind fun targetValue =>
          deriveBudgetCellValue signerValue targetValue st target) = _
      rw [h_read _ (mem_multiFrontierOf_of_writeCells es st h_inj _ (budget_signer_mem _ _)),
        h_read _ h_mem, Option.bind_some, Option.bind_some]
      exact deriveBudgetCellValue_correct es st idx target h_bounds.budget_val
  | registry x =>
      rcases writeCells_of_mem_verifierWriteCells _ _ _ h_w (by simp) with h | ⟨h_eq, _⟩
      · obtain ⟨k, h_act⟩ := registry_cases _ _ _ h
        show (match st.action with
              | .replaceKey _ key      => some (deriveRegistryCellValue key)
              | _                      => none) = _
        rw [h_act]
        exact congrArg some
          (deriveRegistryCellValue_correct_replaceKey es st idx x k h_act)
      · exact absurd h_eq (by simp)
  | localPolicy x =>
      rcases writeCells_of_mem_verifierWriteCells _ _ _ h_w (by simp) with h | ⟨h_eq, _⟩
      · obtain ⟨hx, hcase⟩ := localPolicy_cases _ _ _ h
        subst hx
        rcases hcase with ⟨p, h_act⟩ | h_act
        · show (match st.action with
                | .declareLocalPolicy q => some (deriveDeclaredPolicyCellValue q)
                | .revokeLocalPolicy    => some deriveRevokedPolicyCellValue
                | _                     => none) = _
          rw [h_act]
          exact congrArg some (deriveDeclaredPolicyCellValue_correct es st idx p h_act)
        · show (match st.action with
                | .declareLocalPolicy q => some (deriveDeclaredPolicyCellValue q)
                | .revokeLocalPolicy    => some deriveRevokedPolicyCellValue
                | _                     => none) = _
          rw [h_act]
          exact congrArg some (deriveRevokedPolicyCellValue_correct es st idx h_act)
      · exact absurd h_eq (by simp)
  | bridgeConsumed d =>
      rcases writeCells_of_mem_verifierWriteCells _ _ _ h_w (by simp) with h | ⟨h_eq, _⟩
      · show (match st.action with
              | .deposit r _ amount _ =>
                some (deriveConsumedCellValue { resource := r, amount := amount })
              | .depositWithFee _ userAmount poolAmount _ _ =>
                some (deriveConsumedCellValue
                  { resource := 0, amount := userAmount + poolAmount })
              | _ => none) = _
        rcases bridgeConsumed_cases _ _ _ h with ⟨r, rcp, amt, h_act⟩ |
          ⟨rcp, ua, pa, sa, h_act⟩ <;>
        · rw [h_act]
          exact congrArg some
            (deriveConsumedCellValue_correct es st idx d _ (by rw [h_act]; rfl))
      · exact absurd h_eq (by simp)
  | bridgePending w =>
      rcases writeCells_of_mem_verifierWriteCells _ _ _ h_w (by simp) with h | ⟨h_eq, r, s, amt, rcp, maxFee, h_act⟩
      · exact absurd h (by
          have hr (a) := not_mem_roomAction_writeCells (t := .bridgePending w) st.signer a rfl nofun nofun
          have hs (a) := not_mem_swapAction_writeCells (t := .bridgePending w) st.signer a rfl nofun
          have hd (a) := not_mem_dealAction_writeCells (t := .bridgePending w) st.signer a rfl nofun
          cases st.action <;> simp [Action.writeCells, hr, hs, hd])
      · injection h_eq with hw
        subst hw
        show (match st.action with
              | .withdraw r' _ amount rcp' maxFee' =>
                some (derivePendingCellValue
                  { resource := r', recipient := rcp', amount := amount
                  , maxFee := maxFee', position := idx, wdId := es.bridge.nextWdId })
              | _ => none) = _
        rw [h_act]
        exact congrArg some (derivePendingCellValue_correct es st idx r s amt rcp maxFee h_act)
  | bridgeNextWdId =>
      rcases writeCells_of_mem_verifierWriteCells _ _ _ h_w (by simp) with h | ⟨h_eq, _⟩
      · obtain ⟨r, s, amt, rcp, maxFee, h_act⟩ := bridgeNextWdId_cases _ _ h
        show (bundleValueAt b .bridgeNextWdId).bind deriveCounterCellValue = _
        rw [h_read _ h_mem]
        exact deriveCounterCellValue_correct_nextWdId es st idx r s amt rcp maxFee h_act h_bounds.bs_nxt
      · exact absurd h_eq (by simp)
  | room _ | role _ _ | proposal _ _ | vote _ _ _ =>
      rcases writeCells_of_mem_verifierWriteCells _ _ _ h_w (by simp) with h | ⟨h_eq, _⟩
      · exact derivedRoomCell_of_reads es st idx b h_read h_bounds h_inj _ rfl h plan
      · exact absurd h_eq (by simp)
  | swapPool | swapRound _ | swapOrder _ _ _ =>
      rcases writeCells_of_mem_verifierWriteCells _ _ _ h_w (by simp) with h | ⟨h_eq, _⟩
      · exact derivedSwapCell_of_reads es st idx b h_read h_bounds h_inj _ rfl h plan
      · exact absurd h_eq (by simp)
  | juryPool _ | juryPlace _ _ | dealCount _ | deal _ | ballot _ _ =>
      rcases writeCells_of_mem_verifierWriteCells _ _ _ h_w (by simp) with h | ⟨h_eq, _⟩
      · exact derivedDealCell_of_reads es st idx b h_read h_bounds h_inj _ rfl h plan
      · exact absurd h_eq (by simp)

/-- **Every opened cell's post-value is the post-state's**: derived where
    the step writes the cell, and unmoved where it only reads it. -/
private theorem postCellValue_of_reads (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (b : MultiBundle) (h_adj : FaultProofAdjudicable st.action = true)
    (h_read : BundleReads H es st b) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId))
    (h_width : widthGate st es = true) (t : CellTag)
    (h_mem : t ∈ multiFrontierOf H st es.bridge.nextWdId)
    (plan : List ((ResourceId × ActorId) × Nat))
    (h_plan : plannedBalances (stateBalanceReader es) st.action st.signer = some plan) :
    postCellValue (bundleValueAt b) st idx es.bridge.nextWdId plan t
      = some (getCellValue (stepFunction es st idx) t) := by
  unfold postCellValue
  split
  · next h_w =>
    rw [stepFunction_of_width h_width]
    exact derivedCellValue_of_reads es st idx b h_read h_bounds h_inj t h_mem h_w plan h_plan
  · next h_w =>
    rw [h_read t h_mem, writeSetComplete_stepFunction es st idx t fun h => h_w
      (by rw [verifierWriteCells_eq_writeCellsAt es st h_adj]; exact h)]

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
  case deal a =>
    show ∃ plan, (match a.payment? signer with
      | some (r, payer, cs) => derivePayOutBalances (stateBalanceReader es) r payer cs
      | none => some []) = some plan
    split
    · exact ⟨_, derivePayOutBalances_correct ..⟩
    · exact ⟨_, rfl⟩
  -- The three-leg chained triple's guard is too wide for the sweep's
  -- `repeat' split` (its branch count is combinatorial in the alias
  -- conditions), so the `depositWithFee` arm splits ONCE on the guard
  -- and closes each side definitionally.
  case depositWithFee recipient userAmount poolAmount d sa =>
    show ∃ plan, deriveDepositWithFeeBalances (stateBalanceReader es) 0 recipient
        Bridge.gasPoolActor userAmount poolAmount sa Bridge.ammReserveActor = some plan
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
      deriveWithdrawBalance] <;>
    (repeat' split) <;> simp_all

/-- A list whose every cell has an answer maps to the answers. -/
private theorem mapM_eq_openedOf (f : CellTag → Option ByteArray) (es : ExtendedState)
    (ts : List CellTag) (h : ∀ t ∈ ts, f t = some (getCellValue es t)) :
    ts.mapM (fun t => (f t).map (openedAt H t)) = some (openedOf H es ts) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rw [List.mapM_cons, h t List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    rfl

/-- A bundle that carries the state's withdrawal counter reads it. -/
private theorem bundleNextWdId_of_read (es : ExtendedState) (b : MultiBundle)
    (h_v : bundleValueAt b .bridgeNextWdId = some (getCellValue es .bridgeNextWdId))
    (h_fits : es.bridge.nextWdId < 256 ^ 8) : bundleNextWdId b = es.bridge.nextWdId := by
  unfold bundleNextWdId
  rw [h_v, getCellValue_bridgeNextWdId, Option.bind_some, decodeNatCellValue_natCellValue _ h_fits]
  rfl

/-- A bundle that carries the state's withdrawal counter wherever the
    action writes it names the cells the state's counter does: a
    `withdraw` writes the counter, and no other action's cells depend on
    it. -/
private theorem verifierWriteCells_bundleNextWdId (es : ExtendedState) (st : LedgerAction)
    (b : MultiBundle) (h_bounds : ExtendedState.CanonicalBounds es)
    (h : .bridgeNextWdId ∈ st.action.writeCells st.signer →
      bundleValueAt b .bridgeNextWdId = some (getCellValue es .bridgeNextWdId)) :
    verifierWriteCells st (bundleNextWdId b)
      = verifierWriteCells st es.bridge.nextWdId := by
  cases h_act : st.action with
  | withdraw r s amt rcp maxFee =>
      rw [bundleNextWdId_of_read es b (h (by rw [h_act]; simp [Action.writeCells])) h_bounds.bs_nxt]
  | _ => simp [verifierWriteCells, h_act]

/-- The cells such a bundle opens are likewise the state's. -/
private theorem verifierCells_bundleNextWdId (es : ExtendedState) (st : LedgerAction)
    (b : MultiBundle) (h_bounds : ExtendedState.CanonicalBounds es)
    (h : .bridgeNextWdId ∈ st.action.writeCells st.signer →
      bundleValueAt b .bridgeNextWdId = some (getCellValue es .bridgeNextWdId)) :
    verifierCells st (bundleNextWdId b)
      = verifierCells st es.bridge.nextWdId :=
  congrArg (· ++ _) (verifierWriteCells_bundleNextWdId es st b h_bounds h)

/-! ## An accepted bundle reads the state

The converse of `bundleReads_stepMultiBundle`, for a bundle nobody
vouches for.  A bundle whose claims walk to the state's root opened
every cell to what the tree holds, so its values are the state's.  This
is the one place the argument needs the hash not to collide. -/

/-- A counter read from a bundle fits the 8-byte head it was read
    from. -/
theorem bundleNextWdId_lt (b : MultiBundle) : bundleNextWdId b < 256 ^ 8 := by
  unfold bundleNextWdId
  cases h : (bundleValueAt b .bridgeNextWdId).bind decodeNatCellValue with
  | none => decide
  | some n =>
    obtain ⟨v, -, hv⟩ := Option.bind_eq_some_iff.mp h
    exact decodeNatCellValue_lt hv

/-- What the bundle claims at the cells `ts`, as the walk consumes it. -/
def claimedOpenings (H : ByteArray → ByteArray) (b : MultiBundle) (ts : List CellTag) :
    List OpenedCell :=
  ts.map fun t => openedAt H t ((bundleValueAt b t).getD .empty)

/-- A bundle with a value for every cell claims those openings. -/
private theorem mapM_claimed (b : MultiBundle) : ∀ (ts : List CellTag) (pre : List OpenedCell),
    ts.mapM (fun t => (bundleValueAt b t).map (openedAt H t)) = some pre →
    pre = claimedOpenings H b ts ∧ ∀ t ∈ ts, ∃ v, bundleValueAt b t = some v
  | [], pre, h => by cases h; exact ⟨rfl, by simp⟩
  | t :: ts, pre, h => by
    rw [List.mapM_cons] at h
    match h_v : bundleValueAt b t, h_r : ts.mapM (fun t => (bundleValueAt b t).map (openedAt H t)),
        h with
    | none,   _,        h => simp at h
    | some v, none,     h => simp at h
    | some v, some pre', h =>
      obtain ⟨rfl, h_all⟩ := mapM_claimed b ts pre' h_r
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at h
      subst h
      refine ⟨by simp [claimedOpenings, h_v], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨v, h_v⟩
      · exact h_all u hu

/-- A bundle of the right shape has a value for every cell, and its claims
    walk to the root. -/
private theorem claims_of_shapeOk {root : StateCommit} {st : LedgerAction}
    {b : MultiBundle} (h : bundleShapeOk H root st b = true) :
    b.proof.root H true (claimedOpenings H b (multiFrontierOf H st (bundleNextWdId b)))
        = some root ∧
      ∀ t ∈ multiFrontierOf H st (bundleNextWdId b), ∃ v, bundleValueAt b t = some v := by
  have h_open := (Bool.and_eq_true_iff.mp h).2
  split at h_open
  · cases h_open
  · next pre h_pre =>
    obtain ⟨rfl, h_all⟩ := mapM_claimed b _ _ h_pre
    exact ⟨beq_iff_eq.mp h_open, h_all⟩

/-- The cells whose keys a step's adjudication tells apart: the ones the
    step writes and the ones the pre-state holds. -/
def stepCells (es : ExtendedState) (st : LedgerAction) (nextWdId : Nat) : List CellTag :=
  verifierCells st nextWdId ++ stateCellTags es

/-- **Every string whose collision could move the verdict** on bundle `b`:
    what its proof hashes, the responder's siblings included, what the
    pre-state's tree hashes, the cell keys, and the claimed and true
    values of the cells the step writes. -/
def verifierPreimages (H : ByteArray → ByteArray) (es : ExtendedState) (st : LedgerAction)
    (b : MultiBundle) : List ByteArray :=
  let ts := multiFrontierOf H st (bundleNextWdId b)
  b.proof.preimages H (claimedOpenings H b ts) ++
    smtPreimages H smtDepth (stateCellEntries H es) ++
    (stepCells es st (bundleNextWdId b)).map cellKeyPreimage ++
    ts.flatMap fun t => [(bundleValueAt b t).getD .empty, getCellValue es t]

/-- The keys of the cells a representable action writes fit the key
    layout. -/
private theorem verifierCells_keyBounded (st : LedgerAction) (n : Nat)
    (h_action : Action.fieldsBounded st.action) (h_n : n < 256 ^ 8) :
    ∀ t ∈ verifierCells st n, t.KeyBounded := by
  have wide {d : Nat} (h : d < 256 ^ 8) : d < 256 ^ 32 := Nat.lt_of_lt_of_le h (by decide)
  intro t ht
  refine CellTag.keyBounded_of_bridge (fun d he => wide ?_) (fun w he => wide ?_) <;> subst he
  · have hr (a) := not_mem_roomAction_writeCells (t := .bridgeConsumed d) st.signer a rfl nofun nofun
    have hr' (a) := not_mem_roomAction_readCells (t := .bridgeConsumed d) st.signer a rfl nofun
    have hs (a) := not_mem_swapAction_writeCells (t := .bridgeConsumed d) st.signer a rfl nofun
    have hs' (a) := not_mem_swapAction_readCells (t := .bridgeConsumed d) a nofun
    have hd (a) := not_mem_dealAction_writeCells (t := .bridgeConsumed d) st.signer a rfl nofun
    have hd' (a) := not_mem_dealAction_readCells (t := .bridgeConsumed d) a rfl
    cases h_act : st.action <;> simp_all only [verifierCells, verifierWriteCells, Action.writeCells,
      Action.readCells, Action.fieldsBounded, List.mem_append, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, or_false, false_or, CellTag.bridgeConsumed.injEq]
  · have hr (a) := not_mem_roomAction_writeCells (t := .bridgePending w) st.signer a rfl nofun nofun
    have hr' (a) := not_mem_roomAction_readCells (t := .bridgePending w) st.signer a rfl nofun
    have hs (a) := not_mem_swapAction_writeCells (t := .bridgePending w) st.signer a rfl nofun
    have hs' (a) := not_mem_swapAction_readCells (t := .bridgePending w) a nofun
    have hd (a) := not_mem_dealAction_writeCells (t := .bridgePending w) st.signer a rfl nofun
    have hd' (a) := not_mem_dealAction_readCells (t := .bridgePending w) a rfl
    cases h_act : st.action <;> simp_all only [verifierCells, verifierWriteCells, Action.writeCells,
      Action.readCells, List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false,
      false_or, CellTag.bridgePending.injEq]

/-- **The step's cells have distinct keys.** -/
theorem stepCells_keyInjective (es : ExtendedState) (st : LedgerAction) (n : Nat)
    (h_wf : StateCellsWellFormed es) (h_action : Action.fieldsBounded st.action)
    (h_n : n < 256 ^ 8)
    (h_cf : CollisionFreeOn ((stepCells es st n).map cellKeyPreimage) H) :
    KeyInjectiveOn H (stepCells es st n) :=
  keyInjectiveOn_of_collisionFree _ h_cf fun t ht => (List.mem_append.mp ht).elim
    (verifierCells_keyBounded _ _ h_action h_n t) (h_wf t)

/-- The key pre-images are among those a verdict depends on. -/
theorem collisionFreeOn_stepCells {es : ExtendedState} {st : LedgerAction}
    {b : MultiBundle} (h_cf : CollisionFreeOn (verifierPreimages H es st b) (cutHash H)) :
    CollisionFreeOn ((stepCells es st (bundleNextWdId b)).map cellKeyPreimage) H :=
  (collisionFreeOn_of_cutHash h_cf).mono fun _ hx => by
    simp only [verifierPreimages, List.mem_append]; exact .inl (.inr hx)

/-- So are the proof's and the pre-state tree's. -/
private theorem collisionFreeOn_walk {es : ExtendedState} {st : LedgerAction}
    {b : MultiBundle} (h_cf : CollisionFreeOn (verifierPreimages H es st b) (cutHash H)) :
    CollisionFreeOn (b.proof.preimages H (claimedOpenings H b
        (multiFrontierOf H st (bundleNextWdId b))) ++
      smtPreimages H smtDepth (stateCellEntries H es)) (cutHash H) :=
  h_cf.mono fun _ hx => by
    simp only [verifierPreimages, List.mem_append] at hx ⊢; exact .inl (.inl hx)

/-- The pre-state's entries are separated once its cells have distinct
    keys. -/
theorem stateCellEntries_distinct (hH : Hash32 H) {es : ExtendedState}
    {st : LedgerAction} {n : Nat} (h_inj : KeyInjectiveOn H (stepCells es st n)) :
    BitsDistinctBelow smtDepth (stateCellEntries H es) :=
  stateCellEntries_bitsDistinct_of_live hH es fun t u h_t h_u =>
    h_inj t (List.mem_append_right _ (mem_stateCellTags_of_live es t h_t))
      u (List.mem_append_right _ (mem_stateCellTags_of_live es u h_u))

/-- **A bundle that opens against the state's root reads the state**,
    whoever built it; its counter included, so the cells it was asked for
    are the ones the step writes. -/
theorem bundleReads_of_shapeOk (hH : Hash32 H) (es : ExtendedState) (st : LedgerAction)
    (b : MultiBundle) (h_wf : StateCellsWellFormed es)
    (h_bounds : ExtendedState.CanonicalBounds es) (h_action : Action.fieldsBounded st.action)
    (h_cf : CollisionFreeOn (verifierPreimages H es st b) (cutHash H))
    (h_ok : bundleShapeOk H (commitExtendedStateWith H es) st b = true) :
    verifierCells st (bundleNextWdId b)
        = verifierCells st es.bridge.nextWdId ∧
      BundleReads H es st b := by
  obtain ⟨h_root, h_all⟩ := claims_of_shapeOk h_ok
  have h_inj := stepCells_keyInjective es st _ h_wf h_action (bundleNextWdId_lt b)
    (collisionFreeOn_stepCells h_cf)
  -- The walk opened every claimed cell to what the tree holds.
  have h_reads : ∀ t ∈ multiFrontierOf H st (bundleNextWdId b),
      bundleValueAt b t = some (getCellValue es t) := by
    intro t ht
    obtain ⟨v, h_v⟩ := h_all t ht
    have h_o := (SmtMultiProof.opens_of_root hH h_root (stateCellEntries_distinct hH h_inj)
      (fun o ho => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp ho; exact smtCellKey_size hH u)
      (stateCellEntries_key_size hH es) (collisionFreeOn_walk h_cf)).1 (openedAt H t v)
      (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, by rw [h_v]; rfl⟩))
    rw [h_v, opens_getCellValue es t v (fun u h_u h_key =>
        h_inj u (List.mem_append_right _ (mem_stateCellTags_of_live es u h_u))
          t (List.mem_append_left _ (mem_frontierOf _ t ht)) h_key)
      ((collisionFreeOn_of_cutHash h_cf).mono fun x hx => by
        simp only [verifierPreimages, List.mem_append, List.mem_flatMap]
        exact .inr ⟨t, ht, by rwa [h_v]⟩) h_o]
  -- The counter is one of those cells wherever the cell list reads it.
  have h_src := verifierCells_bundleNextWdId es st b h_bounds fun h_mem =>
    h_reads _ (mem_frontierOf_of_mem _ (h_inj.mono fun _ => List.mem_append_left _) _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ h_mem))))
  refine ⟨h_src, ?_⟩
  unfold BundleReads multiFrontierOf
  rw [← h_src]
  exact h_reads

/-! ## The verifier's answer -/

/-- **On a bundle that reads the state, the width gate answers as the
    runtime's does.** -/
private theorem bundleWidthGate_of_reads (es : ExtendedState) (st : LedgerAction)
    (b : MultiBundle) (h_read : BundleReads H es st b)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId)) :
    bundleWidthGate st b = widthGate st es := by
  have h_mem {t : CellTag} (h : t ∈ st.action.writeCells st.signer) :
      bundleValueAt b t = some (getCellValue es t) :=
    h_read t (mem_multiFrontierOf_of_writeCells es st h_inj t h)
  -- The counter is read by a withdrawal alone, which opens it.
  have h_id : withdrawalIdFits st.action (bundleNextWdId b)
      = withdrawalIdFits st.action es.bridge.nextWdId := by
    cases h_act : st.action with
    | withdraw r s amt rcp maxFee =>
      rw [h_act] at h_mem
      have h_v : bundleValueAt b .bridgeNextWdId = some (getCellValue es .bridgeNextWdId) :=
        h_mem (by simp [Action.writeCells])
      rw [bundleNextWdId_of_read es b h_v h_bounds.bs_nxt]
    | _ => rfl
  have h_budget {x : ActorId}
      (h : CellTag.budget x ∈ multiFrontierOf H st es.bridge.nextWdId) :
      ((bundleValueAt b (.budget x)).bind decodeNatCellValue).getD 0 = es.budgets.balance x := by
    rw [h_read _ h, getCellValue_budget, Option.bind_some,
      decodeNatCellValue_natCellValue _ (h_bounds.budget_val x), Option.getD_some]
  -- The budgets it reads, the credited actor's and the poster's, are written.
  have h_credit := budgetCreditFits_congr (st := st)
    (f := fun x => ((bundleValueAt b (.budget x)).bind decodeNatCellValue).getD 0)
    (fun _ _ h_c => h_budget (mem_multiFrontierOf_of_writeCells es st h_inj _
      (mem_writeCells_budget_credited _ _ _ _ h_c)))
    (h_budget (mem_multiFrontierOf_of_admissionCells es st h_inj _ List.mem_cons_self))
  unfold bundleWidthGate widthGate widthGateAt
  rw [h_id, h_credit]

/-- **On a bundle that reads the state, the verifier walks the
    post-state's own values.**  No derivation refuses. -/
private theorem verifierPostRootMultiWith_of_reads (es : ExtendedState) (st : LedgerAction)
    (idx : Nat) (b : MultiBundle) (root : StateCommit)
    (h_adj : FaultProofAdjudicable st.action = true)
    (h_ok : bundleShapeOk H root st b = true)
    (h_read : BundleReads H es st b) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId))
    (h_width : widthGate st es = true) :
    verifierPostRootMultiWith H root st idx b
      = b.proof.root H false (openedOf H (stepFunction es st idx)
          (multiFrontierOf H st es.bridge.nextWdId)) := by
  obtain ⟨plan, h_plan⟩ := plannedBalances_stateBalanceReader_isSome es st.action st.signer
  have h_cells := verifierCells_bundleNextWdId es st b h_bounds fun h =>
    h_read _ (mem_multiFrontierOf_of_writeCells es st h_inj _ h)
  have h_id : ∀ plan t, postCellValue (bundleValueAt b) st idx (bundleNextWdId b)
      plan t = postCellValue (bundleValueAt b) st idx es.bridge.nextWdId plan t := by
    intro plan t
    unfold postCellValue
    rw [verifierWriteCells_bundleNextWdId es st b h_bounds fun h =>
      h_read _ (mem_multiFrontierOf_of_writeCells es st h_inj _ h)]
  have h_ts : multiFrontierOf H st (bundleNextWdId b)
      = multiFrontierOf H st es.bridge.nextWdId :=
    congrArg (frontierOf H) h_cells
  unfold verifierPostRootMultiWith
  simp only [h_ts, h_id, h_adj, h_ok, Bool.and_self, ite_true,
    bundleWidthGate_of_reads es st b h_read h_bounds h_inj, h_width, Bool.not_true,
    Bool.false_eq_true, ite_false, plannedBalances_of_reads es st b h_read h_bounds h_inj, h_plan,
    mapM_eq_openedOf _ (stepFunction es st idx) _ (fun t ht =>
      postCellValue_of_reads es st idx b h_adj h_read h_bounds h_inj h_width t ht plan h_plan),
    Option.bind_eq_bind, Option.bind_some]

/-- **On a bundle that reads the state, a crossing action leaves the
    root alone**, and the step leaves the state alone. -/
private theorem verifierPostRootMultiWith_of_crossing (es : ExtendedState) (st : LedgerAction)
    (idx : Nat) (b : MultiBundle)
    (h_adj : FaultProofAdjudicable st.action = true)
    (h_ok : bundleShapeOk H (commitExtendedStateWith H es) st b = true)
    (h_read : BundleReads H es st b) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId))
    (h_width : widthGate st es = false) :
    verifierPostRootMultiWith H (commitExtendedStateWith H es) st idx b
      = some (commitExtendedStateWith H (stepFunction es st idx)) := by
  unfold verifierPostRootMultiWith
  rw [stepFunction_of_crossing h_width]
  simp only [h_adj, h_ok, Bool.and_self, ite_true,
    bundleWidthGate_of_reads es st b h_read h_bounds h_inj, h_width, Bool.not_false,
    Option.bind_eq_bind]
  rfl

/-- The step moves no cell off its frontier. -/
theorem stepFunction_off_frontier (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (h_adj : FaultProofAdjudicable st.action = true)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId))
    (t : CellTag) (ht : t ∉ multiFrontierOf H st es.bridge.nextWdId) :
    getCellValue (stepFunction es st idx) t = getCellValue es t :=
  writeSetComplete_stepFunction es st idx t fun h_w => ht (mem_frontierOf_of_mem _ h_inj t
    (List.mem_append_left _
      (by rw [verifierWriteCells_eq_writeCellsAt es st h_adj]; exact h_w)))

/-- A cell the step's post-state holds is one it wrote or one the
    pre-state held. -/
theorem mem_stepCells_of_live (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (h_adj : FaultProofAdjudicable st.action = true)
    (h_inj : KeyInjectiveOn H (verifierCells st es.bridge.nextWdId))
    (u : CellTag) (h : getCellValue (stepFunction es st idx) u ≠ canonicalAbsentValue u) :
    u ∈ stepCells es st es.bridge.nextWdId := by
  by_cases hu : u ∈ multiFrontierOf H st es.bridge.nextWdId
  · exact List.mem_append_left _ (mem_frontierOf _ u hu)
  · rw [stepFunction_off_frontier es st idx h_adj h_inj u hu] at h
    exact List.mem_append_right _ (mem_stateCellTags_of_live es u h)

/-- **What an opening bundle earns is the true post-root.**  Soundness and
    the refusal characterisation are both read off this. -/
private theorem verifierPostRootMultiWith_of_shapeOk (hH : Hash32 H) (es : ExtendedState)
    (st : LedgerAction) (idx : Nat) (b : MultiBundle) (h_wf : StateCellsWellFormed es)
    (h_bounds : ExtendedState.CanonicalBounds es) (h_action : Action.fieldsBounded st.action)
    (h_cf : CollisionFreeOn (verifierPreimages H es st b) (cutHash H))
    (h_adj : FaultProofAdjudicable st.action = true)
    (h_ok : bundleShapeOk H (commitExtendedStateWith H es) st b = true) :
    verifierPostRootMultiWith H (commitExtendedStateWith H es) st idx b
      = some (commitExtendedStateWith H (stepFunction es st idx)) := by
  obtain ⟨h_src, h_read⟩ := bundleReads_of_shapeOk hH es st b h_wf h_bounds h_action h_cf h_ok
  have h_inj := stepCells_keyInjective es st _ h_wf h_action (bundleNextWdId_lt b)
    (collisionFreeOn_stepCells h_cf)
  have h_ts : multiFrontierOf H st (bundleNextWdId b)
      = multiFrontierOf H st es.bridge.nextWdId := congrArg (frontierOf H) h_src
  have h_claims : claimedOpenings H b (multiFrontierOf H st (bundleNextWdId b))
      = openedOf H es (multiFrontierOf H st es.bridge.nextWdId) := by
    rw [h_ts]
    exact List.map_congr_left fun t ht => by rw [h_read t ht]; rfl
  have h_root := (claims_of_shapeOk h_ok).1
  have h_walk := collisionFreeOn_walk h_cf
  rw [h_claims] at h_root h_walk
  unfold stepCells at h_inj
  rw [h_src] at h_inj
  have h_writes := h_inj.mono fun _ => List.mem_append_left (stateCellTags es)
  have h_live := mem_stepCells_of_live es st idx h_adj h_writes
  cases h_width : widthGate st es with
  | false =>
    exact verifierPostRootMultiWith_of_crossing es st idx b h_adj h_ok h_read h_bounds h_writes
      h_width
  | true =>
  rw [verifierPostRootMultiWith_of_reads es st idx b _ h_adj h_ok h_read h_bounds h_writes
    h_width]
  exact SmtMultiProof.root_of_agree hH h_root
    (fun h => frontierOf_cons_ne_nil _ _ (List.map_eq_nil_iff.mp h))
    (stateCellEntries_distinct hH h_inj)
    (stateCellEntries_bitsDistinct_of_live hH _ fun t u h_t h_u =>
      h_inj t (h_live t h_t) u (h_live u h_u))
    (openedOf_key_size hH es _) (stateCellEntries_key_size hH es)
    (stateCellEntries_key_size hH _)
    ((openedOf_keys_eq _ _).trans (openedOf_keys_eq _ _).symm)
    (opens_openedOf _ _ fun t ht u h_u h_key => h_inj u (h_live u h_u) t
      (List.mem_append_left _ (mem_frontierOf _ t ht)) h_key)
    (agreeOffOpened_openedOf es _ _ (stepFunction_off_frontier es st idx h_adj h_writes)) h_walk

/-- **Verifier soundness.**  Whatever bundle a responder submits, if the
    verifier accepts it against the true pre-root, the root it returns is
    the root of the state the step really leaves.

    The bundle is arbitrary, and `verifierPreimages` names the
    responder's own strings: accepting a false root exhibits a collision
    inside that finite set.  The action is arbitrary too: one whose fields
    no encoding carries is a no-op on both sides. -/
@[headline "M" "Verifier soundness"]
theorem verifierPostRootMulti_sound (hH : Hash32 H) (es : ExtendedState) (st : LedgerAction)
    (idx : Nat) (b : MultiBundle) (r : StateCommit) (h_wf : StateCellsWellFormed es)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (verifierPreimages H es st b) (cutHash H))
    (h : verifierPostRootMultiWith H (commitExtendedStateWith H es) st idx b
      = some r) :
    r = commitExtendedStateWith H (stepFunction es st idx) := by
  by_cases h_ok : (FaultProofAdjudicable st.action &&
      bundleShapeOk H (commitExtendedStateWith H es) st b) = true
  · by_cases h_action : Action.fieldsBounded st.action
    case neg =>
      rw [stepFunction_of_crossing (by simp [widthGate, widthGateAt, h_action])]
      unfold verifierPostRootMultiWith at h
      rw [ite_eq_left h_ok] at h
      simp only [bundleWidthGate, widthGateAt, h_action, decide_false, Bool.false_and,
        Bool.not_false, ite_true] at h
      exact (Option.some.inj h).symm
    obtain ⟨h_adj, h_shape⟩ := Bool.and_eq_true_iff.mp h_ok
    rw [verifierPostRootMultiWith_of_shapeOk hH es st idx b h_wf h_bounds h_action h_cf h_adj
      h_shape] at h
    exact (Option.some.inj h).symm
  · unfold verifierPostRootMultiWith at h
    rw [ite_eq_right h_ok] at h
    cases h

/-- **The verifier refuses exactly what it should**: an action the fault
    proof does not adjudicate, or a bundle that does not open the step's
    cells against the pre-root.  No value a well-shaped bundle carries
    can make a derivation or the second walk refuse. -/
@[headline "M" "Refusal means a bad bundle"]
theorem verifierPostRootMulti_eq_none_iff (hH : Hash32 H) (es : ExtendedState)
    (st : LedgerAction) (idx : Nat) (b : MultiBundle) (h_wf : StateCellsWellFormed es)
    (h_bounds : ExtendedState.CanonicalBounds es) (h_action : Action.fieldsBounded st.action)
    (h_cf : CollisionFreeOn (verifierPreimages H es st b) (cutHash H)) :
    verifierPostRootMultiWith H (commitExtendedStateWith H es) st idx b = none ↔
      FaultProofAdjudicable st.action = false ∨
        bundleShapeOk H (commitExtendedStateWith H es) st b = false := by
  constructor
  · intro h
    refine Classical.byContradiction fun h_c => ?_
    simp only [not_or, Bool.not_eq_false] at h_c
    rw [verifierPostRootMultiWith_of_shapeOk hH es st idx b h_wf h_bounds h_action h_cf h_c.1
      h_c.2] at h
    cases h
  · intro h
    unfold verifierPostRootMultiWith
    rcases h with h | h <;> simp [h]

/-! ## The honest bundle is accepted -/

/-- **Verifier completeness.**  The honest bundle for an adjudicable step
    is accepted, at the root the sequencer published.

    Only the cell keys need to be collision-free: the honest walk lands
    where it should under any 32-byte hash. -/
@[headline "M" "Verifier completeness"]
theorem verifierPostRootMulti_complete (hH : Hash32 H) (es : ExtendedState) (st : LedgerAction)
    (idx : Nat) (h_adj : FaultProofAdjudicable st.action = true)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_action : Action.fieldsBounded st.action)
    (h_cf : CollisionFreeOn ((stepCells es st es.bridge.nextWdId).map cellKeyPreimage) H) :
    verifierPostRootMultiWith H (commitExtendedStateWith H es) st idx
        (stepMultiBundleWith H es st)
      = some (commitExtendedStateWith H (stepFunction es st idx)) := by
  have h_inj := stepCells_keyInjective es st _ h_wf h_action h_bounds.bs_nxt h_cf
  have h_writes := h_inj.mono fun _ => List.mem_append_left (stateCellTags es)
  have h_read : BundleReads H es st (stepMultiBundleWith H es st) :=
    bundleReads_stepMultiBundle es st
  have h_src := verifierCells_bundleNextWdId es st _ h_bounds fun h =>
    h_read _ (mem_multiFrontierOf_of_writeCells es st h_writes _ h)
  have h_ne : multiFrontierOf H st es.bridge.nextWdId ≠ [] :=
    frontierOf_cons_ne_nil _ _
  have h_nodup := frontierOf_keys_nodup hH
    (verifierCells st es.bridge.nextWdId)
  have h_live := mem_stepCells_of_live es st idx h_adj h_writes
  have h_de := stateCellEntries_distinct hH h_inj
  have h_ok : bundleShapeOk H (commitExtendedStateWith H es) st
      (stepMultiBundleWith H es st) = true := by
    have h_fst : (stepMultiBundleWith H es st).cells.map Prod.fst
        = multiFrontierOf H st es.bridge.nextWdId := by
      simp [stepMultiBundleWith, Function.comp_def]
    have h_pre := mapM_eq_openedOf (H := H) _ es _ h_read
    unfold bundleShapeOk
    simp only [h_src, h_fst]
    unfold multiFrontierOf at h_pre
    rw [h_pre]
    refine Bool.and_eq_true_iff.mpr ⟨frontierShapeOk_frontierOf hH _, beq_iff_eq.mpr ?_⟩
    exact multiFold_eq_commit_pre hH es _ h_ne h_de (fun t ht u h_u h_key =>
      h_inj u (List.mem_append_right _ (mem_stateCellTags_of_live es u h_u))
        t (List.mem_append_left _ (mem_frontierOf _ t ht)) h_key) h_nodup
  cases h_width : widthGate st es with
  | false =>
    exact verifierPostRootMultiWith_of_crossing es st idx _ h_adj h_ok h_read h_bounds h_writes
      h_width
  | true =>
  rw [verifierPostRootMultiWith_of_reads es st idx _ _ h_adj h_ok h_read h_bounds h_writes
    h_width]
  exact multiFold_eq_commit_post hH es _ _ h_ne
    (stepFunction_off_frontier es st idx h_adj h_writes) h_de
    (stateCellEntries_bitsDistinct_of_live hH _ fun t u h_t h_u =>
      h_inj t (h_live t h_t) u (h_live u h_u))
    (fun t ht u h_u h_key => h_inj u (h_live u h_u) t
      (List.mem_append_left _ (mem_frontierOf _ t ht)) h_key) h_nodup

/-- The post-state root the multiproof verifier reaches for an honest
    step; `none` if it refuses. -/
def stepMultiPostRoot (es : ExtendedState) (st : LedgerAction) (idx : Nat) :
    Option StateCommit :=
  verifierPostRootMulti (commitExtendedState es) st idx (stepMultiBundle es st)

end FaultProof
end LegalKernel
