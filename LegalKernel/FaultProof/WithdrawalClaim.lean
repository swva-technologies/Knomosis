-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.MultiProof
import LegalKernel.FaultProof.StateCellsInjective
import LegalKernel.FaultProof.CanonicalBounds
import LegalKernel.Encoding.BridgeInjective

/-!
# What L1 pays a withdrawal against (Genesis Plan §15D.4)

A withdrawal is a cell of the state, `bridgePending id`, so the state root
that settles a period says which withdrawals there are.  Whoever wants one
paid shows its record and a proof of that one cell.  `KnomosisBridge` makes
the check `withdrawalOpens` against a settled root and pays each record once.

`withdrawal_claim_sound` says that a record which passes is a withdrawal of
the ledger, exactly as it was made; `withdrawal_claim_complete` that every
pending one passes.  With `ClaimChain.settled_root_true`, the root is the
ledger's own.
-/

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority LegalKernel.Bridge

variable {H : ByteArray → ByteArray}

/-- Whether the state under `root` has the withdrawal `wd`, by the proof
    `p`.  The record names its own cell. -/
def withdrawalOpens (H : ByteArray → ByteArray) (root : StateCommit) (wd : PendingWithdrawal)
    (p : SmtMultiProof) : Bool :=
  verifyStateCell H root (.bridgePending wd.wdId) (withdrawalCellValue wd) p

/-- Whether L1's integer types hold the record.  Whatever is shown to the
    contract is one of these. -/
def WithdrawalFits (wd : PendingWithdrawal) : Prop :=
  wd.amount < 256 ^ 32 ∧ wd.maxFee < 256 ^ 32 ∧ wd.position < 256 ^ 8 ∧ wd.wdId < 256 ^ 8

/-- The cells whose keys the check tells apart: the record's and those of
    the state. -/
def withdrawalCells (es : ExtendedState) (wd : PendingWithdrawal) : List CellTag :=
  .bridgePending wd.wdId :: stateCellTags es

/-- Every string whose collision could let a false withdrawal through. -/
def withdrawalPreimages (H : ByteArray → ByteArray) (es : ExtendedState) (wd : PendingWithdrawal)
    (p : SmtMultiProof) : List ByteArray :=
  let t := CellTag.bridgePending wd.wdId
  (withdrawalCellValue wd :: getCellValue es t ::
      (p.preimages H [openedAt H t (withdrawalCellValue wd)] ++
        smtPreimages H smtDepth (stateCellEntries H es))) ++
    (withdrawalCells es wd).map cellKeyPreimage

/-- The keys of `ts` and of the state are told apart, once no two of their
    pre-images collide. -/
theorem keyInjective_shown {es : ExtendedState} {ts : List CellTag}
    (h_wf : StateCellsWellFormed es) (h_ts : ∀ t ∈ ts, t.KeyBounded)
    (h_cf : CollisionFreeOn ((ts ++ stateCellTags es).map cellKeyPreimage) H) :
    KeyInjectiveOn H (ts ++ stateCellTags es) :=
  keyInjectiveOn_of_collisionFree _ h_cf fun t ht => (List.mem_append.mp ht).elim (h_ts t) (h_wf t)

/-- What the two lemmas about one cell ask of the state. -/
theorem separated_shown (hH : Hash32 H) {es : ExtendedState} {ts : List CellTag}
    (h_inj : KeyInjectiveOn H (ts ++ stateCellTags es)) :
    BitsDistinctBelow smtDepth (stateCellEntries H es) ∧
      ∀ t ∈ ts, ∀ u, getCellValue es u ≠ canonicalAbsentValue u →
        smtCellKey H u = smtCellKey H t → u = t := by
  have live u (h : getCellValue es u ≠ canonicalAbsentValue u) : u ∈ ts ++ stateCellTags es :=
    List.mem_append_right _ (mem_stateCellTags_of_live es u h)
  exact ⟨stateCellEntries_bitsDistinct_of_live hH es fun t u ht hu =>
      h_inj t (live t ht) u (live u hu),
    fun t ht u hu => h_inj u (live u hu) t (List.mem_append_left _ ht)⟩

/-- The key of a withdrawal's cell fits. -/
private theorem pending_keyBounded {id : WithdrawalId} (h_id : id < 256 ^ 8) :
    ∀ t ∈ [CellTag.bridgePending id], t.KeyBounded := fun _ ht =>
  List.mem_singleton.mp ht ▸ ⟨Nat.lt_of_lt_of_le h_id (by decide), Nat.pow_pos (by decide)⟩

/-- **L1 pays only withdrawals of the ledger.**  If a record passes the
    check against a state's root, the state has exactly that withdrawal,
    whoever built the proof. -/
@[headline "BF" "L1 pays only withdrawals of the ledger"]
theorem withdrawal_claim_sound (hH : Hash32 H) (es : ExtendedState) (wd : PendingWithdrawal)
    (p : SmtMultiProof) (h_wf : StateCellsWellFormed es)
    (h_bounds : ExtendedState.CanonicalBounds es) (h_fits : WithdrawalFits wd)
    (h_cf : CollisionFreeOn (withdrawalPreimages H es wd p) (cutHash H))
    (h : withdrawalOpens H (commitExtendedStateWith H es) wd p = true) :
    es.bridge.pending[wd.wdId]? = some wd := by
  obtain ⟨h_distinct, h_key⟩ := separated_shown hH
    (keyInjective_shown h_wf (pending_keyBounded h_fits.2.2.2)
      ((collisionFreeOn_of_cutHash h_cf).mono fun _ hx => List.mem_append_right _ hx))
  have h_eq := verifyStateCell_sound hH es _ _ p h_distinct (h_key _ (List.mem_singleton_self _))
    (h_cf.mono fun _ hx => List.mem_append_left _ hx) h
  rw [getCellValue_bridgePending] at h_eq
  cases h_get : es.bridge.pending[wd.wdId]? with
  | none =>
    rw [h_get] at h_eq
    have h_list := congrArg (fun b : ByteArray => b.data.toList) h_eq
    simp [withdrawalCellValue, Encoding.Bridge.PendingWithdrawal.encode,
      Encoding.Encodable.encode, Encoding.cborHeadEncode, ByteArray.empty,
      ByteArray.emptyWithCapacity] at h_list
    exact absurd h_list (List.cons_ne_nil _ _)
  | some pw =>
    rw [h_get] at h_eq
    obtain ⟨h_res, h_amt, h_fee, h_idx, h_id⟩ := pendingWithdrawal_bounded_of_canonicalBounds es _ pw
      h_get h_bounds
    have h_list : Encoding.Bridge.PendingWithdrawal.encode pw =
        Encoding.Bridge.PendingWithdrawal.encode wd := by
      simpa [withdrawalCellValue] using (congrArg ByteArray.data h_eq).symm
    exact congrArg some (Encoding.Bridge.PendingWithdrawal.encode_injective pw wd h_res h_amt h_fee
      h_idx h_id wd.resource.toNat_lt h_fits.1 h_fits.2.1 h_fits.2.2.1 h_fits.2.2.2 h_list)

/-- **Every pending withdrawal can be paid**: the proof anybody can build
    from the state passes the check. -/
@[headline "BF" "Every pending withdrawal can be paid"]
theorem withdrawal_claim_complete (hH : Hash32 H) (es : ExtendedState) (wd : PendingWithdrawal)
    (h_wf : StateCellsWellFormed es) (h_id : wd.wdId < 256 ^ 8)
    (h_cf : CollisionFreeOn ((withdrawalCells es wd).map cellKeyPreimage) H)
    (h : es.bridge.pending[wd.wdId]? = some wd) :
    withdrawalOpens H (commitExtendedStateWith H es) wd
      (proveStateCells H es [.bridgePending wd.wdId]) = true := by
  obtain ⟨h_distinct, h_key⟩ := separated_shown hH
    (keyInjective_shown h_wf (pending_keyBounded h_id) h_cf)
  have := verifyStateCell_proveStateCells hH es (.bridgePending wd.wdId) h_distinct
    (h_key _ (List.mem_singleton_self _))
  rwa [getCellValue_bridgePending, h] at this

end FaultProof
end LegalKernel
