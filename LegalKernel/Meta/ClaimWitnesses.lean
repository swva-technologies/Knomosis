-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Meta.HashWitnesses
import LegalKernel.FaultProof.ClaimChainRefuter

/-!
# Non-vacuity witnesses for the claim chain

Remediation plan RF.3.  The three settlement theorems run on one short
dispute over a ledger of numbers: an honest and a false claim, a rival
shown, a refutation, a settlement.  That the ledger's own refuter meets
what they ask runs on the transfer of `Meta/HashWitnesses.lean`.
-/

namespace LegalKernel.Meta.Witnesses

open LegalKernel LegalKernel.Authority LegalKernel.Encoding
open LegalKernel.FaultProof LegalKernel.Bridge LegalKernel.Runtime

set_option maxRecDepth 100000

/-! ## A dispute over numbers -/

/-- A ledger whose first segment adds one and whose others do nothing. -/
def countingLedger : ClaimChain.Ledger Nat := ⟨fun s r => if s = ⟨0, 0, 0⟩ then r + 1 else r⟩

/-- It refutes what is not the ledger's root. -/
def countingRefuter : ClaimChain.Refuter Nat :=
  ⟨fun s pre post => post != pre.map (countingLedger.after s)⟩

/-- A batch in the first turn; bond 0 claims the true roots of the first
    period and bond 1 false ones, which it shows against bond 0. -/
def falseClaim : List (Nat × ClaimChain.Transaction Nat) :=
  [ (0, .bond), (0, .bond), (1, .record 0 1 false),
    (1825, .claim 0 0 0 (List.replicate 60 (some 1)) true),
    (1826, .claim 1 0 0 (List.replicate 60 (some 7)) true),
    (1827, .showRival 0 1 ⟨0, 0, 0⟩) ]

/-- Somebody refutes bond 1, and seven days later bond 0 settles. -/
def itsRefutation : List (Nat × ClaimChain.Transaction Nat) :=
  [(1828, .refute 1 ⟨0, 0, 0⟩), (52225, .settle (some 0))]

/-- The refuter decides, on any chain. -/
theorem countingRefuter_decides (c : ClaimChain Nat) :
    countingRefuter.Decides countingLedger c := fun _ _ _ => bne_iff_ne

/-- A turn with no batch does nothing in it. -/
theorem counting_idle (c : ClaimChain Nat) (h : c.slots 0 ≠ 0) : countingLedger.Idle c := by
  intro s r h_s
  refine if_neg fun h_eq => h ?_
  rw [h_eq] at h_s; exact h_s

/-- The dispute, which settles at the true root, 1. -/
@[witness_for ClaimChain.settled_root_true]
theorem settled_root_true_witness : witness_type% ClaimChain.settled_root_true :=
  ⟨Nat, inferInstance, countingRefuter, countingLedger, 0, falseClaim ++ itsRefutation,
   countingRefuter_decides _, counting_idle _ (by decide +kernel), by decide +kernel,
   0, ⟨1, 52225, List.replicate 60 (some 1)⟩, by decide +kernel, trivial⟩

/-- Bond 0 in it, from before its rival is refuted. -/
@[witness_for ClaimChain.honest_bond_safe]
theorem honest_bond_safe_witness : witness_type% ClaimChain.honest_bond_safe :=
  ⟨Nat, inferInstance, countingRefuter, countingLedger, 0, falseClaim, itsRefutation, 0,
   countingRefuter_decides _, counting_idle _ (by decide +kernel), by decide +kernel,
   by decide +kernel, by decide +kernel, by simp [itsRefutation], trivial⟩

/-- Its claim, once it has stood seven days and before anybody refutes the
    rival. -/
@[witness_for ClaimChain.true_claim_settles]
theorem true_claim_settles_witness : witness_type% ClaimChain.true_claim_settles :=
  ⟨Nat, inferInstance, countingRefuter, countingLedger, 0, falseClaim,
   countingRefuter_decides _, counting_idle _ (by decide +kernel), by decide +kernel,
   by decide +kernel, ⟨0, 0, 0, List.replicate 60 (some 1), 1825, some 1825, [1]⟩,
   by decide +kernel, by decide +kernel, by decide +kernel, 52225, by decide +kernel,
   by decide +kernel, trivial⟩

/-! ## The transfer's segment in a chain

Its first turn holds the transfer and nothing comes after. -/

/-- The state the transfer leaves. -/
def afterTransfer : ExtendedState := runList provableConfig [] oneHolder transferSegment

/-- What L1 and the ledger have. -/
def transferSetting : ClaimChain.Setting where
  cfg := provableConfig
  table := provableTable
  record := []
  genesis := oneHolder
  entries s := if s = ⟨0, 0, 0⟩ then transferSegment else []

/-- A chain whose first turn has one slot. -/
def transferChain : ClaimChain ByteArray :=
  { ClaimChain.init (ClaimChain.Setting.element checksumHash oneHolder) with
    slots := fun t => if t = 0 then 1 else 0 }

/-- Somebody shows the honest bundles. -/
def transferShown (s : ClaimChain.SegmentId) : List (List MultiBundle) :=
  [segmentBundles checksumHash provableConfig [] (transferSetting.stateBefore transferChain s)
    (transferSetting.entries s)]

/-- The only states of the chain are the one before the transfer and the
    one after it. -/
theorem transferSetting_states (s : ClaimChain.SegmentId) :
    transferSetting.stateBefore transferChain s = oneHolder ∨
      transferSetting.stateBefore transferChain s = afterTransfer := by
  let chain : ClaimChain Nat := { ClaimChain.init 0 with slots := transferChain.slots }
  let states : Nat → ExtendedState | 0 => oneHolder | _ + 1 => afterTransfer
  have h : transferSetting.stateBefore transferChain s = states (countingLedger.before chain s) := by
    refine ClaimChain.before_map states rfl rfl (fun s => ?_) s
    by_cases h_s : s = ⟨0, 0, 0⟩
    · subst h_s; rfl
    · show runList provableConfig [] _ (if s = ⟨0, 0, 0⟩ then transferSegment else []) =
        states (if s = ⟨0, 0, 0⟩ then _ else _)
      rw [if_neg h_s, if_neg h_s]; rfl
  rw [h]
  cases countingLedger.before chain s
  · exact .inl rfl
  · exact .inr rfl

/-- Every segment is ready. -/
theorem transferSetting_ready (s : ClaimChain.SegmentId) :
    SegmentReady (transferSetting.stateBefore transferChain s) (transferSetting.entries s) := by
  by_cases h_s : s = ⟨0, 0, 0⟩
  · subst h_s; exact transferSegment_ready
  · rw [show transferSetting.entries s = [] from if_neg h_s]
    rcases transferSetting_states s with h | h <;> rw [h]
    · exact ⟨transferSegment_ready.cells, transferSegment_ready.bounds,
        transferSegment_ready.anchored, nofun, fun a =>
          Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (transferSegment_ready.nonces a)⟩
    · exact SegmentReady.run provableConfig [] transferSegment [] oneHolder
        (by rw [List.append_nil]; exact transferSegment_ready)

/-- The cell keys of the state after the transfer do not collide. -/
theorem afterTransfer_keys :
    CollisionFreeOn ((stateCellTags afterTransfer).map cellKeyPreimage) (cutHash checksumHash) :=
  separate

/-- Nor do those of any state of the chain, where nothing runs. -/
theorem transferSetting_keys (s : ClaimChain.SegmentId) :
    CollisionFreeOn ((stateCellTags (transferSetting.stateBefore transferChain s)).map
      cellKeyPreimage) (cutHash checksumHash) := by
  rcases transferSetting_states s with h | h <;> rw [h]
  · exact transferSegment_collisionFree.mono fun _ => List.mem_append_left _
  · exact afterTransfer_keys

/-- The chain with the honest bundles is one L1 can judge. -/
theorem transferSetting_sound :
    transferSetting.Sound transferChain checksumHash transferShown where
  hash := checksumHash_size
  policy := rfl
  provable := rfl
  genesis := rfl
  ready s _ := transferSetting_ready s
  fits s _ e h_e := by
    by_cases h_s : s = ⟨0, 0, 0⟩
    · subst h_s
      rw [List.mem_singleton.mp (show e ∈ [(0, ListEntry.posted transferSlots)] from h_e)]
      trivial
    · rw [show transferSetting.entries s = [] from if_neg h_s] at h_e; cases h_e
  honest _ _ := List.mem_singleton_self _
  keys s _ := by
    by_cases h_s : s = ⟨0, 0, 0⟩
    · subst h_s; exact transferSegment_keys
    · rw [show transferSetting.entries s = [] from if_neg h_s]
      refine collisionFreeOn_of_cutHash ((transferSetting_keys s).mono fun x h_x => ?_)
      exact (List.mem_append.mp h_x).resolve_right List.not_mem_nil
  collisionFree s _ bundles h_b := by
    rw [List.mem_singleton.mp h_b]
    by_cases h_s : s = ⟨0, 0, 0⟩
    · subst h_s; exact transferSegment_collisionFree
    · rw [show transferSetting.entries s = [] from if_neg h_s]
      refine (transferSetting_keys s).mono fun x h_x => ?_
      exact (List.mem_append.mp h_x).resolve_right List.not_mem_nil

/-- That chain, judged by the ledger's own refuter. -/
@[witness_for ClaimChain.Setting.refuter_decides]
theorem refuter_decides_witness : witness_type% ClaimChain.Setting.refuter_decides :=
  ⟨checksumHash, transferSetting, transferChain, transferShown, transferSetting_sound, trivial⟩

end LegalKernel.Meta.Witnesses
