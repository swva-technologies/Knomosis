-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.Withdrawal: what a node tells the owner of a withdrawal
(Genesis Plan §15D; remediation plan BF.1b).

L1 pays a withdrawal to whoever shows it in the state of a settled period
(`FaultProof.WithdrawalClaim`).  The node has that state's tree in memory, and
so the proof.

This module is non-TCB.
-/

import LegalKernel.Bridge.InboxSchedule
import LegalKernel.FaultProof.TreeProof
import LegalKernel.FaultProof.WithdrawalClaim
import LegalKernel.FaultProof.WitnessAbi
import LegalKernel.Runtime.CommittedState

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof

/-- A pending withdrawal, with the proof of its cell. -/
def CommittedState.withdrawal (cs : CommittedState) (id : WithdrawalId) :
    Option (PendingWithdrawal × SmtMultiProof) :=
  cs.state.bridge.pending[id]?.map fun wd =>
    (wd, cs.tree.prove hashBytes (openedOf hashBytes cs.state [.bridgePending id]))

/-- What a node gives for a withdrawal of the ledger passes L1's check. -/
@[api] theorem CommittedState.withdrawal_opens (es : ExtendedState) (wd : PendingWithdrawal)
    (h_wf : StateCellsWellFormed es) (h_id : wd.wdId < 256 ^ 8)
    (h_cf : CollisionFreeOn ((withdrawalCells es wd).map cellKeyPreimage) hashBytes)
    (h : es.bridge.pending[wd.wdId]? = some wd) :
    ∃ proof, (CommittedState.of es).withdrawal wd.wdId = some (wd, proof) ∧
      withdrawalOpens hashBytes (CommittedState.of es).root wd proof = true := by
  have h_keys : KeyInjectiveOn hashBytes (stateCellTags es) :=
    keyInjectiveOn_of_collisionFree _
      (h_cf.mono fun _ hx => List.mem_cons_of_mem _ hx) h_wf
  refine ⟨proveStateCells hashBytes es [.bridgePending wd.wdId], ?_, ?_⟩
  · simp only [withdrawal, CommittedState.of, h, Option.map_some,
      prove_stateTree hashBytes_size es _ h_keys]
  · rw [CommittedState.root_of]
    exact withdrawal_claim_complete hashBytes_size es wd h_wf h_id h_cf h

/-- A record as L1's `KnomosisBridge.PendingWithdrawal`. -/
def withdrawalAbi (wd : PendingWithdrawal) : Abi :=
  .struct [ .nat wd.resource.toNat, .nat wd.recipient.val, .nat wd.amount
          , .nat wd.maxFee, .nat wd.position, .nat wd.wdId ]

/-- The call of L1's `KnomosisBridge.withdrawWithProof`, for a withdrawal in
    the state that the claims of `period` settled.  The first 4 bytes name the
    function. -/
def withdrawalCall (period : Nat) (wd : PendingWithdrawal) (proof : SmtMultiProof) : ByteArray :=
  ⟨#[0xc0, 0x86, 0x08, 0xdc]⟩ ++ (Abi.struct [.nat period, withdrawalAbi wd, proofAbi proof]).encode

/-- How many withdrawals a node tells of at once. -/
def recordsAtOnce : Nat := 256

/-- The withdrawals from the number `first` on that were made before `position`,
    at most `recordsAtOnce` of them: what a buyer can go by, once L1 cannot take
    back what is before that. -/
def withdrawalsMade (bridge : BridgeState) (first position : Nat) : List PendingWithdrawal :=
  (List.range' first recordsAtOnce).map (bridge.pending[·]?)
    |>.takeWhile (·.any (·.position < position)) |>.reduceOption

end Runtime
end LegalKernel
