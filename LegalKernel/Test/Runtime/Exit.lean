-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.ExitWitnesses
import LegalKernel.Meta.SwapWitnesses
import LegalKernel.Test.Framework

/-!
# LegalKernel.Test.Runtime.Exit — what the bridge pays once the chain is closed

The run of `Meta/ExitWitnesses.lean`, whom each kind of account's money goes
to, what the bridge refuses, and the API pins of the exit theorems.
-/

namespace LegalKernel.Test.Runtime.Exit

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof
open LegalKernel.Meta
open LegalKernel.Meta.Witnesses
open LegalKernel.Runtime
open LegalKernel.Test

/-- The bridge of the witnesses, with `calls` made of it. -/
def bridge (calls : List ExitBook.Call) : ExitBook :=
  ExitBook.run checksumHash exitBook l1WitnessRecord {} calls

/-- Three claims, each made twice. -/
def paysOnce : TestCase := {
  name := "BF.8a: a closed bridge pays each claim once"
  body := do
    let paid := (bridge exitCalls).paid.map (·.2)
    assertEq [⟨holderAddress, 1, 300⟩, ⟨holderAddress, 0, 4000000000⟩, ⟨holderAddress, 0, 600⟩] paid
      "the BOLD that no root credits, the budget and the ETH"
    assertEq [] (bridge exitCalls.tail).paid "an open bridge pays no claim"
}

/-- Openings that are not the root's. -/
def refusesFalseOpenings : TestCase := {
  name := "BF.8a: a claim that the root does not have is refused"
  body := do
    let root := commitExtendedStateWith checksumHash exitState
    let shown (es : ExtendedState) (f : List ExitClaim.Opening → List ExitClaim.Opening) :=
      ExitClaim.shown checksumHash exitBook l1WitnessRecord root (.balance 0 7)
        (f (ExitClaim.openings checksumHash l1WitnessRecord es (.balance 0 7)))
    assertEq (some ⟨holderAddress, 0, 600⟩) (shown exitState id) "the state's own"
    assertEq none (shown { exitState with base := setBalance exitState.base 0 7 601 } id)
      "another state's"
    assertEq none (shown exitState (·.tail)) "too few"
    assertEq none (shown exitState fun o => o ++ o) "too many"
}

/-- The payee of each kind of account. -/
def payees : TestCase := {
  name := "BF.8a: a room's money goes to its charter's address, and the pools' stays"
  body := do
    let treasury := ExitClaim.balance 1 (Governance.treasuryOf 1)
    let room := oneRoom 0
    assertEq none (treasury.payment exitBook [] room) "a room whose charter names nobody"
    let governance := { room.governance with
      rooms := room.governance.rooms.modify 1 ({ · with exitAddress := ⟨9, by decide⟩ }) }
    let es := { room with governance }
    assertEq (some ⟨⟨9, by decide⟩, 1, 100⟩) (treasury.payment exitBook [] es) "a room"
    for (a, who) in [(gasPoolActor, "the gas pool"), (ammReserveActor, "the swap pool"),
        (Governance.treasuryOf 2, "a room that does not exist"),
        (99, "an account without an address")] do
      let es := { es with base := setBalance es.base 0 a 5 }
      assertEq none (ExitClaim.payment exitBook [] es (.balance 0 a)) who
    let es := { es with base := setBalance es.base 0 6 5 }
    assertEq (some ⟨⟨106, by decide⟩, 0, 5⟩) (ExitClaim.payment exitBook [] es (.balance 0 6))
      "an account with one"
}

/-- The order that the run of `SwapWitnesses` leaves open. -/
def openOrder : TestCase := {
  name := "BF.8a: an open swap order gets what its round pays, and a settled one nothing"
  body := do
    let es := (runtimeFold swapCfg swapStart swapRunLog).state
    assertEq (some ⟨holderAddress, 1, 19940⟩) (ExitClaim.payment exitBook [] es (.order 1 0 7))
      "account 7's"
    let book := (exitBook.assign ⟨108, by decide⟩).1
    assertEq none (ExitClaim.payment book [] es (.order 1 1 8)) "account 8's"
}

/-- A sale before the chain is closed, and the same one after. -/
def noSaleOnceClosed : TestCase := {
  name := "BF.8a: no withdrawal is sold once the chain is closed, and one is still paid"
  body := do
    let root := commitExtendedStateWith checksumHash oneWithdrawn
    let calls := oneSale.map ExitBook.Call.withdrawal
    let sold (b : ExitBook) := b.withdrawals.sold.length
    let paid (b : ExitBook) := b.withdrawals.paid.map (·.to)
    let before := bridge (calls ++ [.close root])
    assertEq (1, [⟨9, by decide⟩]) (sold before, paid before) "sold, and paid to the buyer"
    let after := bridge (.close root :: calls)
    assertEq (0, [oneWithdrawal.recipient]) (sold after, paid after) "paid to its owner"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "BF.8a: the exit theorems keep their statements"
  body := do
    let _ : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (book : AddressBook)
        (record : List L1Deposit) (es : ExtendedState) (c : ExitClaim)
        (openings : List ExitClaim.Opening), StateCellsWellFormed es →
        ExtendedState.CanonicalBounds es → record.length ≤ 2 ^ 64 →
        CollisionFreeOn (c.preimages H record es openings) (cutHash H) → ∀ p : Payment,
        c.shown H book record (commitExtendedStateWith H es) openings = some p →
        c.payment book record es = some p :=
      @ExitClaim.exit_claim_sound
    let _ : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (book : AddressBook)
        (record : List L1Deposit) (es : ExtendedState) (c : ExitClaim),
        StateCellsWellFormed es → ExtendedState.CanonicalBounds es → record.length ≤ 2 ^ 64 →
        CollisionFreeOn ((c.keyCells record es).map cellKeyPreimage) H →
        c.shown H book record (commitExtendedStateWith H es) (c.openings H record es) =
          c.payment book record es :=
      @ExitClaim.exit_claim_complete
    let _ : ∀ {H : ByteArray → ByteArray} (book : AddressBook) (record : List L1Deposit)
        (es : ExtendedState) (root : StateCommit) (calls : List ExitBook.Call),
        (∀ c ∈ calls, c.OfLedger H book record es root) →
        let b := ExitBook.run H book record {} calls
        (b.withdrawals.paid.map (·.wd.wdId)).Nodup ∧ (b.paid.map (·.1)).Nodup ∧
          (∀ p ∈ b.withdrawals.paid,
            es.bridge.pending[p.wd.wdId]? = some p.wd ∧ p.to = b.withdrawals.ownerOf p.wd) ∧
          ∀ p ∈ b.paid, p.1.payment book record es = some p.2 :=
      @ExitBook.exit_paid_once
    let _ : ∀ {H : ByteArray → ByteArray} {cfg : RuntimeConfig} {T : PolicyTable}
        {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
        {list : List (Nat × ListEntry)},
        DepositsFromL1 cfg T bridged genesis → BridgeAccepts bridged record →
        PoolGuardedPolicy cfg.policy → ReserveGuardedPolicy cfg.policy →
        weiPerBudgetUnit * genesis.budgets.total ≤ getBalance genesis.base 0 gasPoolActor →
        genesis.swaps = .empty → list.Pairwise (·.1 < ·.1) →
        (∀ e ∈ list, e.2.terms.pay ≤ e.2.terms.charge) →
        ∀ (book : AddressBook) (root : StateCommit) (calls : List ExitBook.Call),
        (∀ c ∈ calls, c.OfLedger H book record (runList cfg record genesis list) root) →
        let b := ExitBook.run H book record {} calls
        ∀ r ∈ bridged, b.withdrawals.paidOut r + b.paidOut r ≤ depositedOnL1 record r :=
      @exit_covered
    let _ : ∀ {Root : Type} [DecidableEq Root] (R : ClaimChain.Refuter Root)
        (L : ClaimChain.Ledger Root) (genesis : Root)
        (ts : List (Nat × ClaimChain.Transaction Root)) (bond : Nat),
        R.Decides L ((ClaimChain.init genesis).run R ts) →
        L.Idle ((ClaimChain.init genesis).run R ts) →
        ClaimChain.Honest R L ((ClaimChain.init genesis).run R ts) bond
          (ClaimChain.init genesis) ts →
        ClaimChain.Attended R bond (ClaimChain.init genesis) ts →
        ((ClaimChain.init genesis).run R ts).closed = none :=
      @ClaimChain.exit_only_when_stuck
    pure ()
}

/-- The suite. -/
def tests : List TestCase :=
  [paysOnce, refusesFalseOpenings, payees, openOrder, noSaleOnceClosed, apiPins]

end LegalKernel.Test.Runtime.Exit
