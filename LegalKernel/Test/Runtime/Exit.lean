-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.DealWitnesses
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
open LegalKernel.Deals (Deal)
open LegalKernel.FaultProof
open LegalKernel.Governance (Turn)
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
      ExitClaim.shown checksumHash exitBook l1WitnessRecord root 240 (.balance 0 7)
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
    assertEq none (treasury.payment exitBook [] room 0) "a room whose charter names nobody"
    let governance := { room.governance with
      rooms := room.governance.rooms.modify 1 ({ · with exitAddress := ⟨9, by decide⟩ }) }
    let es := { room with governance }
    assertEq (some ⟨⟨9, by decide⟩, 1, 100⟩) (treasury.payment exitBook [] es 0) "a room"
    for (a, who) in [(gasPoolActor, "the gas pool"), (courtActor, "the court"), (ammReserveActor, "the swap pool"),
        (Governance.treasuryOf 2, "a room that does not exist"),
        (99, "an account without an address")] do
      let es := { es with base := setBalance es.base 0 a 5 }
      assertEq none (ExitClaim.payment exitBook [] es 0 (.balance 0 a)) who
    let es := { es with base := setBalance es.base 0 6 5 }
    assertEq (some ⟨⟨106, by decide⟩, 0, 5⟩) (ExitClaim.payment exitBook [] es 0 (.balance 0 6))
      "an account with one"
}

/-- The order that the run of `SwapWitnesses` leaves open. -/
def openOrder : TestCase := {
  name := "BF.8a: an open swap order gets what its round pays, and a settled one nothing"
  body := do
    let es := (runtimeFold swapCfg swapStart swapRunLog).state
    assertEq (some ⟨holderAddress, 1, 19940⟩) (ExitClaim.payment exitBook [] es 0 (.order 1 0 7))
      "account 7's"
    let book := (exitBook.assign ⟨108, by decide⟩).1
    assertEq none (ExitClaim.payment book [] es 0 (.order 1 1 8)) "account 8's"
}

/-- What the parties of an open deal get at the exit, first when nobody can
    decide any more, then when the rules had an end for it. -/
def openDeals : TestCase := {
  name := "JL.3: an open deal pays its parties as it would have ended, or by its fallback"
  body := do
    let book := ([107, 108, 109] : List Nat).foldl
      (fun b n => (b.assign ⟨n % ethAddressBound, Nat.mod_lt _ (Nat.two_pow_pos 160)⟩).1) { AddressBook.empty with nextActorId := 7 }
    let paid (d : Deal) (now : Turn) : List (Option Amount) :=
      let es := { dealGenesis with deals.deals := dealGenesis.deals.deals.insert (7, 0) d }
      [(.payer, 7), (.payee, 8), (.appellant, d.appellant)].map fun (party, a) =>
        (ExitClaim.payment book [] es now (.deal (7, 0) party a)).map (·.amount)
    assertEq [some 990, none, none] (paid openedDeal 0) "one that was not accepted"
    let accepted := { openedDeal with accepted := true }
    assertEq [some 690, some 300, none] (paid accepted 0) "one that nobody contested"
    let answered := { accepted with byPayee := some 900 }
    assertEq [some 690, some 390, none] (paid answered 0) "an offer that can still be answered"
    assertEq [some 90, some 990, none] (paid answered 720) "and one that cannot"
    -- Two votes are paid, 20 each.  The payer's offer is final a day later.
    assertEq [some 670, some 370, none] (paid ruledDeal 369) "a ruling that can be appealed"
    assertEq [some 690, some 350, none] (paid ruledDeal 370) "a final ruling"
    let appealed := { ruledDeal with appeal := some (⟨200, 1, 0, 1, none⟩, 8) }
    assertEq [some 670, some 370, some 120] (paid appealed 370) "an appeal without a result"
    let es := { dealGenesis with deals.deals := dealGenesis.deals.deals.insert (7, 0) accepted }
    for (deal, party, a, what) in [((7, 1), Deal.Party.payee, 8, "a deal that is not there"),
        ((7, 0), .payee, 7, "another party's account"), ((7, 0), .payer, 8, "the payer's")] do
      assertEq none (ExitClaim.payment book [] es 0 (.deal deal party a)) what
}

/-- A sale before the chain is closed, and the same one after. -/
def noSaleOnceClosed : TestCase := {
  name := "BF.8a: no withdrawal is sold once the chain is closed, and one is still paid"
  body := do
    let root := commitExtendedStateWith checksumHash oneWithdrawn
    let calls := oneSale.map ExitBook.Call.withdrawal
    let sold (b : ExitBook) := b.withdrawals.sold.length
    let paid (b : ExitBook) := b.withdrawals.paid.map (·.to)
    let before := bridge (calls ++ [.close root 240])
    assertEq (1, [⟨9, by decide⟩]) (sold before, paid before) "sold, and paid to the buyer"
    let after := bridge (.close root 240 :: calls)
    assertEq (0, [oneWithdrawal.recipient]) (sold after, paid after) "paid to its owner"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "BF.8a: the exit theorems keep their statements"
  body := do
    let _ : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (book : AddressBook)
        (record : List L1Deposit) (es : ExtendedState) (now : Turn) (c : ExitClaim)
        (openings : List ExitClaim.Opening), StateCellsWellFormed es →
        ExtendedState.CanonicalBounds es → record.length ≤ 2 ^ 64 →
        CollisionFreeOn (c.preimages H record es openings) (cutHash H) → ∀ p : Payment,
        c.shown H book record (commitExtendedStateWith H es) now openings = some p →
        c.payment book record es now = some p :=
      @ExitClaim.exit_claim_sound
    let _ : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (book : AddressBook)
        (record : List L1Deposit) (es : ExtendedState) (now : Turn) (c : ExitClaim),
        StateCellsWellFormed es → ExtendedState.CanonicalBounds es → record.length ≤ 2 ^ 64 →
        CollisionFreeOn ((c.keyCells record es).map cellKeyPreimage) H →
        c.shown H book record (commitExtendedStateWith H es) now (c.openings H record es) =
          c.payment book record es now :=
      @ExitClaim.exit_claim_complete
    let _ : ∀ {H : ByteArray → ByteArray} (book : AddressBook) (record : List L1Deposit)
        (es : ExtendedState) (root : StateCommit) (now : Turn) (calls : List ExitBook.Call),
        (∀ c ∈ calls, c.OfLedger H book record es root now) →
        let b := ExitBook.run H book record {} calls
        (b.withdrawals.paid.map (·.wd.wdId)).Nodup ∧ (b.paid.map (·.1)).Nodup ∧
          (∀ p ∈ b.withdrawals.paid,
            es.bridge.pending[p.wd.wdId]? = some p.wd ∧ p.to = b.withdrawals.ownerOf p.wd) ∧
          ∀ p ∈ b.paid, p.1.payment book record es now = some p.2 :=
      @ExitBook.exit_paid_once
    let _ : ∀ {H : ByteArray → ByteArray} {cfg : RuntimeConfig} {T : PolicyTable}
        {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
        {list : List (Nat × ListEntry)},
        DepositsFromL1 cfg T bridged genesis → BridgeAccepts bridged record →
        PoolGuardedPolicy cfg.policy → ReserveGuardedPolicy cfg.policy →
        CourtGuardedPolicy cfg.policy →
        weiPerBudgetUnit * genesis.budgets.total ≤ getBalance genesis.base 0 gasPoolActor →
        genesis.swaps = .empty → genesis.deals = .empty →
        list.Pairwise (·.1 < ·.1) → (∀ e ∈ list, e.1 < 2 ^ 64) →
        (∀ e ∈ list, e.2.terms.pay ≤ e.2.terms.charge) →
        ∀ (book : AddressBook) (root : StateCommit) (now : Turn) (calls : List ExitBook.Call),
        (∀ c ∈ calls, c.OfLedger H book record (runList cfg record genesis list) root now) →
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
  [paysOnce, refusesFalseOpenings, payees, openOrder, openDeals, noSaleOnceClosed, apiPins]

end LegalKernel.Test.Runtime.Exit
