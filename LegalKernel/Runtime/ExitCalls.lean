-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Runtime.ExitCalls: what a node tells whoever wants its money from a
closed chain (Genesis Plan §15D.6; remediation plan BF.8b).

L1's bridge pays what the last settled state owes to whoever shows it
(`Runtime/Exit.lean`).  The node has that state's tree in memory, and so the
calls that do.

This module is non-TCB.
-/

import LegalKernel.Runtime.Exit
import LegalKernel.Runtime.Withdrawal

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof
open LegalKernel.Deals (Deal)
open LegalKernel.Governance (firstTreasury Turn)
open LegalKernel.Swaps (paidIn)

/-! ## The calls -/

/-- What shows L1 cells of the state. -/
def CommittedState.openings (cs : CommittedState) (ts : List CellTag) : List ExitClaim.Opening :=
  ts.map fun t =>
    (getCellValue cs.state t, cs.tree.prove hashBytes (openedOf hashBytes cs.state [t]))

/-- What a node gives for a claim are the openings that L1 pays it for
    (`ExitClaim.exit_claim_complete`). -/
@[api] theorem CommittedState.openings_of (es : ExtendedState) (record : List L1Deposit)
    (c : ExitClaim) (h_keys : KeyInjectiveOn hashBytes (stateCellTags es)) :
    (CommittedState.of es).openings (c.cells record) = c.openings hashBytes record es := by
  simp only [openings, CommittedState.of, ExitClaim.openings,
    prove_stateTree hashBytes_size es _ h_keys]

/-- A deposit as the inbox logged it. -/
structure InboxDeposit where
  /-- The turn it was recorded for. -/
  turn : Nat
  /-- Its slot there, counted from the first of the deposits'. -/
  first : Nat
  /-- Its number. -/
  id : DepositId
  /-- What was deposited. -/
  deposit : L1Deposit

/-- A deposit whose record names `action`; `none` for an action that no deposit
    has. -/
def InboxDeposit.of (turn first : Nat) : Action → Option InboxDeposit
  | .deposit resource recipient amount id =>
    some ⟨turn, first, id, ⟨recipient, resource, amount, 0, 0⟩⟩
  | .depositWithFee recipient userAmount poolAmount id seedAmount =>
    some ⟨turn, first, id, ⟨recipient, 0, userAmount, poolAmount, seedAmount⟩⟩
  | _ => none

/-- A call of the bridge that ends with an account's owner and openings.  The
    first 4 bytes name the function. -/
def exitCall (function : List UInt8) (about : List Abi) (owner : EthAddress)
    (openings : List ExitClaim.Opening) : ByteArray :=
  let shown := Abi.array (openings.map fun (v, p) => .struct [.bytes v, proofAbi p])
  ⟨function.toArray⟩ ++ (Abi.struct (about ++ [.nat owner.val, shown])).encode

/-- The number that L1 knows a party by. -/
def partyCode : Deal.Party → Nat
  | .payer => 0
  | .payee => 1
  | .appellant => 2

/-- The call that shows the bridge a claim: `exitBalance`, `exitBudget`,
    `exitOrder`, `exitDeal` or `exitDeposit`.  The last is about a deposit that the inbox
    tells of; `none` if that is missing. -/
def ExitClaim.call (owner : EthAddress) (told : Option InboxDeposit) (openings : List Opening) :
    ExitClaim → Option ByteArray
  | .balance r a =>
    some (exitCall [0xc2, 0xb5, 0x70, 0xb5] [.nat r.toNat, .nat a.toNat] owner openings)
  | .budget a => some (exitCall [0x30, 0xc0, 0x12, 0xb0] [.nat a.toNat] owner openings)
  | .order n r a =>
    some (exitCall [0x67, 0xe1, 0x1d, 0x51] [.nat n.toNat, .nat r.toNat, .nat a.toNat] owner
      openings)
  | .deal n party a =>
    some (exitCall [0x4c, 0x0e, 0x66, 0x97]
      [.nat n.1.toNat, .nat n.2.toNat, .nat (partyCode party), .nat a.toNat] owner openings)
  | .deposit _ => told.map fun d =>
    exitCall [0x93, 0xea, 0xc0, 0x67]
      [ .nat d.turn, .nat d.first
      , .struct [ .nat d.id, .nat d.deposit.recipient.toNat, .nat d.deposit.resource.toNat
                , .nat d.deposit.userAmount, .nat d.deposit.poolAmount
                , .nat d.deposit.seedAmount ] ] owner openings

/-! ## All that somebody is owed -/

/-- A payment that somebody can have, and the call for it. -/
structure Owed where
  /-- What it is for. -/
  what : String
  /-- What is paid. -/
  resource : ResourceId
  /-- How much. -/
  amount : Nat
  /-- The call. -/
  call : ByteArray

/-- The most payments that a node says at once.  Each has at most three proofs,
    so an answer stays far below the megabyte that a reply holds. -/
def owedAtOnce : Nat := 32

/-- **What a closed chain owes an account**, room or address, with the call for
    each payment: the next `count` after the first `skipped`.  `cs` is the last
    settled state, and `now` the first turn after it.  `owner` is the address that has the account's number, of
    which 0 stands for none.  `deposits` has its deposits, and may have others.
    Withdrawals are owed to addresses, and L1 pays them as before. -/
def owedAt (cs : CommittedState) (now : Turn) (account : ActorId) (owner : EthAddress)
    (deposits : List InboxDeposit) (skipped count : Nat) : List Owed :=
  let es := cs.state
  let book : AddressBook :=
    { AddressBook.empty with reverse := if account = 0 then ∅ else .ofList [(account, owner)] }
  let held (what : String) (c : ExitClaim) :=
    (c.payment book [] es now).map fun p => (what, p, c.cells [], (ExitClaim.call owner none · c))
  let returned (d : InboxDeposit) :=
    let payment := if es.bridge.consumed[d.id]? = none then
      payTo book es account d.deposit.resource (d.deposit.userAmount + d.deposit.poolAmount)
      else none
    payment.map fun p =>
      ("deposit", p, .bridgeConsumed d.id :: ExitClaim.payeeCells account,
        (ExitClaim.call owner (some d) · (.deposit d.id)))
  let orders := es.swaps.orders.keys.filter (·.2 = account)
  let parties := es.deals.deals.toList.flatMap fun (n, d) =>
    [Deal.Party.payer, .payee, .appellant].filterMap fun p =>
      if (d.due (d.lastResult now) p).1 = account then some (ExitClaim.deal n p account) else none
  let owed :=
    (es.base.balances.keys.filterMap fun r => held "balance" (.balance r account)) ++
      (held "budget" (.budget account)).toList ++
      (orders.filterMap fun ((n, r), a) => held "order" (.order n r a)) ++
      parties.filterMap (held "deal") ++
      ((deposits.filter (·.deposit.recipient = account)).filterMap returned)
  -- The proofs are the work, and are made for these alone.
  ((owed.drop skipped).take count).filterMap fun (what, p, cells, call) =>
    (call (cs.openings cells)).map (⟨what, p.resource, p.amount, ·⟩)

end Runtime
end LegalKernel
