-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.WithdrawalSale
import LegalKernel.Test.Bridge.CrossCheck.WithdrawalClaim

/-!
LegalKernel.Test.Bridge.CrossCheck.WithdrawalSale: whom the bridge pays when
withdrawals are sold.

`withdrawal_sale.json` holds a run of random purchases and payments of the
withdrawals of one state, most of them around the blocks where the fee changes
its course, and for each what `PayoutBook.act` makes of it: whether it is
taken, and who gets how much.  `solidity/test/CrossCheck/WithdrawalSale.t.sol`
has `KnomosisBridge` take the same calls.
-/

namespace LegalKernel.Test.Bridge.CrossCheck
namespace WithdrawalSale

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Gen
open LegalKernel.FaultProof.ClaimChain (turnSlots)
open LegalKernel.FaultProof.StepVMCoherence (uint256BE)

/-- An address that nothing else has. -/
def address (n : Nat) : EthAddress :=
  ⟨(2 ^ 100 + n) % ethAddressBound, Nat.mod_lt _ (Nat.two_pow_pos 160)⟩

/-- A withdrawal of ETH or BOLD, from the first three periods.  A few have no
    recipient, and a few owners would give up more than there is. -/
def genWithdrawal (wdId : WithdrawalId) : Gen PendingWithdrawal := do
  let amount ← range 1 1000000
  pure
    { resource := ← weighted (pure 0) [(2, pure 0), (1, pure 1)]
      recipient := ← weighted (pure .zero)
        [(20, do pure (address (← below 5))), (1, pure .zero)]
      amount
      maxFee := ← weighted (pure 0)
        [(6, below (amount / 10 + 1)), (1, pure 0), (1, pure (2 ^ 256 - 1))]
      position := (← below 180) * turnSlots + (← below turnSlots)
      wdId }

/-- A state with 80 withdrawals. -/
def genLedger : Gen ExtendedState := do
  let es ← genState
  let mut pending : Std.TreeMap WithdrawalId PendingWithdrawal compare := ∅
  for wdId in List.range 80 do
    pending := pending.insert wdId (← genWithdrawal wdId)
  pure { es with bridge := { es.bridge with pending, nextWdId := 80 } }

/-- A block at which something changes for a withdrawal, or one near it. -/
def genBlock (wd : PendingWithdrawal) : Gen Nat := do
  let opens := saleOpens wd
  let top := opens + saleRiseBlocks
  weighted (pure top)
    [ (2, do pure (opens - 2 + (← below 4))), (4, do pure (opens + (← below 300)))
    , (2, do pure (top - 2 + (← below 4)))
    , (4, do pure (top + (← below (saleEnds wd - top))))
    , (2, do pure (saleEnds wd - 3 + (← below 5))) ]

/-- A call with what L1 is told of it. -/
structure Case where
  /-- The call. -/
  call : PayoutBook.Call
  /-- The block it is made in. -/
  block : Nat
  /-- Who makes it. -/
  sender : EthAddress
  /-- The block it names. -/
  seen : Nat
  /-- Whether it is taken. -/
  taken : Bool
  /-- Who gets something by it, if it is. -/
  to : EthAddress
  /-- What that is. -/
  got : Nat

/-- The hash of a block of the test's chain. -/
def hashOf (number : Nat) : Nat := number + 1

/-- One call after others, for a withdrawal of the ledger or for one that it
    does not have. -/
def genCase (cs : CommittedState) (b : PayoutBook) :
    Gen (Case × PayoutBook) := do
  let wd ← pick ⟨0, .zero, 0, 0, 0, 0⟩ cs.state.bridge.pending.values
  let wd ← weighted (pure wd) [(9, pure wd), (1, WithdrawalClaim.changeRecord wd)]
  let block ← genBlock wd
  let sender := address (100 + (← below 5))
  let seen := block - (← weighted (pure 1) [(6, range 1 4), (1, range 250 260)])
  let (call, to, got) ←
    if ← chance 2 3 then do
      let most := (saleFee wd block).getD 0
      let fee ← weighted (pure most) [(4, pure most), (2, below (most + 1)), (1, pure (most + 1))]
      let onChain := (← chance 9 10) && block ≤ seen + 256
      pure (PayoutBook.Call.buy wd sender fee block seen onChain, wd.recipient, wd.amount - fee)
    else
      let opened := openedOf hashBytes cs.state [.bridgePending wd.wdId]
      pure (.collect cs.root wd (cs.tree.prove hashBytes opened), b.ownerOf wd, wd.amount)
  let next := b.act hashBytes call
  pure (⟨call, block, sender, seen, next.isSome, to, got⟩, next.getD b)

/-- The state and the run. -/
def story : CommittedState × List Case := Gen.run' (seed := 23) do
  let cs := CommittedState.of (← genLedger)
  let mut book : PayoutBook := {}
  let mut cases := #[]
  for _ in List.range 600 do
    let (case, next) ← genCase cs book
    book := next
    cases := cases.push case
  pure (cs, cases.toList)

/-- The withdrawal a call is about. -/
def Case.wd (c : Case) : PendingWithdrawal :=
  match c.call with
  | .buy wd .. => wd
  | .collect _ wd _ => wd

/-- The ether that comes with a call: the price, if the withdrawal is one of
    ether. -/
def Case.value (c : Case) : Nat :=
  match c.call with
  | .buy wd .. => if wd.resource = 0 then c.got else 0
  | .collect .. => 0

/-- The call to L1.  The root is that of period 0. -/
def Case.data (c : Case) : ByteArray :=
  match c.call with
  | .buy wd _ fee _ seen onChain =>
    -- `buyWithdrawal`
    ⟨#[0x3d, 0xc7, 0xed, 0xa3]⟩ ++ (Abi.struct
      [ withdrawalAbi wd, .nat fee, .nat seen
      , .nat (if onChain || c.block > seen + 256 then hashOf seen else 7) ]).encode
  | .collect _ wd proof => withdrawalCall 0 wd proof

/-- A case as the consumer's `Case`. -/
def Case.abi (c : Case) : Abi :=
  .struct
    [ .nat c.block, .nat c.sender.val, .nat c.value, .nat c.seen, .nat (hashOf c.seen)
    , .bytes c.data, .nat c.taken.toNat, .nat c.wd.resource.toNat, .nat c.to.val, .nat c.got ]

/-- The fixture. -/
def buildFixture : Json :=
  let (cs, cases) := story
  .obj
    [ ("identifier", .str "knomosis-bridge/withdrawal-sale/v1")
    , ("rootHex", .str (hexFromBytes cs.root))
    , ("casesHex", .str (hexFromBytes (uint256BE 32 ++ (Abi.array (cases.map (·.abi))).encode))) ]

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "the run reaches every kind of call"
    , body := do
        let (cs, cases) := story
        let isBuy (c : Case) := c.call.isBuy
        let kinds : List (String × (Case → Bool)) :=
          [ ("sold for a fee", fun c => c.taken && isBuy c && c.got < c.wd.amount)
          , ("sold for nothing", fun c => c.taken && isBuy c && c.got = c.wd.amount)
          , ("sold, but not the ledger's",
              fun c => c.taken && isBuy c && cs.state.bridge.pending[c.wd.wdId]? ≠ some c.wd)
          , ("not sold", fun c => !c.taken && isBuy c)
          , ("paid to a buyer", fun c => c.taken && !isBuy c && c.to ≠ c.wd.recipient)
          , ("paid to the recipient", fun c => c.taken && !isBuy c && c.to = c.wd.recipient)
          , ("not paid", fun c => !c.taken && !isBuy c) ]
        for (kind, p) in kinds do
          let n := cases.countP p
          assertThat (n ≥ 5) s!"{kind}: {n}" }
  , { name := "the fee over a sale"
    , body := do
        let wd : PendingWithdrawal :=
          { resource := 0, recipient := address 1, amount := 1000000, maxFee := 3000
            position := 7 }
        let at' (block : Nat) := saleFee wd block
        assertEq (expected := 55) (actual := saleOpens wd) "opens"
        assertEq (expected := 52225) (actual := saleEnds wd) "ends"
        assertEq (expected := [none, some 0, some 10, some 3000, some 1500, some 0, none])
          (actual := [at' 54, at' 55, at' 56, at' 355, at' 26290, at' 52224, at' 52225]) "fees"
        assertEq (expected := some 5) (actual := saleFee { wd with amount := 5 } 355) "limit" }
  , { name := "API: a withdrawal is paid once, to its owner, and a sale moves nothing"
    , body := do
        let _ : ∀ {H : ByteArray → ByteArray} {es : ExtendedState} (calls : List PayoutBook.Call),
            (∀ c ∈ calls, c.OfLedger H es) →
            ((PayoutBook.run H {} calls).paid.map (·.wd.wdId)).Nodup ∧
              ∀ p ∈ (PayoutBook.run H {} calls).paid,
                es.bridge.pending[p.wd.wdId]? = some p.wd ∧
                  p.to = (PayoutBook.run H {} calls).ownerOf p.wd :=
          @PayoutBook.withdrawal_paid_once
        let _ : ∀ {H : ByteArray → ByteArray} {es : ExtendedState} (calls : List PayoutBook.Call),
            (∀ c ∈ calls, c.OfLedger H es) →
            (PayoutBook.run H {} calls).paid.map (·.wd) =
                (PayoutBook.run H {} (calls.filter fun c => !c.isBuy)).paid.map (·.wd) ∧
              ∀ r, (PayoutBook.run H {} calls).paidOut r ≤ totalWithdrawn es r :=
          @PayoutBook.sale_leaves_escrow
        let _ : ∀ (H : ByteArray → ByteArray) (calls : List PayoutBook.Call),
            ∀ s ∈ (PayoutBook.run H {} calls).sold, s.wd.amount ≤ s.price + s.wd.maxFee :=
          @PayoutBook.sale_price_fair
        pure () }
  , { name := "write withdrawal_sale.json fixture file"
    , body := CrossCheck.writeHashDependentFixture "withdrawal_sale.json"
        buildFixture.encodeIndented } ]

end WithdrawalSale
end LegalKernel.Test.Bridge.CrossCheck
