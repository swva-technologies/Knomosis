-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Runtime.ExitCalls
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Gen.StepCorpus

/-!
LegalKernel.Test.Bridge.CrossCheck.ExitClaim: what the bridge pays once the
chain is closed.

`exit_claim.json` holds claims on random states, each as the call that shows it
to the bridge, and what `ExitClaim.shown` pays for it: what accounts, rooms and
the ledger's own accounts hold, their budgets, their swap orders and deposits,
and the same with something changed.  `solidity/test/CrossCheck/ExitClaim.t.sol`
has `KnomosisBridge` say the same.
-/

namespace LegalKernel.Test.Bridge.CrossCheck
namespace ExitClaim

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof
open LegalKernel.Governance (Turn firstTreasury roomLimit treasuryOf setAsideOf)
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Gen
open LegalKernel.Test.Gen.StepCorpus (Mutation)
open LegalKernel.FaultProof.StepVMCoherence (uint256BE)

/-! ## What L1 has beside the root -/

/-- The address with an account's number: 100 and the number. -/
def holderOf (a : ActorId) : EthAddress :=
  ⟨(100 + a.toNat) % ethAddressBound, Nat.mod_lt _ (Nat.two_pow_pos 160)⟩

/-- The users' accounts have addresses. -/
def book : AddressBook :=
  { AddressBook.empty with reverse := .ofList (users.map fun a => (a, holderOf a)) }

/-- The deposits that the bridge took: of either asset, and with a fee. -/
def record : List L1Deposit :=
  [ ⟨4, 0, 900, 0, 0⟩, ⟨5, 1, 70, 0, 0⟩, ⟨6, 0, 3, 5_000_000_000, 1_000_000_000⟩
  , ⟨7, 0, 0, 2_000_000_000, 0⟩, ⟨4, 1, 2 ^ 127, 0, 0⟩, ⟨5, 0, 1, 1, 1⟩, ⟨6, 0, 8, 0, 0⟩ ]

/-- Where the inbox has a deposit. -/
def placed (id : DepositId) (deposit : L1Deposit) : InboxDeposit :=
  { turn := 100 + id, first := id % 4, id, deposit }

/-! ## The claims -/

/-- A claim shown to L1. -/
structure Case where
  /-- What was changed; empty for nothing. -/
  change : String
  /-- The last settled root. -/
  root : StateCommit
  /-- The first turn after it. -/
  now : Turn
  /-- The claim. -/
  claim : ExitClaim
  /-- The address it is made for. -/
  owner : EthAddress
  /-- The deposit it is about, if it is about one. -/
  told : Option InboxDeposit
  /-- What it shows. -/
  openings : List ExitClaim.Opening

/-- Whose claim it is.  A deposit that is not in the record is nobody's. -/
def accountOf (c : ExitClaim) : Option ActorId :=
  match c with
  | .balance _ a | .budget a | .order _ _ a | .deal _ _ a => some a
  | .deposit id => record[id]?.map (·.recipient)

/-- **What L1 has to pay.**  It asks its inbox whether the deposit is one, and
    whether the account is the address's, unless it is a room's. -/
def Case.pays (c : Case) : Option Payment := do
  let a ← accountOf c.claim
  guard (firstTreasury ≤ a ∨ book.lookupRev a = some c.owner)
  if let .deposit id := c.claim then
    let d ← c.told
    -- The inbox keeps the hash of the action.
    guard (d.turn = 100 + id ∧ d.first = id % 4 ∧
      some (d.deposit.action id) = record[id]?.map (·.action id))
  c.claim.shown hashBytes book record c.root c.now c.openings

/-- Any claim there may be on a state. -/
def genClaim (es : ExtendedState) : Gen ExitClaim := do
  let a ← weighted genActor
    [(5, pick 4 users), (3, do pure (treasuryOf (← pick 1 rooms))), (3, do pure (setAsideOf (← pick 1 rooms))), (1, genActor)]
  match ← below 9 with
  | 5 | 6 =>
    -- L1 holds nothing of the third resource.
    let deals := es.deals.deals.toList.filter (·.2.terms.resource < 2)
    -- Half of the claims are on an appeal's bond, if there is one.
    let appealed := deals.filter (·.2.appeal.isSome)
    let onBond := (← chance 1 2) && !appealed.isEmpty
    let deals := if onBond then appealed else deals
    let some (id, d) := deals[← below deals.length]? | pure (.deal (4, 9) .payee a)
    let party ← if onBond then pure .appellant else pick .payer [.payer, .payee]
    pure (.deal id party (d.due ⟨0, none⟩ party).1)
  | 0 | 1 => pure (.balance (UInt64.ofNat (← below 2)) a)
  | 2 | 8 => pure (.budget a)
  | 3 | 7 => pure (.deposit (← below record.length))
  | _ =>
    let some ((n, r), a) := es.swaps.orders.keys[← below es.swaps.orders.size]?
      | pure (.order 0 0 a)
    pure (.order n r a)

/-- Another claim that is close. -/
def otherClaim : ExitClaim → Gen ExitClaim
  | .balance r a => do pure (← pick (.budget a) [.balance (1 - r) a, .balance r (a + 1), .budget a])
  | .budget a => do pure (← pick (.balance 0 a) [.budget (a + 1), .balance 0 a])
  | .deposit id => pure (.deposit ((id + 1) % record.length))
  | .order n r a => do
    pure (← pick (.order (n + 1) r a) [.order (n + 1) r a, .order n (1 - r) a, .order n r (a + 1)])
  | .deal id party a => do
    let others := ([.payer, .payee, .appellant] : List Deals.Deal.Party).filter (· ≠ party)
    pure (← pick (.deal id party (a + 1))
      [.deal id party (a + 1), .deal (id.1, id.2 + 1) party a, .deal id (← pick party others) a])

/-- Another deposit: one of its fields is another.  With a fee, its resource says
    nothing. -/
def otherDeposit (d : InboxDeposit) : Gen InboxDeposit := do
  let x := d.deposit
  match ← below 6 with
  | 0 => pure { d with turn := d.turn + 1 }
  | 1 => pure { d with first := (d.first + 1) % 4 }
  | 2 => pure { d with deposit := { x with recipient := x.recipient + 1 } }
  | 3 => pure { d with deposit := { x with resource := 1 - x.resource } }
  | 4 => pure { d with deposit := { x with userAmount := x.userAmount + 1 } }
  | _ => pure { d with deposit := { x with poolAmount := x.poolAmount + 1 } }

/-- The changes to an opening. -/
def openingChanges : List Mutation :=
  [ .forgedValue, .forgedPresence, .shortWire, .longWire, .forgedSibling, .flippedMaskBit, .longMask
  , .wrongWitnesses, .tooManyWitnesses ]

/-- A claim as it is, and changed in every way that it can be. -/
def genCases (es : ExtendedState) (other : StateCommit) : Gen (List Case) := do
  let claim ← genClaim es
  -- The first turn of a period, a deal's if it is about one.
  let near ← match claim with
    | .deal id _ _ => match es.deals.deal? id with
      | some d => pick 0 (dealTurns d)
      | none => genDealTurn es.deals
    | _ => genDealTurn es.deals
  let now : Turn := .ofNat ((near / periodTurns + (← below 2)) * periodTurns)
  let openings := claim.openings hashBytes record es
  let told (c : ExitClaim) : Option InboxDeposit := do
    let .deposit id := c | none
    placed id <$> record[id]?
  let honest : Case :=
    { change := "", root := commitExtendedState es, now, claim, told := told claim, openings
      owner := holderOf ((accountOf claim).getD 0) }
  let close ← otherClaim claim
  let mut cases :=
    [ honest
    , { honest with change := "owner", owner := holderOf (← genActor) }
    , { honest with change := "claim", claim := close, told := told close }
    , { honest with change := "count", openings := ← pick [] [openings.tail, openings ++ openings.take 1] } ]
  if ← chance 1 4 then cases := { honest with change := "root", root := other } :: cases
  if claim matches .deal .. then
    cases := { honest with change := "time", now := .ofNat (periodTurns * (← pick 0 [0, 60, 300])) } :: cases
  if let some d := honest.told then
    cases := { honest with change := "deposit", told := some (← otherDeposit d) } :: cases
  let i ← below openings.length
  if let (some t, some (v, p)) := ((claim.cells record)[i]?, openings[i]?) then
    if let some b := ← (← pick .shortWire openingChanges).apply es ⟨[(t, v)], p⟩ then
      if let some (_, v) := b.cells.head? then
        cases := { honest with change := "opening", openings := openings.set i (v, b.proof) } :: cases
  pure cases

/-- The claims. -/
def cases : List Case := Gen.run' (seed := 11) do
  let mut out := []
  let mut other := commitExtendedState .empty
  for _ in List.range 16 do
    let es ← genState
    for _ in List.range 10 do out := out ++ (← genCases es other)
    other := commitExtendedState es
  pure out

/-! ## The fixture -/

/-- A claim as the consumer's `Case`. -/
def Case.abi (c : Case) : Abi :=
  let (to, resource, amount) := match c.pays with
    | some p => (p.to.val, p.resource.toNat, p.amount)
    | none => (0, 0, 0)
  .struct [ .word c.root, .nat (c.now.toNat / periodTurns), .bytes ((c.claim.call c.owner c.told c.openings).getD .empty)
          , .nat to, .nat resource, .nat amount ]

/-- The deposits as the arguments of the consumer's inbox. -/
def recordAbi : Abi :=
  .array (record.zipIdx.map fun (d, id) =>
    .struct [ .nat (placed id d).turn, .nat (placed id d).first, .nat id, .nat d.recipient.toNat
            , .nat d.resource.toNat, .nat d.userAmount, .nat d.poolAmount, .nat d.seedAmount ])

/-- The fixture. -/
def buildFixture : Json :=
  let whole (x : Abi) : Json := .str (hexFromBytes (uint256BE 32 ++ x.encode))
  .obj
    [ ("identifier", .str "knomosis-bridge/exit-claim/v2")
    , ("depositsHex", whole recordAbi)
    , ("casesHex", whole (.array (cases.map (·.abi)))) ]

/-- The kinds of claims. -/
def kindOf : ExitClaim → String
  | .balance _ a => 
      if a < firstTreasury then "balance" else if a &&& roomLimit = 0 then "treasury" else "set aside"
  | .budget _ => "budget"
  | .deposit _ => "deposit"
  | .order .. => "order"
  | .deal _ party _ => s!"deal, {reprStr party}"

/-- The suite. -/
def tests : List TestCase :=
  [ { name := "what is owed is paid, and nothing that was changed"
    , body := do
        for c in cases do
          if c.change ∈ ["count", "root"] then
            assertEq none c.pays s!"changed: {c.change}"
        for change in ["", "owner", "claim", "count", "root", "time", "deposit", "opening"] do
          let n := cases.countP (·.change == change)
          assertThat (n ≥ 15) s!"{n} claims changed in: {change}"
        for kind in ["treasury", "set aside", "balance", "budget", "deposit", "order"] ++
            ([.payer, .payee, .appellant] : List Deals.Deal.Party).map (s!"deal, {reprStr ·}") do
          let n := cases.countP fun c => c.change.isEmpty && kindOf c.claim == kind && c.pays.isSome
          assertThat (n ≥ 3) s!"{n} claims are paid of the kind: {kind}" }
  , { name := "a node finds all that an account is owed"
    , body := do
        for es in Gen.run' (seed := 12) (replicateGen 3 genState) do
          let cs := CommittedState.of es
          let now : Turn := .ofNat dealEpoch
          for a in users ++ rooms.map treasuryOf ++ rooms.map setAsideOf do
            let deposits := record.zipIdx.filterMap fun (d, id) =>
              if d.recipient = a then some (placed id d) else none
            let paid := (List.range 20).flatMap fun page =>
              (owedAt cs now a (holderOf a) deposits (3 * page) 3).map fun o =>
                (o.resource, o.amount, o.call)
            let claims : List ExitClaim := resources.map (.balance · a) ++ [.budget a] ++
              (es.swaps.orders.keys.filter (·.2 = a)).map (fun ((n, r), a) => .order n r a) ++
              (es.deals.deals.toList.flatMap fun (id, d) => ([.payer, .payee, .appellant] : List Deals.Deal.Party).filterMap fun party =>
                if (d.due ⟨0, none⟩ party).1 = a then some (.deal id party a) else none) ++
              deposits.map (.deposit ·.id)
            let wanted := claims.filterMap fun c => do
              let openings := c.openings hashBytes record es
              let p ← c.shown hashBytes book record cs.root now openings
              pure (p.resource, p.amount, (c.call (holderOf a) (deposits.find? (.deposit ·.id = c)) openings).getD .empty)
            assertThat (paid == wanted) s!"account {a}: {paid.length} payments and not {wanted.length}" }
  , { name := "API: a node's openings are the ones that L1 pays for"
    , body := do
        let _ : ∀ (es : ExtendedState) (record : List L1Deposit) (c : Runtime.ExitClaim),
            KeyInjectiveOn hashBytes (stateCellTags es) →
            (CommittedState.of es).openings (c.cells record) = c.openings hashBytes record es :=
          @CommittedState.openings_of
        pure () }
  , { name := "write exit_claim.json fixture file"
    , body := CrossCheck.writeHashDependentFixture "exit_claim.json" buildFixture.encodeIndented } ]

end ExitClaim
end LegalKernel.Test.Bridge.CrossCheck
