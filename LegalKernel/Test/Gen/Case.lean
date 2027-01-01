-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Runtime.Step
import LegalKernel.FaultProof.Terminate
import LegalKernel.Bridge.PolicyTables
import LegalKernel.Test.MockCrypto
import LegalKernel.Test.RetiredTags
import LegalKernel.Test.Gen.Rng

/-!
LegalKernel.Test.Gen.Case — seeded generation of step cases for the
mirror-differential corpora (remediation plan §11.1 MX.1, Genesis Plan
§15D.9).

A `GenCase` is everything one adjudicated step depends on: a
pre-state, a signed action and its log index.  `genCases seed n` is a
pure function of its arguments, so a corpus entry is reproduced from its seed and position alone.

**Shape of the draws.**  States live over eight actors (the four
reserved ones, `bridgeActor` to `ammReserveActor`, and four `users`) and
three resources (the two mirrored legs and one plain resource), small
enough that two draws often touch the same cell.  Each sub-state is
populated sparsely, so a cell a step opens is sometimes present and
sometimes absent.  Balances are mostly small, sometimes exactly what
an action needs, sometimes within a few units of `Laws.maxAmount`, so
both outcomes of every arithmetic precondition occur.  Budgets and the
 withdrawal counter are sometimes within three of their 8-byte
heads, and a registered key sometimes has a refused length, so the width
gate refuses some cases of every kind it can refuse.  Every one of
the live action kinds (`liveActionTags`) is drawn with equal weight.  The signer is drawn first,
usually the one the kind expects (the bridge actor for bridge-only
kinds, a user for budget purchases), and the action is usually about
that signer; the nonce is
usually the expected one; the signature usually passes `mockVerify`.
The policy table is the binary's own, for the gas pool and the AMM
reserve, or one with a rule drawn against the action, so that every
refusal of a table is exercised too.  A room, swap, deal or agent action
is usually drawn from those the ledger accepts in the case's turn.  The deals
run from turn `dealEpoch` on, since a juror sits only after four weeks, so
the turn of a deal's case is one that matters to a deal of its state.

**Well-formedness.**  `wellFormed` is what the runtime maintains and
the commitment assumes: every balance and bridge amount is under
`Laws.maxAmount`, every pending withdrawal sits at its own id below
`nextWdId`, every room, swap and deal record fits its encoding.  The distribution test checks every generated state
against it.
-/

namespace LegalKernel.Test.Gen

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.FaultProof
open LegalKernel.Test
open LegalKernel.Test.MockCrypto

/-! ## The universe -/

/-- The accounts of people. -/
def users : List ActorId := [4, 5, 6, 7]

/-- The actors a case draws from: the four reserved ones, then users. -/
def actors : List ActorId := [bridgeActor, gasPoolActor, courtActor, ammReserveActor] ++ users

/-- The resources a case draws from: the ETH and BOLD legs and one more. -/
def resources : List ResourceId := [0, 1, 2]

/-- The deployment identifier every case signs under. -/
def genDeploymentId : ByteArray := ByteArray.mk (Array.replicate 32 0x5A)

/-! ## Primitive draws -/

/-- An actor. -/
def genActor : Gen ActorId := pick bridgeActor actors

/-- A resource. -/
def genResource : Gen ResourceId := pick 0 resources

/-- A balance: absent-like zero, small, or within three of the ceiling. -/
def genBalance : Gen Amount :=
  weighted (pure 0)
    [ (1, pure 0), (8, range 1 40), (1, do pure (Laws.maxAmount - 1 - (← below 3))) ]

/-- An amount aimed at a holder with balance `bal`: usually within it,
    sometimes zero, sometimes just above it, sometimes near the ceiling.
    Always under `Laws.maxAmount`: no action on the wire names more. -/
def genAmountFor (bal : Amount) : Gen Amount :=
  weighted (pure 1)
    [ (5, range 1 (max bal 1)), (2, range 1 10), (1, pure 0),
      (1, pure (min (bal + 1) (Laws.maxAmount - 1))),
      (1, do pure (Laws.maxAmount - 1 - (← below 3))) ]

/-- A small `Nat` parameter (budget units, rates, grants). -/
def genSmall : Gen Nat := weighted (pure 0) [(1, pure 0), (6, range 1 5), (1, range 6 50)]

/-- A value written under an 8-byte head: usually small, sometimes within
    two of the largest that fits. -/
def genCounter (small : Nat) : Gen Nat :=
  weighted (pure 0) [(7, range 0 small), (1, do pure (256 ^ 8 - 1 - (← below 3)))]

/-- A key to register: usually of the one admitted length, sometimes a
    byte short or empty. -/
def genKey : Gen PublicKey := do
  let key := mockPubKey (← range 100 200)
  weighted (pure key) [(6, pure key), (1, pure (key.extract 0 32)), (1, pure ByteArray.empty)]

/-- An L1 address. -/
def genEthAddress : Gen EthAddress := do
  let k ← range 1 1000
  pure ⟨k % ethAddressBound, Nat.mod_lt _ (by unfold ethAddressBound; exact Nat.two_pow_pos 160)⟩

/-- A one-clause local policy of any of the four clause shapes. -/
def genLocalPolicy : Gen LocalPolicy := do
  let clause ← weighted (pure (.denyTags []))
    [ (1, do pure (.denyTags [← pick 0 liveActionTags])),
      (1, do pure (.requireRecipientIn (← genResource) (← subset 1 2 actors))),
      (1, do pure (.capAmount (← genResource) (← range 0 20))),
      (2, do pure (.allowTopUpFrom (← subset 1 2 actors))) ]
  pure { clauses := [clause] }

/-- A cap within one of the amount `a` moves, and any small one where it
    moves none.  A deposit's is always too low, since no cap binds one.
    Always one a table can hold. -/
def genCapFor (a : Action) : Gen Amount := do
  match a with
  | .deposit _ _ amount _ => pure (amount - 1 - (← below 3))
  | a => pure (min (a.amount?.getD 5 + 1 - (← below 3)) (Laws.maxAmount - 1))

/-- A policy with one clause that concerns `a`: its kind is denied, its
    resource has a list of recipients, or a cap within one of its amount. -/
def genAimedPolicy (a : Action) : Gen LocalPolicy := do
  let r := a.resource?.getD 0
  let clause ← weighted (pure (.denyTags [a.tag]))
    [ (1, pure (.denyTags [a.tag])), (2, do pure (.requireRecipientIn r (← subset 2 3 actors))),
      (2, do pure (.capAmount r (← genCapFor a))) ]
  pure { clauses := [clause] }

/-- A policy to declare: usually a small one, sometimes one just under
    or just over the size limit (1,017, 1,023, 1,026 and 1,032 bytes; no
    policy encodes to 1,024 or 1,025). -/
def genDeclaredPolicy : Gen LocalPolicy := do
  let deny (n : Nat) : LocalPolicyClause := .denyTags (List.replicate n 1)
  weighted genLocalPolicy
    [ (6, genLocalPolicy),
      (2, do
        let cap : LocalPolicyClause := .capAmount (← genResource) (← range 0 20)
        pick .empty [⟨[deny 110]⟩, ⟨[cap, deny 105]⟩, ⟨[deny 111]⟩, ⟨[cap, deny 106]⟩]) ]

/-- The rooms a case draws from. -/
def rooms : List Governance.RoomId := [1, 2, 3]

/-- A voting rule: any quorum and threshold, few approvals, short windows, and
    sometimes no turn to vote in, which no law writes. -/
def genRule : Gen Governance.VoteRule := do
  pure { quorumBps := ← pick 0 [0, 2500, 6000, 10000], thresholdBps := ← pick 0 [0, 5000, 9000]
         minApprovals := UInt64.ofNat (← range 0 3)
         window := UInt64.ofNat (← weighted (range 1 4) [(5, range 1 4), (1, pure 0)])
         delay := UInt64.ofNat (← range 0 2), grace := UInt64.ofNat (← range 1 6) }

/-- A hash of the one admitted length. -/
def genHash : Gen ByteArray := do pure ⟨Array.replicate 32 (UInt8.ofNat (← below 256))⟩

/-! ### Deals -/

/-- The turn in which the first cases begin: four weeks after the first
    jurors joined. -/
def dealEpoch : Nat := 6720

/-- The jury pools a case draws from. -/
def juryPools : List Deals.PoolId := [1, 2]

/-- An amount that a deal can hold: small, now and then within three of the
    largest that fits. -/
def genDealAmount (most : Nat) : Gen Amount :=
  weighted (range 0 most) [(15, range 0 most), (1, do pure (Swaps.sizeLimit - 1 - (← below 3)))]

/-- Terms, usually ones that a deal can be opened with. -/
def genTerms (payer : ActorId) : Gen Deals.DealTerms := do
  let own ← weighted (pure payer) [(9, pure payer), (1, pick 4 users)]
  let agent ← if Governance.firstTreasury ≤ payer then pick 4 users else pure own
  let payee ← weighted (pick 4 users) [(9, pick 4 (users.filter (· ≠ agent))), (1, genActor)]
  let amount ← weighted (range 6 900) [(12, range 6 900), (1, genDealAmount 6)]
  pure { text := ← genHash, resource := ← genResource, payer, agent, payee, pool := ← pick 1 juryPools
         amount, fallback := ← range 0 amount, last := UInt64.ofNat (dealEpoch + (← range 5 60))
         minPay := ← weighted (range 1 (amount / 3)) [(4, range 1 (min 9 (amount / 3))), (4, range 1 (amount / 3)), (1, range 0 (amount / 2))] }

/-- A jury's round that began in turn `start`, at any stage. -/
def genJuryRound (appeal : Bool) (start : Nat) : Gen Deals.JuryRound := do
  let size := Deals.jurySize appeal
  let forPayer ← range 0 (size / 2 + 1)
  let forPayee ← range 0 (min (size / 2 + 1) (size - forPayer))
  let last := start + 120 + (← range 0 300)
  let decided : Option (Governance.Turn × Deals.Side) :=
    if size < 2 * forPayer then some (UInt64.ofNat last, .payer)
    else if size < 2 * forPayee then some (UInt64.ofNat last, .payee) else none
  pure ⟨UInt64.ofNat start, UInt64.ofNat forPayer, UInt64.ofNat forPayee, decided⟩

/-- A deal at any stage; `places` is how many its pool had when it was opened. -/
def genDeal (t : Deals.DealTerms) (places : Nat) : Gen Deals.Deal := do
  let turn := dealEpoch + (← range 0 40)
  let fresh : Deals.Deal := 
    ⟨t, UInt64.ofNat (dealEpoch + (← range 0 25)), UInt64.ofNat places, false, none, none, 0, none, none⟩
  let running := { fresh with accepted := true }
  let first := { running with offered := UInt64.ofNat turn }
  let stage ← below 12
  if stage = 0 then return fresh
  if stage = 1 then return running
  if stage = 2 then return { first with byPayer := some (← range 0 t.amount) }
  if stage = 3 then return { first with byPayee := some (← range 0 t.amount) }
  let x ← range 0 t.amount
  let y ← range x t.amount
  let both := { first with byPayer := some x, byPayee := some y }
  if both.meets then return both
  let round ← genJuryRound false turn
  let case := { both with first := some round }
  match round.decided with
  | some (at_, winner) =>
    if ← chance 1 3 then return case
    let appeal ← genJuryRound true (at_.toNat + (← range 0 239))
    let appellant := if winner = .payer then t.payee else t.agent
    return { case with appeal := some (appeal, appellant) }
  | none => return case

/-- Pools with a few places each, and deals at any stage.  A room's deals have
    the numbers of its proposals. -/
def genDeals : Gen Deals.DealState := do
  let mut s := Deals.DealState.empty
  for pool in juryPools do
    if ← chance 7 8 then
      let places ← weighted (range 1 4) [(8, range 1 4), (1, pure 0)]
      let p : Deals.JuryPool := ⟨← pick 4 users, UInt64.ofNat places, ← genResource, ← genDealAmount 3000⟩
      s := { s with pools := s.pools.insert pool p }
      for i in List.range places do
        let marked : Gen (Option Governance.Turn) := weighted (pure none)
          [(5, pure none), (1, do pure (some (UInt64.ofNat (dealEpoch + (← range 0 60)))))]
        let place : Deals.Place := ⟨← pick 4 users, UInt64.ofNat (← range 0 20), ← marked, ← marked⟩
        s := { s with places := s.places.insert (pool, UInt64.ofNat i) place }
  for payer in users ++ rooms.map Governance.treasuryOf do
    for number in ([0, 1, 2] : List UInt64) do
      if ← chance 1 3 then
        let t ← genTerms payer
        let places := (s.pool? t.pool).elim 0 (·.places.toNat)
        s := { s with deals := s.deals.insert (payer, number) (← genDeal t places) }
        for juror in users do
          if ← chance 1 8 then
            s := { s with ballots := s.ballots.insert ((payer, number), juror) (← pick .payer [.payer, .payee]) }
    if payer < Governance.firstTreasury && (← chance 2 3) then
      let count ← weighted (range 1 3) [(9, range 1 3), (1, pure (2 ^ 64 - 1))]
      s := { s with counts := s.counts.insert payer (UInt64.ofNat count) }
  pure s

/-! ### Agents -/

/-- A limit: small, now and then within three of the largest amount. -/
def genLimit (most : Nat) : Gen Amount :=
  weighted (range 0 most) [(11, range 0 most), (1, do pure (Laws.maxAmount - 1 - (← below 3)))]

/-- How an agent may trade. -/
def genTrades : Gen Agents.TradeLimits := do
  pure ⟨← genLimit 40, ← genLimit 40, ← genLimit 12, ← genLimit 12, UInt64.ofNat (← genCounter 4)⟩

/-- What a budget allows: anyone is paid, a user, or the room itself. -/
def genAllowanceTerms (room : Governance.RoomId) : Gen Agents.AllowanceTerms := do
  let recipient ← weighted (pure 0) [(3, pure 0), (3, pick 4 users), (1, pure (Governance.treasuryOf room))]
  pure { resource := ← genResource, recipient, perPayment := ← genLimit 30
         perPeriod := ← weighted (genLimit 60) [(6, genLimit 60), (1, pure 0)]
         period := UInt64.ofNat (← weighted (range 1 4) [(7, range 1 4), (1, genCounter 2)])
         last := UInt64.ofNat (← genCounter 12) }

/-- The newer laws' records: an agent, budgets at any point of a period, and
    a payment to all members of which some have had their share. -/
def genLaws (g : Governance.GovernanceState) : Gen LawRecords := do
  let mut s : LawRecords := ∅
  for room in rooms do
    if ← chance 2 3 then
      let agent : Agents.Agent :=
        ⟨← pick 4 users, ← chance 1 4, ← genTrades, UInt64.ofNat (← weighted (range 0 5) [(9, range 0 5), (1, genCounter 5)])⟩
      s := s.insert (.agent room) agent
    for number in ([0, 1] : List UInt64) do
      if ← chance 2 3 then
        let terms ← genAllowanceTerms room
        let a : Agents.Allowance :=
          ⟨terms, UInt64.ofNat (← range 0 5), UInt64.ofNat (← range 0 3), ← range 0 terms.perPeriod⟩
        s := s.insert (.allowance room number) a
    let number ← pick 0 ([0, 1] : List Governance.ProposalId)
    if ← chance 2 3 then
      let opened := ((g.proposals.get? (room, number)).elim 2 (·.opened))
      let p : Agents.Shares :=
        ⟨number, ← genResource, ← weighted (range 1 9) [(19, range 1 9), (1, genLimit 9)], opened,
          UInt64.ofNat (← range 1 4), UInt64.ofNat (← weighted (range 2 9) [(9, range 2 9), (1, genCounter 9)])⟩
      s := s.insert (.shares room) p
    for a in users do
      if ← chance 1 3 then
        s := s.insert (.lastShare room a) (← pick 0 ([0, 1, 7] : List Governance.ProposalId))
  pure s

/-- An effect of any kind for a room of `members`.  A payout sometimes goes
    back into a treasury, a deal is sometimes another room's, and a payment to
    all sometimes counts a member too few. -/
def genEffect (room : Governance.RoomId) (members : UInt64) : Gen Governance.Effect := do
  match ← below 8 with
  | 5 => pure (.agent (← pick 4 users) (← genTrades))
  | 6 => pure (.allowance (← pick 0 [0, 1, 2]) (← genAllowanceTerms room))
  | 7 =>
    let count ← weighted (pure members) [(6, pure members), (1, pure (members - 1))]
    let each ← weighted (range 1 5) [(8, range 1 5), (1, genLimit 0)]
    pure (.shares (← genResource) each count (UInt64.ofNat (← genCounter 9)))
  | 4 => do
    let payer ← weighted (pure room) [(7, pure room), (1, pick 1 rooms)]
    pure (.deal { ← genTerms (Governance.treasuryOf payer) with
      amount := ← range 6 30, fallback := ← range 0 6, minPay := ← range 1 2 })
  | 0 => pure (.charter (← genHash) (← genEthAddress) (← genRule) (← genRule))
  | 1 => pure (.officers (← genActor) (← genActor))
  | _ => pure (.payout (← genResource)
           (← weighted (pick 4 users) [(4, pick 4 users), (1, pure (Governance.treasuryOf room)),
             (1, pure (Governance.treasuryOf 1))]) (← range 0 12))

/-- Rooms part way through their votes: a member joined in one of the
    first turns, a proposal opened in one of the next, and a counter is
    sometimes full. -/
def genGovernance : Gen Governance.GovernanceState := do
  let mut g := Governance.GovernanceState.empty
  let user := pick 4 users
  let counter := weighted (range 0 4) [(15, range 0 4), (1, pure (2 ^ 64 - 1))]
  for room in rooms do
    if ← chance 2 3 then
      let r : Governance.Room :=
        { registrar := ← user, steward := ← user, charterHash := ← genHash
          exitAddress := ← genEthAddress, members := UInt64.ofNat (← counter)
          charterRule := ← genRule, payoutRule := ← genRule }
      g := { g with rooms := g.rooms.insert room r }
      for a in users do
        if ← chance 2 3 then
          g := { g with roles := g.roles.insert (room, a) (UInt64.ofNat (← range 0 3)) }
      for number in ([0, 1] : List Governance.ProposalId) do
        if ← chance 2 3 then
          let p : Governance.Proposal :=
            { effect := ← genEffect room (UInt64.ofNat (← range 1 4)), rule := ← genRule
              opened := UInt64.ofNat (← range 1 5)
              electorate := UInt64.ofNat (← range 0 4), approve := UInt64.ofNat (← counter)
              reject := UInt64.ofNat (← counter), abstain := UInt64.ofNat (← counter)
              outcome := ← weighted (pure .pending)
                [(6, pure .pending), (1, pure .enacted), (1, pure .cancelled)] }
          g := { g with proposals := g.proposals.insert (room, number) p }
          for a in users do
            if ← chance 1 3 then
              let choice ← pick .approve [.approve, .reject, .abstain]
              g := { g with votes := g.votes.insert ((room, number), a) choice }
  pure g

/-- What a round of small amounts has collected. -/
def genRound : Gen Swaps.Round := do
  pure ⟨← range 990 4000, ← range 990 4000, ← range 0 30, ← range 0 30⟩

/-- Swaps part way through: a pool in one of the first rounds, whose
    running round started from what the reserve of `base` does not owe, and
    unpaid orders of it and of earlier rounds. -/
def genSwaps (base : State) : Gen Swaps.SwapState := do
  if ← chance 1 6 then return .empty
  let last ← range 0 5
  -- A debt: usually enough for its orders, sometimes none or within two of
  -- the largest that fits.
  let debt := weighted (range 0 60)
    [(4, range 0 60), (2, pure 0), (2, do pure (Laws.maxAmount - 1 - (← below 3)))]
  let owedX ← debt
  let owedY ← debt
  let own (r : ResourceId) (owed : Amount) : Amount :=
    let part := getBalance base r ammReserveActor - owed
    if part < Swaps.sizeLimit then part else 0
  let running : Swaps.Round :=
    { x := own 0 owedX, y := own 1 owedY
      tx := ← range 0 12, ty := ← range 0 12 }
  let round ← weighted (pure running) [(4, pure running), (1, pure .zero), (2, genRound)]
  let mut s : Swaps.SwapState :=
    { Swaps.SwapState.empty with pool := some { number := UInt64.ofNat last, round, owedX, owedY } }
  for n in List.range (last + 1) do
    if ← chance 2 3 then
      let number := UInt64.ofNat n
      let orders ← weighted (range 1 3) [(4, range 1 3), (1, pure 0), (1, pure (2 ^ 64 - 1))]
      let collected ← if n = last then pure round else genRound
      s := { s with rounds := s.rounds.insert number ⟨collected, UInt64.ofNat orders⟩ }
      for r in ([0, 1] : List ResourceId) do
        for a in actors do
          if ← chance 1 3 then
            let amount ← weighted (range 0 30) [(3, range 0 30), (1, pure (Swaps.sizeLimit - 1))]
            s := { s with orders := s.orders.insert ((number, r), a) ⟨amount⟩ }
  pure s

/-! ## States -/

/-- A pre-state.  Each sub-state map is filled sparsely over the
    universe; the per-actor budgets are drawn so that both a paid and
    an unpaid charge occur. -/
def genState : Gen ExtendedState := do
  let mut base := genesisState
  for r in resources do
    for a in actors do
      if ← chance 1 2 then base := setBalance base r a (← genBalance)
  -- Some users, and the pool, hold enough ETH to buy budget units.
  for a in gasPoolActor :: users do
    if ← chance 1 2 then
      base := setBalance base 0 a (weiPerBudgetUnit * (← range 1 12) + (← below 3))
  -- The court usually holds what its deals say.
  let deals ← genDeals
  for r in resources do
    if ← chance 5 6 then
      let held := (deals.deals.toList.filter (·.2.terms.resource = r)).map (·.2.held) |>.sum
      base := setBalance base r courtActor (min held (Laws.maxAmount - 1))
  -- The reserve usually holds more than a round needs to start.
  if ← chance 3 4 then
    for r in resources do
      base := setBalance base r ammReserveActor (← range 1000 4000)
  for r in resources do
    for room in rooms do
      if ← chance 3 4 then
        base := setBalance base r (Governance.treasuryOf room) (← genBalance)
      if ← chance 1 2 then
        base := setBalance base r (Governance.setAsideOf room) (← genBalance)
  -- And a room has usually set aside what its members are owed.
  let governance ← genGovernance
  let laws ← genLaws governance
  for room in rooms do
    if let some p := laws.get? (.shares room) then
      if ← chance 5 6 then
        base := setBalance base p.resource (Governance.setAsideOf room)
          (min (p.each * p.left.toNat) (Laws.maxAmount - 1))
  let mut registry : KeyRegistry := ∅
  for a in actors do
    if ← chance 5 6 then registry := registry.insert a (mockPubKey a.toNat)
  let mut nonces : NonceState := NonceState.empty
  for a in actors do
    if ← chance 1 2 then nonces := { next := nonces.next.insert a (← range 0 5) }
  let mut budgets : BudgetState := ∅
  for a in actors do
    if ← chance 1 2 then
      budgets := budgets.insert a (← genCounter 12)
  let mut policies : LocalPolicies := ∅
  for a in users do
    if ← chance 1 3 then policies := policies.insert a (← genLocalPolicy)
  let mut consumed : Std.TreeMap DepositId DepositRecord compare := ∅
  for d in List.range 6 do
    if ← chance 1 3 then
      consumed := consumed.insert d
        { resource := ← genResource, amount := ← range 0 50 }
  let nextWdId ← genCounter 4
  let mut pending : Std.TreeMap WithdrawalId PendingWithdrawal compare := ∅
  for w in List.range (min nextWdId 4) do
    if ← chance 1 2 then
      pending := pending.insert w
        { resource := ← genResource, recipient := ← genEthAddress,
          amount := ← range 1 40, maxFee := ← range 0 40,
          position := ← range 0 20, wdId := w }
  pure { base, nonces, registry, bridge := { consumed, pending, nextWdId }, localPolicies := policies, budgets,
         governance, swaps := ← genSwaps base, deals, laws }

/-- What the runtime keeps true of every state and the commitment
    relies on: balances and bridge amounts under `Laws.maxAmount`, room,
    swap and deal records that fit their encoding, and every pending withdrawal
    stored at its own id below `nextWdId`. -/
def wellFormed (es : ExtendedState) : Bool :=
  es.base.balances.toList.all (fun p => p.2.toList.all (fun q => decide (q.2 < Laws.maxAmount))) &&
  es.bridge.consumed.toList.all (fun p => decide (p.2.amount < Laws.maxAmount)) &&
  es.bridge.pending.toList.all (fun p =>
    decide (p.1 < es.bridge.nextWdId ∧ p.2.wdId = p.1 ∧ p.2.amount < Laws.maxAmount)) &&
  es.governance.rooms.toList.all (fun p => decide (Encoding.Room.fieldsBounded p.2)) &&
  es.governance.proposals.toList.all (fun p => decide (Encoding.Effect.fieldsBounded p.2.effect)) &&
  es.swaps.pool.all (fun p => decide (Encoding.Round.fieldsBounded p.round ∧ p.fits)) &&
  es.swaps.rounds.toList.all (fun p => decide (Encoding.Round.fieldsBounded p.2.round)) &&
  es.swaps.orders.toList.all (fun p => decide (p.2.amount < Swaps.sizeLimit)) &&
  es.deals.pools.toList.all (fun p => decide (Encoding.JuryPool.fieldsBounded p.2)) &&
  es.deals.deals.toList.all (fun p => decide (Encoding.Deal.fieldsBounded p.2)) &&
  es.laws.toList.all fun
    | ⟨.agent _, a⟩ => decide (Encoding.TradeLimits.fieldsBounded a.trades)
    | ⟨.allowance .., a⟩ => decide (Encoding.AllowanceTerms.fieldsBounded a.terms ∧ a.spent < 256 ^ 32)
    | ⟨.shares _, p⟩ => decide (p.each < 256 ^ 32)
    | ⟨.lastShare .., _⟩ => true

/-! ## Actions -/

/-- An action of constructor index `kind`, aimed at `es`: amounts are
    drawn against the balance they draw on, so both precondition
    outcomes are reachable for every kind that has one. -/
def genActionOfKind (es : ExtendedState) (signer : ActorId) (kind : Nat) : Gen Action := do
  let bal (r : ResourceId) (a : ActorId) : Amount := getBalance es.base r a
  let r ← genResource
  -- Now and then a room's treasury, which no action but a payout debits.
  let a ← weighted genActor
    [(30, pure signer), (9, genActor), (1, pure (Governance.treasuryOf 1))]
  let b ← weighted genActor [(1, pure a), (4, genActor)]
  match kind with
  | 0  => do
      -- Sometimes a receiver with little room left under the ceiling.
      let full := actors.filter fun x => x ≠ a && bal r x > Laws.maxAmount / 2
      let b ← weighted (pure b) [(3, pure b), (1, pick b full)]
      pure (.transfer r a b (← genAmountFor (bal r a)))
  | 4  => pure (.replaceKey a (← genKey))
  | 13 => pure (.deposit r a (← genAmountFor (Laws.maxAmount - 1 - bal r a)) (← range 0 7))
  | 14 => pure (.withdraw r a (← genAmountFor (bal r a)) (← genEthAddress) (← genAmountFor (bal r a)))
  | 15 => pure (.declareLocalPolicy (← genDeclaredPolicy))
  | 16 => pure .revokeLocalPolicy
  | 19 => do
      let userAmount ← range 0 40
      -- Usually a pool leg worth whole budget units.
      let poolAmount ← weighted (range 0 10)
        [ (4, do pure (weiPerBudgetUnit * (← genSmall) + (← range 0 10))), (1, range 0 10),
          (1, do pure (Laws.maxAmount - 1 - (← below 3))),
          -- The most that still fits beside the recipient's part.
          (1, pure (Laws.maxAmount - 1 - userAmount)),
          -- More units than a budget cell holds, in a sum that still fits.
          (1, pure (Laws.maxAmount / 2)) ]
      let seed ← weighted (range 0 10)
        [ (3, range 0 (min 10 poolAmount)), (1, pure poolAmount),
          (1, pure (min (poolAmount + 1) (Laws.maxAmount - 1))) ]
      pure (.depositWithFee a userAmount poolAmount (← range 0 7) seed)
  | 20 => do
      -- Usually units the signer can pay for, bought for itself or for a
      -- recipient that consented.
      let units ← weighted genSmall
        [(3, range 0 (bal 0 signer / weiPerBudgetUnit)), (1, genSmall)]
      let consenting := actors.filter fun x => x ≠ signer && delegatedTopUpConsentBool es x signer
      let recipient ← weighted (pure signer)
        [(3, pure signer), (3, pick b consenting), (1, pure b)]
      pure (.topUpActionBudget recipient units)
  | _  => do
      -- Usually units the signer holds once it has paid the charge; never
      -- more than the action's 8-byte field can carry.
      let held := es.budgets.balance signer
      pure (.sellBudget (← weighted genSmall
        [(3, range 0 (min held 50)), (1, pure (min (held + 1) (256 ^ 8 - 1)))]))

/-- A room action of constructor index `kind` and its signer, usually a
    pair the rooms of `es` accept in turn `now`. -/
def genRoomStep (es : ExtendedState) (now : Governance.Turn) (kind : Nat) :
    Gen (ActorId × Action) := do
  let g := es.governance
  let proposals := g.proposals.toList
  let candidates : List Governance.RoomAction ← match kind with
    | 26 => rooms.mapM fun room => do
        pure (.openRoom room (← genActor) (← genActor) (← genHash) (← genEthAddress)
          (← genRule) (← genRule))
    | 27 => pure (rooms.flatMap fun room => users.flatMap fun a =>
        [.setRole room a true, .setRole room a false])
    | 28 => rooms.flatMapM fun room => do
        let effect ← genEffect room ((g.room? room).elim 0 (·.members))
        pure (([0, 1, 2] : List Governance.ProposalId).map fun n => .propose room n effect)
    | 29 => do
        let choice ← pick .approve [.approve, .reject, .abstain]
        pure (proposals.map fun (key, _) => .castVote key.1 key.2 choice)
    | 30 => pure (proposals.map fun (key, _) => .cancelProposal key.1 key.2)
    | _  => proposals.flatMapM fun (key, p) => do
        pure [.enact key.1 key.2 p.effect, .enact key.1 key.2 (← genEffect key.1 1)]
  let steps := users.flatMap fun signer => candidates.map fun a => (signer, Action.room a)
  -- A member's proposal counts as accepted whatever its rules, so that
  -- the rules alone sometimes refuse one.
  let accepted := steps.filter fun (signer, a) =>
    let a := match a with
      | .room (.propose room n _) => .room (.propose room n (.officers 4 4))
      | a => a
    (nextGovernance now a signer g).isSome
  let other : ActorId × Action := (← genActor, .room (.cancelProposal 1 2))
  let any ← pick other steps
  -- One the signer has the standing for, though perhaps not here or now.
  let near ← pick any (steps.filter fun (signer, _) => accepted.any (·.1 = signer))
  weighted (pure any) [(6, pick any accepted), (1, pure any), (2, pure near)]

/-- An order (kind 33) or a settlement (kind 34) and its signer, usually a
    pair the swap rounds of `es` accept in turn `now`. -/
def genSwapStep (es : ExtendedState) (now : Governance.Turn) (kind : Nat) :
    Gen (ActorId × Action) := do
  let candidates ← if kind = 33 then do
      let running := Swaps.roundOf now
      let number ← weighted (pure running) [(9, pure running), (1, pure (running + 1))]
      let minOut ← weighted (range 0 3) [(5, range 0 3), (1, genSmall)]
      actors.flatMapM fun signer => do
        let fromResource ← weighted (pick 0 [0, 1]) [(9, pick 0 [0, 1]), (1, genResource)]
        let held := getBalance es.base fromResource signer
        let amount ← weighted (range 1 25) [(5, range 1 (min 25 (max 1 held))), (1, pure (min (held + 1) (Laws.maxAmount - 1)))]
        pure [(signer, Action.swap (.order number fromResource amount minOut))]
    else
      let signer ← genActor
      let near ← weighted (pure 0) [(9, pure 0), (1, pure 1)]
      pure <| es.swaps.orders.toList.map fun (((number, fromResource), account), o) =>
        let round := (es.swaps.round? number).elim Swaps.Round.zero (·.round)
        (signer, Action.swap (.settle number fromResource account (round.out fromResource o.amount + near)))
  let applies (s : Swaps.SwapState) := candidates.filter fun (signer, a) =>
    (nextSwaps now a signer es.base s).isSome
  let accepted := applies es.swaps
  let more (s : Swaps.SwapState) := (applies s).filter (· ∉ accepted)
  -- Payments that only a pool owing more would make.
  let rich (p : Swaps.Pool) := { p with owedX := 10 ^ 9, owedY := 10 ^ 9 }
  let short := more { es.swaps with pool := es.swaps.pool.map rich }
  -- Orders that only the signer's own order of the round leaves no room for.
  let full := more { es.swaps with orders := ∅ }
  let any ← pick (← genActor, .swap (.settle 0 0 (← genActor) (← genSmall))) candidates
  weighted (pure any)
    [(2, pick any accepted), (2, pick any short), (4, pick any full), (1, pure any)]

/-- The same action with one field changed. -/
def bendAgentAction (a : Agents.AgentAction) : Gen Agents.AgentAction := do
  let which ← below 5
  let off (n : Nat) := if which % 2 = 0 then n + 1 else n - 1
  match a with
  | .spend room number r recipient x => pure (match which with
    | 0 => .spend room (number + 1) r recipient x
    | 1 => .spend room number (r + 1) recipient x
    | 2 => .spend room number r (recipient + 1) x
    | _ => .spend room number r recipient (off x))
  | .trade room round r x minOut => pure (match which with
    | 0 => .trade room (round + 1) r x minOut
    | 1 => .trade room round (r + 1) x minOut
    | _ => .trade room round r (off x) minOut)
  | .pauseAgent room paused => pure (.pauseAgent room !paused)
  | .payShare room member r x => pure (match which with
    | 0 => .payShare room (member + 1) r x
    | 1 => .payShare room member (r + 1) x
    | _ => .payShare room member r (off x))
  | .returnShares room r x => pure (match which with
    | 0 => .returnShares room (r + 1) x
    | _ => .returnShares room r (off x))

/-- An action of a room's agent or its steward, or a payment to a member, of
    constructor index `kind`, and its signer: usually a pair that the laws of
    `es` accept in turn `now`, with an amount at one of its limits. -/
def genAgentStep (es : ExtendedState) (now : Governance.Turn) (kind : Nat) :
    Gen (ActorId × Action) := do
  let payee ← weighted (pick 4 users) [(6, pick 4 users), (1, genActor)]
  let small ← range 1 5
  let sizes (limits : List Amount) := small :: limits.filter (0 < ·)
  let candidates : List (ActorId × Agents.AgentAction) := es.laws.toList.flatMap fun
    | ⟨.allowance room number, a⟩ =>
      if kind ≠ 43 then [] else
        let t := a.terms
        let agent : ActorId := (es.laws.get? (.agent room)).elim 4 (·.account)
        let recipient := if t.recipient = 0 then payee else t.recipient
        let held := getBalance es.base t.resource (Governance.treasuryOf room)
        (sizes [min t.perPayment (min held (t.perPeriod - a.spentIn now)), t.perPayment, t.perPeriod - a.spentIn now]).map
          fun x => (agent, .spend room number t.resource recipient x)
    | ⟨.agent room, a⟩ =>
      if kind = 45 then
        let steward : ActorId := (es.governance.room? room).elim 4 (·.steward)
        [(steward, .pauseAgent room !a.paused)]
      else if kind = 44 then
        ([0, 1] : List ResourceId).flatMap fun r =>
          let (most, keep) := a.trades.of r
          let held := getBalance es.base r (Governance.treasuryOf room)
          (sizes [min most (held - keep), most, held - keep]).map fun x =>
            (a.account, .trade room (Swaps.roundOf now) r x 1)
      else []
    | ⟨.shares room, p⟩ =>
      if kind = 46 then users.map fun member => (payee, .payShare room member p.resource p.each)
      else if kind = 47 then [(payee, .returnShares room p.resource (p.each * p.left.toNat))]
      else []
    | ⟨.lastShare .., _⟩ => []
  let fits := candidates.filter fun (_, a) => a.payment?.all (·.2.2.2 < Laws.maxAmount)
  let accepted := fits.filter fun (signer, a) => es.records.accepts now (.agent a) signer es.base
  let any ← pick (← genActor, .pauseAgent 1 true) fits
  let near ← pick any accepted
  let (signer, a) ← weighted (pure near)
    [(8, pure near), (2, pure any), (1, do pure (← genActor, near.2)), (4, do pure (near.1, ← bendAgentAction near.2))]
  pure (signer, .agent a)

/-- The turns from which something else applies to a deal. -/
def dealTurns (d : Deals.Deal) : List Nat :=
  let round (r : Deals.JuryRound) : List Nat :=
    let drawn := r.drawPeriod * Deals.drawTurns
    [drawn, drawn + Deals.firstSetTurns, drawn + Deals.firstSetTurns + Deals.spareTurns, r.start.toNat + Deals.juryTurns] ++
      r.decided.toList.map fun (t, _) => t.toNat + Deals.dayTurns
  d.terms.last.toNat :: (d.offered.toNat + Deals.answerTurns) ::
    (d.first.toList ++ d.appeal.toList.map (·.1)).flatMap round

/-- A turn near one that matters to the deals of `s`. -/
def genDealTurn (s : Deals.DealState) : Gen Nat := do
  let turns := s.deals.toList.flatMap (dealTurns ·.2)
  let near ← pick dealEpoch turns
  weighted (pure near)
    [(3, pure near), (1, pure (near - 1)), (2, do pure (near + (← range 0 60))), (3, range dealEpoch (dealEpoch + 60))]

/-- What the signer might do about a deal in turn `now`, with every amount as
    the rules have it.  `draw` is what is drawn for a period. -/
def dealMoves (now : Governance.Turn) (draw : Nat → UInt64) (signer : ActorId)
    (share : Amount) (seat : Nat) (choice : Deals.Side) (kind : Nat) (id : Deals.DealId)
    (d : Deals.Deal) : List Deals.DealAction :=
  let t := d.terms
  match kind with
  | 38 => [.accept id]
  | 39 =>
    let deposit := if d.sideOf signer = some .payee then t.deposit else 0
    [.offer id (share % (t.amount + 1)) t.text t.resource deposit]
  | 40 => [false, true].filterMap fun onAppeal => do
      let r ← d.round onAppeal
      let random := draw r.drawPeriod
      let seat := UInt64.ofNat (seat % r.seats onAppeal now)
      let place := UInt64.ofNat (Deals.pick random id onAppeal seat % d.places.toNat)
      pure (.ballot id t.pool onAppeal seat place (UInt64.ofNat r.drawPeriod) random choice t.resource (d.jurorPay onAppeal))
  | 41 => [.appeal id t.resource d.bond]
  | _ =>
    let results := (d.result now).toList ++ ((d.sideOf signer).map d.giveUp).toList
    results.map fun res =>
      let (toPayer, toPayee, rest) := d.split res
      .close id t.resource t.payee d.appellant toPayer toPayee rest

/-- The same action with one field changed. -/
def bendDealAction (a : Deals.DealAction) : Gen Deals.DealAction := do
  let which ← below 7
  let off (n : Nat) := if which % 2 = 0 then n + 1 else n - 1
  match a with
  | .openPool pool r x => pure (if which < 4 then .openPool (3 - pool) r x else .openPool pool (r + 1) (off x))
  | .setPlace pool place juror => pure (.setPlace pool (place + 1) juror)
  | .openDeal number t => pure (match ← below 9 with
    | 0 => .openDeal (number + 1) t
    | 1 => .openDeal number { t with payee := t.payer }
    | 2 => .openDeal number { t with payee := courtActor }
    | 3 => .openDeal number { t with agent := t.payee }
    | 4 => .openDeal number { t with fallback := t.amount + 1 }
    | 5 => .openDeal number { t with minPay := t.amount / 3 + 1 }
    | 6 => .openDeal number { t with resource := t.resource + 1 }
    | 7 => .openDeal number { t with pool := 3 - t.pool }
    | _ => .openDeal number { t with minPay := 0 })
  | .accept deal => pure (.accept (deal.1, deal.2 + 1))
  | .offer deal share file r deposit => pure (match which with
    | 0 => .offer (deal.1, deal.2 + 1) share file r deposit
    | 1 => .offer deal share file (r + 1) deposit
    | 2 => .offer deal (2 ^ 113) file r deposit
    | _ => .offer deal share file r (off deposit))
  | .ballot deal pool onAppeal seat place period random choice r pay => pure (match which with
    | 0 => .ballot deal (3 - pool) onAppeal seat place period random choice r pay
    | 1 => .ballot deal pool onAppeal (seat + 7) place period random choice r pay
    | 2 => .ballot deal pool onAppeal seat (place + 1) period random choice r pay
    | 3 => .ballot deal pool onAppeal seat place (period + 1) random choice r pay
    | 4 => .ballot deal pool onAppeal seat place period (random + 1) choice r pay
    | 5 => .ballot deal pool onAppeal seat place period random choice (r + 1) pay
    | _ => .ballot deal pool onAppeal seat place period random choice r (off pay))
  | .appeal deal r bond => pure (match which with
    | 0 => .appeal (deal.1, deal.2 + 1) r bond
    | 1 => .appeal deal (r + 1) bond
    | _ => .appeal deal r (off bond))
  | .close deal r payee appellant x y z => pure (match which with
    | 0 => .close (deal.1, deal.2 + 1) r payee appellant x y z
    | 1 => .close deal (r + 1) payee appellant x y z
    | 2 => .close deal r (payee + 1) appellant x y z
    | 3 => .close deal r payee (appellant + 1) x y z
    | 4 => .close deal r payee appellant (off x) y z
    | 5 => .close deal r payee appellant x (off y) z
    | _ => .close deal r payee appellant x y (z + 1))

/-- A deal action of constructor index `kind` and its signer, usually a pair
    the deals of `es` accept in turn `now`. -/
def genDealStep (es : ExtendedState) (now : Governance.Turn) (draw : Nat → UInt64) (kind : Nat) :
    Gen (ActorId × Action) := do
  let s := es.deals
  -- Now and then what only a later turn accepts: after the draw, or on the
  -- day that calls more seats.
  let now := now + (← weighted (pure 0) [(6, pure 0), (1, pure 3), (1, pure (.ofNat Deals.firstSetTurns))])
  let signers := courtActor :: users
  let candidates : List (ActorId × Deals.DealAction) ← match kind with
    | 35 => (3 :: juryPools).mapM fun pool => do
        pure (← pick 4 users, .openPool pool (← genResource) (← genDealAmount 3000))
    | 36 => juryPools.flatMapM fun pool => do
        let juror ← weighted (pure 0) [(1, pure 0), (2, pick 4 users)]
        let places := (s.pool? pool).elim 1 (·.places.toNat + 1)
        pure (users.flatMap fun signer => (List.range (min places 6)).map fun place =>
          (signer, .setPlace pool (UInt64.ofNat place) juror))
    | 37 => signers.mapM fun signer => do
        let t ← genTerms signer
        -- Usually in the pool's money.
        let ours := (s.pool? t.pool).elim t.resource (·.resource)
        let t := { t with resource := ← weighted (pure ours) [(7, pure ours), (1, pure t.resource)] }
        let last ← weighted (pure 5) [(8, range 1 60), (1, pure 0)]
        -- Usually an amount that the signer has.
        let held := getBalance es.base t.resource signer
        let t ← if held < 40 then pure t else do
          let amount ← range 6 (min 900 (held * 3 / 4))
          pure { t with amount, fallback := ← range 0 amount, minPay := ← range 1 (amount / 40 + 1) }
        pure (signer, .openDeal ((s.count? signer).getD 0) { t with last := now + UInt64.ofNat last })
    | _ => do
        let share ← range 0 900
        let seat ← weighted (range 0 2) [(3, range 0 2), (2, range 0 8), (1, range 0 30)]
        let choice ← pick .payer [.payer, .payee]
        pure (s.deals.toList.flatMap fun (id, d) => signers.flatMap fun signer =>
          (dealMoves now draw signer share seat choice kind id d).map (signer, ·))
  let accepted := candidates.filter fun (signer, a) => (a.apply now signer s).isSome
  let any ← pick (← genActor, .accept (4, 9)) candidates
  let near ← pick any accepted
  let (signer, a) ← weighted (pure any)
    [(6, pure near), (2, pure any), (1, pure (courtActor, near.2)), (6, do pure (near.1, ← bendDealAction near.2))]
  pure (signer, .deal a)

/-! ## Policy tables -/

/-- A grant of a kind.  Half of them have one limit, a cap near the amount
    `a` moves of its resource; the rest have each limit or not. -/
def genGrant (a : Action) (kind : Nat) : Gen KindGrant := do
  let list (xs : List UInt64) : Gen (Option (List UInt64)) := do
    if ← chance 1 3 then pure (some (← subset 2 3 xs)) else pure none
  if ← chance 1 2 then
    return { kind, amountCaps := ← a.resource?.toList.mapM fun r => do pure (r, ← genCapFor a) }
  pure { kind, resources := ← list resources, selfBound := ← chance 1 6
         counterparties := ← list actors
         amountCaps := ← (← subset 1 2 resources).mapM fun r => do
           pure (r, ← genCapFor a) }

/-- The table a case is judged by: usually the binary's, else one whose
    rule for the signer grants the action's kind or says nothing of it, or
    one that allows everything, which leaves the ledger's own rules. -/
def genCaseTable (signer : ActorId) (a : Action) : Gen PolicyTable := do
  let kind := a.tag
  let other ← range 0 47
  let rule (kinds : List Nat) : Gen PolicyRule := do
    pure { grants := ← kinds.mapM (genGrant a), otherKinds := ← chance 2 3 }
  let drawn : Gen PolicyTable := do
    let near ← rule (if other < kind then [other, kind] else [kind])
    let far ← rule (if other = kind then [] else [other])
    let row (rule : PolicyRule) : PolicyRow := { signer, rule }
    pure (← pick { rows := [], default := near }
      [ { rows := [], default := near }, { rows := [row near], default := far },
        { rows := [row far], default := near } ])
  let allows : PolicyTable := { rows := [], default := { grants := [], otherKinds := true } }
  weighted (pure binaryTable)
    [(3, pure binaryTable), (if kind = 13 then 6 else 2, drawn), (1, pure allows)]

/-! ## Cases -/

/-- One adjudicated step's inputs. -/
structure GenCase where
  /-- The committed pre-state. -/
  es          : ExtendedState
  /-- The posted action. -/
  st          : LedgerAction
  /-- Its log index. -/
  idx         : Nat
  /-- The deployment's policy table. -/
  table       : PolicyTable

/-- The runtime configuration a case runs under. -/
def GenCase.config (c : GenCase) : RuntimeConfig :=
  { verify := mockVerify, policy := c.table.toPolicy, deploymentId := genDeploymentId }

/-- The signer a kind is usually submitted by: the bridge's account for a
    deposit, a user for budget purchases and sales (now and then the pool,
    which they refuse), any actor otherwise. -/
def preferredSigner (kind : Nat) : Gen ActorId :=
  if kind ∈ [13, 19] then pure bridgeActor
  else if kind ∈ [20, 32] then weighted (pick 4 users)
    [(5, pick 4 users), (1, pure gasPoolActor)]
  else genActor

/-- How L1's inbox records an action under an account: the bridge's holds the
    deposits, and no caller has it. -/
def inboxOrigin (account : ActorId) : Origin :=
  if account = bridgeActor then .deposited else .queued

/-- What the signer of `st` agreed to; what is not signed has no limits. -/
def limitsOf (st : LedgerAction) : Limits :=
  match st.origin with
  | .signed _ _ _ limits => limits
  | .queued | .deposited => {}

/-- What the signer of an action that costs `charge` in turn `turn` might agree
    to: usually that or more, sometimes one unit or one turn too few. -/
def genLimits (charge turn : Nat) : Gen Limits := do
  pure { maxCharge := UInt64.ofNat (← weighted (pure charge)
           [(8, range charge (charge + 3)), (1, pure (charge - 1))])
         lastTurn := UInt64.ofNat (← weighted (pure turn)
           [(8, range turn (turn + 3)), (1, pure (turn - 1))])
         relayOnly := ← chance 1 8 }

/-- One case. -/
def genCase : Gen GenCase := do
  let es ← genState
  -- The last kinds of a deal have the most rules.
  let kind ← weighted (pick 0 liveActionTags) [(4, pick 0 liveActionTags), (1, range 40 42)]
  -- An enactment usually comes in the turns a proposal that passed has, and
  -- an order in those of the last round.
  let passed := es.governance.proposals.toList.filter fun (_, p) =>
    p.outcome = .pending && p.passes
  let turn ← match kind, passed, es.swaps.pool with
    | 31, (_, first) :: _, _ => do
        let (_, p) ← pick (⟨0, 0⟩, first) passed
        weighted (range 0 9)
          [(1, range 0 9), (4, do pure (p.closes + p.rule.delay.toNat + (← below p.rule.grace.toNat)))]
    -- A juror has a week from the draw, and an appeal a day from the ruling.
    | 40, _, _ => do
        let open' := es.deals.deals.toList.filterMap fun (_, d) => do
          let r ← d.appeal.map (·.1) <|> d.first
          if r.decided.isSome then none else some (r.drawPeriod * Deals.drawTurns)
        let since ← range 0 (Deals.juryTurns + 9)
        pure ((← pick dealEpoch open') + (← weighted (pure since) [(3, pure since), (2, below 4)]) - 3)
    | 41, _, _ => do
        let rulings := es.deals.deals.toList.filterMap fun (_, d) =>
          if d.appeal.isSome then none else d.first.bind (·.decided) |>.map (·.1.toNat)
        pure ((← pick dealEpoch rulings) + (← range 0 (Deals.dayTurns + 9)))
    | 35, _, _ | 36, _, _ | 37, _, _ | 38, _, _ | 39, _, _ | 42, _, _ =>
        genDealTurn es.deals
    | 33, _, some p | 44, _, some p => do pure (2 * p.number.toNat + (← weighted (below 2) [(4, below 2), (1, range 2 9)])
        - (← weighted (pure 0) [(7, pure 0), (1, pure 2)]))
    | _, _, _ => range 0 9
  let idx := turn * Governance.slotsPerTurn + (← range 0 12)
  let signer ← weighted genActor [(7, preferredSigner kind), (3, genActor)]
  -- A delegated top-up needs a recipient that names the signer, which a
  -- drawn policy rarely does.
  let es ← if kind = 20 && (← chance 1 2) then do
      let consent : LocalPolicy := ⟨[.allowTopUpFrom [signer]]⟩
      pure { es with localPolicies := es.localPolicies.insert (← pick 4 users) consent }
    -- A gas pool or an AMM reserve with no room left for its share.
    else if kind = 19 && (← chance 1 2) then
      let full ← pick gasPoolActor [gasPoolActor, ammReserveActor]
      pure { es with base := setBalance es.base 0 full (Laws.maxAmount - 1 - (← below 3)) }
    else pure es
  let (signer, action) ← if kind ∈ [26, 27, 28, 29, 30, 31] then genRoomStep es (Governance.turnOf idx) kind
    else if kind ∈ [33, 34] then genSwapStep es (Governance.turnOf idx) kind
    else if kind ∈ [35, 36, 37, 38, 39, 40, 41, 42] then do
      let seed ← word
      genDealStep es (Governance.turnOf idx) (seed + UInt64.ofNat ·) kind
    else if 43 ≤ kind then genAgentStep es (Governance.turnOf idx) kind
    else do pure (signer, ← genActionOfKind es signer kind)
  let es ← match action with
    -- A budget with hardly any room left for the units.
    | .topUpActionBudget recipient units => do
        if ← chance 1 8 then
          pure { es with budgets := es.budgets.insert recipient (2 ^ 64 - 1 - (← range 0 units)) }
        else pure es
    -- A pool that hardly has room to owe more.
    | .swap (.settle ..) => do
        let full := Laws.maxAmount - 1
        let pool ← weighted (pure es.swaps.pool)
          [ (6, pure es.swaps.pool)
          , (1, pure (es.swaps.pool.map ({ · with owedX := full, owedY := full }))) ]
        pure { es with swaps := { es.swaps with pool } }
    -- A jury without places, or one that has cast every vote.
    | .deal (.ballot id _ onAppeal ..) => do
        let some d := es.deals.deal? id | pure es
        let some r := d.round onAppeal | pure es
        let full := UInt64.ofNat (Deals.jurySize onAppeal / 2)
        let (places, r) ← weighted (pure (d.places, r))
          [ (6, pure (d.places, r)), (1, pure (0, r))
          , (1, pure (d.places, { r with forPayer := full, forPayee := full + 1 })) ]
        let d := { d.afterBallot onAppeal r with places }
        pure { es with deals := { es.deals with deals := es.deals.deals.insert id d } }
    | _ => pure es
  -- Often a policy of the signer's that has something to say of this action.
  let es ← if ← chance 1 4 then do
      pure { es with localPolicies := es.localPolicies.insert signer (← genAimedPolicy action) }
    else pure es
  -- Often a signer that nothing but the rules keeps from acting.
  let es ← if ← chance 1 2 then do
      let paid : Option (ResourceId × ActorId × Laws.Credits) := match action with
        | .deal a => a.payment? signer
        | _ => none
      let base := match paid with
        | some (r, payer, cs) =>
          let sum := cs.foldl (fun n (c : ActorId × Amount) => n + c.2) 0
          if payer = signer then setBalance es.base r signer (max (getBalance es.base r signer) sum)
          else es.base
        | none => match action with
          | .agent a => a.payment?.elim es.base fun (r, payer, _, x) =>
              setBalance es.base r payer (max (getBalance es.base r payer) x)
          | _ => es.base
      pure { es with base
                     registry := es.registry.insert signer (mockPubKey signer.toNat)
                     budgets := es.budgets.insert signer (max 9 (es.budgets.balance signer)) }
    else pure es
  let expected := expectsNonce es signer
  let nonce ← weighted (pure expected) [(9, pure expected), (1, do pure (expected + (← range 1 2)))]
  let sig ← weighted (pure (mockSign ByteArray.empty ByteArray.empty))
    [(19, pure (mockSign ByteArray.empty ByteArray.empty)), (1, pure ByteArray.empty)]
  -- Often the poster gets less than the charge, sometimes nothing.
  let charge ← range 0 4
  let terms :=
    { charge, poster := ← genActor, pay := ← range 0 charge, relayed := ← chance 1 3 }
  -- A deposit is nearly always one that L1 recorded.
  let signed := Origin.signed nonce sig terms (← genLimits charge turn)
  let origin ← if signer = bridgeActor ∧ kind ∈ [13, 19] then
      weighted (pure .deposited) [(7, pure .deposited), (1, pure signed)]
    else pure signed
  pure { es, st := { action, signer, origin }, idx
         table := ← genCaseTable signer action }

/-- The first `n` cases of the stream `seed` names. -/
def genCases (seed n : Nat) : List GenCase := (replicateGen n genCase).run' seed

/-! ## Classification

What the distribution test counts: the kind, whether the kernel
precondition held, whether a write would cross its width, the
runtime's verdict, which opened cells exist in the pre-state, and
whether two of the step's writes name one cell. -/

/-- The runtime's verdict on a case. -/
inductive StepVerdict where
  /-- Admitted and applied. -/
  | accepted
  /-- Refused by `BridgeAdmissibleWith`. -/
  | notAdmissible
  /-- Admissible but refused by the budget gate. -/
  | budgetRejected
  /-- Admissible, but dearer or later than its signer agreed to. -/
  | pastLimits
  deriving Repr, DecidableEq, BEq

/-- The runtime's verdict on `c`. -/
def GenCase.verdict (c : GenCase) : StepVerdict :=
  match runtimeStep c.config c.es c.idx c.st with
  | .ok _ => .accepted
  | .error .notAdmissible => .notAdmissible
  | .error .budgetRejected => .budgetRejected
  | .error .pastLimits => .pastLimits

/-- Whether the kernel precondition of the action holds at the
    pre-state. -/
def GenCase.preHolds (c : GenCase) : Bool :=
  let t := c.st.action.toTransition c.st.signer
  @decide (t.pre c.es.base) (t.decPre c.es.base)

/-- Whether the step writes past a fixed-width head. -/
def GenCase.crossing (c : GenCase) : Bool :=
  !widthGate c.st c.es

/-- Whether the action does so itself, whatever its poster is paid. -/
def GenCase.actionCrosses (c : GenCase) : Bool :=
  !widthGate ⟨c.st.action, c.st.signer, .queued⟩ c.es

/-- The cells the step's multiproof opens. -/
def GenCase.frontier (c : GenCase) : List CellTag :=
  multiFrontierOf hashBytes c.st c.es.bridge.nextWdId

/-- How many opened cells exist in the pre-state, and how many do not. -/
def GenCase.presentAbsent (c : GenCase) : Nat × Nat :=
  let keys := (stateCellEntries hashBytes c.es).map Prod.fst
  let present := c.frontier.filter fun t => keys.contains (smtCellKey hashBytes t)
  (present.length, c.frontier.length - present.length)

/-- Whether two of the action's writes name the same cell.  The first write
    is the poster's, which any action's signer can be. -/
def GenCase.duplicateCells (c : GenCase) : Bool :=
  let ws := (verifierWriteCells c.st c.es.bridge.nextWdId).tail
  ws.eraseDups.length != ws.length

end LegalKernel.Test.Gen
