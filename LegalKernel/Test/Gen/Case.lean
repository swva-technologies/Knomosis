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
import LegalKernel.Test.Gen.Rng

/-!
LegalKernel.Test.Gen.Case — seeded generation of step cases for the
mirror-differential corpora (remediation plan §11.1 MX.1, Genesis Plan
§15D.9).

A `GenCase` is everything one adjudicated step depends on: a
pre-state, a signed action, its log index and the deployment's epoch
length.  `genCases seed n` is a pure function of its arguments, so a
corpus entry is reproduced from its seed and position alone.

**Shape of the draws.**  States live over eight actors (the four
reserved ones, `bridgeActor` to `ammReserveActor`, and four users) and
three resources (the two mirrored legs and one plain resource), small
enough that two draws often touch the same cell.  Each sub-state is
populated sparsely, so a cell a step opens is sometimes present and
sometimes absent.  Balances are mostly small, sometimes exactly what
an action needs, sometimes within a few units of `Laws.maxAmount`, so
both outcomes of every arithmetic precondition occur.  Epoch budgets and
the withdrawal counter are sometimes within three of their 8-byte
heads, and a registered key sometimes has a refused length, so the width
gate refuses some cases of every kind it can refuse.  Every one of
the twenty-five live action kinds is drawn with equal weight (index 23
is the retired `ammSwap` and never drawn).  The signer is drawn first,
usually the one the kind expects (the bridge actor for bridge-only
kinds, a user for budget purchases), and the action is usually about
that signer; the nonce is
usually the expected one; the signature usually passes `mockVerify`.
The authority policy is the binary's own: the gas-pool and AMM-reserve
deployment table, so the policy's refusals are exercised too.

**Well-formedness.**  `wellFormed` is what the runtime maintains and
the commitment assumes: every balance and bridge amount is under
`Laws.maxAmount`, every pending withdrawal sits at its own id below
`nextWdId`.  The distribution test checks every generated state
against it.
-/

namespace LegalKernel.Test.Gen

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Disputes
open LegalKernel.Runtime
open LegalKernel.FaultProof
open LegalKernel.Test.MockCrypto

/-! ## The universe -/

/-- The actors a case draws from: the four reserved ones, then users. -/
def actors : List ActorId := [bridgeActor, gasPoolActor, sequencerActor, ammReserveActor, 4, 5, 6, 7]

/-- The resources a case draws from: the ETH and BOLD legs and one more. -/
def resources : List ResourceId := [0, 1, 2]

/-- The action kinds drawn: every constructor index but the retired 23. -/
def liveKinds : List Nat := (List.range 26).filter (· ≠ 23)

/-- The deployment identifier every case signs under. -/
def genDeploymentId : ByteArray := ByteArray.mk (Array.replicate 32 0x5A)

/-- The gas-pool caps of the generated deployment. -/
def genGasPoolConfig : GasPoolConfig := { maxDrainPerActionEth := 5, maxDrainPerActionBold := 5 }

/-- The generated deployment's budget price list: refunds on the ETH
    leg (the one refund leg), mint prices on both legs, and a per-action
    refund cap a large draw can exceed.  BOLD top-ups and refunds are
    therefore refused, which the distribution suite counts as refusals. -/
def genPricing : BudgetPricing :=
  { refundRateEth := 2, mintPriceEth := 2, mintPriceBold := 3, refundCapEth := 20 }

/-- The generated deployment's authority policy: the binary's table with
    the gas pool and the AMM reserve both enabled. -/
def genPolicy : AuthorityPolicy := (deploymentTable (some genGasPoolConfig) (some {})).toPolicy

/-! ## Primitive draws -/

/-- An actor. -/
def genActor : Gen ActorId := pick bridgeActor actors

/-- A resource. -/
def genResource : Gen ResourceId := pick 0 resources

/-- A small 32-byte blob, distinct per draw index. -/
def genBytes32 : Gen ByteArray := do
  let b ← below 256
  pure (ByteArray.mk (Array.replicate 32 (UInt8.ofNat b)))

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
    [ (1, do pure (.denyTags [← pick 0 liveKinds])),
      (1, do pure (.requireRecipientIn (← genResource) (← subset 1 2 actors))),
      (1, do pure (.capAmount (← genResource) (← range 0 20))),
      (2, do pure (.allowTopUpFrom (← subset 1 2 actors))) ]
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

/-! ## States -/

/-- A pre-state.  Each sub-state map is filled sparsely over the
    universe; the budget policy's epoch and the per-actor budgets are
    drawn so that normalisation, consumption and refusal all occur. -/
def genState : Gen ExtendedState := do
  let mut base := genesisState
  for r in resources do
    for a in actors do
      if ← chance 1 2 then base := setBalance base r a (← genBalance)
  -- The AMM reserve usually holds liquidity above the swap floor.
  if ← chance 3 4 then
    for r in resources do
      base := setBalance base r ammReserveActor (← range AmmMath.minimumLiquidity 3000)
  let mut registry : KeyRegistry := ∅
  for a in actors do
    if ← chance 5 6 then registry := registry.insert a (mockPubKey a.toNat)
  let mut nonces : NonceState := NonceState.empty
  for a in actors do
    if ← chance 1 2 then nonces := { next := nonces.next.insert a (← range 0 5) }
  let mut budgets : EpochBudgetState := ∅
  for a in actors do
    if ← chance 1 2 then
      budgets := budgets.insert a { lastSeenEpoch := ← range 0 3, budgetBalance := ← genCounter 12 }
  let mut policies : LocalPolicies := ∅
  for a in actors.drop 4 do
    if ← chance 1 3 then policies := policies.insert a (← genLocalPolicy)
  let mut consumed : Std.TreeMap DepositId DepositRecord compare := ∅
  for d in List.range 6 do
    if ← chance 1 3 then
      consumed := consumed.insert d
        { resource := ← genResource, userAmount := ← range 0 40,
          poolAmount := ← range 0 10, budgetGrant := ← range 0 5 }
  let nextWdId ← genCounter 4
  let mut pending : Std.TreeMap WithdrawalId PendingWithdrawal compare := ∅
  for w in List.range (min nextWdId 4) do
    if ← chance 1 2 then
      pending := pending.insert w
        { resource := ← genResource, recipient := ← genEthAddress,
          amount := ← range 1 40, l2LogIndex := ← range 0 20, wdId := w }
  let bridge : BridgeState :=
    { consumed, pending, nextWdId,
      boldCircuitClosed := ← chance 1 8,
      ammDisabled := ← chance 1 4 }
  let policy := BudgetPolicy.bounded (← range 0 3) (← range 1 2) (← range 0 3)
    (← pick 0 [0, 1, 2, 3, 4])
  pure { base, nonces, registry, bridge, localPolicies := policies,
         epochBudgets := budgets, budgetPolicy := policy }

/-- What the runtime keeps true of every state and the commitment
    relies on: balances and bridge amounts under `Laws.maxAmount`, and
    every pending withdrawal stored at its own id below `nextWdId`. -/
def wellFormed (es : ExtendedState) : Bool :=
  es.base.balances.toList.all (fun p => p.2.toList.all (fun q => decide (q.2 < Laws.maxAmount))) &&
  es.bridge.consumed.toList.all (fun p =>
    decide (p.2.userAmount < Laws.maxAmount ∧ p.2.poolAmount < Laws.maxAmount)) &&
  es.bridge.pending.toList.all (fun p =>
    decide (p.1 < es.bridge.nextWdId ∧ p.2.wdId = p.1 ∧ p.2.amount < Laws.maxAmount))

/-! ## Actions -/

/-- An action of constructor index `kind`, aimed at `es`: amounts are
    drawn against the balance they draw on, so both precondition
    outcomes are reachable for every kind that has one. -/
def genActionOfKind (es : ExtendedState) (signer : ActorId) (kind : Nat) : Gen Action := do
  let bal (r : ResourceId) (a : ActorId) : Amount := getBalance es.base r a
  let r ← genResource
  -- ETH is the generated refund leg, so it is drawn most often.
  let gasR ← weighted genResource [(5, pure 0), (2, pure 1), (1, pure 2)]
  let a ← weighted genActor [(3, pure signer), (1, genActor)]
  let b ← weighted genActor [(1, pure a), (4, genActor)]
  match kind with
  | 0  => do
      -- Sometimes a receiver with little room left under the ceiling.
      let full := actors.filter fun x => x ≠ a && bal r x > Laws.maxAmount / 2
      let b ← weighted (pure b) [(3, pure b), (1, pick b full)]
      pure (.transfer r a b (← genAmountFor (bal r a)))
  | 1  => pure (.mint r a (← genAmountFor (Laws.maxAmount - 1 - bal r a)))
  | 2  => pure (.burn r a (← genAmountFor (bal r a)))
  | 3  => pure (.freezeResource r)
  | 4  => pure (.replaceKey a (← genKey))
  | 5  => pure (.reward r a (← genAmountFor (Laws.maxAmount - 1 - bal r a)))
  | 6  => pure (.distributeOthers r a (← genAmountFor 10))
  | 7  => pure (.proportionalDilute r a (← genAmountFor 10))
  | 8  => pure (.dispute { challenger := a, claim := .signatureInvalid (← range 0 5),
                           evidence := ByteArray.empty, nonce := ← range 0 5,
                           sig := ByteArray.empty })
  | 9  => pure (.disputeWithdraw (← range 0 5))
  | 10 => pure (.verdict { disputeId := ← range 0 5, outcome := .upheld,
                           rationale := ByteArray.empty, signatures := [] })
  | 11 => pure (.rollback (← range 0 5))
  | 12 => do
      -- Usually a first-time registration, which is all conjunct 7 admits.
      let fresh := actors.filter fun x => es.registry[x]?.isNone
      let who ← weighted genActor [(3, pick b fresh), (1, genActor)]
      pure (.registerIdentity who (← genKey))
  | 13 => pure (.deposit r a (← genAmountFor (Laws.maxAmount - 1 - bal r a)) (← range 0 7))
  | 14 => pure (.withdraw r a (← genAmountFor (bal r a)) (← genEthAddress))
  | 15 => pure (.declareLocalPolicy (← genDeclaredPolicy))
  | 16 => pure .revokeLocalPolicy
  | 17 => pure (.faultProofChallenge (← genBytes32) (← range 0 5) (← range 5 10) (← genBytes32))
  | 18 => pure (.faultProofResolution (← genBytes32) (← range 0 3) a (← range 0 5))
  | 19 => do
      let pool ← weighted genActor [(3, pure gasPoolActor), (1, genActor)]
      let poolAmount ← weighted (range 0 10)
        [(4, range 0 10), (1, do pure (Laws.maxAmount - 1 - (← below 3)))]
      pure (.depositWithFee r a pool (← range 0 40) poolAmount (← genSmall) (← range 0 7)
              (← weighted (range 0 poolAmount)
                [ (3, range 0 poolAmount), (1, pure poolAmount),
                  (1, pure (min (poolAmount + 1) (Laws.maxAmount - 1))) ]))
  | 20 | 21 => do
      let pool ← weighted genActor [(3, pure gasPoolActor), (1, genActor)]
      let inc ← genSmall
      -- Usually priced to pass the price check, sometimes not.
      let gas ← weighted (genAmountFor (bal gasR signer))
        [ (3, do pure (max (inc * genPricing.mintPrice gasR) 1 + (← below 3))),
          (1, genAmountFor (bal gasR signer)) ]
      -- A delegated top-up usually names a recipient that consented.
      let consenting := actors.filter fun x => x ≠ signer && delegatedTopUpConsentBool es x signer
      let recipient ← weighted (pure b) [(3, pick b consenting), (1, pure b)]
      if kind = 20 then pure (.topUpActionBudget gasR gas inc pool)
      else pure (.topUpActionBudgetFor recipient gasR gas inc pool)
  | 22 => do
      let pool ← weighted genActor [(3, pure gasPoolActor), (1, genActor)]
      let rate ← weighted genSmall [(4, pure (genPricing.refundRate gasR)), (1, genSmall)]
      let units ← weighted genSmall [(3, pure 1), (1, genSmall)]
      pure (.claimBudgetRefund gasR units rate pool)
  | 24 => do
      let reserve ← weighted genActor [(3, pure ammReserveActor), (1, genActor)]
      let pool ← weighted genActor [(3, pure gasPoolActor), (1, genActor)]
      let amount ← weighted (genAmountFor (bal r reserve))
        [(3, pure (bal r reserve)), (1, genAmountFor (bal r reserve))]
      pure (.reclaimAmmReserves r amount reserve pool)
  | _  => do
      let reserve ← weighted genActor [(3, pure ammReserveActor), (1, genActor)]
      -- Usually a leg the user actually holds.
      let r ← weighted (pure r) [(3, pick r (resources.filter fun x => bal x a ≥ 5)), (1, pure r)]
      let toR ← weighted genResource [(1, pure r), (4, pick r (resources.filter (· ≠ r)))]
      -- A swap below a few units quotes nothing against the floor-sized
      -- reserve, so the input is usually a sizeable share of the balance.
      let amountIn ← weighted (genAmountFor (bal r a))
        [(3, range (min 5 (bal r a)) (bal r a)), (1, genAmountFor (bal r a))]
      pure (.reserveSwap r toR a amountIn (← range 0 3) reserve)

/-! ## Cases -/

/-- One adjudicated step's inputs. -/
structure GenCase where
  /-- The committed pre-state. -/
  es          : ExtendedState
  /-- The submitted action. -/
  st          : SignedAction
  /-- Its log index. -/
  idx         : Nat

/-- The runtime configuration every case runs under. -/
def genConfig : RuntimeConfig :=
  { verify := mockVerify, policy := genPolicy, deploymentId := genDeploymentId,
    pricing := genPricing }

/-- The signer a kind is usually submitted by: the bridge actor for the
    bridge-only kinds (`Action.isBridgeOnly`), a user for the budget
    purchases and refunds (which refuse the bridge and the pool) and
    for swaps, any actor otherwise. -/
def preferredSigner (kind : Nat) : Gen ActorId :=
  if kind ∈ [12, 13, 19, 24] then pure bridgeActor
  else if kind ∈ [20, 21, 22, 25] then pick 4 (actors.drop 4)
  else genActor

/-- One case.  The nonce is read off the epoch-advanced state, which is
    what the admission gate reads. -/
def genCase : Gen GenCase := do
  let es ← genState
  let kind ← pick 0 liveKinds
  let signer ← weighted genActor [(7, preferredSigner kind), (3, genActor)]
  let action ← genActionOfKind es signer kind
  let idx ← range 0 12
  let expected := expectsNonce (es.withAdvancedEpoch idx) signer
  let nonce ← weighted (pure expected) [(9, pure expected), (1, do pure (expected + (← range 1 2)))]
  let sig ← weighted (pure (mockSign ByteArray.empty ByteArray.empty))
    [(19, pure (mockSign ByteArray.empty ByteArray.empty)), (1, pure ByteArray.empty)]
  pure { es, st := { action, signer, nonce, sig }, idx }

/-- The first `n` cases of the stream `seed` names. -/
def genCases (seed n : Nat) : List GenCase := (replicateGen n genCase).run' seed

/-! ## Classification

What the distribution test counts: the kind, whether the kernel
precondition held, whether a write would cross its width, the runtime's verdict, which opened cells exist in
the pre-state, whether two of the step's writes name one cell, and
whether the log index crosses an epoch boundary. -/

/-- The runtime's verdict on a case. -/
inductive StepVerdict where
  /-- Admitted and applied. -/
  | accepted
  /-- Refused by `BridgeAdmissibleWith`. -/
  | notAdmissible
  /-- Admissible but refused by the budget gate. -/
  | budgetRejected
  deriving Repr, DecidableEq, BEq

/-- The runtime's verdict on `c`. -/
def GenCase.verdict (c : GenCase) : StepVerdict :=
  match runtimeStep genConfig c.es c.idx c.st with
  | .ok _ => .accepted
  | .error .notAdmissible => .notAdmissible
  | .error .budgetRejected => .budgetRejected

/-- The state the step sees: the pre-state with its epoch advanced. -/
def GenCase.effective (c : GenCase) : ExtendedState := c.es.withAdvancedEpoch c.idx

/-- Whether the kernel precondition of the action holds at the
    effective state. -/
def GenCase.preHolds (c : GenCase) : Bool :=
  let t := c.st.action.toTransition c.st.signer
  @decide (t.pre c.effective.base) (t.decPre c.effective.base)

/-- Whether the action writes past a fixed-width head. -/
def GenCase.crossing (c : GenCase) : Bool :=
  !widthGate c.st.action c.st.signer c.effective

/-- The cells the step's multiproof opens. -/
def GenCase.frontier (c : GenCase) : List CellTag :=
  multiFrontierOf hashBytes c.st.action c.st.signer c.es.bridge.nextWdId

/-- How many opened cells exist in the pre-state, and how many do not. -/
def GenCase.presentAbsent (c : GenCase) : Nat × Nat :=
  let keys := (stateCellEntries hashBytes c.es).map Prod.fst
  let present := c.frontier.filter fun t => keys.contains (smtCellKey hashBytes t)
  (present.length, c.frontier.length - present.length)

/-- Whether two of the step's writes name the same cell. -/
def GenCase.duplicateCells (c : GenCase) : Bool :=
  let ws := verifierWriteCells c.st.action c.st.signer c.es.bridge.nextWdId
  ws.eraseDups.length != ws.length

/-- Whether the case's log index advances the budget epoch. -/
def GenCase.epochBoundary (c : GenCase) : Bool :=
  c.effective.budgetPolicy != c.es.budgetPolicy

end LegalKernel.Test.Gen
