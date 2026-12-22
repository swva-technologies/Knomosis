-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.StepVM: what the L1 step computes,
pinned per piece and end to end (`step_vm.json`).

  * the canonical byte forms of cell values, and the absent value of each
    cell kind;
  * the derived post-values: the two uniform cells, the balances, and the
    record cells;
  * the write set of every action kind, from the action's L1 bytes;
  * whole steps: the bundle, the published pre-root and the published
    post-root the L1 must reach.

This module is not part of the trusted computing base.
-/

import LegalKernel.FaultProof.StepVMCoherence
import LegalKernel.FaultProof.Terminate
import LegalKernel.FaultProof.VerifierWrites
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.Runtime (hashBytes)
open LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence
open LegalKernel.Authority

namespace LegalKernel.Test.Bridge.CrossCheck.StepVM

/-- The base state every fixture builds on.

    `ExtendedState.empty` ships `budgetPolicy := .bounded 0 1 0` — a
    zero free tier at epoch 0.  `ActorBudget.empty` then never
    normalises, its balance stays 0, and the consume refuses for every
    signer, so the step returns the un-updated budgets
    and the corpus exercises the budget leg on NO entry.  That is how
    the epoch-budget write obligation went unnoticed for as long as it
    did: the only cross-stack evidence covering the reference apply
    was blind to half of it.

    A non-zero epoch against a real free tier makes the consume
    succeed, so the fixtures cover the divergence they exist to
    cover. -/
private def fixtureBase : ExtendedState :=
  { ExtendedState.empty with budgetPolicy := .bounded 100 1 1 0 }

/-- A minimal canonical `Dispute` payload (signatureInvalid
    claim against log index 0). -/
private def minimalDispute (challenger : ActorId) (nonceVal : Nonce) :
    Disputes.Dispute :=
  { challenger,
    claim := .signatureInvalid 0,
    evidence := ByteArray.empty,
    nonce := nonceVal,
    sig := ByteArray.empty }

/-! ### CBE value-encoder goldens (the state-root flip's foundation)

Once `executeStep` computes cell VALUES rather than hashing them, it
must produce each one in its canonical CBE byte form — the SMT leaf is
hashed over those bytes, so a value that is numerically right and
byte-wrong re-walks to a different root and the honest sequencer's root
becomes unreachable.

Two things make this worth a golden rather than an inspection.  The
CBE head is LITTLE-endian while `actionFieldsForL1` is big-endian, so
both orders live in the same contract and a wrong-endianness encoder
produces a plausible 9-byte value.  And the widths are FIXED, not
minimal — a uint is always 8 payload bytes even when the value fits in
one — because a length-minimal encoding would give two encodings of the
same number, and an SMT leaf must be a function of the value alone.

`solidity/src/lib/CBEEncode.sol` is the mirror.
-/

/-- Probe values for the CBE encoders: zero, one, byte and word
    boundaries, and the maxima each width admits.  The boundaries are
    where a fixed-width little-endian writer with an off-by-one goes
    wrong while every small value still passes. -/
def cbeUintGoldenVals : List Nat :=
  [0, 1, 0xFF, 0x0100, 0x0102030405060708, 0xFFFFFFFFFFFFFFFF]

/-- ...and for the 32-byte amount head. -/
def cbeAmountGoldenVals : List Nat :=
  [0, 1, 0xFF, 0x0100, 0x0102030405060708,
   0xFFFFFFFFFFFFFFFF, 0x0102030405060708090A0B0C0D0E0F10,
   0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF]

/-- Byte-string payloads: empty (whose 9-byte head is what
    distinguishes a present-empty registry entry from an absent one),
    one byte, and a 33-byte payload that crosses the word boundary. -/
def cbeBytesGoldenPayloads : List ByteArray :=
  [ ByteArray.empty
  , ByteArray.mk #[0xAB]
  , ByteArray.mk (Array.range 33 |>.map (fun i => UInt8.ofNat (i + 1))) ]

/-- Lean's actual CBE encoder output for each probe, for the Solidity
    side to byte-match against `CBEEncode`. -/
def cbeEncoderGoldens : List Test.Bridge.CrossCheck.Json :=
  let h := fun (v : Nat) => Test.Bridge.CrossCheck.hexFromBytes (uint256BE v)
  cbeUintGoldenVals.map (fun v =>
    .obj [ ("kind", .str "uint")
         , ("valueHex", .str (h v))
         , ("payloadHex", .str "0x")
         , ("encodedHex", .str (Test.Bridge.CrossCheck.hexFromBytes
             (ByteArray.mk (Encoding.Encodable.encode (T := Nat) v).toArray))) ])
  ++ cbeAmountGoldenVals.map (fun v =>
    .obj [ ("kind", .str "amount")
         , ("valueHex", .str (h v))
         , ("payloadHex", .str "0x")
         , ("encodedHex", .str (Test.Bridge.CrossCheck.hexFromBytes
             (ByteArray.mk (Encoding.encodeAmount v).toArray))) ])
  ++ cbeBytesGoldenPayloads.map (fun bs =>
    .obj [ ("kind", .str "bytes")
         , ("valueHex", .str (h 0))
         , ("payloadHex", .str (Test.Bridge.CrossCheck.hexFromBytes bs))
         , ("encodedHex", .str (Test.Bridge.CrossCheck.hexFromBytes
             (ByteArray.mk (Encoding.Encodable.encode (T := ByteArray) bs).toArray))) ])

/-! ### Uniform-cell derivation goldens

The two cells EVERY action writes, derived from proven pre-values —
what `solidity/src/lib/StepWrites.sol` must reproduce.  They are the
cells `stepVMHash` is silent about (it reads and emits balance cells
only), so they are also the ones its output would be wrong about for
every action the moment it is compared against a state root.

The grant triple is emitted rather than re-derived on the Solidity
side: `budgetGrant`'s recipient differs per variant — the deposit's
recipient, the SIGNER, or a named recipient — so a mirror that assumed
"top up the signer" would agree on twenty-two variants and diverge on
two.  Emitting it makes the disagreement visible in the corpus instead
of in a game.
-/

/-- Whether an action grants at all, the `(recipient, amount)` it
    grants, and the extra units a refund claim consumes.  Mirrors
    `budgetGrant`'s per-variant arms and `refundConsumeExtra`.

    The leading `Bool` is not redundant with `amount ≠ 0`.
    `ActorBudget.topUp` NORMALISES before it adds, so a grant of zero
    still refreshes a stale cell to the free tier — a granting variant
    whose amount happens to be zero is not the same as a variant that
    grants nothing.  The L1 mirror inferred one from the other and so
    skipped the normalisation, forking the root; `StepPlan.planGrant`
    now carries the flag and this emits it. -/
private def grantPlanOf (action : Action) (signer : ActorId) :
    Bool × ActorId × Nat × Nat :=
  match action with
  | .depositWithFee _ recipient _ _ _ g _ _ => (true, recipient, g, 0)
  | .topUpActionBudget _ _ inc _          => (true, signer, inc, 0)
  | .topUpActionBudgetFor recipient _ _ inc _ => (true, recipient, inc, 0)
  | .claimBudgetRefund _ budgetUnits _ _  => (false, signer, 0, budgetUnits)
  | _                                     => (false, signer, 0, 0)

/-- Per-entry goldens for the nonce and epoch-budget derivations, over
    the fixture base state — the pre-values, the grant triple, and the
    derived post-values Lean's `VerifierWrites` produces. -/
def uniformWriteGoldens : List Test.Bridge.CrossCheck.Json :=
  let signer : ActorId := 7
  let hx := Test.Bridge.CrossCheck.hexFromBytes
  let h256 := fun (v : Nat) => hx (uint256BE v)
  let probes : List (String × Action) :=
    [ ("transfer",            .transfer 1 signer 8 5)
    , ("mint",                .mint 1 8 5)
    , ("withdraw",            .withdraw 1 signer 5 LegalKernel.Bridge.EthAddress.zero)
    , ("depositWithFee",      .depositWithFee 1 8 9 5 1 3 3 1)
    , ("topUpActionBudget",   .topUpActionBudget 1 5 2 9)
    , ("topUpActionBudgetFor", .topUpActionBudgetFor 8 1 5 2 9)
    , ("claimBudgetRefund",   .claimBudgetRefund 1 2 3 9)
      -- A GRANTING variant whose grant is ZERO.  `fixtureBase`'s policy
      -- is `.bounded 100 1 1 0` and actor 8 holds no budget cell, so
      -- `lastSeenEpoch 0 < 1` and `topUp … 0` is `normalise`: the cell
      -- moves to `{1, 100}` and becomes PRESENT in the tree.  A verifier
      -- that reads "amount is zero" as "no grant" leaves it canonically
      -- absent and folds to a different root.  Reachable in production
      -- whenever a deposit's `poolAmount / weiPerBudgetUnit` floors to
      -- zero.
    , ("depositWithFeeZeroGrant", .depositWithFee 1 8 9 5 1 0 4 0) ]
  -- Every probe at three points of the epoch schedule: advancement off,
  -- inside a three-entry epoch, and on its boundary, where the policy
  -- cell moves and the budget is priced in the new epoch.
  let ticking : ExtendedState := { fixtureBase with budgetPolicy := .bounded 100 1 1 3 }
  let points : List (ExtendedState × Nat) := [(fixtureBase, 0), (ticking, 5), (ticking, 6)]
  points.flatMap fun (es, idx) => probes.flatMap (fun (name, action) =>
    let st : SignedAction :=
      { action, signer, nonce := 0, sig := ByteArray.empty }
    let post := stepFunction es st idx
    let (grants, grantRecipient, grantAmount, refundExtra) := grantPlanOf action signer
    -- The signer's own cell and, where they differ, the grant
    -- recipient's: the branch that credits a recipient on a step the
    -- signer could afford is only exercised when the two are distinct.
    let targets : List ActorId :=
      if grantRecipient = signer then [signer] else [signer, grantRecipient]
    targets.map (fun target =>
      .obj [ ("variant",        .str name)
           , ("l2LogIndex",     .num idx)
           , ("signer",         .str (h256 signer.toNat))
           , ("target",         .str (h256 target.toNat))
           , ("grants",         .bool grants)
           , ("grantRecipient", .str (h256 grantRecipient.toNat))
           , ("grantAmount",    .str (h256 grantAmount))
           , ("refundExtra",    .str (h256 refundExtra))
           , ("noncePreHex",    .str (hx (getCellValue es (.nonce signer))))
           , ("noncePostHex",   .str (hx (getCellValue post (.nonce signer))))
           , ("policyHex",      .str (hx (getCellValue es .budgetPolicy)))
           , ("policyPostHex",  .str (hx (getCellValue post .budgetPolicy)))
           , ("signerBudgetPreHex",
              .str (hx (getCellValue es (.epochBudget signer))))
           , ("targetBudgetPreHex",
              .str (hx (getCellValue es (.epochBudget target))))
           , ("targetBudgetPostHex",
              .str (hx (getCellValue post (.epochBudget target)))) ]))

/-! ### Balance-derivation goldens

The per-variant half.  Each probe carries the proven pre-balances, the
action's amounts, and the post-values Lean's `VerifierWrites` derives —
including the cases a happy-path corpus would never reach:

  * a **self-transfer**, where the credit reads the DEBITED state and
    the net change is zero;
  * a **failing precondition**, where `step_impl` no-ops and both cells
    keep their pre-values — the case the L1 currently REVERTS on, which
    costs the responsible party the game by timeout rather than
    settling it;
  * a **same-actor chain**, where the payer IS the pool actor.
-/

/-- One balance-derivation probe as JSON.  `kind` selects which
    `StepWrites` function the Solidity side calls; the two `post`
    columns are Lean's derived values. -/
private def balanceGolden (kind : String) (xPre yPre : Nat)
    (x y : Nat) (amountA amountB : Nat) (xPost yPost : Nat) :
    Test.Bridge.CrossCheck.Json :=
  let h := fun (v : Nat) => Test.Bridge.CrossCheck.hexFromBytes (uint256BE v)
  .obj [ ("kind", .str kind)
       , ("xPre", .str (h xPre)), ("yPre", .str (h yPre))
       , ("x", .str (h x)), ("y", .str (h y))
       , ("amountA", .str (h amountA)), ("amountB", .str (h amountB))
       , ("xPost", .str (h xPost)), ("yPost", .str (h yPost)) ]

/-- Balance-derivation goldens, computed by the production
    `VerifierWrites` functions over the fixture base state. -/
def balanceWriteGoldens : List Test.Bridge.CrossCheck.Json :=
  -- A POPULATED state, on two resources.  `fixtureBase` holds no
  -- balances, so every probe over it would start from zero — the
  -- transfer would fail its precondition, the self-transfer and the
  -- chained pair would be indistinguishable from the no-op, and the
  -- goldens would agree with a Solidity mirror that did nothing at
  -- all.  A vacuous golden is worse than none: it reads as coverage.
  let es : ExtendedState :=
    let base : LegalKernel.State :=
      { balances :=
          ((∅ : Std.TreeMap ResourceId BalanceMap compare).insert 1
             ((((∅ : BalanceMap).insert 7 100).insert 8 40).insert 9 25)).insert 2
             ((∅ : BalanceMap).insert 9 60) }
    { fixtureBase with base := base }
  let r : ResourceId := 1
  let read := stateBalanceReader es
  let bal := fun (a : ActorId) => LegalKernel.getBalance es.base r a
  -- Pull the derived pair out of the `Option (List …)` the derivations
  -- return, defaulting to the pre-values on a shape the probe should
  -- never produce (which would then fail the Solidity comparison
  -- loudly rather than silently agreeing).
  let pair := fun (o : Option (List ((ResourceId × ActorId) × Nat)))
      (dx dy : Nat) =>
    match o with
    | some [(_, vx), (_, vy)] => (vx, vy)
    | some [(_, vx)]          => (vx, dy)
    | _                       => (dx, dy)
  let transferOk := pair (deriveTransferBalances read r 7 8 30) (bal 7) (bal 8)
  let transferSelf := pair (deriveTransferBalances read r 7 7 30) (bal 7) (bal 7)
  let transferNoop :=
    pair (deriveTransferBalances read r 7 8 999999) (bal 7) (bal 8)
  let mintOk := pair (deriveCreditBalance read r 8 5) (bal 8) 0
  let burnOk := pair (deriveBurnBalance read r 8 5) (bal 8) 0
  let burnNoop := pair (deriveBurnBalance read r 8 999999) (bal 8) 0
  let depositOk := pair (deriveDepositBalance read r 8 0) (bal 8) 0
  let topUpOk := pair (deriveTopUpBalances read r 7 9 5) (bal 7) (bal 9)
  let topUpSelf := pair (deriveTopUpBalances read r 7 7 5) (bal 7) (bal 7)
  [ balanceGolden "transfer" (bal 7) (bal 8) 7 8 30 0 transferOk.1 transferOk.2
  , balanceGolden "transfer" (bal 7) (bal 7) 7 7 30 0 transferSelf.1 transferSelf.2
  , balanceGolden "transfer" (bal 7) (bal 8) 7 8 999999 0
      transferNoop.1 transferNoop.2
  , balanceGolden "credit" (bal 8) 0 8 0 5 0 mintOk.1 mintOk.2
  , balanceGolden "debit" (bal 8) 0 8 0 5 0 burnOk.1 burnOk.2
  , balanceGolden "debit" (bal 8) 0 8 0 999999 0 burnNoop.1 burnNoop.2
  , balanceGolden "deposit" (bal 8) 0 8 0 0 0 depositOk.1 depositOk.2
  , balanceGolden "topUp" (bal 7) (bal 9) 7 9 5 0 topUpOk.1 topUpOk.2
  , balanceGolden "topUp" (bal 7) (bal 7) 7 7 5 0 topUpSelf.1 topUpSelf.2 ]

/-! ### Registry / policy / bridge cell goldens

The cells whose post-values come from the ACTION's own fields.  Cheap
to derive and easy to get subtly wrong: the registry value rides the
CBE byte-string encoder (so a present-EMPTY key is distinguishable from
an absent one), a revoke emits the ABSENT marker rather than an encoded
empty policy, and the two bridge records are field concatenations whose
component encoders differ (uint head vs amount head vs byte-string).
-/

/-- Per-cell goldens for the action-field-derived cells. -/
def recordWriteGoldens : List Test.Bridge.CrossCheck.Json :=
  let hx := Test.Bridge.CrossCheck.hexFromBytes
  let h256 := fun (v : Nat) => hx (uint256BE v)
  let key := ByteArray.mk #[0xAA, 0xBB, 0xCC]
  let rcp := LegalKernel.Bridge.EthAddress.zero
  [ .obj [ ("kind", .str "registry"), ("payloadHex", .str (hx key))
         , ("a", .str (h256 0)), ("b", .str (h256 0))
         , ("c", .str (h256 0)), ("d", .str (h256 0))
         , ("encodedHex", .str (hx (deriveRegistryCellValue key))) ]
    -- The EMPTY key: its 9-byte head is what makes a present-empty
    -- registration distinguishable from an absent one, and
    -- registration is an admissibility gate.
  , .obj [ ("kind", .str "registry"), ("payloadHex", .str (hx ByteArray.empty))
         , ("a", .str (h256 0)), ("b", .str (h256 0))
         , ("c", .str (h256 0)), ("d", .str (h256 0))
         , ("encodedHex", .str (hx (deriveRegistryCellValue ByteArray.empty))) ]
    -- The two field-passthrough cases.  `payloadHex` carries the
    -- ACTION FIELDS here, not a key: the Solidity side slices them
    -- itself, so a layout change shows up as a mismatch rather than
    -- as a silently-correct-looking value.
  , .obj [ ("kind", .str "registryFromFields")
         , ("payloadHex",
            .str (hx (actionFieldsForL1 (.replaceKey 8 key))))
         , ("a", .str (h256 0)), ("b", .str (h256 0))
         , ("c", .str (h256 0)), ("d", .str (h256 0))
         , ("encodedHex", .str (hx (deriveRegistryCellValue key))) ]
  , .obj [ ("kind", .str "declaredPolicy")
         , ("payloadHex",
            .str (hx (actionFieldsForL1
              (.declareLocalPolicy Authority.LocalPolicy.empty))))
         , ("a", .str (h256 0)), ("b", .str (h256 0))
         , ("c", .str (h256 0)), ("d", .str (h256 0))
         , ("encodedHex", .str (hx (deriveDeclaredPolicyCellValue
             Authority.LocalPolicy.empty))) ]
  , .obj [ ("kind", .str "revokedPolicy"), ("payloadHex", .str "0x")
         , ("a", .str (h256 0)), ("b", .str (h256 0))
         , ("c", .str (h256 0)), ("d", .str (h256 0))
         , ("encodedHex", .str (hx deriveRevokedPolicyCellValue)) ]
  , .obj [ ("kind", .str "consumed"), ("payloadHex", .str "0x")
         , ("a", .str (h256 1)), ("b", .str (h256 5))
         , ("c", .str (h256 0)), ("d", .str (h256 0))
         , ("encodedHex", .str (hx (deriveConsumedCellValue
             { resource := 1, userAmount := 5
             , poolAmount := 0, budgetGrant := 0 }))) ]
  , .obj [ ("kind", .str "consumed"), ("payloadHex", .str "0x")
         , ("a", .str (h256 1)), ("b", .str (h256 5))
         , ("c", .str (h256 2)), ("d", .str (h256 3))
         , ("encodedHex", .str (hx (deriveConsumedCellValue
             { resource := 1, userAmount := 5
             , poolAmount := 2, budgetGrant := 3 }))) ]
  , .obj [ ("kind", .str "pending")
         , ("payloadHex", .str (hx (LegalKernel.Bridge.EthAddress.toBytes rcp)))
         , ("a", .str (h256 1)), ("b", .str (h256 5))
         -- `c` is the l2LogIndex, `d` the withdrawal id.  They are
         -- DELIBERATELY different numbers: the two counters diverge in
         -- production after the first non-withdraw action, and the L1
         -- used to bind the proof index to the wrong one.  A golden
         -- that made them equal would pass either way.
         , ("c", .str (h256 7)), ("d", .str (h256 3))
         , ("encodedHex", .str (hx (derivePendingCellValue
             { resource := 1, recipient := rcp
             , amount := 5, l2LogIndex := 7, wdId := 3 }))) ] ]

/-! ### The multiproof wire, per probe

The probes, covering the shapes a verifier has to handle: the
two-cell chain, its aliased case, the failing precondition, the
state-keyed write, and each action-field-derived cell.

Each carries TWO independently-computed roots — the one the merged
walk reaches by folding derived writes into the pre-root, and the one
`commitExtendedState (stepFunction …)` gives from the
post-STATE.  A verifier is right only if they coincide, which is
strictly more than agreeing with some other verifier: the retired
chained column asserted the latter, and this asserts the former.
-/

/-- Per-probe multiproof goldens: the action in its L1 form, the
    frontier's cells with their proven pre-values in path order, the
    shared wire, and the two roots the wire serves. -/
def multiProofGoldens : List Test.Bridge.CrossCheck.Json :=
  -- The probe signer's REGISTERED key: the SEC1-compressed secp256k1
  -- verifying key for secret scalar `0x01…01` — the same key the
  -- `knomosis verify-check` self-test vector uses.  Registered so the
  -- game consumers (`BatchGame.t.sol`, `KnomosisFaultProofGame.t.sol`)
  -- can sign the probe's canonical digest IN-TEST with `vm.sign` and
  -- drive the F-A signature gate's honest path; the probes' pre/post
  -- roots include the registry cell accordingly.
  let signerPk : ByteArray := ByteArray.mk
    #[0x03,0x1b,0x84,0xc5,0x56,0x7b,0x12,0x64,0x40,0x99,0x5d,0x3e,0xd5,0xaa,0xba,0x05,
      0x65,0xd7,0x1e,0x18,0x34,0x60,0x48,0x19,0xff,0x9c,0x17,0xf5,0xe9,0xd5,0xdd,0x07,0x8f]
  let es : ExtendedState :=
    let base : LegalKernel.State :=
      { balances :=
          ((∅ : Std.TreeMap ResourceId BalanceMap compare).insert 1
             ((((∅ : BalanceMap).insert 7 100).insert 8 40).insert 9 25)).insert 2
             ((∅ : BalanceMap).insert 9 60) }
    { fixtureBase with
        base := base
        registry := (∅ : KeyRegistry).insert 7 signerPk }
  let signer : ActorId := 7
  let hx := Test.Bridge.CrossCheck.hexFromBytes
  let probes : List (String × Action) :=
    [ ("transfer",   .transfer 1 signer 8 30)
      -- The same-cell shapes.  Under the chained fold they are two
      -- writes at one cell; under a multiproof they are ONE opening,
      -- which is where the calldata saving concentrates and where a
      -- dedup bug would live.
    , ("selfTransfer", .transfer 1 signer signer 30)
    , ("mint",       .mint 1 8 5)
    , ("burn",       .burn 1 8 5)
    , ("burnNoop",   .burn 1 8 999999)
    , ("reward",     .reward 1 8 5)
    , ("freezeResource", .freezeResource 1)
    , ("withdraw",   .withdraw 1 signer 5 LegalKernel.Bridge.EthAddress.zero)
    , ("deposit",    .deposit 1 8 5 3)
    , ("depositWithFee", .depositWithFee 1 8 9 5 2 3 4 1)
    , ("depositWithFeeSelf", .depositWithFee 1 signer 9 5 2 3 5 1)
    , ("topUpActionBudget", .topUpActionBudget 1 10 4 9)
    , ("topUpActionBudgetForSelf", .topUpActionBudgetFor signer 1 10 4 9)
    , ("topUpActionBudgetFor", .topUpActionBudgetFor 8 1 10 4 9)
    , ("claimBudgetRefund", .claimBudgetRefund 1 2 3 9)
    , ("registerIdentity", .registerIdentity 8 (ByteArray.mk (Array.replicate 33 2)))
    , ("replaceKey", .replaceKey 8 (ByteArray.mk (Array.replicate 33 3)))
      -- A key of the wrong length: the width gate makes the step a no-op.
    , ("replaceKeyWrongLength", .replaceKey 8 (ByteArray.mk #[0xAA, 0xBB]))
    , ("declareLocalPolicy", .declareLocalPolicy Authority.LocalPolicy.empty)
    , ("revokeLocalPolicy", .revokeLocalPolicy) ]
  -- The F-A negative control: the SAME transfer over a state whose
  -- signer is UNREGISTERED (the registry cell is absent).  The game
  -- consumers drive it to a ChallengerWon settlement — no key can
  -- have authorised the entry — while `executeStepToRootMulti`
  -- treats it like any other probe (the signature gate lives in the
  -- game, not the step VM).
  let esUnregistered : ExtendedState :=
    let base : LegalKernel.State :=
      { balances :=
          ((∅ : Std.TreeMap ResourceId BalanceMap compare).insert 1
             ((((∅ : BalanceMap).insert 7 100).insert 8 40).insert 9 25)).insert 2
             ((∅ : BalanceMap).insert 9 60) }
    { fixtureBase with base := base }
  -- Three-entry epochs: index 5 is inside one, index 6 opens the next.
  let esTicking : ExtendedState := { es with budgetPolicy := .bounded 100 1 1 3 }
  let mkGolden := fun (es : ExtendedState) (idx : Nat) (name : String) (action : Action) =>
    let st : SignedAction :=
      { action, signer, nonce := 0, sig := ByteArray.empty }
    match stepMultiPostRoot es st idx with
    | none => none
    | some root =>
      let b := stepMultiBundle es st
      some (.obj
        [ ("variant", .str name)
        , ("preStateRootHex", .str (hx (commitExtendedState es)))
          -- What the merged walk produces, and what
          -- `executeStepToRootMulti` must return.
        , ("postStateRootHex", .str (hx root))
          -- The published root of the step, computed
          -- WITHOUT the fold.  Emitted separately so the consumer
          -- compares two independent numbers rather than one number
          -- with itself: the fold is only right if it lands on the
          -- root an honest sequencer publishes.
        , ("publishedPostRootHex",
           .str (hx (commitExtendedState (stepFunction es st idx))))
        , ("actionKindByte", .num (actionKindByte action).toNat)
        , ("actionFieldsHex", .str (hx (actionFieldsForL1 action)))
        , ("signerNat", .num signer.toNat)
          -- The pre-state's expected nonce for the signer — the only
          -- value the admission gate accepts a signature over, and
          -- what the F-A digest recomputation uses.  Redundant with
          -- the frontier's nonce cell; emitted so a consumer can sign
          -- the digest without first decoding the cell.
        , ("signerNonceNat", .num (Authority.expectsNonce es signer))
          -- F-A: the signer's registry cell — its pre-value (empty =
          -- canonically absent, the unregistered case) and its opening
          -- against the PRE-state root, as `terminateOnSingleStep`
          -- takes it.
        , ("registryValueHex",
           .str (hx (getCellValue es (.registry signer))))
        , ("registryProof",
           Test.Bridge.CrossCheck.proofJson (proveStateCells hashBytes es [.registry signer]))
        , ("l2LogIndex", .num idx)
        , ("proof", Test.Bridge.CrossCheck.proofJson b.proof)
        , ("cellCount", .num b.cells.length)
          -- The frontier, in path order: the cells the wire opens with
          -- the pre-values it proves, the policy cell among them.
        , ("cells", .arr (b.cells.map (fun c =>
            let (t, v) := c
            let (kindNat, keyA, keyB) : Nat × Nat × Nat := t.flatKey
            .obj [ ("cellKind", .num kindNat)
                 , ("keyA", .num keyA), ("keyB", .num keyB)
                 , ("preValueHex", .str (hx v)) ])))
        ])
  probes.filterMap (fun (name, action) => mkGolden es 0 name action) ++
    [ (esUnregistered, 0, "transferUnregistered", .transfer 1 signer 8 30)
    , (esTicking, 5, "transferInsideEpoch", .transfer 1 signer 8 30)
    , (esTicking, 6, "transferEpochBoundary", .transfer 1 signer 8 30)
    , (esTicking, 6, "topUpForEpochBoundary", .topUpActionBudgetFor 8 1 10 4 9)
    ].filterMap (fun (es, idx, name, action) => mkGolden es idx name action)

/-! ### The write SET, per variant

The last piece of the flip's specification: which cells each action
writes, as a function of `(actionKind, actionFields, signer)` plus the
proven `.bridgeNextWdId`.  A verifier re-derives this list and rejects
a bundle naming different cells — without it, a responder could omit a
write and fold to a root where that cell never moved.

Emitted per variant with the ACTUAL field bytes the L1 decodes, so a
mirror's field-offset error shows up here rather than being reasoned
about.  Every offset in `actionFieldsForL1` is a place a mirror can be
silently wrong: the layouts are big-endian and the widths differ
(`uint64BE` for identifiers, `uint128BE` for amounts), so a
one-field slip still decodes to a plausible actor id.
-/

/-- Per-variant write-set goldens: the action's L1 form, and the
    ordered `(cellKind, keyA, keyB)` list `writeCellsAt` produces. -/
def writeSetGoldens : List Test.Bridge.CrossCheck.Json :=
  let es := fixtureBase
  let signer : ActorId := 7
  let hx := Test.Bridge.CrossCheck.hexFromBytes
  let probes : List Action :=
    [ .transfer 1 signer 8 30, .mint 1 8 5, .burn 1 8 5, .freezeResource 1
    , .replaceKey 8 (ByteArray.mk #[1, 2, 3]), .reward 1 8 5
      -- The two bulk variants.  Present so the corpus covers all
      -- twenty-five kinds and the EXCLUSION is data rather than a
      -- hand-written constant on the L1 side: their write set is the
      -- actor set at a resource, which a verifier holding only the
      -- pre-root cannot enumerate.
    , .distributeOthers 1 8 5, .proportionalDilute 1 8 5
    , .dispute (minimalDispute signer 0), .disputeWithdraw 0
    , .verdict { disputeId := 0, outcome := .upheld
               , rationale := ByteArray.empty, signatures := [] }
    , .rollback 0
    , .registerIdentity 8 (ByteArray.mk #[9])
    , .deposit 1 8 5 3
    , .withdraw 1 signer 5 LegalKernel.Bridge.EthAddress.zero
    , .declareLocalPolicy Authority.LocalPolicy.empty, .revokeLocalPolicy
    , .faultProofChallenge ByteArray.empty 0 1 ByteArray.empty
    , .faultProofResolution ByteArray.empty 0 8 0
    , .depositWithFee 1 8 9 5 1 3 4 1, .topUpActionBudget 1 5 2 9
    , .topUpActionBudgetFor 8 1 5 2 9, .claimBudgetRefund 1 2 3 9
    , .reclaimAmmReserves 1 25 9 8, .reserveSwap 1 2 signer 5 4 3 ]
  probes.map (fun action =>
    let cells := Authority.Action.writeCellsAt es action signer
    .obj [ ("actionKindByte", .num (actionKindByte action).toNat)
         , ("actionFieldsHex", .str (hx (actionFieldsForL1 action)))
         , ("signerNat", .num signer.toNat)
           -- The proven counter the `withdraw` arm keys its pending
           -- cell by; inert for every other variant, and emitted for
           -- all of them so the mirror takes the same input shape.
         , ("nextWdIdPre", .num es.bridge.nextWdId)
           -- Whether the fault proof can adjudicate this kind at all.
           -- False on exactly the bulk pair, and emitted per probe so
           -- the L1's own predicate is pinned against
           -- `FaultProofAdjudicable` rather than restated.
         , ("adjudicable", .bool (FaultProofAdjudicable action))
         , ("cellCount", .num cells.length)
         , ("cells", .arr (cells.map (fun t =>
             let (k, a, b) : Nat × Nat × Nat := t.flatKey
             .obj [ ("cellKind", .num k), ("keyA", .num a), ("keyB", .num b) ]))) ])

/-! ### Canonical absence, per cell kind

The last primitive the fold needs, and it is not cosmetic:
`stateCellEntries` DROPS canonically-absent cells, so "value is
canonically absent" and "key is absent from the tree" are the same
condition.  A cell at this value has an EMPTY sub-tree beneath its key,
so its leaf is the canonical empty one rather than a hash of the
preimage — which is what makes an absent cell openable at all, and a
step crediting a fresh actor opens one on its first line.
-/

/-- One representative tag per LIVE cell kind (7/8 are the retired
    book-mirror holes), so the goldens cover all thirteen rather than
    the handful a step happens to touch. -/
def absentValueProbeTags : List CellTag :=
  [ .balance 1 7, .nonce 7, .registry 7, .localPolicy 7
  , .bridgeConsumed 3, .bridgePending 4, .bridgeNextWdId
  , .bridgeBoldCircuitClosed, .bridgeBoldTvlCap
  , .bridgeBoldTotalLockedValue, .bridgeAmmDisabled
  , .epochBudget 7, .budgetPolicy ]

/-- The canonical absent bytes for every cell kind. -/
def absentValueGoldens : List Test.Bridge.CrossCheck.Json :=
  absentValueProbeTags.map (fun t =>
    let (k, _, _) : Nat × Nat × Nat := t.flatKey
    .obj [ ("cellKind", .num k)
         , ("absentValueHex",
            .str (Test.Bridge.CrossCheck.hexFromBytes
              (canonicalAbsentValue t))) ])

/-- Tests for the step-VM corpus. -/
def tests : List Test.TestCase :=
  [ { name := "the fold lands on the published root"
    , body := do
        -- The corpus's own version of the property the L1 must have:
        -- what the merged walk computes from a pre-root and a wire is
        -- the root `commitExtendedState (stepFunction …)`
        -- gives from the post-STATE.  Two independent computations, so
        -- a verifier that agreed with itself would still fail here.
        --
        -- ...and the fold is not the identity, which is what makes the
        -- first assertion say something: every variant advances the
        -- signer's nonce, so a probe's post-root is not its pre-root, even
        -- where the LAW no-ops.  The one exception is the action the width
        -- gate refuses, which moves nothing.
        let get : Test.Bridge.CrossCheck.Json → String →
            Option Test.Bridge.CrossCheck.Json := fun j k =>
          match j with
          | .obj fields => (fields.find? (fun p => p.1 = k)).map Prod.snd
          | _           => none
        Test.assert (multiProofGoldens.length > 0)
          "the multiproof goldens must be non-empty"
        for g in multiProofGoldens do
          match get g "variant", get g "postStateRootHex",
                get g "publishedPostRootHex", get g "preStateRootHex" with
          | some (.str v), some (.str fold), some (.str published),
            some (.str pre) =>
            Test.assertEq (expected := published) (actual := fold)
              s!"{v}: the fold must land on the production advance's root"
            Test.assert ((fold != pre) == (v != "replaceKeyWrongLength"))
              s!"{v}: the fold must move the root unless the width gate refuses the action"
          | _, _, _, _ => throw <| IO.userError "malformed multiproof golden"
    }
  , { name := "every action kind has a write-set golden"
    , body := do
        let kinds := writeSetGoldens.filterMap fun
          | .obj (("actionKindByte", .num k) :: _) => some k
          | _ => none
        Test.assertEq (expected := (List.range 26).filter (· != 23))
          (actual := kinds) "each live kind once, in order"
    }
  , { name := "write step_vm.json fixture file"
    , body := do
        let header : Test.Bridge.CrossCheck.Json := .obj
          [ ("isKeccak256Linked", .bool LegalKernel.Bridge.isKeccak256Linked)
            -- The one swap-fee constant the L1's `AmmMath` must share.
          , ("reserveSwapFeeBps", .num Bridge.AmmMath.swapFeeBps)
          , ("cbeEncoderGoldens", .arr cbeEncoderGoldens)
          , ("cbeEncoderGoldensCount", .num cbeEncoderGoldens.length)
          , ("uniformWriteGoldens", .arr uniformWriteGoldens)
          , ("uniformWriteGoldensCount", .num uniformWriteGoldens.length)
          , ("balanceWriteGoldens", .arr balanceWriteGoldens)
          , ("balanceWriteGoldensCount", .num balanceWriteGoldens.length)
          , ("recordWriteGoldens", .arr recordWriteGoldens)
          , ("recordWriteGoldensCount", .num recordWriteGoldens.length)
          , ("multiProofGoldens", .arr multiProofGoldens)
          , ("multiProofGoldensCount", .num multiProofGoldens.length)
          , ("writeSetGoldens", .arr writeSetGoldens)
          , ("writeSetGoldensCount", .num writeSetGoldens.length)
          , ("absentValueGoldens", .arr absentValueGoldens)
          , ("absentValueGoldensCount", .num absentValueGoldens.length) ]
        Test.Bridge.CrossCheck.writeHashDependentFixture "step_vm.json" header.encode
    }
  ]

end LegalKernel.Test.Bridge.CrossCheck.StepVM
