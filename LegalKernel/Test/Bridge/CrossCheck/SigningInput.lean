-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.SigningInput — the encoder corpus
(remediation plan MX.4; Workstream F-A).

Writes `signing_input.json`: for signed actions of every live kind, the
packed L1 field layout (`actionFieldsForL1`), the canonical CBE action
encoding (`Action.encode`), the §8.8.5 sign-input bytes
(`Authority.signingInput`) and the CBE `SignedAction` the host accepts.
The first rows are written by hand (one per constructor, plus corners);
the rest are drawn by `Gen.wireSignedAction`, `rowsPerKind` of each kind,
over the whole width of every field.

Two encoders answer to it.  `solidity/src/lib/SignInput.sol` transcodes
the packed fields the batch leaf binds into the sign-input whose digest
the signature covers (`solidity/test/CrossCheck/SigningInput.t.sol`).
`knomosis-l1-ingest`'s `encoding.rs` writes the CBE action, the
sign-input and the signed action
(`runtime/knomosis-l1-ingest/tests/lean_encoders.rs`).  Each rebuilds
every row from `(kind, fieldsHex, signer, nonce, deploymentIdHex,
sigHex)` alone.

The corpus carries bytes, never digests, so it is the same under the
fallback hash and under keccak, and both consumers always run.

This module is non-TCB.
-/

import LegalKernel
import LegalKernel.Test.Framework
import LegalKernel.Test.RetiredTags
import LegalKernel.Test.Gen.Wire
import LegalKernel.Test.Bridge.CrossCheck.Framework

namespace LegalKernel.Test.Bridge.CrossCheck

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Test

namespace SigningInput

/-! ## Fixed fixture parameters -/

/-- The fixture's deployment id: 32 bytes of `0xDD` (the shape of a
    real genesis-state hash, value arbitrary but frozen). -/
def fixtureDeploymentId : ByteArray :=
  ByteArray.mk (Array.replicate 32 (0xDD : UInt8))

/-- `2^64 - 1`, the largest value an 8-byte CBE uint head represents. -/
def maxU64 : Nat := 18446744073709551615

/-! ## Entry builder -/

/-- The signature of the hand-written rows: the admitted length, every
    byte distinct. -/
def fixtureSig : ByteArray :=
  ByteArray.mk (Array.ofFn (n := wireSignatureSize) fun i => i.val.toUInt8)

/-- One row.  Every derived column is computed by the Lean reference
    functions, never by the encoders under test. -/
def mkRow (category : String) (st : SignedAction) (deploymentId : ByteArray) : Json :=
  let cbe := ByteArray.mk (Encodable.encode (T := Action) st.action).toArray
  .obj
    [ ("category",        .str category)
    , ("kind",            .num (StepVMCoherence.actionKindByte st.action).toNat)
    , ("signer",          .num st.signer.toNat)
    , ("nonce",           .num st.nonce)
    , ("deploymentIdHex", .str (hexFromBytes deploymentId))
    , ("sigHex",          .str (hexFromBytes st.sig))
    , ("fieldsHex",       .str (hexFromBytes (StepVMCoherence.actionFieldsForL1 st.action)))
    , ("cbeActionHex",    .str (hexFromBytes cbe))
    , ("signingInputHex", .str (hexFromBytes
        (Authority.signingInput st.action st.signer st.nonce deploymentId)))
    , ("signedActionHex", .str (hexFromBytes
        (ByteArray.mk (Encodable.encode (T := SignedAction) st).toArray)))
    ]

/-- A hand-written row. -/
def mkEntry (category : String) (action : Action) (signer nonce : Nat)
    (deploymentId : ByteArray := fixtureDeploymentId) : Json :=
  mkRow category { action, signer := UInt64.ofNat signer, nonce, sig := fixtureSig } deploymentId

/-! ## Sample payloads for the opaque variants -/

/-- A 20-byte L1 recipient address (`0x0102…14`). -/
def sampleRecipientL1 : Bridge.EthAddress :=
  (Bridge.EthAddress.ofBytes
    (ByteArray.mk (Array.ofFn (n := 20) fun i => (i.val + 1).toUInt8))).getD
    Bridge.EthAddress.zero

/-- A compressed-key-shaped 33-byte registry payload. -/
def samplePk : ByteArray :=
  ByteArray.mk (#[0x02] ++ Array.replicate 32 (0xAB : UInt8))

/-! ## The corpus: every frozen constructor once, plus corners -/

/-- One canonical entry per `Action` constructor, plus
    boundary rows: max-u64 identifiers and signer/nonce, a wide
    amount, an empty registry key, and the empty deployment id. -/
def handWritten : List Json :=
  [ mkEntry "transfer:canonical" (.transfer 1 7 8 30) 7 3
  , mkEntry "mint:canonical" (.mint 1 7 100) 0 0
  , mkEntry "burn:canonical" (.burn 1 7 5) 7 1
  , mkEntry "freezeResource:canonical" (.freezeResource 2) 4 9
  , mkEntry "replaceKey:canonical" (.replaceKey 7 (ByteArray.mk #[1, 2, 3])) 7 2
  , mkEntry "reward:canonical" (.reward 1 8 12) 4 5
  , mkEntry "distributeOthers:canonical" (.distributeOthers 1 7 9) 4 6
  , mkEntry "proportionalDilute:canonical" (.proportionalDilute 1 7 21) 4 7
  , mkEntry "registerIdentity:canonical" (.registerIdentity 9 samplePk) 1 0
  , mkEntry "deposit:canonical" (.deposit 0 7 1000 42) 1 11
  , mkEntry "withdraw:canonical" (.withdraw 0 7 500 sampleRecipientL1) 7 12
  , mkEntry "declareLocalPolicy:canonical"
      (.declareLocalPolicy Authority.LocalPolicy.empty) 7 13
  , mkEntry "revokeLocalPolicy:canonical" .revokeLocalPolicy 7 14
  , mkEntry "depositWithFee:canonical" (.depositWithFee 0 1 2 1000 500 10 42 25) 1 17
  , mkEntry "topUpActionBudget:canonical" (.topUpActionBudget 0 100 5 2) 7 18
  , mkEntry "topUpActionBudgetFor:canonical"
      (.topUpActionBudgetFor 7 0 100 5 2) 8 19
  , mkEntry "claimBudgetRefund:canonical" (.claimBudgetRefund 0 50 5 2) 2 20
  -- Tag 23 (`ammSwap`) is RETIRED — no canonical signing vector.
  , mkEntry "reclaimAmmReserves:canonical" (.reclaimAmmReserves 0 777 3 2) 1 22
  , mkEntry "reserveSwap:canonical" (.reserveSwap 0 1 7 1000 900 3) 7 23
    -- Boundary rows.
  , mkEntry "transfer:max-u64-ids-wide-amount"
      (.transfer (UInt64.ofNat maxU64) (UInt64.ofNat maxU64)
        (UInt64.ofNat maxU64) (2 ^ 128 - 1)) maxU64 maxU64
  , mkEntry "registerIdentity:empty-key"
      (.registerIdentity 3 ByteArray.empty) 3 0
  , mkEntry "reserveSwap:max-amounts"
      (.reserveSwap 1 0 (UInt64.ofNat maxU64) (2 ^ 200) (2 ^ 199) 3)
      maxU64 1
  , mkEntry "transfer:empty-deployment-id" (.transfer 1 7 8 30) 7 3
      (deploymentId := ByteArray.empty)
  ]

/-- Generated rows of each live kind. -/
def rowsPerKind : Nat := 8

/-- The seed of the generated rows. -/
def corpusSeed : Nat := 1

/-- The generated rows with their signed actions, kind by kind. -/
def generated : List (SignedAction × ByteArray) :=
  (liveActionTags.flatMapM fun kind =>
    Gen.replicateGen rowsPerKind do
      pure (← Gen.wireSignedAction kind, ← Gen.wireDeploymentId)).run' corpusSeed

/-- The whole corpus. -/
def entries : List Json :=
  handWritten ++ generated.mapIdx fun i (st, deploymentId) =>
    mkRow s!"generated:{i}" st deploymentId

/-- The fixture's JSON value: header + entries. -/
def buildFixture : Json :=
  let header : Json := .obj
    [ ("identifier", .str "knomosis-faultproof/signing-input/v2")
    , ("count",      .num entries.length)
    , ("domain",     .str Authority.signedActionDomain)
    , ("note",
        .str "cbeActionHex, signingInputHex and signedActionHex are Lean's; every encoder must reproduce them from (kind, fieldsHex, signer, nonce, deploymentIdHex, sigHex) alone")
    ]
  .obj [ ("header", header), ("entries", .arr entries) ]

/-- Fixture file name. -/
def fixtureName : String := "signing_input.json"

/-! ## Test cases -/

/-- The suite: the generated rows decode, per-kind coverage, structural
    consistency of every entry (the sign-input CONTAINS the CBE
    action, the domain prefix leads, the deployment id follows), and
    the fixture write. -/
def tests : List TestCase :=
  [ { name := "MX.4: every generated signed action is canonical and decodes back"
    , body := do
        for (st, _) in generated do
          let bytes := Encodable.encode (T := SignedAction) st
          match Encodable.decode (T := SignedAction) bytes with
          | .ok (back, []) =>
            if Encodable.encode (T := SignedAction) back ≠ bytes then
              throw <| IO.userError "a generated signed action does not round-trip"
          | _ => throw <| IO.userError "a generated signed action does not decode"
    }
  , { name := "FA.1: every live kind appears, and no retired one"
    , body := do
        let kinds := entries.filterMap fun e =>
          match e with
          | .obj fields =>
            match fields.lookup "kind" with
            | some (.num k) => some k
            | _ => none
          | _ => none
        for k in liveActionTags do
          if ¬ kinds.contains k then
            throw <| IO.userError s!"kind {k} missing from the corpus"
        -- A signing vector for a constructor that no longer exists would
        -- be unverifiable.
        if kinds.any retiredActionTags.contains then
          throw <| IO.userError "a retired kind appears in the corpus"
    }
  , { name := "FA.1: every sign-input embeds domain ++ deploymentId ++ cbeAction"
    , body := do
        -- Structural self-consistency: signingInputHex must equal
        -- cbeBytes(domain) ++ cbeBytes(deploymentId) ++ cbeActionHex
        -- ++ cbeUint(signer) ++ cbeUint(nonce).  Recompose from the
        -- entry's own columns and compare — this pins the CONCAT
        -- structure the Solidity assembler mirrors, not just the
        -- opaque final bytes.
        for e in entries do
          match e with
          | .obj fields =>
            let getStr (k : String) : String :=
              match fields.lookup k with
              | some (.str s) => s
              | _ => ""
            let getNum (k : String) : Nat :=
              match fields.lookup k with
              | some (.num n) => n
              | _ => 0
            let depId := (bytesFromHex (getStr "deploymentIdHex")).getD ByteArray.empty
            let cbe := (bytesFromHex (getStr "cbeActionHex")).getD ByteArray.empty
            let recomposed :=
              ByteArray.mk
                (Encodable.encode (T := ByteArray)
                  Authority.signedActionDomainBytes).toArray ++
              ByteArray.mk (Encodable.encode (T := ByteArray) depId).toArray ++
              cbe ++
              ByteArray.mk (Encodable.encode (T := Nat) (getNum "signer")).toArray ++
              ByteArray.mk (Encodable.encode (T := Nat) (getNum "nonce")).toArray
            let expected :=
              (bytesFromHex (getStr "signingInputHex")).getD ByteArray.empty
            if recomposed ≠ expected then
              throw <| IO.userError
                s!"{getStr "category"}: recomposed sign-input ≠ Lean signingInput"
          | _ => throw <| IO.userError "entry is not a JSON object"
    }
  , { name := "FA.1: write signing_input.json fixture file"
    , body := Test.Bridge.CrossCheck.writeFixture fixtureName buildFixture.encodeIndented
    }
  ]

end SigningInput
end LegalKernel.Test.Bridge.CrossCheck
