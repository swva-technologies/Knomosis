-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.FaultProof.StepVMCoherence — value-level + API-
stability tests for Workstream SVC's cross-stack-coherence
extension.

  * `actionKindByte` is the variant's index on both stacks, with the
    retired index left as a hole.
  * `actionFieldsForL1` puts each field where the L1 decoder reads it.
  * Every action declares the nonce and budget cells it writes, and
    the production advance is the runtime's.
-/

import LegalKernel.FaultProof.StepVMCoherence
import LegalKernel.FaultProof.StateCells
import LegalKernel.FaultProof.ProductionApply
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.Authority
open LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence
open LegalKernel.Test

namespace LegalKernel.Test.FaultProof.StepVMCoherence

/-- The big-endian number in `width` bytes from `offset`: a field as the
    L1 decoder reads it. -/
def bigEndian (b : ByteArray) (offset width : Nat) : Nat :=
  (b.extract offset (offset + width)).toList.foldl (fun n x => n * 256 + x.toNat) 0

/-- Tests for the SVC step-VM coherence module. -/
def tests : List TestCase :=
  [ -- ## actionKindByte: per-variant index pinning
    { name := "actionKindByte: transfer is 0"
    , body := do
        assertEq (expected := (0 : UInt8))
          (actual := actionKindByte (.transfer 0 0 0 0))
          "Action.transfer's dispatcher index is 0"
    }
  , { name := "actionKindByte: mint is 1"
    , body := do
        assertEq (expected := (1 : UInt8))
          (actual := actionKindByte (.mint 0 0 0))
          "Action.mint's dispatcher index is 1"
    }
  , { name := "actionKindByte: burn is 2"
    , body := do
        assertEq (expected := (2 : UInt8))
          (actual := actionKindByte (.burn 0 0 0)) "burn"
    }
  , { name := "actionKindByte: freezeResource is 3"
    , body := do
        assertEq (expected := (3 : UInt8))
          (actual := actionKindByte (.freezeResource 0)) "freezeResource"
    }
  , { name := "actionKindByte: replaceKey is 4"
    , body := do
        assertEq (expected := (4 : UInt8))
          (actual := actionKindByte (.replaceKey 0 ByteArray.empty))
          "replaceKey"
    }
  , { name := "actionKindByte: reward is 5"
    , body := do
        assertEq (expected := (5 : UInt8))
          (actual := actionKindByte (.reward 0 0 0)) "reward"
    }
  , { name := "actionKindByte: distributeOthers is 6"
    , body := do
        assertEq (expected := (6 : UInt8))
          (actual := actionKindByte (.distributeOthers 0 0 0))
          "distributeOthers"
    }
  , { name := "actionKindByte: proportionalDilute is 7"
    , body := do
        assertEq (expected := (7 : UInt8))
          (actual := actionKindByte (.proportionalDilute 0 0 0))
          "proportionalDilute"
    }
  , { name := "actionKindByte: registerIdentity is 12"
    , body := do
        assertEq (expected := (12 : UInt8))
          (actual := actionKindByte (.registerIdentity 0 ByteArray.empty))
          "registerIdentity"
    }
  , { name := "actionKindByte: deposit is 13"
    , body := do
        assertEq (expected := (13 : UInt8))
          (actual := actionKindByte (.deposit 0 0 0 0)) "deposit"
    }
  , { name := "actionKindByte: withdraw is 14"
    , body := do
        let addr : Bridge.EthAddress := Bridge.EthAddress.zero
        assertEq (expected := (14 : UInt8))
          (actual := actionKindByte (.withdraw 0 0 0 addr))
          "withdraw"
    }
  , { name := "actionKindByte: declareLocalPolicy is 15"
    , body := do
        assertEq (expected := (15 : UInt8))
          (actual := actionKindByte (.declareLocalPolicy
                       LocalPolicy.empty))
          "declareLocalPolicy"
    }
  , { name := "actionKindByte: revokeLocalPolicy is 16"
    , body := do
        assertEq (expected := (16 : UInt8))
          (actual := actionKindByte .revokeLocalPolicy)
          "revokeLocalPolicy"
    }
    -- Workstream GP: two new variants at action-indices 19, 20.
  , { name := "actionKindByte: depositWithFee is 19"
    , body := do
        assertEq (expected := (19 : UInt8))
          (actual := actionKindByte
            (.depositWithFee 0 0 0 0 0))
          "depositWithFee"
    }
  , { name := "actionKindByte: topUpActionBudget is 20"
    , body := do
        assertEq (expected := (20 : UInt8))
          (actual := actionKindByte
            (.topUpActionBudget 0 0))
          "topUpActionBudget"
    }
  -- Kinds 21, 22 and 23 are retired; the neighbouring pins guard the hole.
  , { name := "actionKindByte: reclaimAmmReserves is 24"
    , body := do
        assertEq (expected := (24 : UInt8))
          (actual := actionKindByte
            (.reclaimAmmReserves 0 0 3 1))
          "reclaimAmmReserves"
    }
    -- ## actionFieldsForL1: byte-shape pinning
  , { name := "actionFieldsForL1: transfer produces 56 bytes"
    , body := do
        let bytes := actionFieldsForL1 (.transfer 0 0 0 0)
        assertEq (expected := 56) (actual := bytes.size)
          "transfer fields = 3 × uint64BE + 1 × uint256BE = 56 bytes"
    }
  , { name := "actionFieldsForL1: mint produces 48 bytes"
    , body := do
        let bytes := actionFieldsForL1 (.mint 0 0 0)
        assertEq (expected := 48) (actual := bytes.size)
          "mint fields = 2 × uint64BE + 1 × uint256BE = 48 bytes"
    }
  , { name := "actionFieldsForL1: burn produces 48 bytes"
    , body := do
        let bytes := actionFieldsForL1 (.burn 0 0 0)
        assertEq (expected := 48) (actual := bytes.size)
          "burn fields = 2 × uint64BE + 1 × uint256BE = 48 bytes"
    }
  , { name := "actionFieldsForL1: freezeResource produces 8 bytes"
    , body := do
        let bytes := actionFieldsForL1 (.freezeResource 0)
        assertEq (expected := 8) (actual := bytes.size)
          "freezeResource fields = 1 × uint64BE = 8 bytes"
    }
  , { name := "actionFieldsForL1: reward produces 48 bytes"
    , body := do
        let bytes := actionFieldsForL1 (.reward 0 0 0)
        assertEq (expected := 48) (actual := bytes.size)
          "reward fields = 2 × uint64BE + 1 × uint256BE = 48 bytes"
    }
  , { name := "actionFieldsForL1: distributeOthers produces 48 bytes"
    , body := do
        let bytes := actionFieldsForL1 (.distributeOthers 0 0 0)
        assertEq (expected := 48) (actual := bytes.size)
          "distributeOthers fields = 2 × uint64BE + 1 × uint256BE = 48 bytes"
    }
  , { name := "actionFieldsForL1: proportionalDilute produces 48 bytes"
    , body := do
        let bytes := actionFieldsForL1 (.proportionalDilute 0 0 0)
        assertEq (expected := 48) (actual := bytes.size)
          "proportionalDilute fields = 2 × uint64BE + 1 × uint256BE = 48 bytes"
    }
  , { name := "actionFieldsForL1: deposit produces 56 bytes"
    , body := do
        let bytes := actionFieldsForL1 (.deposit 0 0 0 0)
        assertEq (expected := 56) (actual := bytes.size)
          "deposit fields = 3 × uint64BE + 1 × uint256BE = 56 bytes"
    }
  , { name := "actionFieldsForL1: revokeLocalPolicy is empty"
    , body := do
        let bytes := actionFieldsForL1 .revokeLocalPolicy
        assertEq (expected := 0) (actual := bytes.size)
          "revokeLocalPolicy has no fields"
    }
    -- ## actionFieldsForL1: big-endian byte order
  , { name := "actionFieldsForL1: transfer encodes r=1 as 8 BE bytes with 1 in last byte"
    , body := do
        let bytes := actionFieldsForL1 (.transfer 1 0 0 0)
        -- r is the first 8 bytes (BE), so bytes[7] should be 1.
        assertEq (expected := (1 : UInt8)) (actual := bytes.data[7]!)
          "r=1 in BE: byte 7 = 1"
        assertEq (expected := (0 : UInt8)) (actual := bytes.data[0]!)
          "r=1 in BE: byte 0 = 0"
    }
  , { name := "actionFieldsForL1: transfer encodes amount=0x42 at byte 55"
    , body := do
        let bytes := actionFieldsForL1 (.transfer 0 0 0 0x42)
        -- amount is the last 32 bytes (BE), so bytes[55] is its LSB.
        assertEq (expected := (0x42 : UInt8)) (actual := bytes.data[55]!)
          "amount=0x42 in BE: byte 55 = 0x42"
        -- The amount's most-significant byte, zero for a small value.
        assertEq (expected := (0 : UInt8)) (actual := bytes.data[24]!)
          "amount high byte is zero for a small amount"
        -- Byte 39 is where the RETIRED 16-byte layout put this LSB.
        -- Pinned at zero so a stack still reading the old width fails
        -- here rather than silently adjudicating a different number.
        assertEq (expected := (0 : UInt8)) (actual := bytes.data[39]!)
          "the retired layout's LSB position now holds a zero"
    }
  , { name := "the cell head tags are the wire constants"
    , body := do
        -- Pinned as a literal because it IS the wire: Solidity's
        -- `CBEDecode.TAG_AMOUNT` must carry the same byte.  It moved when the body widened
        -- so a stale decoder fails on the tag instead of reading a
        -- 33-byte value as 17 and mis-parsing the remainder.
        assertEq (expected := (0x06 : UInt8)) (actual := Encoding.cbeTagAmount)
          "cbeTagAmount is the byte the Solidity mirror expects"
        assertEq (expected := (0x00 : UInt8)) (actual := Encoding.cbeTagUint)
          "cbeTagUint is unchanged"
    }
  , { name := "cross-stack: transfer field layout matches Solidity decoder"
    , body := do
        -- Build a transfer with distinct values and verify the
        -- bytes can be re-decoded at the right
        -- offsets.
        let bytes := actionFieldsForL1
          (.transfer (10 : UInt64) (20 : UInt64) (30 : UInt64) (40 : Nat))
        let r := bigEndian bytes 0 8
        let s := bigEndian bytes 8 8
        let rcv := bigEndian bytes 16 8
        let amt := bigEndian bytes 24 32
        assertEq (expected := 10) (actual := r) "r = 10"
        assertEq (expected := 20) (actual := s) "sender = 20"
        assertEq (expected := 30) (actual := rcv) "receiver = 30"
        assertEq (expected := 40) (actual := amt) "amount = 40"
    }
  , { name := "cross-stack: mint field layout matches Solidity decoder"
    , body := do
        let bytes := actionFieldsForL1
          (.mint (100 : UInt64) (200 : UInt64) (300 : Nat))
        assertEq (expected := 100) (actual := bigEndian bytes 0 8) "r"
        assertEq (expected := 200) (actual := bigEndian bytes 8 8) "to"
        assertEq (expected := 300) (actual := bigEndian bytes 16 32) "amount"
    }
  , { name := "cross-stack: deposit field layout matches Solidity decoder"
    , body := do
        let bytes := actionFieldsForL1
          (.deposit (1 : UInt64) (2 : UInt64) (3 : Nat) (4 : Nat))
        assertEq (expected := 1) (actual := bigEndian bytes 0 8) "r"
        assertEq (expected := 2) (actual := bigEndian bytes 8 8) "recipient"
        assertEq (expected := 3) (actual := bigEndian bytes 16 32) "amount"
        assertEq (expected := 4) (actual := bigEndian bytes 48 8) "depositId"
    }
  , { name := "cross-stack: depositWithFee field layout matches Solidity decoder"
    , body := do
        let bytes := actionFieldsForL1
          (.depositWithFee (1 : UInt64) (2 : Nat) (3 : Nat) (4 : Nat) (5 : Nat))
        assertEq (expected := 112) (actual := bytes.size)
                 "2 × uint64BE + 3 × uint256BE = 112 bytes"
        assertEq (expected := 1) (actual := bigEndian bytes 0 8)   "recipient"
        assertEq (expected := 2) (actual := bigEndian bytes 8 32)  "userAmount"
        assertEq (expected := 3) (actual := bigEndian bytes 40 32) "poolAmount"
        assertEq (expected := 4) (actual := bigEndian bytes 72 8)  "depositId"
        assertEq (expected := 5) (actual := bigEndian bytes 80 32) "seedAmount"
    }
  , { name := "cross-stack: topUpActionBudget field layout matches Solidity decoder"
    , body := do
        let bytes := actionFieldsForL1 (.topUpActionBudget (1 : UInt64) (2 : Nat))
        assertEq (expected := 16) (actual := bytes.size) "2 × uint64BE = 16 bytes"
        assertEq (expected := 1) (actual := bigEndian bytes 0 8) "recipient"
        assertEq (expected := 2) (actual := bigEndian bytes 8 8) "units"
    }
  , { name := "OBLIGATION: writeCells declares the nonce for every action"
    , body := do
        let signer : ActorId := 7
        let actions : List Action :=
          [ .transfer 1 7 8 5, .mint 1 8 5, .burn 1 8 5, .freezeResource 1
          , .replaceKey 7 (ByteArray.mk #[1]), .reward 1 8 5
          , .distributeOthers 1 2 5, .proportionalDilute 1 2 5
          , .registerIdentity 7 (ByteArray.mk #[1])
          , .deposit 1 8 5 3, .withdraw 1 7 5 LegalKernel.Bridge.EthAddress.zero
          , .declareLocalPolicy Authority.LocalPolicy.empty, .revokeLocalPolicy
          , .depositWithFee 8 5 1 3 1, .topUpActionBudget 8 1
          , .reclaimAmmReserves 1 5 9 8 ]
        for a in actions do
          if !((Action.writeCells a signer).contains (.nonce signer)) then
            throw <| IO.userError
              s!"writeCells omits the nonce for kind {actionKindByte a}"
    }
  , { name := "every action declares the signer's budget cell"
    , body := do
        -- The charge is signer-keyed and fires whatever the action is.
        let signer : ActorId := 7
        let action : Action := .transfer 1 signer 8 5
        let st : SignedAction := { action, signer, nonce := 0, sig := ByteArray.empty }
        assert ((Action.writeCells action signer).contains (.budget signer))
          "writeCells declares the budget write"
        let actions : List Action :=
          [ .transfer 1 7 8 5, .mint 1 8 5, .burn 1 8 5, .freezeResource 1
          , .replaceKey 7 (ByteArray.mk #[1]), .reward 1 8 5
          , .distributeOthers 1 2 5, .proportionalDilute 1 2 5
          , .registerIdentity 7 (ByteArray.mk #[1])
          , .deposit 1 8 5 3, .withdraw 1 7 5 LegalKernel.Bridge.EthAddress.zero
          , .declareLocalPolicy Authority.LocalPolicy.empty, .revokeLocalPolicy
          , .depositWithFee 8 5 1 3 1, .topUpActionBudget 8 1
          , .reclaimAmmReserves 1 5 9 8 ]
        for a in actions do
          if !((Action.writeCells a signer).contains (.budget signer)) then
            throw <| IO.userError
              s!"writeCells omits the budget for kind {actionKindByte a}"
        -- And the two crediting variants additionally declare the
        -- RECIPIENT's cell, because that is where the credit lands.
        assert ((Action.writeCells (.depositWithFee 8 5 1 3 1) signer).contains
                  (.budget 8))
          "depositWithFee declares the recipient's budget cell"
        assert ((Action.writeCells (.topUpActionBudget 8 1) signer).contains
                  (.budget 8))
          "topUpActionBudget declares the recipient's budget cell"
        -- A state whose signer can pay.
        let es : ExtendedState :=
          { ExtendedState.empty with
              base := LegalKernel.setBalance ExtendedState.empty.base 1 signer 100
            , budgets := BudgetState.empty.credit signer 50
            , actionCost := 3 }
        let after := productionApplyBudget es st 0
        assert (stepGatesAdmit es st 0) "the action is admitted"
        assert ((getCellValue es (.budget signer)).toList
                  != (getCellValue after (.budget signer)).toList)
          "but the production advance moves the cell"
        -- And it moves the published root, so a step VM that omitted
        -- the write would compute a root no state has.
        let omitted : ExtendedState := { after with budgets := es.budgets }
        assert ((commitExtendedState omitted).toList
                  != (commitExtendedState after).toList)
          "omitting it lands on a different root"
    }
  , { name := "productionApplyBudget models the budget leg"
    , body := do
        -- The runtime charges the signer's budget on every
        -- non-bridgeActor action, which `productionApply` alone does
        -- not model.  Budget cells are tag 13, so the root binds them.
        let signer : ActorId := 7
        let st : SignedAction :=
          { action := .transfer 1 7 8 0, signer, nonce := 0
          , sig := ByteArray.empty }
        let es : ExtendedState :=
          { ExtendedState.empty with
              actionCost := 3
            , budgets := (∅ : BudgetState).insert signer 50 }
        let viaBudget := productionApplyBudget es st 0
        let viaBridge := productionApply es st 0
        assert ((getCellValue viaBudget (.budget signer)).toList
                  != (getCellValue viaBridge (.budget signer)).toList)
          "the budget leg moves the signer's budget cell"
        assert ((commitExtendedState viaBudget).toList
                  != (commitExtendedState viaBridge).toList)
          "and therefore the root"
        -- `bridgeActor` is exempt from the charge, so its budget
        -- cell does not move.
        let stBridge : SignedAction :=
          { action := .transfer 1 0 8 0, signer := LegalKernel.Bridge.bridgeActor
          , nonce := 0, sig := ByteArray.empty }
        assertEq (expected := (getCellValue (productionApply es stBridge 0)
                    (.budget LegalKernel.Bridge.bridgeActor)).toList)
          (actual := (getCellValue (productionApplyBudget es stBridge 0)
                    (.budget LegalKernel.Bridge.bridgeActor)).toList)
          "bridgeActor is exempt from the charge"
    }
  , { name := "API stability: the production-faithful core"
    , body := do
        let _tot : ∀ (verify : Authority.PublicKey → ByteArray →
              Authority.Signature → Bool)
            (P : Authority.AuthorityPolicy) (deploymentId : ByteArray)
            (es : ExtendedState) (st : LedgerAction) (l2LogIndex : Nat)
            (h : LegalKernel.Bridge.BridgeAdmissibleWith verify P deploymentId es st),
            LegalKernel.Bridge.apply_bridge_admissible_with verify P deploymentId es st
                l2LogIndex h
              = productionApply es st l2LogIndex :=
          apply_bridge_admissible_with_eq_productionApply
        let _bud : ∀ (verify : Authority.PublicKey → ByteArray →
              Authority.Signature → Bool)
            (P : Authority.AuthorityPolicy) (d : ByteArray) (es : ExtendedState)
            (st : LedgerAction) (l2LogIndex : Nat)
            (h : LegalKernel.Bridge.BridgeAdmissibleWith verify P d es st),
            LegalKernel.Bridge.apply_bridge_admissible_with_budget verify P d es st
                l2LogIndex h
              = (if stepGatesAdmit es st l2LogIndex then
                   some (productionApplyBudget es st l2LogIndex) else none) :=
          apply_bridge_admissible_with_budget_eq
        pure ()
    }
  ]

end LegalKernel.Test.FaultProof.StepVMCoherence
