-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.FaultProof.StateRoot: the published root moves when a
sub-state does, and the bridge's L1 mirror fields survive their encoding.

`commitExtendedStateWith_determines_cells` proves the first for a
collision-free hash; these cases run it on the linked one, a sub-state at
a time.  The mirror fields are the three BOLD deposit guards and the
`ammDisabled` kill switch.
-/

import LegalKernel.FaultProof.StateCells
import LegalKernel.Encoding.State
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.FaultProof
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Test

namespace LegalKernel.Test.FaultProof.StateRoot

/-- State-root sensitivity and mirror-field encoding. -/
def tests : List TestCase :=
  [ { name := "a balance changes the state root"
    , body := do
        let es0 := ExtendedState.empty
        assert (commitExtendedState es0 ≠
            commitExtendedState { es0 with base := setBalance es0.base 1 42 100 })
          "a differing balance must change the state root"
    }
  , { name := "a nonce changes the state root"
    , body := do
        let es0 := ExtendedState.empty
        assert (commitExtendedState es0 ≠ commitExtendedState (advanceNonce es0 5))
          "a differing nonce must change the state root"
    }
  , { name := "a registered key changes the state root"
    , body := do
        let es0 := ExtendedState.empty
        assert (commitExtendedState es0 ≠ commitExtendedState { es0 with
            registry := es0.registry.insert 7 ByteArray.empty })
          "a differing registry must change the state root"
    }
  , { name := "post-deposit state-root changes"
    , body := do
        let es0 := ExtendedState.empty
        let dep : DepositRecord := { resource := 0, userAmount := 900, poolAmount := 100, budgetGrant := 10 }
        let bs1 := es0.bridge.markConsumed 42 dep
        let es1 : ExtendedState := { es0 with bridge := bs1 }
        let c0 := commitExtendedState es0
        let c1 := commitExtendedState es1
        assert (c0 ≠ c1) "post-deposit commit differs from genesis"
    }
  , { name := "post-circuit-close changes state-root"
    , body := do
        let es0 := ExtendedState.empty
        let bs1 : BridgeState := { es0.bridge with boldCircuitClosed := true }
        let es1 : ExtendedState := { es0 with bridge := bs1 }
        let c0 := commitExtendedState es0
        let c1 := commitExtendedState es1
        assert (c0 ≠ c1) "post-circuit-close commit differs from genesis"
    }
  , { name := "BridgeState encoding grows with non-zero guard fields"
    , body := do
        let bs0 := BridgeState.empty
        let bs1 : BridgeState := { bs0 with boldTvlCap := 999 }
        let e0 := Bridge.BridgeState.encode bs0
        let e1 := Bridge.BridgeState.encode bs1
        assert (e0 != e1) "non-zero boldTvlCap changes encoding bytes"
    }
  , { name := "BridgeState encoding with mirror fields round-trips"
    , body := do
        let bs : BridgeState := { BridgeState.empty with
          boldCircuitClosed := true, boldTvlCap := 99999,
          boldTotalLockedValue := 55555, ammDisabled := true }
        let encoded := Bridge.BridgeState.encode bs
        match Bridge.BridgeState.decode encoded with
        | .ok (bs', rest) =>
          assert (rest == []) "no trailing bytes after decode"
          assertEq (expected := bs.boldCircuitClosed) (actual := bs'.boldCircuitClosed) "boldCircuitClosed roundtrip"
          assertEq (expected := bs.boldTvlCap) (actual := bs'.boldTvlCap) "boldTvlCap roundtrip"
          assertEq (expected := bs.boldTotalLockedValue) (actual := bs'.boldTotalLockedValue) "boldTotalLockedValue roundtrip"
          assertEq (expected := bs.ammDisabled) (actual := bs'.ammDisabled) "ammDisabled roundtrip"
        | .error e => throw <| IO.userError s!"decode failed: {repr e}"
    }
  , { name := "decoder rejects non-canonical boldCircuitClosed"
    , body := do
        let bs := BridgeState.empty
        let tampered : Encoding.Stream :=
          Bridge.BridgeState.encodeConsumed bs ++
          Bridge.BridgeState.encodePending bs ++
          Encodable.encode (T := Nat) bs.nextWdId ++
          Encodable.encode (T := Nat) 2 ++
          encodeAmount bs.boldTvlCap ++
          encodeAmount bs.boldTotalLockedValue ++
          Encodable.encode (T := Nat) (if bs.ammDisabled then 1 else 0)
        match Bridge.BridgeState.decode tampered with
        | .error _ => pure ()
        | .ok _ => throw <| IO.userError "decoder accepted non-canonical circuitClosed=2"
    }
  , { name := "ammDisabled change alters top-level state-root"
    , body := do
        let es0 := ExtendedState.empty
        let bs1 : BridgeState := { es0.bridge with ammDisabled := true }
        let es1 : ExtendedState := { es0 with bridge := bs1 }
        let c0 := commitExtendedState es0
        let c1 := commitExtendedState es1
        assert (c0 ≠ c1) "post-kill-switch state root differs from genesis"
    }
  , { name := "decoder rejects non-canonical ammDisabled"
    , body := do
        let bs := BridgeState.empty
        let tampered : Encoding.Stream :=
          Bridge.BridgeState.encodeConsumed bs ++
          Bridge.BridgeState.encodePending bs ++
          Encodable.encode (T := Nat) bs.nextWdId ++
          Encodable.encode (T := Nat) (if bs.boldCircuitClosed then 1 else 0) ++
          encodeAmount bs.boldTvlCap ++
          encodeAmount bs.boldTotalLockedValue ++
          Encodable.encode (T := Nat) 2
        match Bridge.BridgeState.decode tampered with
        | .error _ => pure ()
        | .ok _ => throw <| IO.userError "decoder accepted non-canonical ammDisabled=2"
    }
  , { name := "disabled-AMM state round-trips"
    , body := do
        let bs : BridgeState := { BridgeState.empty with ammDisabled := true }
        match Bridge.BridgeState.decode (Bridge.BridgeState.encode bs) with
        | .ok (bs', rest) =>
          assert (rest == []) "no trailing bytes after decode"
          assertEq (expected := true) (actual := bs'.ammDisabled) "ammDisabled=true roundtrip"
        | .error e => throw <| IO.userError s!"decode failed: {repr e}"
    }
  , { name := "state root reflects epochBudgets"
    , body := do
        let base : Authority.ExtendedState := { base := genesisState
                                              , nonces := Authority.NonceState.empty
                                              , registry := Authority.KeyRegistry.empty }
        -- Same state, except one actor holds a budget cell.
        let withBudget : Authority.ExtendedState :=
          { base with
            epochBudgets := Authority.EpochBudgetState.empty.topUp 7 0 0 500 }
        Test.assert
          (commitExtendedState base != commitExtendedState withBudget)
          "a differing epochBudgets ledger must change the state root"
    }
  , { name := "state root reflects budgetPolicy"
    , body := do
        let base : Authority.ExtendedState := { base := genesisState
                                              , nonces := Authority.NonceState.empty
                                              , registry := Authority.KeyRegistry.empty }
        let otherPolicy : Authority.ExtendedState :=
          { base with budgetPolicy := .bounded 10 1 100 0 }
        Test.assert
          (commitExtendedState base != commitExtendedState otherPolicy)
          "a differing budgetPolicy must change the state root"
    }
  , { name := "top-level root reflects ammDisabled on populated states"
    , body := do
        let es0 := ExtendedState.empty
        let es1 : ExtendedState :=
          { es0 with
            base := LegalKernel.setBalance es0.base 0 7 1000
            bridge := { es0.bridge with boldTvlCap := 5555 } }
        let es2 : ExtendedState :=
          { es1 with bridge := { es1.bridge with ammDisabled := true } }
        assert (commitExtendedState es1 ≠ commitExtendedState es2)
          "kill-switch flip alters the top-level root on a populated state"
    }
  ]

end LegalKernel.Test.FaultProof.StateRoot
