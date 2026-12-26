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
sub-state does.

`commitExtendedStateWith_determines_cells` proves it for a collision-free
hash; these cases run it on the linked one, a sub-state at a time.
-/

import LegalKernel.FaultProof.StateCells
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.FaultProof
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Test

namespace LegalKernel.Test.FaultProof.StateRoot

/-- State-root sensitivity. -/
def tests : List TestCase :=
  [ { name := "a balance changes the state root"
    , body := do
        let es0 := ExtendedState.empty
        assertThat (commitExtendedState es0 ≠
            commitExtendedState { es0 with base := setBalance es0.base 1 42 100 })
          "a differing balance must change the state root"
    }
  , { name := "a nonce changes the state root"
    , body := do
        let es0 := ExtendedState.empty
        assertThat (commitExtendedState es0 ≠ commitExtendedState (advanceNonce es0 5))
          "a differing nonce must change the state root"
    }
  , { name := "a registered key changes the state root"
    , body := do
        let es0 := ExtendedState.empty
        assertThat (commitExtendedState es0 ≠ commitExtendedState { es0 with
            registry := es0.registry.insert 7 ByteArray.empty })
          "a differing registry must change the state root"
    }
  , { name := "post-deposit state-root changes"
    , body := do
        let es0 := ExtendedState.empty
        let dep : DepositRecord := { resource := 0, amount := 1000 }
        let bs1 := es0.bridge.markConsumed 42 dep
        let es1 : ExtendedState := { es0 with bridge := bs1 }
        let c0 := commitExtendedState es0
        let c1 := commitExtendedState es1
        assertThat (c0 ≠ c1) "post-deposit commit differs from genesis"
    }
  , { name := "state root reflects budgets"
    , body := do
        let base : Authority.ExtendedState := { base := genesisState
                                              , nonces := Authority.NonceState.empty
                                              , registry := Authority.KeyRegistry.empty }
        -- Same state, except one actor holds a budget cell.
        let withBudget : Authority.ExtendedState :=
          { base with
            budgets := Authority.BudgetState.empty.credit 7 500 }
        Test.assertThat
          (commitExtendedState base != commitExtendedState withBudget)
          "a differing budgets ledger must change the state root"
    }
  ]

end LegalKernel.Test.FaultProof.StateRoot
