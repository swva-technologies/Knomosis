-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.FaultProof.Witness — value-level + API-stability
tests for the `FaultProofChallengerWon` propositional witness
(Workstream H WU H.4.4e + WU H.8.4).

Tests cover:
  * Witness construction via `FaultProofChallengerWon.of_log_entry`.
  * Projection theorems (`logIdx_proj`, `action_eq_proj`,
    `carries_l1_attestation`).
  * `L1AttestationSemantics` under a concrete instantiation.  (The
    composed `faultProof_challenger_won_implies_state_root_wrong` was
    deleted by remediation unit GM.1: it consumed the vacuous
    `ResponseTrace` theory.)
-/

import LegalKernel.FaultProof.Witness
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.FaultProof
open LegalKernel.Authority
open LegalKernel.Disputes
open LegalKernel.Runtime
open LegalKernel.Test

namespace LegalKernel.Test.FaultProof.Witness

/-- Tests for the `FaultProofChallengerWon` witness type's API and
    its projection / composition theorems. -/
def tests : List TestCase :=
  [ -- ===== API stability =====
    { name := "FaultProofChallengerWon.of_log_entry API stable"
    , body := do
        let _pin : ∀ (log : List LogEntry) (logIdx : LogIndex) (entry : LogEntry),
            log[logIdx]? = some entry →
            ∀ (gameId : Nat) (winner : ActorId) (revertFromIdx : LogIndex)
              (bindingHash : ByteArray),
            entry.signedAction.action =
              .faultProofResolution bindingHash gameId winner revertFromIdx →
            l1FaultProofVerifier bindingHash gameId winner revertFromIdx = true →
            FaultProofChallengerWon log gameId revertFromIdx :=
          @FaultProofChallengerWon.of_log_entry
        pure ()
    }
  , { name := "FaultProofChallengerWon.logIdx_proj API stable"
    , body := do
        let _pin : ∀ {log : List LogEntry} {gameId : Nat} {revertFromIdx : LogIndex}
            (w : FaultProofChallengerWon log gameId revertFromIdx),
            log[w.logIdx]? = some w.entry :=
          @FaultProofChallengerWon.logIdx_proj
        pure ()
    }
  , { name := "FaultProofChallengerWon.action_eq_proj API stable"
    , body := do
        let _pin : ∀ {log : List LogEntry} {gameId : Nat} {revertFromIdx : LogIndex}
            (w : FaultProofChallengerWon log gameId revertFromIdx),
            ∃ bh ww, w.entry.signedAction.action =
              .faultProofResolution bh gameId ww revertFromIdx :=
          @FaultProofChallengerWon.action_eq_proj
        pure ()
    }
  , { name := "l1FaultProofVerifier API stable (opaque present)"
    , body := do
        let _ := l1FaultProofVerifier ByteArray.empty 0 0 0
        pure ()
    }
  , -- ===== New projection theorem =====
    { name := "faultProof_challenger_won_carries_l1_attestation API stable"
    , body := do
        let _pin : ∀ {log : List LogEntry} {gameId : Nat} {revertFromIdx : LogIndex}
            (w : FaultProofChallengerWon log gameId revertFromIdx),
            ∃ bh winner,
              w.entry.signedAction.action =
                .faultProofResolution bh gameId winner revertFromIdx ∧
              l1FaultProofVerifier bh gameId winner revertFromIdx = true :=
          @faultProof_challenger_won_carries_l1_attestation
        pure ()
    }
  , -- ===== L1AttestationSemantics definition + use =====
    { name := "L1AttestationSemantics API stable"
    , body := do
        let _pin : ExtendedState → List LogEntry → StateCommit → Prop :=
          @L1AttestationSemantics
        pure ()
    }
  , -- ===== canonicalCommitAt is deterministic + total =====
    { name := "canonicalCommitAt is deterministic"
    , body := do
        let genesis := ExtendedState.empty
        let log : List LogEntry := []
        let c₁ := canonicalCommitAt genesis log 0
        let c₂ := canonicalCommitAt genesis log 0
        assert (c₁ = c₂) "canonicalCommitAt is deterministic"
    }
  , { name := "canonicalCommitAt has 32-byte output"
    , body := do
        let genesis := ExtendedState.empty
        let log : List LogEntry := []
        let c := canonicalCommitAt genesis log 5
        assertEq (expected := 32)
                 (actual := c.size)
                 "canonicalCommitAt is 32 bytes"
    }
  , -- ===== Concrete L1AttestationSemantics: positive-attestation
    -- always-implies-inequality (deployment assumption form) =====
    { name := "L1AttestationSemantics can be supplied as deployment axiom"
    , body := do
        -- A deployment-side `L1AttestationSemantics` is a propositional
        -- assumption capturing the L1 contract's verified semantics.
        -- We exhibit one shape: "every positive attestation implies
        -- the sequencer-root differs from the canonical commit".
        -- The deployment must DISCHARGE this proof out-of-band by
        -- cross-stack verification (WU H.10.1).  Here we just
        -- confirm the predicate type-checks at a concrete commit.
        let genesis := ExtendedState.empty
        let log : List LogEntry := []
        let sequencerRoot : StateCommit := ByteArray.empty
        let _sem_type : Prop :=
          L1AttestationSemantics genesis log sequencerRoot
        let _ := _sem_type
        pure ()
    }
  ]

end LegalKernel.Test.FaultProof.Witness
