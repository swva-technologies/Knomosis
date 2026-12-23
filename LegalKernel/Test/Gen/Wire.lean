-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Gen.Wire — generated signed actions and L1 events for
the encoder corpora (remediation plan MX.4).

`Gen.Case` draws actions a state can admit, so its identifiers are small
and its amounts sit near balances.  An encoder corpus wants the
opposite: every field drawn over its whole width, so that a swapped byte
order, a narrowed integer or a shifted offset changes the bytes.  Every
action drawn here is inside `Action.fieldsBounded`.

This module is non-TCB.
-/

import LegalKernel.Authority.SignedAction
import LegalKernel.Bridge.Ingest
import LegalKernel.Laws.AmountBound
import LegalKernel.Test.Gen.Rng

namespace LegalKernel.Test.Gen

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge

/-! ## Fields over their whole width -/

/-- An unsigned integer of `width` bytes: usually uniform, sometimes
    zero, small, or the largest one. -/
def wireNat (width : Nat) : Gen Nat := do
  let limbs ← replicateGen ((width + 7) / 8) word
  let uniform := limbs.foldl (fun acc w => acc * 2 ^ 64 + w.toNat) 0 % 256 ^ width
  weighted (pure uniform)
    [(5, pure uniform), (1, pure 0), (1, range 1 300), (1, pure (256 ^ width - 1))]

/-- An 8-byte identifier (actor or resource). -/
def wireId : Gen UInt64 := do pure (UInt64.ofNat (← wireNat 8))

/-- An amount, below the ceiling the wire carries. -/
def wireAmount : Gen Amount := do pure (min (← wireNat 32) (Laws.maxAmount - 1))

/-- `n` random bytes. -/
def wireBytes (n : Nat) : Gen ByteArray := do
  pure (ByteArray.mk ((← replicateGen n word).map (·.toUInt8)).toArray)

/-- An L1 address. -/
def wireAddress : Gen EthAddress := do
  pure ⟨(← wireNat 20) % ethAddressBound, Nat.mod_lt _ (Nat.two_pow_pos 160)⟩

/-- A voting rule. -/
def wireRule : Gen Governance.VoteRule := do
  pure ⟨← wireId, ← wireId, ← wireId, ← wireId, ← wireId⟩

/-- An effect of any of the three kinds. -/
def wireEffect : Gen Governance.Effect := do
  match ← below 3 with
  | 0 => pure (.charter (← wireBytes 32) (← wireAddress) (← wireRule) (← wireRule))
  | 1 => pure (.officers (← wireId) (← wireId))
  | _ => pure (.payout (← wireId) (← wireId) (← wireAmount))

/-- A policy of up to three clauses, each of any of the four shapes with
    lists of up to three entries. -/
def wirePolicy : Gen LocalPolicy := do
  let clause : Gen LocalPolicyClause := do
    match ← below 4 with
    | 0 => pure (.denyTags (← replicateGen (← range 0 3) (wireNat 8)))
    | 1 => pure (.requireRecipientIn (← wireId) (← replicateGen (← range 0 3) wireId))
    | 2 => pure (.capAmount (← wireId) (← wireAmount))
    | _ => pure (.allowTopUpFrom (← replicateGen (← range 0 3) wireId))
  pure { clauses := ← replicateGen (← range 0 3) clause }

/-! ## Signed actions -/

/-- An action of constructor index `kind`, which must be a live one. -/
def wireAction (kind : Nat) : Gen Action := do
  match kind with
  | 0  => pure (.transfer (← wireId) (← wireId) (← wireId) (← wireAmount))
  | 1  => pure (.mint (← wireId) (← wireId) (← wireAmount))
  | 2  => pure (.burn (← wireId) (← wireId) (← wireAmount))
  | 3  => pure (.freezeResource (← wireId))
  | 4  => pure (.replaceKey (← wireId) (← wireBytes (← pick 33 [0, 1, 33, 64])))
  | 5  => pure (.reward (← wireId) (← wireId) (← wireAmount))
  | 6  => pure (.distributeOthers (← wireId) (← wireId) (← wireAmount))
  | 7  => pure (.proportionalDilute (← wireId) (← wireId) (← wireAmount))
  | 12 => pure (.registerIdentity (← wireId) (← wireBytes (← pick 33 [0, 1, 33, 64])))
  | 13 => pure (.deposit (← wireId) (← wireId) (← wireAmount) (← wireNat 8))
  | 14 => pure (.withdraw (← wireId) (← wireId) (← wireAmount) (← wireAddress))
  | 15 => pure (.declareLocalPolicy (← wirePolicy))
  | 16 => pure .revokeLocalPolicy
  | 19 => pure (.depositWithFee (← wireId) (← wireAmount) (← wireAmount) (← wireNat 8) (← wireAmount))
  | 20 => pure (.topUpActionBudget (← wireId) (← wireNat 8))
  | 24 => pure (.reclaimAmmReserves (← wireId) (← wireAmount) (← wireId) (← wireId))
  | 25 => pure (.reserveSwap (← wireId) (← wireId) (← wireId) (← wireAmount) (← wireAmount)
                  (← wireId))
  | 26 => pure (.room (.openRoom (← wireId) (← wireId) (← wireId) (← wireBytes 32)
                  (← wireAddress) (← wireRule) (← wireRule)))
  | 27 => pure (.room (.setRole (← wireId) (← wireId) (← chance 1 2)))
  | 28 => pure (.room (.propose (← wireId) (← wireId) (← wireEffect)))
  | 29 => pure (.room (.castVote (← wireId) (← wireId) (← pick .approve [.approve, .reject, .abstain])))
  | 30 => pure (.room (.cancelProposal (← wireId) (← wireId)))
  | _  => pure (.room (.enact (← wireId) (← wireId) (← wireEffect)))

/-- A signed action of constructor index `kind`, with a signature of the
    admitted length. -/
def wireSignedAction (kind : Nat) : Gen SignedAction := do
  pure { action := ← wireAction kind, signer := ← wireId, nonce := ← wireNat 8,
         sig := ← wireBytes wireSignatureSize }

/-- A deployment identifier: usually the 32 bytes a deployment has. -/
def wireDeploymentId : Gen ByteArray := do
  wireBytes (← weighted (pure 32) [(4, pure 32), (1, pure 0), (1, range 1 80)])

/-! ## L1 events -/

/-- An L1 event about one of `addrs`, usually a registration.  Drawing
    from a short list makes rotations as common as first registrations. -/
def wireEvent (addrs : List EthAddress) : Gen L1Event := do
  let addr ← pick EthAddress.zero addrs
  match ← below 6 with
  | 0 => pure (.identityRevoked addr (← wireNat 8) (← wireNat 8))
  | 1 => pure (.depositInitiated addr (← wireId) (← wireAmount) (← wireBytes 32)
                 (← wireNat 8) (← wireNat 8))
  | _ => pure (.identityRegistered addr (← wireBytes 33) (← wireNat 8) (← wireNat 8))

end LegalKernel.Test.Gen
