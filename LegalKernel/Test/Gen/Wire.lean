-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Gen.Wire — generated signed actions for the
encoder corpora (remediation plan MX.4).

`Gen.Case` draws actions a state can admit, so its identifiers are small
and its amounts sit near balances.  An encoder corpus wants the
opposite: every field drawn over its whole width, so that a swapped byte
order, a narrowed integer or a shifted offset changes the bytes.  Every
action drawn here is inside `Action.fieldsBounded`.

This module is non-TCB.
-/

import LegalKernel.Authority.SignedAction
import LegalKernel.Encoding.BlobOpening
import LegalKernel.Encoding.PostedAction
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
  pure ⟨← wireId, ← wireId, ← wireId, ← wireId, ← wireId, ← wireId⟩

/-- An amount that a deal can hold. -/
def wireDealAmount : Gen Amount := do pure (min (← wireNat 14) (Swaps.sizeLimit - 1))

/-- A deal's terms. -/
def wireTerms : Gen Deals.DealTerms := do
  pure ⟨← wireBytes 32, ← wireId, ← wireId, ← wireId, ← wireId, ← wireId, ← wireDealAmount,
    ← wireDealAmount, ← wireId, ← wireDealAmount⟩

/-- An effect of any kind. -/
def wireEffect : Gen Governance.Effect := do
  match ← below 7 with
  | 4 => pure (.agent (← wireId) ⟨← wireAmount, ← wireAmount, ← wireAmount, ← wireAmount, ← wireId⟩)
  | 5 => pure (.allowance (← wireId) ⟨← wireId, ← wireId, ← wireAmount, ← wireAmount, ← wireId, ← wireId⟩)
  | 6 => pure (.shares (← wireId) (← wireAmount) (← wireId) (← wireId))
  | 3 => pure (.deal (← wireTerms))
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
  | 4  => pure (.replaceKey (← wireId) (← wireBytes (← pick 33 [0, 1, 33, 64])))
  | 13 => pure (.deposit (← wireId) (← wireId) (← wireAmount) (← wireNat 8))
  | 14 => pure (.withdraw (← wireId) (← wireId) (← wireAmount) (← wireAddress) (← wireAmount))
  | 15 => pure (.declareLocalPolicy (← wirePolicy))
  | 16 => pure .revokeLocalPolicy
  | 19 => pure (.depositWithFee (← wireId) (← wireAmount) (← wireAmount) (← wireNat 8) (← wireAmount))
  | 20 => pure (.topUpActionBudget (← wireId) (← wireNat 8))
  | 32 => pure (.sellBudget (← wireNat 8))
  | 26 => pure (.room (.openRoom (← wireId) (← wireId) (← wireId) (← wireBytes 32)
                  (← wireAddress) (← wireRule) (← wireRule)))
  | 27 => pure (.room (.setRole (← wireId) (← wireId) (← chance 1 2)))
  | 28 => pure (.room (.propose (← wireId) (← wireId) (← wireEffect)))
  | 29 => pure (.room (.castVote (← wireId) (← wireId) (← pick .approve [.approve, .reject, .abstain])))
  | 30 => pure (.room (.cancelProposal (← wireId) (← wireId)))
  | 31 => pure (.room (.enact (← wireId) (← wireId) (← wireEffect)))
  | 33 => pure (.swap (.order (← wireId) (← wireId) (← wireAmount) (← wireAmount)))
  | 34 => pure (.swap (.settle (← wireId) (← wireId) (← wireId) (← wireAmount)))
  | 35 => pure (.deal (.openPool (← wireId) (← wireId) (← wireDealAmount)))
  | 36 => pure (.deal (.setPlace (← wireId) (← wireId) (← wireId)))
  | 37 => pure (.deal (.openDeal (← wireId) (← wireTerms)))
  | 38 => pure (.deal (.accept (← wireId, ← wireId)))
  | 39 => pure (.deal (.offer (← wireId, ← wireId) (← wireAmount) (← wireBytes 32)
                  (← wireId) (← wireAmount)))
  | 40 => pure (.deal (.ballot (← wireId, ← wireId) (← wireId) (← chance 1 2) (← wireId) (← wireId)
                  (← wireId) (← wireId) (← pick .payer [.payer, .payee]) (← wireId) (← wireAmount)))
  | 41 => pure (.deal (.appeal (← wireId, ← wireId) (← wireId) (← wireAmount)))
  | 43 => pure (.agent (.spend (← wireId) (← wireId) (← wireId) (← wireId) (← wireAmount)))
  | 44 => pure (.agent (.trade (← wireId) (← wireId) (← wireId) (← wireAmount) (← wireAmount)))
  | 45 => pure (.agent (.pauseAgent (← wireId) (← chance 1 2)))
  | 46 => pure (.agent (.payShare (← wireId) (← wireId) (← wireId) (← wireAmount)))
  | 47 => pure (.agent (.returnShares (← wireId) (← wireId) (← wireAmount)))
  | _  => pure (.deal (.close (← wireId, ← wireId) (← wireId) (← wireId) (← wireId)
                  (← wireAmount) (← wireAmount) (← wireAmount)))

/-- A signer's limits. -/
def wireLimits : Gen Limits := do
  pure { maxCharge := ← wireId, lastTurn := ← wireId, relayOnly := ← chance 1 4 }

/-- A signed action of constructor index `kind`, with a signature of the
    admitted length. -/
def wireSignedAction (kind : Nat) : Gen SignedAction := do
  pure { action := ← wireAction kind, signer := ← wireId, nonce := ← wireNat 8,
         sig := ← wireBytes wireSignatureSize, limits := ← wireLimits }

/-! ## Slots -/

/-- A byte that means something somewhere in a posted action: a count, a
    CBE tag, a width, or anything. -/
def wireByte : Gen UInt8 := do
  pure (UInt8.ofNat (← weighted (below 256)
    [(2, below 256), (3, pick 0 [0, 1, 2, 3, 6, 8, 9, 10, 11, 20, 32, 33, 255])]))

/-- A place in a row of `n` bytes, one in four times past the signer and
    the signature. -/
def wirePlace (n : Nat) : Gen Nat := do
  if ← chance 1 4 then below n else pure (min (n - 1) (66 + (← below (n - 66 + 1))))

/-- What somebody might post for `p`: usually its own bytes, sometimes
    with one byte changed, put in or taken out. -/
def wirePosted (p : Encoding.PostedAction) : Gen Encoding.Stream := do
  let bs := p.encode
  let i ← wirePlace bs.length
  match ← below 6 with
  | 0 => pure (bs.set i (← wireByte))
  | 1 => pure (bs.take i ++ (← wireByte) :: bs.drop i)
  | 2 => pure (bs.eraseIdx i)
  | _ => pure bs

/-- The field elements a verifier is given for one position: an action of
    kind `kind`, its elements or its bytes possibly spoiled, and up to two
    empty slots that follow it. -/
def wireWindow (kind : Nat) : Gen (List Encoding.Stream) := do
  let long : Gen Action := do
    let allowed ← replicateGen (← range 100 135) wireId
    pure (.declareLocalPolicy { clauses := [.requireRecipientIn 1 allowed] })
  let action ← weighted (wireAction kind) [(8, wireAction kind), (if kind = 15 then 4 else 0, long)]
  let slots := Encoding.toSlots
    (← wirePosted { action, signer := ← wireId, sig := ← wireBytes wireSignatureSize, limits := ← wireLimits })
  let slots ← match ← below 12 with
    | 0 => pure (slots.modifyHead (·.set 0 (← wireByte)))
    | 1 => pure (slots.eraseIdx (← below slots.length))
    | _ => pure slots
  let els := (slots ++ (← replicateGen (← below 3) (pure (List.replicate 124 (0 : UInt8))))).flatMap
    Encoding.slotToElements
  let i ← below els.length
  let element := els[i]?.getD []
  match ← below 12 with
  | 0 => pure (els.set i (element.set 0 (← wireByte)))
  | 1 => pure (els.set i (element.set (← below 32) (← wireByte)))
  | 2 => pure (els.set (4 * (← below (els.length / 4))) (0 :: (← wireByte) :: element.drop 2))
  | _ => pure els

/-- A deployment identifier: usually the 32 bytes a deployment has. -/
def wireDeploymentId : Gen ByteArray := do
  wireBytes (← weighted (pure 32) [(4, pure 32), (1, pure 0), (1, range 1 80)])

/-! ## L1 events -/

end LegalKernel.Test.Gen
