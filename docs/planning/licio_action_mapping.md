<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Licio's six actions on the Knomosis ledger (LI.0)

Remediation-plan unit LI.0 (`docs/planning/remediation_plan.md` §12.1).
This page names, for each of Licio's six wallet-signed action types,
the Knomosis action that expresses it.  The decision of 2026-12-14
puts Licio governance on-ledger (plan §9.6), so where no existing law
fits, the action is a governance law of workstream GL, and GL.0's
design note starts from this page.  The same page is committed in
Licio as `docs/knomosis/action-mapping.md`.

## What the wallet signs

Today Licio's wallet signs one of six EIP-712 structs
(`packages/shared/src/knomosis/typed-data.ts`: `ProposalSignature`,
`TreasuryDeposit`, `GrantPayout`, `CharterUpdate`,
`BountyContribution`, `StewardRotation`) and posts the signed message
to the gateway.  The gateway accepts only a CBE `SignedAction`
(`docs/api/gateway.openapi.yaml`, `ActionSubmission`), and the kernel
verifies a signature over the Knomosis sign input
(`LegalKernel/Encoding/SignInput.lean`, wrapped for wallets by
`Bridge.eip712Wrap`).  So after LI.1 the object a wallet signs is the
Knomosis action itself, and Licio's six structs become what they
should be: the human-readable preview of that action, with Licio's
context (room, proposal, grant) beside it.  LI.1 builds the CBE
encoder and the `SignedAction`; this page says which action each one
builds.

## Identifiers

| Licio value | Ledger value | Who keeps the mapping |
|---|---|---|
| Wallet address (`actor` in the binding) | `ActorId`, bound to the wallet's key by `registerIdentity` | the ledger (identity registry); Licio stores the actor id per wallet |
| User id (`incomingUserId`, `outgoingUserId`) | the `ActorId` of the user's registered wallet | Licio.  Identity stays in Licio (plan §9.6): the ledger never sees a user id or any personal data |
| Room id | a room id in the governance state (GL.1a), below `2^63`, whose record holds the registrar, steward, charter hash and voting rules | the ledger, once GL.1a lands |
| Room treasury (`treasuryId`) | account `2^63 + room`, which no law can write a key for (GL.3) | the ledger |
| Asset code (`ETH`, `BOLD`, an ERC-20) | `ResourceId`: 0 = ETH, 1 = BOLD, ERC-20s by the bridge's `erc20ResourceIds` | the deployment manifest; Licio's pin |
| Proposal id, grant id | a proposal id in the governance state; a grant IS a passed payout proposal | the ledger |
| Bounty id | none on the ledger (see bounty contribution below) | Licio |
| `nonce`, `expiration`, `deploymentId` | the `SignedAction` nonce, and the EIP-712 domain (chain id, deployment) | the ledger.  `expiration` becomes the action's last turn (SQ.8a) |
| `amount` (minor units, uint256) | `Amount`, `< 2^256` | identical |

## The mapping

| Licio action | Knomosis action | Law | Notes |
|---|---|---|---|
| `treasury_deposit` | `transfer r signer roomTreasury amount` | existing: `Laws/Transfer.lean` | The plan's default.  The depositor must already hold `amount` of `r` on L2 (a bridge deposit first).  Nothing new is needed |
| `bounty_contribution` | `transfer r signer roomTreasury amount` | existing: `Laws/Transfer.lean` | The plan's default.  The ledger records the contribution to the room treasury; which bounty it funds stays in Licio, keyed by the transfer's log index.  Paying the bounty out is a `grant_payout`-style `executePayout`.  GL.0 decides whether bounties need a per-bounty escrow actor instead, which would keep the earmark on-ledger at the cost of one actor per bounty |
| `proposal_sign`, purpose `vote` | `castVote room proposal choice` | GL.1b | `choice` ∈ approve / reject / abstain.  A second vote by the same voter is a no-op; the tally is a running counter (plan §9.6, adjudicable by construction) |
| `proposal_sign`, purpose `approval` / `multisig` | `castVote` in a room whose members are the signers, with a quorum of N | GL.1b | The counters already are an N-of-M rule, so it has no law of its own |
| (no Licio action today) | `openRoom`, `setRole` | GL.1b | A room opens with its registrar, steward, charter hash, exit address and voting rules; the registrar (Licio's eligibility service) writes who is a member |
| (no Licio action today) | `propose room proposal effect` | GL.1b | Licio creates proposals off-ledger today.  On-ledger a member opens one, and it states its exact effect |
| (no Licio action today) | `cancelProposal room proposal` | GL.1c | The steward's veto over an effect that has not been enacted, except one that replaces the steward or the registrar |
| `grant_payout` | `enact room proposal (payout r recipient amount)` | GL.1c | A transfer out of the room treasury, once, after the vote passed and its delay ran out.  Anyone may submit it: the authority is the vote, not the signer.  `recipient` is the recipient's `ActorId` |
| `charter_update` | `enact room proposal (charter …)` | GL.1c | The charter itself stays off-ledger, committed by hash.  `charterVersionId` is Licio's label for the version |
| `steward_rotation` | `enact room proposal (officers registrar steward)` | GL.1c | The members confirm the result of Licio's steward election.  `outgoing` is whoever holds the seat; `incoming` is an actor id |

Every governance action is supply-neutral, and only a payout moves a
balance (GL.2b: `treasury_outflow_requires_enactment`).

## What GL.0 settled

`docs/planning/governance_laws_design.md` §2: one member, one vote;
roles written by the room's registrar; bounties held by the room
treasury; no expiry field of their own; no separate approval law.

## Order of work

LI.0 (this page) → GL.0 (design note and statement packet SP2g, both
written) →
GL.1a to GL.1c (state and laws) → LI.1 (Licio builds these actions).
Until GL.1b lands, only `treasury_deposit` and `bounty_contribution`
have a ledger action, both `transfer`.
