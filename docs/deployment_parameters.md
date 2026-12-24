<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Knomosis — Deployment Parameter Sizing Guide

**Date:** 2026-06-16
**Status:** Workstream P2 deliverable.  Companion to
`docs/economic_incentive_analysis.md` (the incentive conditions),
`docs/audits/20-production-security-review-and-external-audit-scope.md`
(§4.5 / E-1), and `docs/testnet_readiness.md` (§3.1).

> **Why this document exists.**  Knomosis's *safety* properties are
> mechanised theorems, but its mechanism parameters — bonds, stakes,
> caps, fees, timeouts — are **deployment-immutable constructor values**.
> Incentive-compatibility and the safety/liveness margins
> depend *entirely* on choosing them correctly for the target chain, gas
> price, and asset values.  This guide enumerates **every**
> deployment-immutable parameter of the fund-holding contracts, maps each
> to the IC condition (or constructor guard) that constrains it, and gives
> sizing guidance.  It is the operator-facing complement to the
> *parametric* economic analysis: that document states the *conditions*;
> this one says *which knob* and *how to turn it*.
>
> **All parameters below are immutable after construction** (changing one
> requires a full `KnomosisMigration` redeploy).  Size them once,
> correctly.  Parameter facts verified against the contract source on
> 2026-06-16.

---

## 1. How to size: the calibration harness

Do **not** invent numbers.  `scripts/economic_simulation.py` turns the
incentive conditions into numbers:

```bash
python3 scripts/economic_simulation.py        # prints the tables and asserts IC-6 and IC-7
```

It models the claims about state roots and the gas pool, and prints what
false claims cost an attacker and a watcher at a range of gas prices, and
the v1-honour-system vs v2-receipt-verified pool over-payment.  Set the bond
and the highest base fee you allow for in its constants, and confirm that the
checks still pass before fixing the numbers below.  Record the chosen values
in the deployment manifest and the `make testnet-acceptance` fixtures.

---

## 2. KnomosisClaimChain — the bond of a claimant (IC-7)

`constructor(IKnomosisInbox inbox, IKnomosisRefuter refuter, uint256 bondAmount,
bytes32 genesisRoot)`

| Parameter | Unit | Guidance |
|-----------|------|----------|
| `bondAmount` | wei | Locked once by whoever claims state roots, and burned whole when one of its roots is shown to be false.  At least the most gas a transaction may use (2^24) at the highest gas price you allow for, so that a watcher's refund is whole: 17 ETH covers 1,013 gwei. |
| `genesisRoot` | bytes32 | The state root before the first action.  `knomosis genesis-root` prints it under the host's genesis flags.  **Guard:** it must be a tree node, which it is once the genesis state has a price for an action and one account with a key. |

Every length, of turns, periods, the seven days of a claim and the rest, is a
constant of the contracts (`ClaimClock.sol`) and not a parameter.

## 3. KnomosisAdmission — the policy the refuter applies

`constructor(bytes32 policyTableHash, bytes32 deploymentId)`

Both must be the L2's own: the hash of the table that `knomosis policy-table`
prints, and the bridge's `deploymentId`.  `DeploySepolia.s.sol` computes the
first from the table and reads the second off the bridge.

## 4. KnomosisSequencerStake — the stake behind the first dispute verifier

It says nothing about who may post.  That is `KnomosisSequencerBond`, whose
bond of 4 ETH, draws and delays are constants.


`constructor(bytes32 knomosisVersionTag, address sequencer,
address disputeVerifier, address bridge, uint256 slashRatioBps,
uint64 disputeWindowBlocks, address burnAddress)`

| Parameter | Unit | Guidance |
|-----------|------|----------|
| `slashRatioBps` | bps | Fraction of the slashed sequencer stake paid to the successful challenger; the remainder burns to `burnAddress`.  Size the challenger share ≥ the challenger's cost .  **Note (audit-21 finding 2.1):** the first upheld dispute consumes 100 % of `totalStaked`; under a multi-concurrent-dispute model, escrow per-dispute portions instead. |
| `disputeWindowBlocks` | L1 blocks | Window to open a sequencer-stake dispute. |
| `burnAddress` | address | Sink for the non-challenger slash remainder. |

## 5. KnomosisBridge — custody, fees, TVL, BOLD, AMM

`constructor(ConstructorArgs args)` — the economically-load-bearing fields:

| Field | Unit | IC / guard | Guidance |
|-------|------|-----------|----------|
| `tvlCap` | wei | §5 (exposure bound) | Global ceiling on bridged value.  Bounds total at-risk capital; start conservative on a young deployment and raise via migration as confidence grows. |
| `minFeeBps` / `maxFeeBps` | bps | §5 (user picks fee) | The band within which a depositor **chooses** the pool fee.  The deployer cannot extract via a high default (the *user* picks); a malicious user paying a high fee only gifts the sequencer.  **Constructor guards:** `minFeeBps ≤ maxFeeBps` and `maxFeeBps ≤ MAX_FEE_BPS_CAP (= 5000 bps = 50 %)`.  Size the band to the real L1-cost-recovery range. |
| `boldTvlCap` | wei | §5 (per-asset bound) | Per-BOLD TVL sub-cap.  **Guard:** `≤ tvlCap` (`BoldTvlCapExceedsGlobal`).  Bounds single-asset (BOLD) exposure; the circuit breaker + Liquity auto-trigger are the dynamic complements. |
| `ammSeedRatioBps` | bps | §5 | Fraction of each pool-fee deposit routed to AMM liquidity.  **Guard:** `≤ MAX_AMM_SEED_RATIO_BPS`.  `0` disables the AMM (pre-v1.3 behaviour). |
| `boldCircuitBreaker` | address | §5 | Emergency BOLD-pause role.  Cannot move funds / alter roots / change immutables.  Held by a `KnomosisRoleMultisig` (`KNOMOSIS_BOLD_BREAKER_SIGNERS` / `_THRESHOLD`, floor 2) that may call only `closeBoldCircuit` / `openBoldCircuit` (BF.3, audit-21 B.2). |
| `boldAdmin` | address | §5 | `setBoldTvlCap` role.  Held by its own `KnomosisRoleMultisig` (`KNOMOSIS_BOLD_ADMIN_SIGNERS` / `_THRESHOLD`) that may call only `setBoldTvlCap`; distinct from `boldCircuitBreaker`. |
| `ammDisasterRecovery` | address | §5 | The only caller of `emergencyDisableAmm()`.  **Guard:** required non-zero on a *functional* AMM (BOLD-enabled with `ammSeedRatioBps > 0`) — `AmmDisasterRecoveryRequired`; `!= address(this)`.  **Set this to the `KnomosisAmmDisasterRecoveryMultisig` (§6).** |

Wiring/identity fields (`knomosisVersionTag`, `deploymentId`, `attestor`,
`disputeVerifier`, `sequencerStake`, `migration`, `boldTokenAddress`,
`erc20ResourceIds`/`erc20TokenAddrs`, and the `disputeWindowBlocks` /
`maxRedemptionWindowBlocks` / `maxAttestationStaleBlocks` / `cooldownBlocks`
windows) are correctness/topology parameters — set them per the deployment
topology in `docs/testnet_readiness.md` §2, not by economic sizing.  The
`boldTokenAddress` is **chain-conditional** (a Genesis-Plan §13.6 amendment):
on **mainnet** (chainid 1) it must be `address(0)` (BOLD opt-out) or the
canonical `BOLD_TOKEN_ADDRESS` pin — the mainnet authenticity guard is
unconditional; on **any other chain** (a testnet such as Sepolia, or a local
devnet) it may be `address(0)` **or** an operator-supplied chain-native BOLD
token, authenticated by the retained code-presence + `symbol() == "BOLD"`
cross-check (there is no canonical mainnet BOLD to pin off-chain).  The
effective token is exposed by the bridge's `boldToken()` immutable and every
runtime BOLD path resolves through it; the Liquity auto-trigger stays off
off-mainnet (its TroveManager oracles are mainnet-only).  See
`docs/sepolia_deployment_runbook.md` §4.3 for the Sepolia BOLD workflow.

## 6. KnomosisAmmDisasterRecoveryMultisig — the AMM kill switch (§5)

`constructor(address bridge, address[] signers, uint256 threshold)`

| Parameter | IC / guard | Guidance |
|-----------|-----------|----------|
| `signers` (N) + `threshold` (M-of-N) | §5 | The `M`-of-`N` quorum that can fire `emergencyDisableAmm`.  **Constructor guard:** `threshold ≥ MIN_DISABLE_THRESHOLD (= 3)`; signers must be distinct, non-zero, and not the bridge/self.  Choose `N` and the signer set so that **collusion of `threshold` signers is costlier than the AMM reserve value** (a single — or `threshold − 1` — compromised key cannot trigger recovery).  A 7-day group-expiry bounds a stale-quorum attack. |

## 7. Off-Solidity parameters

One IC condition is governed outside the Solidity constructors:

- **Gas-pool drain + claim budget (IC-6)** — `maxDrainPerAction{Eth,Bold}`
  live in the `gasPoolActor` `LocalPolicy` (genesis manifest; GP.7.2/7.3),
  and each claim is charged `--action-cost` budget units
  (`docs/gas_pool_runbook.md` §8.1), which the sequencer buys for the pool.
  The budget is not a limit on the operator, so size the caps for the
  worst-case over-claim at the claim rate you would notice and stop; **enable the v2 receipt-verified path (GP.8.5)
  before the pool holds material value.**  v2 covers **both legs**: the ETH
  leg is wei-exact (oracle-free), and the BOLD leg converts the wei cost at
  an attested **ETH→BOLD rate oracle** (`l1EthBoldRateOracle`, GENESIS_PLAN
  §15E.7) — a *second* off-chain trust assumption that a BOLD-receipt-verified
  deployment must provision and cross-check (run ≥1 independent
  `receipt_verifier` observer); a stale/low rate only under-reimburses.

## 8. Operational (non-parameter) prerequisites

- **(IC-3) Watchtower liveness** — run ≥1 **independent**, funded
  watcher (plan unit DG.4b); alert when settlement falls behind
  ([`fault_proof_runbook.md`](fault_proof_runbook.md) §7).  No constructor
  value substitutes for this.
- **Key custody** — `gasPoolActor`, `sequencerActor`, the multisig signers,
  and the L1 submitter; see `docs/testnet_readiness.md` §3.5.
- **Trust-binding gates** — run `knomosis hash-check` + `knomosis
  verify-check` (and the `--check` artefact pins,
  `scripts/verify_{secp256k1,keccak}_link.sh`) in the deploy pipeline so a
  fallback hash/verifier can never reach production (security review F-1/F-2).

---

*This guide is the parameter-sizing complement to
`docs/economic_incentive_analysis.md`.  Run
`scripts/economic_simulation.py` to turn its IC conditions into concrete
floors for the values above; record the chosen values in the deployment
manifest before `make testnet-acceptance`.*
