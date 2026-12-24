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
> **All parameters below are immutable after construction**, and nobody can
> change one: another value takes another deployment.  Size them once,
> correctly.

---

## 1. How to size: the calibration harness

Do **not** invent numbers.  `scripts/economic_simulation.py` turns the
incentive conditions into numbers:

```bash
python3 scripts/economic_simulation.py        # prints the tables and asserts IC-6, IC-7
```

It models the claims about state roots, and prints what
false claims cost an attacker and a watcher at a range of gas prices.  Set the bond
and the highest base fee you allow for in its constants, and confirm that the
checks still pass before fixing the numbers below.

---

## 2. KnomosisClaimChain — the bond of a claimant (IC-7)

`constructor(IKnomosisInbox inbox, IKnomosisRefuter refuter, uint256 bondAmount,
bytes32 genesisRoot)`

| Parameter | Unit | Guidance |
|-----------|------|----------|
| `bondAmount` | wei | Locked once by whoever claims state roots, and burned whole when one of its roots is shown to be false.  At least the most gas a transaction may use (2^24) at the highest gas price you allow for, so that a watcher's refund is whole: 17 ETH covers 1,013 gwei. |
| `genesisRoot` | bytes32 | The state root before the first action.  `knomosis genesis-root` prints it under the host's genesis flags.  It is 0 without any.  **Guard:** its last byte must be 0, 1 or 2, as every state root's is. |

Every length, of turns, periods, the seven days of a claim and the rest, is a
constant of the contracts (`ClaimClock.sol`) and not a parameter.

## 3. KnomosisAdmission — the policy the refuter applies

`constructor(bytes32 policyTableHash, bytes32 deploymentId)`

Both must be the L2's own: the hash of the table that `knomosis policy-table`
prints, and the bridge's `deploymentId`.  `DeploySepolia.s.sol` computes the
first from the table and reads the second off the bridge.

`KnomosisSequencerBond` has none: its bond of 4 ETH, the draws and the delays
are constants.

## 4. KnomosisBridge — custody, fees, TVL, BOLD, AMM

`constructor(ConstructorArgs args)` — the economically-load-bearing fields:

| Field | Unit | IC / guard | Guidance |
|-------|------|-----------|----------|
| `tvlCap` | wei | §5 (exposure bound) | Global ceiling on bridged value.  Bounds total at-risk capital; start conservative on a young deployment. |
| `minFeeBps` / `maxFeeBps` | bps | §5 (user picks fee) | The band within which a depositor **chooses** the pool fee.  The deployer cannot extract via a high default (the *user* picks); a malicious user paying a high fee only gifts the sequencer.  **Constructor guards:** `minFeeBps ≤ maxFeeBps` and `maxFeeBps ≤ MAX_FEE_BPS_CAP (= 5000 bps = 50 %)`.  Size the band to the real L1-cost-recovery range. |
| `boldTvlCap` | wei | §5 (per-asset bound) | Per-BOLD TVL sub-cap.  **Guard:** `≤ tvlCap` (`BoldTvlCapExceedsGlobal`).  Bounds what a loss of BOLD's value can take.  Deposits of BOLD also end for good once Liquity V2 has shut a branch down, which anybody may show. |
| `ammSeedRatioBps` | bps | §5 | Fraction of each pool-fee deposit routed to AMM liquidity.  **Guard:** `≤ MAX_AMM_SEED_RATIO_BPS`.  `0` disables the AMM (pre-v1.3 behaviour). |

The others (`knomosisVersionTag`, `inbox`, `boldTokenAddress`,
`erc20ResourceIds`/`erc20TokenAddrs`) say what the bridge is wired to and
are not sized.  The
`boldTokenAddress` is **chain-conditional** (a Genesis-Plan §13.6 amendment):
on **mainnet** (chainid 1) it must be `address(0)` (BOLD opt-out) or the
canonical `BOLD_TOKEN_ADDRESS` pin — the mainnet authenticity guard is
unconditional; on **any other chain** (a testnet such as Sepolia, or a local
devnet) it may be `address(0)` **or** an operator-supplied chain-native BOLD
token, authenticated by the retained code-presence + `symbol() == "BOLD"`
cross-check (there is no canonical mainnet BOLD to pin off-chain).  The
effective token is exposed by the bridge's `boldToken()` immutable and every
runtime BOLD path resolves through it.  On mainnet the three TroveManagers
of Liquity V2 must have code; elsewhere there are none, and only the cap
holds.  See
`docs/sepolia_deployment_runbook.md` §4.3 for the Sepolia BOLD workflow.

## 5. Off-Solidity parameters

None.  The price of a slot and what a poster earns follow L1's fees by rule
(IC-6; `docs/economic_incentive_analysis.md` §4).

## 6. Operational (non-parameter) prerequisites

- **(IC-3) Watchtower liveness** — run ≥1 **independent**, funded
  watcher; alert when settlement falls behind
  ([`fault_proof_runbook.md`](fault_proof_runbook.md) §6 and §7).  No constructor
  value substitutes for this.
- **Key custody** — the keys of sequencers' seats; see `docs/testnet_readiness.md` §3.5.
- **Trust-binding gates** — run `knomosis hash-check` + `knomosis
  verify-check` (and the `--check` artefact pins,
  `scripts/verify_{secp256k1,keccak}_link.sh`) in the deploy pipeline so a
  fallback hash/verifier can never reach production (security review F-1/F-2).

---

*This guide is the parameter-sizing complement to
`docs/economic_incentive_analysis.md`.  Run
`scripts/economic_simulation.py` to turn its IC conditions into concrete
floors for the values above.*
