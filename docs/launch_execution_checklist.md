<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Knomosis — Sepolia Launch Execution Checklist (value-bearing, BOLD + AMM)

**Status:** Operator-facing execution checklist for a value-bearing Sepolia
launch of the FULL suite (BOLD + functional AMM).  This is the
**execution-ordered index**: it sequences the steps and points at the
reference docs that own the detail — it deliberately does **not** duplicate
them.

- Deploy procedure (reference): `docs/sepolia_deployment_runbook.md`
- Parameter sizing: `docs/deployment_parameters.md` + `scripts/economic_simulation.py`
- Fill-in env template: `solidity/deploy.sepolia.env.example`
- One-command wrapper: `scripts/deploy_sepolia_launch.sh`
- Dispute and watching ops: `docs/fault_proof_runbook.md`
- Gas pool, budgets and posters' pay: `docs/gas_pool_runbook.md`
- Readiness gates: `docs/testnet_readiness.md` §3

> **The only manual inputs a launch requires** (everything else is
> automated by the wrapper):
> 1. **Fund the deployer EOA** with Sepolia ETH.
> 2. **Fill the env template** with your parameters and signer.
> 3. **Provide** `SEPOLIA_RPC_URL` + `ETHERSCAN_API_KEY`.

---

## 0. Pre-flight (before you touch the RPC)

- [ ] **PR merged.** The launch commit is on `main`; you are deploying a
      merged, reviewed tree (not a feature branch).
- [ ] **Toolchain present.** `foundry` (`forge`/`cast`), the Lean toolchain
      (`./scripts/setup.sh`), and the Rust workspace build
      (`cd runtime && cargo build --workspace`). See runbook §1.
- [ ] **Foundry broadcast preflight.** `forge --version` says 1.11.0, and
      `make deploy-local` succeeds against a local
      `anvil --hardfork amsterdam --gas-limit 60000000` (runbook §4.2).
- [ ] **Parameters sized.** Run `python3 scripts/economic_simulation.py`
      with YOUR claim bond and highest gas price; confirm its asserts
      pass with the values you will use. Record them. See
      `docs/deployment_parameters.md`.
- [ ] **Env filled.** `cp solidity/deploy.sepolia.env.example
      solidity/deploy.sepolia.env` and fill every `SET-THIS…` — including
      `KNOMOSIS_GENESIS_STATE_COMMIT` (what `knomosis genesis-root` prints with
      the host's genesis flags; required, no default) and
      `KNOMOSIS_POLICY_TABLE` (the `encoding` line of `knomosis
      policy-table` with the same flags; required). The filled copy is
      git-ignored — never commit it.
- [ ] **Keys custodied** (§4.3). No contract has a role to give: the deployer has no
      say after the deployment.
- [ ] **Deployer EOA funded** for ≈214M gas (runbook §1).
- [ ] **RPC + Etherscan** set (`SEPOLIA_RPC_URL`, `ETHERSCAN_API_KEY`).

## 1. Deploy (one command)

```bash
./scripts/deploy_sepolia_launch.sh solidity/deploy.sepolia.env
```

The wrapper runs, fail-fast, in order: env validation → **F-1/F-2
trust-binding gate** (a fallback crypto adaptor can never reach a
value-bearing deploy) → **dry-run on a fork** (catches config errors with no
gas) → **confirm** → **real broadcast + Etherscan verify** → prints the
addresses manifest. Add `--with-l2-stack` to bring up the L2 daemons against
the manifest in the same run, or `--dry-run` to stop before broadcasting.

- [ ] Dry-run passed (consistent deployment).
- [ ] Broadcast + Etherscan source-verification succeeded.
- [ ] If it stopped part of the way: `--resume`, never a new run (runbook §4.2).
- [ ] Manifest written to `solidity/deployments/sepolia.json`.

## 2. Post-deploy verification

- [ ] **Manifest sanity.** Every contract address is present and non-zero.
      See runbook §5.
- [ ] **On-chain wiring.** `bridge.boldToken()` is the token you gave, and
      `bridge.inbox()` the inbox of the manifest.
- [ ] **Runtime crypto grade.** The binary you will run reports production
      crypto: `knomosis hash-check` **and** `knomosis verify-check` both exit
      0 (F-1/F-2 on the *deployed* binary, not just the build gate).
- [ ] **Sources verified on Etherscan** for every deployed contract.

## 3. L2 stack + gateway

- [ ] **L2 daemons up** against the manifest:
      `MANIFEST=solidity/deployments/sepolia.json ./scripts/knomosis_l2_sepolia_stack.sh`
      (or the wrapper's `--with-l2-stack`). See runbook §6.
- [ ] **The beacon node keeps every blob** (runbook §6.1).
- [ ] **systemd runs the stack**, and `ALERT_CMD` reaches a person: stop one
      daemon by hand and see that the message comes (runbook §6.2).
- [ ] **A second machine** runs a watcher and the archive (runbook §6.3).
- [ ] **Gateway healthy.** `/healthz` 200; `/readyz` reports the indexer +
      upstreams ready; `/v1/info` shows the expected admission stage and
      wire versions. Auth is fail-closed (token file present,
      not world-readable). See runbook §7.
- [ ] **Public TLS** terminates at the gateway (or a co-located edge) — the
      per-request read deadline now bounds the TLS handshake/record I/O
      (slow-loris hardened); set `--sse-*` tunables per your load.

## 4. Ongoing operations (the launch is not "done" at broadcast)

### 4.1 Watchtower liveness (IC-3 — load-bearing, no constructor substitutes)
- [ ] **A node with a seat runs** from the deployment on and has drawn for
      the next period (`drawOf`), or no turn of the first periods has a holder. See `docs/fault_proof_runbook.md` §3.
- [ ] **≥ 1 independent, funded watcher** that replays the L2 and compares
      every claimed root (`knomosis-l1 --watch`, `docs/fault_proof_runbook.md`
      §6).
- [ ] Run a **second, independently-operated** watcher before the bridge
      holds material value (do not co-locate them).

### 4.2 Monitoring + alerting
- [ ] **`knomosis-l1 --check` runs every five minutes**, as the stack script does
      by itself, and a failure reaches a person (`docs/operations_runbook.md` §1
      and §2).  Something outside the
      machine notices when it stops.
- [ ] **Liquity V2 (mainnet):** alert on `BoldCircuitClosed`, which ends
      deposits of BOLD for good. See `docs/gas_pool_runbook.md` §1.
- [ ] **Gateway:** `/readyz`, request-error rate, SSE stream count vs
      `--sse-max-streams`.

### 4.3 Key custody + rotation
- [ ] The keys of seats, watchers and buyers and the gateway's tokens are kept,
      copied and replaced as `docs/operations_runbook.md` §3 says.

### 4.4 Incident response
- [ ] **A false claim:** refute it (`docs/fault_proof_runbook.md` §6). It is
      the one thing that can be stopped: nobody can pause a contract.
- [ ] **Liquity V2 shuts a branch down (mainnet):** anybody calls
      `closeBoldCircuitIfAnyLiquityBranchShutdown()`; withdrawals go on.
- [ ] **Teardown / redeploy** procedure: runbook §10.

## 5. Sign-off

- [ ] All of §0–§3 checked; §4.1 watchtower confirmed live; §4.2 alerts wired.
- [ ] The chosen parameter values are recorded (manifest + ops store) and
      match what `scripts/economic_simulation.py` asserts.
- [ ] `docs/testnet_readiness.md` §3 gates reconciled.

*This checklist sequences the launch; the reference docs above own the
detail. When a step here disagrees with a reference doc, the reference doc
wins — open an issue so this index is corrected.*
