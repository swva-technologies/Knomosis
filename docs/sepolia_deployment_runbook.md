<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Knomosis — Sepolia Deployment + Licio Gateway Integration Runbook

**Status:** operator runbook for a **shadow / test** deployment of the full
Knomosis stack to the **Ethereum Sepolia testnet** (L1 chain id `11155111`), so
the [Licio](https://github.com/hatter6822/Licio) client (a React 19 PWA + Hono
BFF) can implement full integration testing against the Knomosis **gateway**.

This runbook is a sibling of `docs/fault_proof_runbook.md`,
`docs/gas_pool_runbook.md`, and `docs/gateway_runbook.md`.  It owns the
end-to-end operator procedure; the design lives in
`docs/GENESIS_PLAN.md`, parameter sizing in `docs/deployment_parameters.md`,
the go/no-go gate in `docs/testnet_readiness.md`, and the gateway API in
`docs/api/gateway.openapi.yaml`.  `docs/DEVELOPMENT.md` §11 is the short
overview that points here.

> **Launch kit (the fast path).**  For a value-bearing BOLD+AMM launch the
> only manual inputs are: fund the deployer EOA, fill
> `solidity/deploy.sepolia.env.example` with your parameters and signer, and provide `SEPOLIA_RPC_URL` + `ETHERSCAN_API_KEY`.  Then
> `./scripts/deploy_sepolia_launch.sh` runs the whole flow (F-1/F-2 gate →
> dry-run → confirm → broadcast + verify → manifest → optional L2 stack).
> The execution-ordered checklist — including the post-deploy verification,
> monitoring/alerting, key-custody/rotation, and watchtower ops — is
> `docs/launch_execution_checklist.md`.  The sections below remain the
> reference detail the kit automates.

---

## 0. Topology — what talks to what

```
      L1 (Ethereum Sepolia)                    L2 (Knomosis)                 Client
 ┌──────────────────────────────┐      ┌────────────────────────────┐   ┌──────────┐
 │ KnomosisBridge (custody)      │◄─────┤ knomosis-host (sequencer)  │   │  Licio   │
 │ KnomosisClaimChain + Refuter  │      │   admit → append event log │   │  Hono    │
 │ KnomosisInbox + SequencerBond │◄────►│ knomosis-l1                │   │  BFF     │
 │ KnomosisAdmission + StepVM    │      │ knomosis-indexer (SQLite)  │   │ (:3001)  │
 │ BlobActionSource              │      │   what is final            │   └────┬─────┘
 │                               │      │ knomosis-gateway (HTTP+SSE)│◄───────┘ bearer
 └──────────────────────────────┘      └────────────────────────────┘   server-to-server
                                                                        ┌──────────┐
                                                                        │  Licio   │
                                                                        │  PWA     │
                                                                        │ (:5173)  │
                                                                         └──────────┘
                                                                         (via BFF)
```

**Licio is not a blockchain client.** Its integration surface is the
**gateway** HTTP/JSON + SSE API. The gateway is fronted by the L2 daemon
stack, which is anchored to the Sepolia L1 contracts. So "deploy + test on
Sepolia" = (1) deploy the L1 contracts + emit a manifest, (2) run the L2
stack against that manifest, (3) expose the gateway to Licio's BFF.

---

## 1. Prerequisites

| Need | How |
|------|-----|
| Toolchains | `./scripts/setup.sh --build` (Lean + Foundry 1.11.0 + solc 0.8.36); `cd runtime && cargo build --release` (the Rust daemons) |
| A funded **Sepolia deployer EOA** | Nine contracts, ≈214M gas under Sepolia's rules since the Glamsterdam fork, where a byte of code costs 1,530 gas; 5 test-ETH cover that at 20 gwei. Get test-ETH from a Sepolia faucet. |
| A **Sepolia RPC endpoint** | Alchemy / Infura / a public endpoint → `SEPOLIA_RPC_URL` |
| An **Etherscan API key** (Sepolia) | For `--verify` source-verification → `ETHERSCAN_API_KEY` (one Etherscan v2 key verifies on every chain) |
| An **L1 node of your own** | `knomosis-l1` reads the inbox through it over plain HTTP, and the ledger believes it → `L1_RPC_URL` (§6).  Its beacon part serves the blobs of posted turns, which are checked → `L1_BEACON_URL`.  It has to keep **every** blob, which a beacon node does only when told (§6) |
| A **sequencer's key** with ≥ 4.1 test-ETH | It buys the seat (a bond of 4 ETH) and pays for posting → `SEQUENCER_KEY_FILE` (§6) |
| A **claimant's key** with the claim bond and 1 test-ETH | It claims the state roots, and nothing settles without one → `WATCHER_KEY_FILE` (§6).  The bond is 17 ETH by default; where that much test-ETH is hard to get, set `KNOMOSIS_CLAIM_BOND` lower before you deploy (§4.4), which makes a false claim cheaper |

Never put a funded private key in a committed file or in shell history for a
value-bearing deployment.  `make deploy-sepolia` therefore prefers a Foundry
**keystore account** (`KNOMOSIS_DEPLOYER_ACCOUNT`, imported once via
`cast wallet import <name> --interactive`) so the key is never passed on the
command line (`ps`/`/proc`-visible).  A raw `PRIVATE_KEY` env var is a fallback
for a shadow/no-value testnet only (the target warns and forwards it to
`--private-key`, which is `ps`-visible for the broadcast).

---

## 2. Pre-deploy trust-binding gates (F-1 / F-2 — REQUIRED)

The kernel ships fail-closed fallbacks for its two off-chain trust
assumptions (the hash function and the signature verifier). Run these in the
deploy pipeline so a fallback can **never** reach a value-bearing deployment
(security review F-1/F-2; `docs/testnet_readiness.md` §3.2):

```bash
.lake/build/bin/knomosis hash-check      # exit 1 on the FNV-1a-64 fallback
.lake/build/bin/knomosis verify-check    # exit 1 on the Lean-opaque verifier fallback
./scripts/verify_secp256k1_link.sh --check   # SHA-256 pin of the secp256k1 cdylib
./scripts/verify_keccak_link.sh      --check   # SHA-256 pin of the keccak cdylib
./scripts/verify_release_crypto.sh             # BOTH adaptors linked in one binary
```

A green run of all five is the go signal for a value-bearing deployment. For
a pure shadow/no-value testnet they are advisory but recommended.

---

## 3. Sizing the parameters (do not guess)

Every fund-holding constructor value is **deployment-immutable**. Size them
with the calibration harness before the broadcast:

```bash
python3 scripts/economic_simulation.py       # IC-6, IC-7
```

Then set the environment for the deploy per `docs/deployment_parameters.md`
(claim bond, deposit limits, fee band).
The deploy script's env vars are enumerated in §4.4.  All but the genesis
root and the policy table have a testnet-sane default; a real deployment
should set the sized economics explicitly.

---

## 4. Deploy the L1 contracts (`make deploy-sepolia`)

`solidity/script/DeploySepolia.s.sol` deploys **every contract**, each in a
transaction of its own.  Contracts that name each other are given addresses
computed from the deployer's nonce, and the script checks them once they are
there.  It writes the manifest to `solidity/deployments/sepolia.json`.  Forge
runs all of it before it sends the first transaction, so a value that a
constructor refuses costs nothing.

The step verifier and its laws are compiled alone first (`make step-verifier`),
in a foundry profile of its own, `deploy`: solc can make other bytes of a
contract when it compiles other files along with it.  The script stops before
the first transaction if they are not the bytes that `verification/` proves.

### 4.1 Dry-run first (in-memory, no broadcast)

```bash
cd solidity
make deploy-sepolia-dryrun          # simulates the full deploy, writes the manifest
```

### 4.2 The real Sepolia broadcast + source-verification

```bash
cd solidity
export SEPOLIA_RPC_URL=https://sepolia.infura.io/v3/<KEY>
export ETHERSCAN_API_KEY=<KEY>
export KNOMOSIS_DEPLOYER_ACCOUNT=my-sepolia-deployer  # forge keystore (recommended; key off argv)
# export PRIVATE_KEY=0x<funded-key>                   # raw-key fallback (ps-visible; shadow testnet only)
export KNOMOSIS_GENESIS_STATE_COMMIT=0x...  # REQUIRED, no default (the script
                                      # hard-reverts without it): what `knomosis
                                      # genesis-root` prints (release binary, the
                                      # host's genesis flags).
export KNOMOSIS_POLICY_TABLE=0x...    # REQUIRED: the L2 authority policy,
                                      # the `encoding` line of `knomosis
                                      # policy-table` (release binary, the
                                      # host's genesis flags); the manifest
                                      # records it and its hash, and the L2
                                      # stack refuses a host whose table differs
make deploy-sepolia                   # broadcasts + verifies on Etherscan
```

> **Foundry version.** Use the pinned one, 1.11.0, which `./scripts/setup.sh`
> installs.  Releases before it do not know Sepolia's gas prices, and a
> deployment with them runs out of gas.  Try it first against a local node
> with the same rules: `anvil --hardfork amsterdam --gas-limit 60000000`, then
> `make deploy-local`.

**When it stops part of the way,** say because the RPC failed, do not start it
again: a new run deploys everything anew at other addresses.  Go on with the
transactions that are left, from the same directory and with the same settings:

```bash
FOUNDRY_PROFILE=deploy forge script script/DeploySepolia.s.sol --rpc-url sepolia --broadcast --verify \
  --slow --gas-estimate-multiplier 110 --account "$KNOMOSIS_DEPLOYER_ACCOUNT" --resume
```

### 4.3 BOLD + AMM on Sepolia (optional)

BOLD is **chain-conditional** (Genesis-Plan §13.6 amendment; see
`docs/deployment_parameters.md` §4): on **mainnet** the bridge requires the
canonical `BOLD_TOKEN_ADDRESS` pin; on **Sepolia** (or any non-mainnet chain)
it accepts an **operator-supplied** BOLD token that has code and whose
`symbol()` is `"BOLD"`. To take BOLD, deploy the test token of this
repository, whose deployer gets all there is and hands it out, and set:

```bash
(cd solidity && forge create script/TestBold.sol:TestBold --rpc-url "$SEPOLIA_RPC_URL" \
  --account "$KNOMOSIS_DEPLOYER_ACCOUNT" --broadcast)
export KNOMOSIS_BOLD_TOKEN=0x...            # what it printed after "Deployed to:"
export KNOMOSIS_AMM_SEED_RATIO_BPS=1000     # >0 makes the AMM functional (10%)
make deploy-sepolia
```

When `KNOMOSIS_BOLD_TOKEN` is unset the deployment is **ETH-only** — a
fully valid first-testnet shape. To rehearse the full BOLD + AMM deploy path with no
real BOLD token, use `make deploy-local` (a live anvil node) or
`make devnet` (which starts and stops one), which stands up a
`TestBold` and deploys everything against it.

### 4.4 Full env-var reference

| Variable | Default | Meaning |
|----------|---------|---------|
| `KNOMOSIS_VERSION_TAG` | `keccak256("knomosis-sepolia-v1")` | deployment-namespacing tag |
| `KNOMOSIS_ETH_LIMIT` / `_ETH_LIMIT_PER_BLOCK` | 100 ETH / start ÷ 72,000 | how much ETH the bridge may hold (`docs/deployment_parameters.md` §4) |
| `KNOMOSIS_MIN_FEE_BPS` / `_MAX_FEE_BPS` | 0 / 5000 | the fees a depositor may choose |
| `KNOMOSIS_BOLD_TOKEN` | 0 | BOLD leg (0 ⇒ ETH-only) |
| `KNOMOSIS_BOLD_LIMIT` / `_BOLD_LIMIT_PER_BLOCK` | 250,000 BOLD / start ÷ 72,000 | how much BOLD it may hold |
| `KNOMOSIS_AMM_SEED_RATIO_BPS` | 0 | the part of each fee that goes to the L2 swap pool, at most 8000 |
| `KNOMOSIS_CLAIM_BOND` | 17e | wei a claimant of state roots locks, burned whole when one of its roots is false |
| `KNOMOSIS_GENESIS_STATE_COMMIT` | **required** | the state root before the first action, the root before period 0 on the claim chain: `knomosis genesis-root` under the host's genesis flags prints it.  It is 0 for a ledger that starts empty, with no `--genesis-key`.  The script refuses what cannot be a state root |
| `KNOMOSIS_POLICY_TABLE` | **required** | the L2 authority policy as its canonical `PolicyTable` encoding (PT.2): `knomosis policy-table` under the host's genesis flags prints it; the script decodes it (refusing a non-canonical table) and writes `policyTable` and `policyTableHash` to the manifest, which `knomosis_l2_sepolia_stack.sh` checks before starting the host |
| `KNOMOSIS_MANIFEST_OUT` | `deployments/<network>.json` | manifest output path |
| `KNOMOSIS_DEPLOYER_ACCOUNT` | unset | forge keystore account name for the broadcast signer (read by `solidity/Makefile`; preferred over a raw `PRIVATE_KEY` — §4.2) |

---

## 5. The deployment manifest

`make deploy-sepolia` writes `solidity/deployments/sepolia.json` — the single
source of truth the L2 daemons, the gateway, and the Licio client read (it
closes the `docs/testnet_readiness.md` §3 "no addresses manifest" gap; nothing
in the repo consumed contract addresses from a file before):

```json
{
  "network": "sepolia",
  "chainId": 11155111,
  "deploymentId": "0x…",
  "knomosisVersionTag": "0x…",
  "deployedAtBlock": 1234567,
  "boldToken": "0x…",
  "policyTable": "0x…",
  "policyTableHash": "0x…",
  "contracts": {
    "KnomosisBridge": "0x…",
    "KnomosisStepLaws": "0x…",
    "KnomosisStepVMRoot": "0x…",
    "KnomosisAdmission": "0x…",
    "BlobActionSource": "0x…",
    "KnomosisInbox": "0x…",
    "KnomosisSequencerBond": "0x…",
    "KnomosisRefuter": "0x…",
    "KnomosisClaimChain": "0x…"
  }
}
```

The `chainId` field is the **L1** settlement chain (Sepolia 11155111 /
mainnet 1).

Consumers: the stack script reads `.contracts.KnomosisInbox` for
`knomosis-l1`; every deploymentId-scoped daemon reads `.deploymentId`. Commit the manifest (or
publish it to your ops store) so the whole team wires to the same addresses.

---

## 6. Bring up the L2 stack

`scripts/knomosis_l2_sepolia_stack.sh` reads the manifest and launches the L2
daemons in dependency order. Build the daemons first:

```bash
./scripts/verify_release_crypto.sh         # leaves runtime/target/knomosis-production
cd runtime && cargo build --release && cd ..
```

Then start the stack (host → l1 → watcher → indexer → gateway) with
an L1 node, `http://host[:port][/path]` for each of its two parts:

```bash
L1_RPC_URL=http://localhost:8545 \
L1_BEACON_URL=http://localhost:5052 \
MANIFEST=solidity/deployments/sepolia.json \
  ./scripts/knomosis_l2_sepolia_stack.sh
```

It prints the gateway URL + the path to a `chmod 600` bearer-token file (the
raw token is **not** echoed to stdout — read it with `cat "$TOKEN_FILE"`) and
holds the stack up until Ctrl-C.

**The ledger follows L1.**  `knomosis-l1` tells the ledger what the inbox
holds for each turn: queued actions and deposits.  The ledger runs those
first and takes signed actions behind them, so while `knomosis-l1` or its
node is down for more than a minute, the host answers `Busy`.  In a turn that
your seat does not hold, the host sends users' actions to the holder's node,
and answers `Busy` if there is none.  A user
appears on L2 through L1 alone: a deposit gives an address an account and a
budget, and a queued `replaceKey` sets its key.

**What was posted.**  `knomosis-l1` reads every posted turn back from the
beacon node, and the ledger corrects its log to it.  So a node without a seat
follows the ledger from L1 alone.

**The archive.**  A beacon node drops a blob after about 18 days, and whoever
starts a node later needs it from somebody who kept it.  The stack keeps every
blob it reads in `BLOBS_DIR`, some 120 MB a day if every turn is full, and never
deletes one.  With `BLOBS_ADDR=0.0.0.0:7657` it gives them to others, who add
the address to theirs:

```bash
L1_BEACON_URL="http://localhost:5052 http://archive.example:7657"
```

Nobody has to trust an archive, since every blob is held to the hash that L1
has.  But one has to exist: **run at least two, by different operators and on
different machines.**  A period whose blobs nobody kept can be claimed by nobody
who starts anew.

**The seat.**  Whoever holds a turn takes its signed actions and posts them
to L1.  Buy a seat with the key in `SEQUENCER_KEY_FILE`, a file with the key
in hex that only you can read:

```bash
BOND=$(jq -r .contracts.KnomosisSequencerBond solidity/deployments/sepolia.json)
cast send "$BOND" 'enter(uint256)' 0 --value 4ether \
  --private-key "$(cat "$SEQUENCER_KEY_FILE")" --rpc-url "$SEPOLIA_RPC_URL"
```

It has turns from the second period after that, 6 to 12 hours later.
`knomosis-l1` posts every turn that took an action, in the 5 minutes after
the turn, and pays twice as much every 3 blocks until the transaction lands.
Keep test-ETH on the address, and do not send other transactions from it.
`cast send "$BOND" 'giveUp(uint256)' 0` ends the seat.

**Relaying.**  With `RELAY=1` your node also brings actions to L1 that no
sequencer has run within a turn, those of other people's silent turns
included.  The key pays for the transaction and for the batch's place, 2,000
gas a slot, and the actions that run pay it back.  An action that its signer
has spent meanwhile pays nothing.  It needs no seat, but an account.

**Watching.**  The stack also compares every claim about the ledger's roots
with what your node has.  With `WATCHER_KEY_FILE`, another key like the
sequencer's that no other program uses, it has L1 delete the false ones; with
`CLAIM=1` it claims every period too, under a bond that you lock by hand
(`docs/fault_proof_runbook.md` §5 and §6).  The ledger needs at least one
watcher that is not a sequencer's own.

**Your node's address.**  The other nodes ask yours what it has run, and send
it their users' actions in your turns.  Set `PEER_ADDR` to the address the host
listens on for that, and announce how others reach it, as an IP address and a
port:

```bash
cast send "$BOND" 'announce(string)' "192.0.2.1:7656" \
  --private-key "$(cat "$SEQUENCER_KEY_FILE")" --rpc-url "$SEPOLIA_RPC_URL"
```

That port is for strangers: it takes at most 256 connections, and each request
is an action or a question about promises.  Limit the connections of one
address in your firewall.  Without an announced address the seat still works,
but only your own users' actions get into its turns, and other nodes show them
minutes later.

**Your promises.**  Each action that the ledger takes in your turn is promised
to it, signed, and kept in `$RUNDIR/promises` until L1 has it.  If your node
loses that directory within a turn, it can post something else than it
promised, and the bond is lost.  So keep it on a disk that survives a restart,
and never run two nodes with one key.

**Genesis keys.**  `GENESIS_KEYS="ACTOR:PUBKEYHEX ..."` registers keys from
the start (33-byte SEC1-compressed secp256k1 keys), such as the sequencer's.
The bridge has none.  The registry is part of genesis: the `knomosis` binary
records it in `<log>.genesiskeys` and refuses to continue a log under a
different one, and `knomosis-replay` rebuilds it from that file.

Daemon roles + the exact per-daemon flags are in
`docs/dev_history/rust_host_runtime_plan.md` and each crate's `--help`.

**Action budgets.**  A signed action pays for its slots from its signer's
prepaid budget, which starts at zero: one unit is 1 gwei of ETH, and L1's
fees fix the price of a slot (`docs/abi.md` §10.2.3).  A user gets units from
the fee of an ETH deposit, from ETH sent along with a token deposit, or by
signing `topUpActionBudget` with L2 ETH.

**The key that posts.**  The address of `SEQUENCER_KEY_FILE` is paid into its
account on the ledger, so it needs one before the stack starts: make a deposit
from it, or queue an action in `KnomosisInbox`.  `knomosis-l1` refuses to
start otherwise.

---

### 6.1 What the L1 node has to serve

`knomosis-l1` asks for the newest block every second, and reads the state and
the logs of the turns that are not settled at each new one, some 20 calls.  The
watcher does the same.  A free plan of a provider is likely too small for that
(an estimate: count your own calls for an hour), so run a node of your own.  A
provider that allows only short ranges of blocks for logs is fine: the programs
ask for half as much when it refuses.

The beacon node has to serve all the blobs of a block.  By default one keeps
only a few columns of each and answers without the rest.  Start it with:

| Client | Option |
|---|---|
| Lighthouse, Lodestar | `--supernode` |
| Prysm | `--semi-supernode` |
| Teku | `--p2p-subscribe-all-custody-subnets-enabled` |

### 6.2 Keeping it up

The script starts a part that stops again, and every five minutes asks
`knomosis-l1 --check` what needs a person
(`docs/operations_runbook.md` §1).  It writes both to its output, and gives
each line to the command in `ALERT_CMD` as its argument, the same one at most
once an hour.  `PURSES` names the addresses that pay, and the least wei each
should have.  A command for a chat's webhook:

```bash
#!/bin/sh
# /usr/local/bin/tell-the-operator
exec curl -fsS -m 20 --json "$(jq -n --arg text "$1" '{text: $text}')" "https://…"
```

For the machine's own restarts, have systemd run the script, as a user of its
own.  `/etc/knomosis.env` holds the settings, a `NAME=value` a line:

```ini
# /etc/systemd/system/knomosis.service
[Unit]
Description=Knomosis node
After=network-online.target
Wants=network-online.target

[Service]
User=knomosis
WorkingDirectory=/home/knomosis/Knomosis
EnvironmentFile=/etc/knomosis.env
ExecStart=/home/knomosis/Knomosis/scripts/knomosis_l2_sepolia_stack.sh
Restart=always
RestartSec=10

[Install]
WantedBy=multi-user.target
```

`systemctl enable --now knomosis` starts it, and `journalctl -u knomosis -f`
shows its output.  The gateway's token stays the same from one start to the
next, in `$RUNDIR/gateway-token`.  To change it, write another there and
restart.

### 6.3 A second machine

One machine that is down for a month ends the ledger: 31 days after a period
that did not settle, anybody can close it.  And what one disk loses, such as
the blobs that L1 no longer has, is gone.  So run the script on a second
machine too, without the sequencer's key, as a watcher with a key and a bond
of its own (`WATCHER_KEY_FILE`, `CLAIM=1`) and as an archive
(`BLOBS_ADDR=0.0.0.0:7657`).

---

## 7. The gateway for the Licio client

The **gateway** (`runtime/knomosis-gateway/`, contract
`docs/api/gateway.openapi.yaml`) is Licio's whole integration surface. It owns
its own HTTP/1.1 + native-TLS stack (no `tiny_http`) and is **fail-closed**:
no token file ⇒ every non-exempt request is denied.

### 7.1 Recommended topology: server-to-server via the Licio Hono BFF

The Licio **Hono BFF** (Node, `:3001`) holds the bearer token and calls the
gateway; the browser never talks to the gateway directly, so **no browser
CORS** is needed and the token stays server-side. Read the token from the
launcher's printed token file (`cat "$TOKEN_FILE"`) and wire it into the BFF:

```ts
// Licio Hono BFF → Knomosis gateway
const KNOMOSIS_GATEWAY = process.env.KNOMOSIS_GATEWAY_URL;   // http://127.0.0.1:8080
const KNOMOSIS_TOKEN   = process.env.KNOMOSIS_GATEWAY_TOKEN; // the printed bearer token
const h = { Authorization: `Bearer ${KNOMOSIS_TOKEN}` };

await fetch(`${KNOMOSIS_GATEWAY}/v1/info`, { headers: h });
await fetch(`${KNOMOSIS_GATEWAY}/v1/actors/${actorId}/balances`, { headers: h });
```

### 7.2 Alternative: browser-direct (CORS + TLS)

To let the Licio PWA (`http://localhost:5173`) call the gateway directly, set
`GW_CORS_ORIGIN=http://localhost:5173` for the launcher (adds the OPTIONS
preflight + `Access-Control-*` headers) and terminate TLS — either in-process
(`--tls-listen`/`--tls-cert`/`--tls-key`, see `docs/gateway_runbook.md`) or at
a co-located edge. Note this exposes the bearer token to the browser; the
server-to-server topology (§7.1) is preferred.

### 7.3 The endpoints Licio exercises (reads + submit + SSE)

| Method + path | Purpose |
|---------------|---------|
| `GET /readyz` | readiness (auth-exempt) — 200 once host+subscribe+indexer are reachable |
| `GET /v1/info` | deploymentId, admission stage, wire-protocol versions, indexer cursor |
| `GET /v1/addresses/{address}`, `GET /v1/actors/{id}` | an account: signer address and next nonce |
| `GET /v1/rooms/{room}` · `…/proposals/{proposal}` | a governed room; a proposal and its tally |
| `GET /v1/withdrawals/{withdrawal}` | the L1 call that pays a withdrawal, about a week after it was made |
| `GET /v1/actors/{id}/balances` · `…/balances/{resource}` | per-actor balances (ETag/304 revalidation) |
| `GET /v1/actors/{id}/budget` | the actor's prepaid action budget |
| `GET /v1/pools/{pool}?resource={0\|1}` | gas-pool ledger (0=ETH, 1=BOLD) |
| `POST /v1/actions` | submit a client-signed `SignedAction` (octet-stream or json+base64) → §5 verdict; `Idempotency-Key` dedups |
| `POST /v1/actions/check` | whether an action would run now: each condition of the ledger in English, before anybody signs |
| `GET /v1/events?since&limit&type` | the final events, page by page |
| `GET /v1/events/stream?since&type` | every event at once as Server-Sent Events, with `final` and `back` marks (`Last-Event-ID` resumes) |

**Submit path (no key custody):** the client signs a `SignedAction` and Licio
forwards the **opaque bytes** to `POST /v1/actions`; the gateway never holds a
signing key. See `docs/abi.md` §5 for the action set and §10 for the host wire
protocol; verdict → HTTP mapping is in the OpenAPI (`Ok`/`NotAdmissible` → 200,
`ParseError` → 400, `Busy` → 503+`Retry-After`, deadline → 504, oversize →
413).

### 7.4 How a wallet signs

There is no network to add: Knomosis is not an EVM chain, and a wallet
stays on whatever network it is on.  The client asks it to sign the
action as **EIP-712 typed data** (`eth_signTypedData_v4`, one type per
action kind, `docs/abi.md` §7), so the wallet shows the action's own
fields, and submits the signed `SignedAction` to `POST /v1/actions`.

### 7.5 Smoke test

```bash
GW=http://127.0.0.1:8080 ; TOK=<printed-token>
curl -s $GW/readyz                                             # {"ready":true,...}
curl -s -H "Authorization: Bearer $TOK" $GW/v1/info | jq .     # deployment metadata
curl -s -H "Authorization: Bearer $TOK" "$GW/v1/events?since=0&limit=10" | jq .
curl -sN -H "Authorization: Bearer $TOK" $GW/v1/events/stream   # live SSE (Ctrl-C)
```

---

## 8. Licio integration checklist

- [ ] `make deploy-sepolia` succeeded; contracts **source-verified** on
      Sepolia Etherscan; `deployments/sepolia.json` committed/published.
- [ ] L2 core stack up; `GET /readyz` returns `{"ready":true}`.
- [ ] Licio BFF has `KNOMOSIS_GATEWAY_URL` + `KNOMOSIS_GATEWAY_TOKEN`
      (server-side only); the token file is **not** world-readable.
- [ ] BFF proxies reads (`/v1/actors/*`, `/v1/pools/*`, `/v1/info`), submit
      (`POST /v1/actions`), and the SSE stream (`/v1/events/stream`).
- [ ] Licio generates its actor `SignedAction`s client-side and forwards the
      opaque bytes (no key custody in Knomosis).
- [ ] (browser-direct only) `--cors-origin http://localhost:5173` set + TLS
      terminated; else server-to-server via the Hono BFF.
- [ ] An L1 deposit appears as an L2 balance (`knomosis-l1`), within half an
      hour.

---

## 9. Closing the `docs/testnet_readiness.md` §3 checklist

This runbook drives §3.1 (all contracts deployed + verified),
§3.4 (`make deploy-sepolia` against a real RPC — the non-bundling
`DeploySepolia` removes the `--disable-code-size-limit` caveat that the F.3
`Deployer` bundler carried), and adds the client-integration row (gateway
auth-token file perms, optional `--tls-listen` / `--cors-origin`, read-only
`--indexer-db`, `/readyz` probes). §3.2 (F-1/F-2) is §2 above; §3.3
(watching) is `knomosis-l1 --watch`, `docs/fault_proof_runbook.md` §6; §3.5
(key custody + monitoring) is `docs/operations_runbook.md`.

---

## 10. Teardown

Ctrl-C the launcher, or `systemctl stop knomosis` (it stops every daemon in reverse order). The run
directory (`.knomosis-l2-run/` by default: the event log, the indexer SQLite,
the generated token file, daemon logs) persists for inspection — delete it to
reset. The L1 contracts are **immutable**; there is no on-chain teardown (a
fresh deployment mints new addresses + a new `deploymentId`).
