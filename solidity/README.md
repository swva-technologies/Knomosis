# Knomosis Solidity contracts

L1 mirror of Knomosis's kernel: **immutable contracts, with their shared
libraries and interfaces,** that anchor deposits, the
L2's actions, claims about its state roots and their refutation, and
withdrawals.

The full design rationale lives in
[`docs/dev_history/ethereum_integration_plan.md`](../docs/dev_history/ethereum_integration_plan.md)
§9 (Workstream E) and §20 (immutability amendment); claims and
refutations are specified in
[`docs/planning/refutation_protocol_design.md`](../docs/planning/refutation_protocol_design.md),
and the step contract and the state tree are motivated in
[`docs/fault_proof_design.md`](../docs/fault_proof_design.md).
Read those first; this README is the day-to-day developer guide.

## Layout

```
solidity/
├── foundry.toml             — toolchain + remappings + via_ir
├── lib/                     — vendored OpenZeppelin + forge-std
├── src/
│   ├── contracts/
│   │   ├── BlobActionSource.sol                  — slots of an EIP-4844 blob, by cell openings
│   │   ├── KnomosisAdmission.sol                 — whether the ledger admits an action
│   │   ├── KnomosisBridge.sol             (E.1)  — L1 escrow
│   │   ├── KnomosisClaimChain.sol                — claims, bonds and settled roots (DG.1a)
│   │   ├── KnomosisInbox.sol                     — what each turn runs, and who may post
│   │   ├── KnomosisRefuter.sol                   — re-runs a disputed segment (DG.1b)
│   │   ├── KnomosisSequencerBond.sol             — whose turn it is, and their bonds (SQ.2)
│   │   └── KnomosisStepVMRoot.sol         (H)    — the state root after one action (pure)
│   ├── interfaces/                            — what the contracts call of each
│   │                                            other and of others
│   └── lib/
│       ├── ActionSignature.sol  — whether a key signed an action
│       ├── Admission.sol        — the ledger's admission rules (mirrors Lean FaultProof/VerifierAdmission)
│       ├── BlobDomain.sol       — the points a blob's elements are values at
│       ├── CBEDecode.sol        — CBE byte decoder (mirrors Lean)
│       ├── CBEEncode.sol        — CBE value encoders (inverse of CBEDecode)
│       ├── CellOpening.sol      — proves what cells of an EIP-4844 blob hold (EIP-2537)
│       ├── ClaimClock.sol       — the claim chain's lengths (mirrors Lean FaultProof/ClaimChain)
│       ├── DealSteps.sol        — the deal encodings and the eight laws of deals and juries (mirrors Lean Deals/Action)
│       ├── ElementOpening.sol   — proves one element of an EIP-4844 blob
│       ├── KzgSetup.sol         — the trusted setup's G1 points, as a contract's code
│       ├── L1Root.sol           — a state root as a field element of a blob
│       ├── LedgerAction.sol     — an action as the L1 checks take it
│       ├── PolicyTableDecode.sol — policy-table decoder (deploy checks)
│       ├── RoomFields.sol       — room action and cell encodings (mirrors Lean Encoding/Governance)
│       ├── RoomSteps.sol        — the six room laws (mirrors Lean Governance/Action)
│       ├── Secp256k1.sol        — SEC1 pubkey decompression → address (F-A)
│       ├── SignInput.sol        — recomputes the L2 signing digest on L1 (F-A)
│       ├── SlotPrice.sol        — what a slot costs and pays its poster (mirrors Lean Runtime/SlotPrice)
│       ├── SlotReader.sol       — what a blob slot holds, for any bytes (mirrors Lean Encoding/BlobSlots, PostedAction)
│       ├── SmtMultiVerifier.sol — state-tree multiproof verifier
│       ├── StepPlan.sol         — per-variant scalars the cell derivations need
│       ├── StepWrites.sol       — cell keys, leaves, derived writes (mirrors Lean VerifierWrites)
│       └── SwapSteps.sol        — the swap encodings and the two swap laws (mirrors Lean Swaps/Action)
├── scripts/
│   ├── audit_compile_time_caps*.sh   — GP.5.2 cap gate + self-test
│   ├── check_gas_baseline.py         — GP.11.9 gas-regression gate
│   ├── check_no_roles.py             — no contract has a privileged role
│   ├── generate_gas_runbook_table.py — GP.11.9 runbook-table generator
│   ├── local_devnet.sh               — live-anvil deploy + verify (`make devnet`)
│   └── vendor-deps.sh                — pinned dependency vendoring
└── test/
    ├── *.t.sol                  — per-contract unit suites (incl. the
    │                               GP.11.9 BenchmarkGasV1_3 gas benchmarks)
    ├── BenchmarkGasV1_3.gas-baseline.json — committed GP.11.9 gas baseline
    ├── CrossCheck/*.t.sol       — cross-stack suites (Lean ↔ Solidity)
    ├── goldens/                 — F.2 mainnet keccak cross-stack
    │                               golden vectors (own README)
    └── utils/                   — mocks and shared helpers
```

Total: **~480 forge tests passing across 55 suites** (`forge test`;
fuzz and property tests additionally report per-test run counts).
None are skipped: the hash-dependent cross-check corpora are keccak
artifacts by construction (the Lean fixture writers refuse to author
them on a fallback-hash build), and the consuming suites require the
keccak-linked fixture header (`_requireKeccakLinked`) instead of
skipping.

## Build & test

```bash
# Install Foundry (one-time):
curl -sSfL https://github.com/foundry-rs/foundry/releases/download/v1.11.0/foundry_v1.11.0_linux_amd64.tar.gz \
  -o /tmp/foundry.tar.gz
tar xzf /tmp/foundry.tar.gz -C /usr/local/foundry/bin
export PATH="/usr/local/foundry/bin:$PATH"

# Install solc 0.8.36 (one-time):
curl -sSfL https://github.com/ethereum/solidity/releases/download/v0.8.36/solc-static-linux \
  -o /tmp/solc
echo "c8d35afdddc3cd2743ee88b8f25e0fecd16e2bdd5f2120f37e52cd9cc45ae0e6  /tmp/solc" | sha256sum -c -
install -m 0755 /tmp/solc /usr/local/bin/solc

# Vendor OpenZeppelin v5.7.0 + forge-std v1.18.0 (run from this dir):
./scripts/vendor-deps.sh

# Build + test:
forge build
forge test
make test-cross-stack             # CrossCheck/ only
make audit-caps                   # GP.5.2 fee-split-cap audit gate
make audit-caps-selftest          # self-test: prove the gate trips
make snapshot-gas-check           # GP.11.9 gas-benchmark regression gate
make snapshot-gas                 # regenerate the GP.11.9 baseline + runbook table
make snapshot-gas-selftest        # self-tests for the GP.11.9 gate + generator
make check-no-roles               # no contract has a privileged role
make devnet                       # start anvil, deploy to it and check
make deploy-sepolia-dryrun        # the whole deployment in memory
make deploy-sepolia               # REAL Sepolia broadcast + Etherscan verify
make deploy-local                 # the whole deployment on a running anvil
make coverage                     # line/branch coverage (via --ir-minimum)
make coverage-lcov                # coverage as lcov.info for CI / IDE
make vendor-deps                  # pinned dependency vendoring (as above)
make clean                        # forge clean
```

`foundry.toml` pins:

* `solc = "/usr/local/bin/solc"` — the solc *binary path*, not a
  `solc_version` key — with `evm_version = "osaka"`.  The version
  at that path is pinned to exactly 0.8.36 by the install step above
  and by CI, and the sources declare `pragma solidity ^0.8.36`.
* `via_ir = true` — required because a few functions are
  stack-too-deep without it.
* `optimizer_runs = 200`.

## Continuous integration

`.github/workflows/ci-solidity.yml` runs on every PR that touches
`solidity/**`.  Two independent jobs: `caps-audit` runs the GP.5.2
constitutional-cap gate + self-test (`make audit-caps` /
`make audit-caps-selftest`; pure bash, no toolchain), and `forge`
installs the pinned Foundry + solc, vendors dependencies, and runs
`forge build` + `forge test` over the full suite under the project's
`[profile.ci]` (`FOUNDRY_PROFILE=ci`, fuzz = 1000), followed by the
GP.11.9 gas-benchmark regression gate (`make snapshot-gas-check` —
re-runs the deterministic `BenchmarkGasV1_3` suite and fails on any
per-benchmark gas increase beyond 5% over the committed
`test/BenchmarkGasV1_3.gas-baseline.json`, on benchmark-set drift, or
on a runbook table out of sync with the baseline; improvements beyond
5% warn).  The gate's behavioural self-tests
(`make snapshot-gas-selftest`; pure python3) run in the fast
`caps-audit` job.  The split keeps the fast tripwires independent of
the slower contract build.

## Immutability discipline

Per §4.8 / §20 of the integration plan, every contract here is
deployed immutably:

* **No proxy, no `initialize`.** Constructors set every field that says how a
  contract behaves, and each contract stays as it was deployed.
* **No role.** No function compares its caller with an address, beyond whose
  money or claim it is, and the calls of one contract by another.
  `make check-no-roles` reads what `solc` makes of the sources and fails on a
  question about the caller that is not on its short list.
* **No `pause()`.** What stops a deposit is the state everybody sees: an
  asset at its limit (`LimitReached`), or for BOLD a branch of
  Liquity V2 that is shut down (`BoldDepositPaused`).  Nothing stops a
  withdrawal.
* **Recovery by refutation, not by code.** A false claim about a state root is
  deleted before it settles.  A bug in a contract that pays out wrongly cannot
  be undone.

## Cross-stack equivalence

Per Workstream F.1, the Solidity contracts must produce
byte-identical results to the Lean reference implementation.
Specifically:

* `CBEDecode` decodes byte-for-byte the same way as
  `LegalKernel.Encoding.cborHeadDecode`.
* `KnomosisBridge.withdrawWithProof` opens exactly what
  `LegalKernel.FaultProof.withdrawalOpens` opens, and `buyWithdrawal` sells
  what `PayoutBook.act` sells.
* Its exit pays exactly what `LegalKernel.Runtime.ExitClaim` says a closed
  chain owes for a claim.
* `SignInput`'s digest is the hash of `Authority.signingInput`, and
  Foundry's own EIP-712 agrees.
* `KnomosisBridge`'s `receiptHash` derivation matches
  `LegalKernel.Laws.Deposit.depositId`.
* `KnomosisStepVMRoot.executeStepToRootMulti` matches
  `LegalKernel.FaultProof.verifierPostRootMulti` byte-for-byte.
* `KnomosisClaimChain` accepts and refuses what
  `LegalKernel.FaultProof.ClaimChain` does, on random runs, and
  `KnomosisRefuter` answers as `LegalKernel.FaultProof.Refutation`.

The Lean side (`LegalKernel/Test/Bridge/CrossCheck/*` and
`LegalKernel/Test/FaultProof/CrossCheck/*`) generates JSON fixtures
for them. The Solidity side (`solidity/test/CrossCheck/*`)
consumes the fixtures via `vm.readFile` + `vm.parseJson` and
asserts byte equality against the recorded Lean outputs. The
hash-dependent fixtures are keccak artifacts by construction (the
Lean writers refuse to author them on a fallback-hash build); each
consuming suite requires the fixture header's `isKeccak256Linked`
flag via `_requireKeccakLinked` rather than skipping.

To regenerate fixtures (Lean side):

```bash
make corpus-check
```

This regenerates every fixture under real keccak in
`solidity/test/CrossCheck/fixtures/`, and fails if a committed byte
moved; the regenerated files are left to review and commit.

## `KnomosisBridge.sol`

The L1 escrow for deposits and withdrawals.

| WU     | Function                                             |
|--------|------------------------------------------------------|
| E.1.1  | `depositETH(uint256)` / `depositERC20(...)` — deposit entry |
| E.1.3  | `withdrawWithProof(...)` — pay a withdrawal of a settled period |
| WD.3   | `buyWithdrawal(...)` — buy one whose period has not settled |
| BF.8b  | `exitBalance(...)`, `exitBudget(...)`, `exitOrder(...)`, `exitDeposit(...)` — pay what the last settled state owes once the chain is closed |
| GP.5.1 | `depositETHWithFee(uint256 amount, uint16 chosenFeeBps)` — user-chosen fee-split deposit |
| GP.5.4 | `depositERC20(uint64, IERC20, uint256, uint256 forBudget)` payable — BOLD, with ETH along for action budget |
| GP.5.5 | `closeBoldCircuitIfAnyLiquityBranchShutdown()` — ends deposits of BOLD for good |
| GP.11.1 | `ammSeedRatioBps()` — the immutable deposit-seed ratio + its cap (the embedded-AMM reserve books this WU scaffolded were EXCISED under the one-AMM L2-primary topology) |
| GP.11.2 | deposit-side AMM seed split — `_registerDepositWithFee` computes `floor(poolAmount * ammSeedRatioBps / 10000)` per fee-split deposit; the split is carried in `DepositWithFeeInitiated.ammSeedAmount`, bound in the `receiptHash`, and credited to the L2 reserve actor by the kernel (the backing wei stays in general escrow) |
| GP.11.9 | gas-cost benchmarks — `test/BenchmarkGasV1_3.t.sol` (per-call gas + exact calldata cost) + committed `test/BenchmarkGasV1_3.gas-baseline.json` + `make snapshot-gas{,-check,-selftest}` + one-sided >5%-increase CI gate + generated runbook table |

**Deposits go through the inbox.**  Each is recorded in `KnomosisInbox`
as the action that credits it, so no sequencer can leave it out.  The
inbox's fee (`depositFee(baseFee)`, 20,000 gas at the base fee unless many wait)
comes on top of the amount, out of what the call brings, and the rest goes
back.  A call that brings too little reverts with `ValueTooLow(needed)`.

**GP.5.1 fee deposit.**  `depositETHWithFee(amount, chosenFeeBps)` lets the
caller pick a fee in basis points within the deployment's immutable
`[minFeeBps, maxFeeBps]` band (capped above by the constitutional
`MAX_FEE_BPS_CAP = 5000`).  `amount` splits into a `userAmount`
(credited to the caller on L2) and a `poolAmount` (the fee);
`userAmount + poolAmount = amount` exactly, the floor-division
residue going to the user.  On L2 the caller is credited one unit of
action budget for each whole gwei the gas pool keeps, a rate fixed by
the protocol, so the bridge holds no price.  Only ETH buys budget.
Coverage: `test/BridgeFeeSplit.t.sol` (behavioural) and
`test/CrossCheck/DepositFeeSplit.t.sol` (byte-for-byte against the
Lean `deposit_fee_split.json` corpus, by the `test/utils/FeeSplitMath.sol`
reference and on a live bridge).

**GP.5.2 constitutional-cap audit gate.**  The compile-time caps, such
as `MAX_FEE_BPS_CAP = 5000` (50% max fee), are protected by two
independent layers.  A compiled-contract pin
(`test/BridgeFeeSplit.t.sol::test_compileTimeCaps_pinned` and its
siblings) asserts each value through the public getter; the source-level
gate `scripts/audit_compile_time_caps.sh` (run via `make audit-caps`)
fails before `solc` runs if any literal drifts in `KnomosisBridge.sol`.
The gate reads each cap's value *by name* (anchored on `constant
<name> =`), checks the declared `uintN` width, requires exactly one
declaration, and matches over a comment-stripped view of the source
(so a canonical-looking line hidden in a `//` or multi-line `/* */`
comment cannot mask a drifted real declaration) — so a value change, a
type narrowing, a missing / duplicated declaration, or a comment-masked
drift all fail closed, while a value-preserving underscore reformat
(`100_000` vs `100000`) passes.
`scripts/audit_compile_time_caps_selftest.sh` (run via `make
audit-caps-selftest`) proves those behaviours reproducibly — it
asserts the gate accepts the canonical source and rejects every drift
class — so the tripwire cannot be silently disabled by a later edit.
Both layers run on every Solidity PR via
`.github/workflows/ci-solidity.yml`: the `caps-audit` job runs the gate
+ self-test (no toolchain, fast), and the `forge` job runs the runtime
pin alongside the full suite.  Changing any cap is a
Genesis-Plan §13.6 amendment that triggers the two-reviewer rule; the
gate's `CAPS` table must be updated in the same PR.  GP.5.5 extends the
same gate with three address pins for the constitutional Liquity V2
per-branch TroveManagers (`LIQUITY_V2_TROVE_MANAGER_ETH /
_WSTETH / _RETH` — the contracts whose `shutdownTime()` ends deposits of
BOLD), under the same two layers
(`test_troveManagerConstants_pinned`);
the self-test also confirms that the gate reads a declaration
forge-fmt wrapped over two lines.  GP.11.1 adds the constitutional cap
`MAX_AMM_SEED_RATIO_BPS = 8000` (the 80% cap on the deposit→AMM seed
ratio) to the same gate, with the runtime pin
`test/AmmStorage.t.sol::test_ammCompileTimeCaps_pinned`.

**GP.11.1 AMM seed configuration.**  `KnomosisBridge.sol` declares
the immutable `ammSeedRatioBps` (the bps fraction of each pool-fee
deposit carved out as the L2 pool's seed leg, a `ConstructorArgs`
field validated `<= MAX_AMM_SEED_RATIO_BPS` at construction —
`AmmSeedRatioExceedsMax` otherwise) and the cap above.  A value of
`ammSeedRatioBps = 0` disables the AMM.  The two L1 reserve books
this WU originally scaffolded (`ammReserveEth` / `ammReserveBold`)
were excised under the one-AMM L2-primary topology — the pool's
reserves are the L2 reserve actor's ordinary balances.  Coverage:
`test/AmmStorage.t.sol` (cap pinned, seed-ratio store/validate incl.
the `> MAX` reverts and the ratio-invariance of the canonical deposit
event).

**GP.11.2 deposit-side AMM seed split.**  A fee deposit's seed leg is
`ammSeedAmount = floor(poolAmount * ammSeedRatioBps / 10000)`, computed
by the `view _ammSeedSplit(poolAmount)` helper: 0 when the AMM is
disabled, when BOLD is, or when the seed floors to zero.  The gas pool
keeps `poolAmount - ammSeedAmount`.  The seed is credited to the L2
reserve actor by the kernel; its backing wei stays in the bridge's
general escrow (there are no L1 reserve books).  The
split is carried in the `DepositWithFeeInitiated` event and bound in the
receipt, `keccak256(abi.encode(deploymentId, sender, 0, userAmount,
poolAmount, ammSeedAmount, depositorNonce))` with the ETH resource id
third, so a replay with a tampered split hashes differently.  An indexer
tracking the L2 pool's reserve accumulates `ammSeedAmount` or reads the
reserve actor's balances from the L2.  Coverage:
`test/AmmDepositSeeding.t.sol` (the event's seed at each kind of ratio,
the zero-fee and dust cases, the receipt's binding, the deposits that
seed nothing, a comparative gas pin and the conservation fuzz test).

**GP.5.4 BOLD deposits.**  BOLD is deposited by
`depositERC20(RESOURCE_ID_BOLD, boldToken, amount, forBudget)` like any other
ERC-20, with the same balance-delta check against fee-on-transfer and
rebasing tokens, plus the two GP.5.5 checks below.  `forBudget` of the
ETH sent along is registered as a second deposit, all of it fee, so a depositor of another asset arrives on L2 with action budget.
BOLD support is **opt-in**: the
constructor takes a `boldTokenAddress` that is either `address(0)`
(BOLD disabled — the bridge still deploys on chains without BOLD, and
a BOLD deposit reverts `UnsupportedResource`) or a valid BOLD token.  The
token is **chain-conditional** (a §13.6 amendment): on **mainnet**
(chainid 1) it must equal the constitutional pin `BOLD_TOKEN_ADDRESS`
(`0x6440f144b7e50D6a8439336510312d2F54beB01D`); on **any other chain**
(a testnet such as Sepolia, or a local devnet) it is an
operator-supplied chain-native BOLD token.  In either case the
constructor cross-checks `boldToken.symbol() == EXPECTED_BOLD_SYMBOL`
(defence-in-depth — a reverting, absent, or mismatched symbol fails
construction).  The effective token is exposed via the
`boldToken()` immutable.  Coverage: `test/BoldDeposit.t.sol` (the
constructor's checks, the non-conformant mocks of
`test/utils/MockBold.sol`, deposits with and without ETH along, and an
end-to-end deposit -> settled period -> `withdrawWithProof` ->
replay-rejection test).  When BOLD is enabled the constructor
AUTO-BINDS `(RESOURCE_ID_BOLD -> boldToken)` in the resource map
and reserves both from the deployer's map (`BoldResourceReserved`), so
BOLD withdrawals via `withdrawWithProof` always resolve to the effective
BOLD token with no deployer action and no way to misconfigure (the
`resourceToken(uint64)` getter exposes the binding).  The two BOLD
constitutional pins are guarded both at runtime (`test_boldConstants_pinned`)
and source-level (the GP.5.2 `audit_compile_time_caps.sh` gate, extended
with address / string checks).

**What bounds a loss.**  Nobody can move either limit:

1. **How much of each asset may be locked.**  `lockedOf(id)` counts one
   asset's deposits less its withdrawals, and a deposit that would take it
   above `limitOf(id)` reverts.  The constructor fixes where the limit of each
   asset starts and how much every block adds to it; a withdrawal never asks
   for it.  `docs/deployment_parameters.md` §4 sizes them.
2. **The end of deposits of BOLD.**  Liquity V2 records in each branch's
   TroveManager when it shut the branch down, which it cannot take back.
   `closeBoldCircuitIfAnyLiquityBranchShutdown()` reads the three pinned
   TroveManagers, and once one reports it, deposits of BOLD revert for good.
   Anybody may call it.  Each is read by `staticcall` with a fixed gas limit
   (`LIQUITY_ORACLE_READ_GAS`), and one that reverts, has no code or answers
   in another shape counts as not shut down: the call then reports
   `LiquityV2ReadFailed`.  A mainnet deployment that takes BOLD needs code at
   all three.  On other chains there is no Liquity V2, and only the cap holds.

ETH deposits and every withdrawal go on.  Coverage:
`test/BoldCircuitBreaker.t.sol`, with the oracles of
`test/utils/MockLiquityV2.sol`.

**GP.11.9 gas-cost benchmarks.**  `test/BenchmarkGasV1_3.t.sol` pins a
deterministic gas baseline for every v1.3 L1 operation and the
round-trip exit legs: `depositETHWithFee` / a BOLD `depositERC20` in
first-deposit and repeat shapes, the BOLD `approve` prerequisite
(measured against the OZ-faithful `MockBoldOz`, whose
`_spendAllowance` skips the allowance write at max allowance exactly
like production BOLD), the end of BOLD deposits at the first branch,
at the last and with none shut down,
`buyWithdrawal` and `withdrawWithProof` on both legs (the latter with 24
siblings), and
a plain-`depositETH` v1.0 reference row.  (The `ammSwap_*` rows left
with the excised L1 venue; users swap on the L2, whose L1
cost is the amortised per-action share, runbook §4.5.)  The suite runs under forge's
isolated mode (`--isolate`, enforced by the make targets), so each
`vm.snapshotGasLastCall` value is the FULL user-transaction gas
(intrinsic + calldata + execution, EIP-3529 refunds netted; deltas
land exactly on EVM constants, e.g. the first-interaction premium is
precisely the 17 100-gas zero→non-zero SSTORE surcharge), plus the
exact EIP-2028 calldata cost of its canonical calldata
(`vm.snapshotValue`, `<name>.calldata_gas`) as a breakdown, with
companion `test_sanity_*` tests pinning every scenario assumption.  The
committed baseline (`test/BenchmarkGasV1_3.gas-baseline.json`) and the
runbook §4.2 table generated from it
(`scripts/generate_gas_runbook_table.py`) are regenerated together by
`make snapshot-gas`; the `make snapshot-gas-check` CI gate
(`scripts/check_gas_baseline.py`) fails on any per-benchmark gas
increase beyond 5% (one-sided, per the GP.11.9 plan rule), on
benchmark-set drift, and on a stale runbook table, while improvements
beyond 5% warn (ratchet them in).  Both scripts carry behavioural
self-tests (`make snapshot-gas-selftest`).  Operator-facing numbers
and the $-cost methodology live in `docs/gas_pool_runbook.md` §4.

## Actions and roots on L1

Anyone may claim state roots under a bond, and anyone may delete a false
claim with one transaction.  How to operate the contracts is in
[`docs/fault_proof_runbook.md`](../docs/fault_proof_runbook.md).

* **`KnomosisInbox`** says what each turn runs: the actions anybody queued
  for itself, the bridge's deposits, blobs of signed actions that anybody
  relayed, and the blobs the turn's holder posted, with the fees that price
  their slots.
  It gives addresses their account numbers
  (`LegalKernel/Bridge/Inbox.lean`, `InboxSchedule.lean`), and records
  L1's randomness, from which `ISequencerSeats` draws the holders of the
  turns.  Anyone may post a period's blobs again.
* **`KnomosisSequencerBond`** is those seats.  Whoever locks 4 ETH has one,
  and loses it when it breaks a promise about a turn it held.  It also says
  where its node takes actions (`announce`).  The
  `sequencer_seats.json` corpus holds it to `LegalKernel/Bridge/Seats.lean`.
* **`KnomosisClaimChain`** holds bonds, claims, rivals and settled roots
  (`LegalKernel/FaultProof/ClaimChain.lean`).
* **`KnomosisRefuter`** opens the slots of a disputed segment and re-runs
  them (`LegalKernel/FaultProof/Refutation.lean`), with `BlobActionSource`
  for the slots, `KnomosisAdmission` for the ledger's rules and
  `KnomosisStepVMRoot` for the state root after an action, which calls
  `KnomosisStepLaws` for the laws of rooms, swap rounds and deals.

## Production deployment notes

* `script/DeploySepolia.s.sol` deploys everything.  Contracts that name each
  other are given addresses computed from the deployer's nonce, which the
  script compares once they are there (`docs/fault_proof_runbook.md` §1).
* Run `forge test` on the deployment artefacts as a smoke check
  before proposing on-chain.
