# Knomosis Solidity contracts — operator-facing build / test / deploy targets.
# Pinned toolchain: Foundry v1.11.0, solc 0.8.39.

.PHONY: all
all: build test

.PHONY: build
build:
	forge build

.PHONY: test
test:
	forge test

.PHONY: test-cross-stack
test-cross-stack:
	forge test --match-path 'test/CrossCheck/*'

# Regenerate every Lean-emitted corpus under real keccak and fail if a
# committed byte moves (the regenerated files are left to commit).
.PHONY: corpus-check
corpus-check:
	../scripts/verify_keccak_crossstack.sh --corpus-only

# Line/statement/branch/function coverage.
#
# `--ir-minimum` is REQUIRED: the production contracts (e.g.
# KnomosisStepVMRoot) need `via_ir` to compile (stack-too-deep
# otherwise), but forge's coverage instrumentation cannot rewrite fully
# optimized via_ir output — so `forge coverage` without a flag falls back
# to legacy codegen and dies stack-too-deep.  `--ir-minimum` enables
# via_ir at minimum optimization, which forge CAN instrument.
# `coverage-lcov` emits `lcov.info` for CI / IDE consumption.
.PHONY: coverage
coverage:
	forge coverage --ir-minimum --report summary

.PHONY: coverage-lcov
coverage-lcov:
	forge coverage --ir-minimum --report lcov

# Workstream GP.11.9 — gas-cost benchmarks for the v1.3 L1 operations.
#
# The deterministic `BenchmarkGasV1_3` suite (test/BenchmarkGasV1_3.t.sol)
# runs under forge's ISOLATED mode (`--isolate`), in which every
# benchmarked call executes as its own EVM transaction — foundry's
# documented-accurate mode for the `snapshotGas*` cheatcodes.  The
# recorded value is therefore the TRUE end-user transaction gas:
# 21 000 intrinsic + EIP-2028 calldata + execution, with EIP-3529
# refunds netted and the transaction target pre-warmed (EIP-2929),
# exactly as on L1.  (Empirically verified: isolated-vs-unisolated
# deltas decode to the gas to `21 000 + calldata − refunds` on every
# benchmark.)  Transactions with blobs cannot run in that mode, so the
# benchmarks of postings, claims and refutations add the 21 000 and the
# calldata themselves.  Each benchmark also records the exact EIP-2028 calldata
# cost of its canonical calldata (`vm.snapshotValue`,
# `<name>.calldata_gas`) so the runbook table can break the total down.
# Both land in the forge scratch file `snapshots/BenchmarkGasV1_3.json`
# (gitignored; a PARTIAL or non-isolated forge run rewrites it, so it
# is never committed directly).  The committed baseline is the
# verified isolated full-run copy below.
#
#   make snapshot-gas          — re-run the suite (isolated), promote
#                                the fresh snapshot to the committed
#                                baseline, and regenerate the runbook
#                                §9.2 table derived from it (one
#                                command keeps measurement and
#                                documentation in lockstep)
#   make snapshot-gas-check    — CI gate: re-runs the suite, then
#                                (a) fails on any per-benchmark gas
#                                INCREASE beyond 5% (the GP.11.9 rule;
#                                one-sided — improvements only WARN, with
#                                a nudge to ratchet them in),
#                                (b) fails on benchmark-set drift (a
#                                benchmark added/removed/renamed without a
#                                regenerated baseline), and
#                                (c) fails if the runbook table is out of
#                                sync with the committed baseline
#   make snapshot-gas-selftest — behavioural self-tests for the gate and
#                                the table generator (pure python3, no
#                                forge), proving the tripwires cannot be
#                                silently disabled
#
# `FORGE_SNAPSHOT_CHECK=false` guards against an exported environment
# override flipping forge's cheatcode snapshots from record mode into its
# built-in exact-match compare mode.  Baselines are stable for the pinned
# (forge 1.11.0, solc 0.8.39, foundry.toml) toolchain; regenerating with a
# different toolchain may shift numbers and fail the check.
SNAPSHOT_GAS_BASELINE = test/BenchmarkGasV1_3.gas-baseline.json
SNAPSHOT_GAS_FRESH    = snapshots/BenchmarkGasV1_3.json
SNAPSHOT_GAS_RUN      = --match-contract BenchmarkGasV1_3 --isolate

.PHONY: snapshot-gas
snapshot-gas:
	rm -f $(SNAPSHOT_GAS_FRESH)
	FORGE_SNAPSHOT_CHECK=false forge test $(SNAPSHOT_GAS_RUN)
	cp $(SNAPSHOT_GAS_FRESH) $(SNAPSHOT_GAS_BASELINE)
	python3 scripts/generate_gas_runbook_table.py

.PHONY: snapshot-gas-check
snapshot-gas-check:
	rm -f $(SNAPSHOT_GAS_FRESH)
	FORGE_SNAPSHOT_CHECK=false forge test $(SNAPSHOT_GAS_RUN)
	python3 scripts/check_gas_baseline.py --baseline $(SNAPSHOT_GAS_BASELINE) --fresh $(SNAPSHOT_GAS_FRESH) --max-increase-pct 5
	python3 scripts/generate_gas_runbook_table.py --check

.PHONY: snapshot-gas-selftest
snapshot-gas-selftest:
	python3 scripts/check_gas_baseline.py --selftest
	python3 scripts/generate_gas_runbook_table.py --selftest

# Workstream GP.5.2 — constitutional fee-split-cap audit gate.
# Pure grep/sed/awk; no solc/forge dependency.  Fails if a compile-time
# cap or address pin in KnomosisBridge.sol drifts from its canonical
# value.  Changing any value is a Genesis-Plan §13.6 amendment +
# two-reviewer rule.
.PHONY: audit-caps
audit-caps:
	./scripts/audit_compile_time_caps.sh

# Self-test for the cap audit gate: proves the tripwire ACCEPTS the
# canonical source and REJECTS every drift class (value / type /
# missing / duplicate), guarding against a future edit that silently
# disables the gate.  Pure bash; no solc/forge dependency.
.PHONY: audit-caps-selftest
audit-caps-selftest:
	./scripts/audit_compile_time_caps_selftest.sh

# No contract has a privileged role: every question that code under `src/`
# asks about its caller is on the short list in the script.
.PHONY: check-no-roles
check-no-roles:
	./scripts/check_no_roles.py

.PHONY: vendor-deps
vendor-deps:
	./scripts/vendor-deps.sh

# Deploy to a local anvil that this starts, and check what is there.
.PHONY: devnet
devnet:
	./scripts/local_devnet.sh

# The whole system against a local anvil: the ledger with its production
# cryptography, the daemons, and users, sequencers and claimants, honest and
# not.  About ten minutes.
.PHONY: e2e
e2e:
	../scripts/e2e.sh

# ---------------------------------------------------------------------------
# Deployment to Sepolia (docs/sepolia_deployment_runbook.md).
#
# `DeploySepolia.s.sol` deploys every contract in a transaction of its own and
# writes `deployments/<network>.json`.  A real one needs SEPOLIA_RPC_URL,
# ETHERSCAN_API_KEY and a signer; `deploy.sepolia.env.example` lists the rest.
#
# The contracts that refute a claim are compiled apart from the others, and the
# script refuses the step verifier and its laws unless their bytes are those
# that `verification/` proves.
.PHONY: step-verifier
step-verifier:
	FOUNDRY_PROFILE=deploy forge build --force src/contracts/KnomosisRefuter.sol src/contracts/BlobActionSource.sol src/contracts/KnomosisStepLaws.sol src/contracts/KnomosisLawGate.sol

DEPLOY := FOUNDRY_PROFILE=deploy forge script script/

.PHONY: deploy-sepolia-dryrun
deploy-sepolia-dryrun: step-verifier
	mkdir -p deployments
	# Both have no default.  Here: a made-up root, and the binary's default
	# table (`knomosis policy-table` with no genesis flags).
	KNOMOSIS_GENESIS_STATE_COMMIT=$$(cast keccak "knomosis.dryrun.genesis" | sed "s/..$$/02/") \
	KNOMOSIS_POLICY_TABLE=$$(python3 -c "import json; print(next(t['encodingHex'] for t in json.load(open('test/CrossCheck/fixtures/policy_table.json'))['tables'] if t['name'] == 'binary'))") \
		$(DEPLOY)DeploySepolia.s.sol

# Signer selection keeps the funded key OUT of argv / `ps` / `/proc`:
#   KNOMOSIS_DEPLOYER_ACCOUNT — a Foundry keystore account name (RECOMMENDED;
#     import once with `cast wallet import <name> --interactive`; forge prompts
#     for the password, so the key never enters the process listing).
#   PRIVATE_KEY — a raw hex key.  FALLBACK for a NO-VALUE shadow testnet ONLY
#     (it is visible via `ps`/`/proc` for the duration of the broadcast) —
#     never use it for a key holding real value.
#
# DEPLOY_GAS is the gas limit of each creation, in hundredths of what the
# simulation used.  The largest, KnomosisStepVMRoot with its laws, uses 46.3
# million of a block's 60 million, so forge's own 130 would not fit any block.
DEPLOY_GAS := --gas-estimate-multiplier 110

.PHONY: deploy-sepolia
deploy-sepolia: step-verifier
	@if [ -z "$$SEPOLIA_RPC_URL" ]; then echo "error: SEPOLIA_RPC_URL not set" >&2; exit 1; fi
	mkdir -p deployments
	@if [ -n "$$KNOMOSIS_DEPLOYER_ACCOUNT" ]; then \
		$(DEPLOY)DeploySepolia.s.sol --rpc-url sepolia --broadcast --verify --slow $(DEPLOY_GAS) --account "$$KNOMOSIS_DEPLOYER_ACCOUNT"; \
	elif [ -n "$$PRIVATE_KEY" ]; then \
		echo "WARNING: PRIVATE_KEY is passed on the command line (ps/proc-visible). Prefer KNOMOSIS_DEPLOYER_ACCOUNT (a forge keystore) for a funded key." >&2; \
		$(DEPLOY)DeploySepolia.s.sol --rpc-url sepolia --broadcast --verify --slow $(DEPLOY_GAS) --private-key "$$PRIVATE_KEY"; \
	else \
		echo "error: set KNOMOSIS_DEPLOYER_ACCOUNT (a forge keystore, recommended) or PRIVATE_KEY (raw key, shadow-testnet only)" >&2; exit 1; \
	fi

# Deploy to a local `anvil` on 127.0.0.1:8545, with a stand-in for BOLD.  The
# policy table is KNOMOSIS_POLICY_TABLE, or one that allows every kind, and the
# ledger starts from KNOMOSIS_GENESIS_STATE_COMMIT, or from a made-up root.
.PHONY: deploy-local
deploy-local: step-verifier
	mkdir -p deployments
	KNOMOSIS_GENESIS_STATE_COMMIT=$${KNOMOSIS_GENESIS_STATE_COMMIT:-$$(cast keccak "knomosis.local.genesis" | sed "s/..$$/02/")} \
	KNOMOSIS_POLICY_TABLE=$${KNOMOSIS_POLICY_TABLE:-0x040000000000000000040000000000000000000100000000000000} \
	$(DEPLOY)DeploySepoliaLocal.s.sol \
		--rpc-url anvil --broadcast --start-fresh --slow $(DEPLOY_GAS) \
		--private-key 0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80

.PHONY: clean
clean:
	forge clean
