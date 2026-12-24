// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Script} from "forge-std/Script.sol";
import {VmSafe} from "forge-std/Vm.sol";
import {console2 as console} from "forge-std/console2.sol";

import {KnomosisIdentityRegistry} from "src/contracts/KnomosisIdentityRegistry.sol";
import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {KnomosisDisputeVerifier} from "src/contracts/KnomosisDisputeVerifier.sol";
import {KnomosisSequencerBond} from "src/contracts/KnomosisSequencerBond.sol";
import {KnomosisSequencerStake} from "src/contracts/KnomosisSequencerStake.sol";
import {KnomosisAmmDisasterRecoveryMultisig} from
    "src/contracts/KnomosisAmmDisasterRecoveryMultisig.sol";
import {KnomosisRoleMultisig} from "src/contracts/KnomosisRoleMultisig.sol";
import {KnomosisStepVMRoot} from "src/contracts/KnomosisStepVMRoot.sol";
import {KnomosisAdmission} from "src/contracts/KnomosisAdmission.sol";
import {BlobActionSource} from "src/contracts/BlobActionSource.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {KnomosisRefuter} from "src/contracts/KnomosisRefuter.sol";
import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";
import {PolicyTableChecker} from "./PolicyTableChecker.sol";

/// @title DeploySepolia
/// @notice Unified, production-shaped deployment of the FULL Knomosis L1
///         contract suite to a public testnet (Sepolia, chainid 11155111) or
///         mainnet.  Unlike the F.3 `TestnetAcceptance.s.sol` (which uses the
///         `test/utils/Deployer` CREATE3 *bundler* — a 42 KB harness that
///         exceeds EIP-170 and needs `--disable-code-size-limit`), this
///         script deploys every contract as its OWN transaction via
///         plain-nonce CREATE prediction, so it works against a real RPC with
///         no code-size accommodation (every production contract is under the
///         24 576-byte cap — the largest, `KnomosisBridge`, is 17 195 B).
///
///         It emits a machine-readable JSON manifest
///         (`deployments/<network>.json`) that the L2 daemon stack
///         (`knomosis-l1`), the gateway, and the Licio client consume — closing the
///         `docs/testnet_readiness.md` §3 "no addresses manifest" gap.
///
///         Run (dry-run / in-memory simulation, writes the manifest with the
///         simulated addresses):
///         ```bash
///         forge script script/DeploySepolia.s.sol
///         ```
///         Real Sepolia broadcast + Etherscan source-verification:
///         ```bash
///         SEPOLIA_RPC_URL=... ETHERSCAN_API_KEY=... \
///         KNOMOSIS_ATTESTOR=0x... KNOMOSIS_SEQUENCER=0x... \
///         forge script script/DeploySepolia.s.sol \
///             --rpc-url sepolia --broadcast --verify --slow \
///             --private-key $PRIVATE_KEY
///         ```
///
///         See `docs/sepolia_deployment_runbook.md` for the full operator
///         procedure and `docs/deployment_parameters.md` for parameter sizing.
///
/// @dev    Deploy order (LOAD-BEARING — plain-nonce CREATE prediction binds
///         each address to a specific broadcaster nonce; nothing may deploy
///         between a prediction and the matching `new`):
///           Cluster A (bridge core; a 3-way immutable cycle broken by
///           prediction): IdentityRegistry, Bridge, DisputeVerifier(v1),
///           SequencerStake, [AmmDisasterRecoveryMultisig only when a
///           FUNCTIONAL AMM is configured], [the BOLD circuit-breaker and
///           BOLD-admin `KnomosisRoleMultisig`s only when BOLD is enabled];
///           then `assertConsistent()`.
///           Cluster B (actions and roots on L1): StepVMRoot, Admission,
///           BlobActionSource, Inbox (which names the claim chain and the
///           sequencers' bond, so both addresses are predicted),
///           SequencerBond, Refuter, ClaimChain.
///         Each reversible emergency role (BOLD circuit breaker, BOLD
///         admin) is an M-of-N `KnomosisRoleMultisig`, never a
///         single key (BF.3; `docs/TRUST_MODEL.md` "Operators and keys").
///         The recovery contract `KnomosisMigration` is NOT a genesis
///         contract: `bridge.migration()` is `address(0)` at v1 genesis.
contract DeploySepolia is Script {
    /// @notice Burn sink for the slash-burn remainder (mirrors the F.3
    ///         `TestnetAcceptance` / `Deployer` convention).
    address internal constant BURN_ADDRESS = address(0xdEaD);

    // ---- Dry-run placeholder actors (NEVER used on a real broadcast: the
    //      operator supplies real addresses via env; these only let a bare
    //      `forge script` in-memory simulation run with zero env). ----
    address internal constant PLACEHOLDER_ATTESTOR = address(0xA11A5);
    address internal constant PLACEHOLDER_SEQUENCER = address(0x5E9);
    address internal constant PLACEHOLDER_ADJUDICATOR = address(0xAD30);
    address internal constant PLACEHOLDER_BOLD_BREAKER_SIGNER = address(0xB12E6);
    address internal constant PLACEHOLDER_BOLD_ADMIN_SIGNER = address(0xAD814);
    address internal constant PLACEHOLDER_MULTISIG_SIGNER = address(0xD801);

    /// @notice Every deployment-shaping parameter, resolved from the
    ///         environment (or a testnet-sane default) by `_readConfig`.
    struct DeployConfig {
        bytes32 versionTag;
        // Cluster-A actors.
        address attestor;
        address sequencer;
        address[] adjudicators;
        uint8 quorum;
        // Bridge windows + economics.
        uint64 disputeWindowBlocks;
        uint64 maxRedemptionWindowBlocks;
        uint64 maxAttestationStaleBlocks;
        uint64 cooldownBlocks;
        uint256 tvlCap;
        uint16 minFeeBps;
        uint16 maxFeeBps;
        // BOLD + AMM.  `boldToken == address(0)` opts OUT of BOLD (ETH-only).
        address boldToken;
        uint256 boldTvlCap;
        // The two BOLD roles are each held by a `KnomosisRoleMultisig`.
        RoleQuorum boldBreaker;
        RoleQuorum boldAdmin;
        bool enableLiquityAutoTrigger;
        uint16 ammSeedRatioBps;
        address[] ammMultisigSigners;
        uint256 ammMultisigThreshold;
        // Sequencer stake.
        uint256 slashRatioBps;
        /// @dev Wei a challenger posts to `KnomosisDisputeVerifier.fileDispute`,
        ///      refunded on UPHELD and forfeited to the sequencer on
        ///      REJECTED.  An open dispute locks the sequencer's whole
        ///      stake, so this is what prices the griefing vector that
        ///      permissionless filing would otherwise open.
        uint256 verifierChallengerBond;
        // The claim chain: the bond that covers a claimant's claims, and the
        // state root of the ledger before its first action.
        uint256 claimBond;
        bytes32 genesisStateCommit;
        // Manifest output path.
        string outPath;
        string network;
        // PT.2: the L2 deployment's authority policy as its canonical
        // `PolicyTable` encoding, and that table's commitment.
        bytes policyTable;
        bytes32 policyTableHash;
    }

    /// @notice The signer set and threshold of one role multisig.
    struct RoleQuorum {
        address[] signers;
        uint256 threshold;
        /// @dev Whether the signers came from the explicit env list (a real
        ///      broadcast requires it) rather than the keyless derivation.
        bool explicitSigners;
    }

    /// @notice The deployed contract addresses + derived identifiers.
    struct Deployed {
        address registry;
        address bridge;
        address disputeVerifier;
        address sequencerStake;
        address ammMultisig; // address(0) when no functional AMM
        address boldBreakerMultisig; // address(0) when BOLD is disabled
        address boldAdminMultisig; // address(0) when BOLD is disabled
        address stepVM;
        address admission;
        address actionSource;
        address inbox;
        address sequencerBond;
        address refuter;
        address claimChain;
        bytes32 deploymentId;
        bool boldEnabled;
    }

    /// @notice Entry point: read config from the environment and deploy.
    function run() external virtual {
        _deployAll(_readConfig());
    }

    // ------------------------------------------------------------------
    // Config
    // ------------------------------------------------------------------

    /// @notice Resolve the full deployment config from the environment.
    ///         Every value has a testnet-sane default via `vm.envOr`, so a
    ///         bare `forge script` in-memory simulation runs with zero env;
    ///         a real broadcast supplies the production actor addresses.
    function _readConfig() internal view returns (DeployConfig memory cfg) {
        cfg.versionTag = vm.envOr("KNOMOSIS_VERSION_TAG", keccak256("knomosis-sepolia-v1"));

        cfg.attestor = vm.envOr("KNOMOSIS_ATTESTOR", PLACEHOLDER_ATTESTOR);
        cfg.sequencer = vm.envOr("KNOMOSIS_SEQUENCER", PLACEHOLDER_SEQUENCER);

        // Adjudicator set.  A REAL (value-bearing) deployment MUST supply an
        // explicit, distinct, independently-custodied set via
        // `KNOMOSIS_ADJUDICATORS` (a comma-separated address list) — it takes
        // precedence.  The `KNOMOSIS_ADJUDICATOR` base + `_COUNT` derivation is
        // a SEQUENTIAL-PLACEHOLDER fallback (base, base+1, ... — addresses with
        // no known private keys) for in-memory dry-runs / tests ONLY; it must
        // never be used for a deployment that adjudicates real disputes.
        address[] memory adjSet = vm.envOr("KNOMOSIS_ADJUDICATORS", ",", new address[](0));
        // Whether the operator EXPLICITLY supplied the plural committee list.  The
        // `KNOMOSIS_ADJUDICATOR`/`_COUNT` fallback below derives sequential
        // `base+i` addresses with NO known private keys (test / dry-run only, even
        // for a non-placeholder base), so a real broadcast must require the
        // explicit list — enforced by the ScriptBroadcast gate at the end of this
        // function.
        bool adjExplicit = adjSet.length > 0;
        if (adjSet.length == 0) {
            address adjBase = vm.envOr("KNOMOSIS_ADJUDICATOR", PLACEHOLDER_ADJUDICATOR);
            uint256 adjCount = vm.envOr("KNOMOSIS_ADJUDICATOR_COUNT", uint256(3));
            adjSet = _deriveSet(adjBase, adjCount);
        }
        uint256 adjQuorum = vm.envOr("KNOMOSIS_ADJUDICATOR_QUORUM", adjSet.length);
        // Validate BEFORE the uint8 narrowing so a mis-sized value fails fast
        // with a clear message instead of silently truncating mod 256 (e.g.
        // count/quorum 256 -> 0, which would revert QuorumThresholdOutOfRange
        // and brick the deploy, or 260 -> a weaker-than-intended 4-of-N quorum).
        require(adjSet.length >= 1 && adjSet.length <= 255, "adjudicator count must be 1..255");
        // Reject duplicates: the dispute verifiers collapse duplicate
        // adjudicators into distinct membership entries, so a duplicate (a
        // simple typo in the list) would drop the effective committee size
        // below `adjQuorum` and make disputes unfinalizable in a value-bearing
        // deployment.  Check BEFORE defaulting/validating the quorum.
        _requireDistinctNonZero(adjSet, "adjudicator");
        require(adjQuorum >= 1 && adjQuorum <= adjSet.length, "adjudicator quorum out of range");
        // `adjQuorum <= adjSet.length <= 255` is enforced above, so the uint8
        // narrowing cannot truncate.
        // forge-lint: disable-next-line(unsafe-typecast)
        cfg.quorum = uint8(adjQuorum);
        cfg.adjudicators = adjSet;

        cfg.disputeWindowBlocks = uint64(vm.envOr("KNOMOSIS_DISPUTE_WINDOW", uint256(50_400)));
        cfg.maxRedemptionWindowBlocks = uint64(vm.envOr("KNOMOSIS_MAX_REDEMPTION", uint256(36_000)));
        cfg.maxAttestationStaleBlocks = uint64(vm.envOr("KNOMOSIS_ATTEST_STALE", uint256(7_200)));
        cfg.cooldownBlocks = uint64(vm.envOr("KNOMOSIS_COOLDOWN", uint256(7_200)));
        cfg.tvlCap = vm.envOr("KNOMOSIS_TVL_CAP", uint256(100_000 ether));
        cfg.minFeeBps = uint16(vm.envOr("KNOMOSIS_MIN_FEE_BPS", uint256(0)));
        cfg.maxFeeBps = uint16(vm.envOr("KNOMOSIS_MAX_FEE_BPS", uint256(5_000)));

        // BOLD + AMM.  Unset KNOMOSIS_BOLD_TOKEN => ETH-only (address(0)).
        cfg.boldToken = vm.envOr("KNOMOSIS_BOLD_TOKEN", address(0));
        cfg.boldTvlCap = vm.envOr("KNOMOSIS_BOLD_TVL_CAP", cfg.tvlCap);
        cfg.boldBreaker = _readRoleQuorum("KNOMOSIS_BOLD_BREAKER", PLACEHOLDER_BOLD_BREAKER_SIGNER);
        cfg.boldAdmin = _readRoleQuorum("KNOMOSIS_BOLD_ADMIN", PLACEHOLDER_BOLD_ADMIN_SIGNER);
        cfg.enableLiquityAutoTrigger = vm.envOr("KNOMOSIS_ENABLE_LIQUITY_AUTOTRIGGER", false);
        cfg.ammSeedRatioBps = uint16(vm.envOr("KNOMOSIS_AMM_SEED_RATIO_BPS", uint256(0)));

        // AMM disaster-recovery multisig signers.  As with the adjudicators, a
        // REAL deployment MUST supply an explicit, distinct, independently-
        // custodied set via `KNOMOSIS_AMM_MULTISIG_SIGNERS` (comma-separated) —
        // it takes precedence.  A 3-of-N kill switch whose signers are
        // sequential `base+i` placeholders has no controlling keys and can
        // never be fired, so the base + `_COUNT` derivation is a dry-run / test
        // fallback ONLY.  (The multisig constructor still enforces distinctness,
        // non-zero, not-bridge/self, and threshold >= MIN_DISABLE_THRESHOLD.)
        address[] memory sigSet =
            vm.envOr("KNOMOSIS_AMM_MULTISIG_SIGNERS", ",", new address[](0));
        // As with the adjudicators, the `KNOMOSIS_AMM_MULTISIG_SIGNER`/`_COUNT`
        // fallback derives keyless `base+i` placeholders, so a real broadcast must
        // require the explicit plural list (ScriptBroadcast gate below).
        bool sigExplicit = sigSet.length > 0;
        if (sigSet.length == 0) {
            address sigBase = vm.envOr("KNOMOSIS_AMM_MULTISIG_SIGNER", PLACEHOLDER_MULTISIG_SIGNER);
            uint256 sigCount = vm.envOr("KNOMOSIS_AMM_MULTISIG_COUNT", uint256(5));
            sigSet = _deriveSet(sigBase, sigCount);
        }
        // Reject duplicate signers here for a clear, early error (the multisig
        // constructor also enforces distinctness, but this names the offending
        // set at config time rather than reverting deep in the deploy).
        _requireDistinctNonZero(sigSet, "AMM multisig signer");
        cfg.ammMultisigThreshold = vm.envOr("KNOMOSIS_AMM_MULTISIG_THRESHOLD", uint256(3));
        cfg.ammMultisigSigners = sigSet;

        // When the AMM (and thus its disaster-recovery multisig) will actually be
        // deployed, mirror the multisig constructor's threshold / signer-count
        // bounds HERE — in the config pass, before any `vm.startBroadcast()` — so an
        // operator typo (threshold below the 3-of-N floor, threshold above the
        // signer count, or a signer set over the cap) fails preflight instead of
        // reverting mid-broadcast, after the registry / bridge / verifier / stake
        // contracts are already on-chain (wasted gas + an orphaned partial
        // deployment on the direct `make deploy-sepolia` path).  This condition
        // mirrors `functionalAmm` in `_deployAll`.  The constructor still re-checks
        // these (plus non-zero / not-bridge / not-self, which need the deployed
        // addresses), so this is a fail-fast, not a replacement — and remains the
        // authority if the constants below ever drift.  The bounds are the
        // `KnomosisAmmDisasterRecoveryMultisig` constants `MIN_DISABLE_THRESHOLD`
        // (3) and `MAX_SIGNERS` (32), inlined because Solidity does not expose a
        // contract's `public constant` through the type name.
        uint256 minDisableThreshold = 3; // KnomosisAmmDisasterRecoveryMultisig.MIN_DISABLE_THRESHOLD
        uint256 maxSigners = 32; // KnomosisAmmDisasterRecoveryMultisig.MAX_SIGNERS
        if (cfg.boldToken != address(0) && cfg.ammSeedRatioBps > 0) {
            require(
                cfg.ammMultisigThreshold >= minDisableThreshold,
                "AMM multisig threshold below the 3-of-N floor (MIN_DISABLE_THRESHOLD)"
            );
            require(
                cfg.ammMultisigThreshold <= sigSet.length,
                "AMM multisig threshold exceeds the signer count"
            );
            require(sigSet.length <= maxSigners, "AMM multisig signer count exceeds MAX_SIGNERS (32)");
        }

        cfg.slashRatioBps = vm.envOr("KNOMOSIS_SLASH_BPS", uint256(5_000));

        cfg.verifierChallengerBond =
            vm.envOr("KNOMOSIS_VERIFIER_CHALLENGER_BOND", uint256(0.05 ether));

        // `docs/planning/refutation_protocol_design.md` derives the default.
        cfg.claimBond = vm.envOr("KNOMOSIS_CLAIM_BOND", uint256(17 ether));
        // REQUIRED: `commitExtendedState` of the ledger's genesis state.  Its
        // last byte is 1 if that has one cell, such as a single key, and 2 if
        // it has more.  A genesis with no key is refused here, and so is what
        // the claim chain would refuse, before anything is deployed.
        cfg.genesisStateCommit = vm.envBytes32("KNOMOSIS_GENESIS_STATE_COMMIT");
        uint8 kind = uint8(uint256(cfg.genesisStateCommit));
        require(
            kind == 1 || kind == 2,
            "KNOMOSIS_GENESIS_STATE_COMMIT is not the root of a state (its last byte must be 01 or 02)"
        );

        // PT.2: the L2's authority policy, REQUIRED like the genesis
        // commit (a deployment must say what it admits).  Print it with
        // `knomosis policy-table` under the same genesis flags the L2
        // host runs with.  `_deployAll` decodes it before broadcasting,
        // so a malformed or non-canonical table fails before anything is
        // deployed, and its commitment goes in the manifest the L2 stack
        // checks at start.
        cfg.policyTable = vm.envBytes("KNOMOSIS_POLICY_TABLE");

        cfg.network = _networkName(block.chainid);
        cfg.outPath = vm.envOr(
            "KNOMOSIS_MANIFEST_OUT", string.concat("deployments/", cfg.network, ".json")
        );

        // ------------------------------------------------------------------
        // Real-broadcast safety gate.  On a live `forge script --broadcast`
        // ONLY — `vm.isContext` keeps this inert during `forge test` and
        // non-broadcast dry-runs, which legitimately run on the in-memory
        // placeholder defaults — every production actor and every env integer
        // must be EXPLICITLY and validly supplied.  This guards the documented
        // direct `make deploy-sepolia` path, which bypasses the launch wrapper's
        // env validation.  It runs here in `_readConfig`, BEFORE any
        // `vm.startBroadcast()`, so a bad config reverts with ZERO gas instead
        // of half-deploying real contracts that are then permanently unusable
        // (placeholder actors have no controlled keys; a silently-narrowed knob
        // deploys the wrong value).
        if (vm.isContext(VmSafe.ForgeContext.ScriptBroadcast)) {
            // (1) Production actors / committees must not be the in-memory
            //     placeholder sentinels (an omitted env var).
            require(
                cfg.attestor != PLACEHOLDER_ATTESTOR,
                "KNOMOSIS_ATTESTOR is the placeholder (unset) on a real broadcast"
            );
            require(
                cfg.sequencer != PLACEHOLDER_SEQUENCER,
                "KNOMOSIS_SEQUENCER is the placeholder (unset) on a real broadcast"
            );
            // A zero core actor slips past the sentinels above (they are all
            // non-zero), yet reverts a constructor mid-broadcast — attestor via
            // KnomosisBridge `NotAttestor`, sequencer via KnomosisSequencerStake
            // `ZeroAddress` — after earlier contracts are already live.  Reject them here so the
            // typo costs zero gas.
            require(
                cfg.attestor != address(0),
                "KNOMOSIS_ATTESTOR is the zero address on a real broadcast"
            );
            require(
                cfg.sequencer != address(0),
                "KNOMOSIS_SEQUENCER is the zero address on a real broadcast"
            );
            // The adjudicator committee must be the operator's EXPLICIT list, not
            // the `base+i` derivation — which is keyless test-only even for a
            // non-placeholder base, so a derived committee makes disputes
            // permanently unfinalizable (the verifier's quorum expects signatures
            // from addresses with no known keys).
            require(
                adjExplicit,
                "KNOMOSIS_ADJUDICATORS (explicit committee list) is required on a real broadcast: the base+i derivation is keyless test-only"
            );
            // The BOLD roles deploy only on a BOLD-enabled deployment.  Each
            // must name an EXPLICIT signer set: the base+i derivation is
            // keyless, so a derived quorum could never act.  The retired
            // single-key variables are refused rather than ignored, so an
            // operator who still sets one learns it is gone.
            require(
                !vm.envExists("KNOMOSIS_BOLD_CIRCUIT_BREAKER") && !vm.envExists("KNOMOSIS_BOLD_ADMIN"),
                "KNOMOSIS_BOLD_CIRCUIT_BREAKER / KNOMOSIS_BOLD_ADMIN are retired: the BOLD roles are KnomosisRoleMultisigs (set KNOMOSIS_BOLD_BREAKER_SIGNERS / KNOMOSIS_BOLD_ADMIN_SIGNERS)"
            );
            if (cfg.boldToken != address(0)) {
                _requireRoleQuorumForBroadcast(cfg.boldBreaker, "KNOMOSIS_BOLD_BREAKER");
                _requireRoleQuorumForBroadcast(cfg.boldAdmin, "KNOMOSIS_BOLD_ADMIN");
                // Mirror the bridge's `BoldTvlCapExceedsGlobal`: the per-BOLD
                // sub-cap must not exceed the global TVL ceiling.  Both are
                // uint256 (no width narrowing), so compare the cfg values
                // directly.  `boldTvlCap` defaults to `tvlCap` when unset, so an
                // omitted knob passes (equal).
                require(
                    cfg.boldTvlCap <= cfg.tvlCap,
                    "KNOMOSIS_BOLD_TVL_CAP exceeds KNOMOSIS_TVL_CAP (bridge BoldTvlCapExceedsGlobal) on a real BOLD broadcast"
                );
            }
            // functionalAmm (mirrors `_deployAll`): the multisig is deployed only
            // when a BOLD leg + a non-zero seed ratio are both present.  Its
            // signer set must likewise be the EXPLICIT list, else the AMM kill
            // switch is controlled by keyless `base+i` derivations and can never
            // be fired after a value-bearing deploy.
            if (cfg.boldToken != address(0) && cfg.ammSeedRatioBps > 0) {
                require(
                    sigExplicit,
                    "KNOMOSIS_AMM_MULTISIG_SIGNERS (explicit signer set) is required on a real broadcast: the base+i derivation is keyless test-only"
                );
            }

            // (2) Env integers must fit their on-chain field width.  An oversized
            //     decimal silently narrows on the `uintN(...)` cast (e.g. a value
            //     of 2^64 + 500 becomes `uint16(500)`) and would otherwise deploy
            //     the wrong value with no error.  Reading the raw `uint256`
            //     (default 0, which always fits) makes an unset knob a no-op.
            _requireEnvFits("KNOMOSIS_AMM_SEED_RATIO_BPS", type(uint16).max);
            _requireEnvFits("KNOMOSIS_MIN_FEE_BPS", type(uint16).max);
            _requireEnvFits("KNOMOSIS_MAX_FEE_BPS", type(uint16).max);
            _requireEnvFits("KNOMOSIS_DISPUTE_WINDOW", type(uint64).max);
            _requireEnvFits("KNOMOSIS_MAX_REDEMPTION", type(uint64).max);
            _requireEnvFits("KNOMOSIS_ATTEST_STALE", type(uint64).max);
            _requireEnvFits("KNOMOSIS_COOLDOWN", type(uint64).max);

            // (3) Env values that FIT their field width but violate a downstream
            //     constructor bound.  Each reverts a specific constructor
            //     mid-broadcast — after earlier contracts are already live —
            //     leaving an orphaned partial deployment.  Mirror the bounds here
            //     so a value-bearing typo fails with zero gas.  The width checks
            //     above ran first, so every `cfg.*` below equals its true env
            //     value (nothing wrapped).  The `5000` / `8000` / `10000`
            //     literals mirror KnomosisBridge.MAX_FEE_BPS_CAP /
            //     MAX_AMM_SEED_RATIO_BPS and KnomosisSequencerStake's 10_000
            //     slash ceiling — a contract `public constant` is not reachable
            //     as `Contract.CONST` from a script, so the values are inlined
            //     with this cross-reference.
            //   Bridge economic bounds:
            require(
                cfg.minFeeBps <= cfg.maxFeeBps,
                "KNOMOSIS_MIN_FEE_BPS exceeds KNOMOSIS_MAX_FEE_BPS (bridge MinFeeBpsExceedsMax) on a real broadcast"
            );
            require(
                cfg.maxFeeBps <= 5000,
                "KNOMOSIS_MAX_FEE_BPS exceeds MAX_FEE_BPS_CAP=5000 (bridge MaxFeeBpsExceedsCap) on a real broadcast"
            );
            require(
                cfg.ammSeedRatioBps <= 8000,
                "KNOMOSIS_AMM_SEED_RATIO_BPS exceeds MAX_AMM_SEED_RATIO_BPS=8000 (bridge AmmSeedRatioExceedsMax) on a real broadcast"
            );
            //   Bridge window topology (dispute window must dominate; neither the
            //   dispute window nor the attestation-staleness window may be zero):
            require(
                cfg.disputeWindowBlocks >= cfg.maxRedemptionWindowBlocks,
                "KNOMOSIS_DISPUTE_WINDOW < KNOMOSIS_MAX_REDEMPTION (bridge InvariantViolation_DisputeWindowVsRedemption) on a real broadcast"
            );
            require(
                cfg.disputeWindowBlocks > 0,
                "KNOMOSIS_DISPUTE_WINDOW is zero (bridge ZeroDisputeWindow) on a real broadcast"
            );
            require(
                cfg.maxAttestationStaleBlocks > 0,
                "KNOMOSIS_ATTEST_STALE is zero (bridge ZeroMaxAttestationStaleBlocks) on a real broadcast"
            );
            //   Sequencer-stake bound:
            require(
                cfg.slashRatioBps <= 10_000,
                "KNOMOSIS_SLASH_BPS exceeds 10000 (stake SlashRatioOutOfRange) on a real broadcast"
            );
            //   Claims with no bond would cost a false claimant nothing.
            require(cfg.claimBond > 0, "KNOMOSIS_CLAIM_BOND is zero on a real broadcast");

            // (4) The manifest output path must live under `deployments/`, the
            //     only directory `foundry.toml` `fs_permissions` grants
            //     `vm.writeJson` write access to.  An absolute or escaping path
            //     would broadcast the whole deploy and THEN fail at
            //     `_writeManifest` (after `vm.stopBroadcast()`), leaving live
            //     contracts with no manifest.  Reject it before any broadcast.
            _requireManifestUnderDeployments(cfg.outPath);
        }
    }

    /// @notice Revert unless `outPath` is a relative path under the
    ///         `deployments/` directory that `foundry.toml` `fs_permissions`
    ///         grants `vm.writeJson` write access to.  Rejects an absolute path
    ///         (leading `/`), a path not prefixed with `deployments/`, and any
    ///         `..` path-escape.  Guards the direct `make deploy-sepolia` path so
    ///         a mis-set `KNOMOSIS_MANIFEST_OUT` fails BEFORE broadcasting rather
    ///         than after `vm.stopBroadcast()` when the manifest write reverts.
    function _requireManifestUnderDeployments(string memory outPath) internal pure {
        bytes memory p = bytes(outPath);
        bytes memory prefix = bytes("deployments/");
        require(
            p.length > prefix.length,
            "KNOMOSIS_MANIFEST_OUT must be a relative path under deployments/ (foundry.toml fs_permissions)"
        );
        for (uint256 i = 0; i < prefix.length; ++i) {
            require(
                p[i] == prefix[i],
                "KNOMOSIS_MANIFEST_OUT must be under deployments/ (foundry.toml fs_permissions restricts vm.writeJson)"
            );
        }
        // Reject any "../" path-escape out of the permitted directory.
        for (uint256 i = 0; i + 1 < p.length; ++i) {
            require(
                !(p[i] == 0x2e && p[i + 1] == 0x2e),
                "KNOMOSIS_MANIFEST_OUT must not contain '..' (path escape out of deployments/)"
            );
        }
    }

    /// @notice On a real broadcast, revert if the decimal env value at `key`
    ///         exceeds `max` — i.e. it would silently narrow when cast to its
    ///         on-chain field width (`uint16` / `uint64`).  Reads the
    ///         raw `uint256` with a `0` default (which always fits), so an unset
    ///         knob is a no-op while a set-but-oversized one fails fast, before
    ///         any broadcast.
    function _requireEnvFits(string memory key, uint256 max) internal view {
        require(
            vm.envOr(key, uint256(0)) <= max,
            string.concat(key, " exceeds its on-chain field width (would silently narrow)")
        );
    }

    /// @notice Derive `count` distinct addresses from a base (base, base+1,
    ///         ...).  Mirrors the F.3 `TestnetAcceptance` adjudicator
    ///         convention.  These are SEQUENTIAL PLACEHOLDERS with no known
    ///         private keys — for in-memory dry-runs / tests ONLY.  A real
    ///         deployment supplies an explicit, independently-custodied set via
    ///         `KNOMOSIS_ADJUDICATORS` / `KNOMOSIS_AMM_MULTISIG_SIGNERS`
    ///         (comma-separated lists that take precedence), per
    ///         `docs/deployment_parameters.md`.
    function _deriveSet(address base, uint256 count) internal pure returns (address[] memory set) {
        set = new address[](count);
        for (uint256 i = 0; i < count; ++i) {
            // `i < count` (a small committee size), so the uint160 narrowing
            // of the loop index can never truncate a meaningful value.
            // forge-lint: disable-next-line(unsafe-typecast)
            set[i] = address(uint160(base) + uint160(i));
        }
    }

    /// @notice Revert if `set` contains a duplicate OR a zero address.  A
    ///         value-bearing committee / signer set with a duplicate would have
    ///         a smaller *effective* (distinct) size than `set.length` once the
    ///         downstream contracts de-duplicate it, silently invalidating a
    ///         quorum / threshold keyed to the raw length.  A zero entry is
    ///         likewise rejected here: the verifier / multisig constructors do
    ///         reject `address(0)`, but only from inside `_deployAll` AFTER
    ///         `vm.startBroadcast()` has already deployed earlier contracts — so
    ///         a typo on the documented direct `make deploy-sepolia` path would
    ///         spend gas and leave an orphaned partial deployment.  Catching it
    ///         in this config pass fails BEFORE any broadcast.  O(n^2), fine for
    ///         a small set (<= 255).  `_deriveSet` output is distinct + non-zero
    ///         by construction; this guards the operator-supplied explicit lists.
    function _requireDistinctNonZero(address[] memory set, string memory label) internal pure {
        for (uint256 i = 0; i < set.length; ++i) {
            require(set[i] != address(0), string.concat("zero ", label, " address"));
            for (uint256 j = i + 1; j < set.length; ++j) {
                require(set[i] != set[j], string.concat("duplicate ", label, " address"));
            }
        }
    }

    /// @notice Read one role multisig's quorum from `<prefix>_SIGNERS`
    ///         (comma-separated) and `<prefix>_THRESHOLD` (default 2).  An
    ///         unset signer list falls back to three keyless `base+i`
    ///         placeholders, which only a dry run may use
    ///         (`_requireRoleQuorumForBroadcast`).  The bounds mirror the
    ///         `KnomosisRoleMultisig` constructor (`MIN_THRESHOLD` 2,
    ///         `MAX_SIGNERS` 32), checked here so a typo fails before any
    ///         broadcast rather than mid-deployment.
    function _readRoleQuorum(string memory prefix, address placeholderBase)
        internal
        view
        returns (RoleQuorum memory q)
    {
        string memory label = string.concat(prefix, "_SIGNERS");
        q.signers = vm.envOr(label, ",", new address[](0));
        q.explicitSigners = q.signers.length > 0;
        if (!q.explicitSigners) q.signers = _deriveSet(placeholderBase, 3);
        _requireDistinctNonZero(q.signers, label);
        q.threshold = vm.envOr(string.concat(prefix, "_THRESHOLD"), uint256(2));
        require(q.threshold >= 2, string.concat(prefix, "_THRESHOLD is below 2: one key is the single-key role BF.3 replaces"));
        require(q.threshold <= q.signers.length, string.concat(prefix, "_THRESHOLD exceeds the signer count"));
        require(q.signers.length <= 32, string.concat(label, " exceeds KnomosisRoleMultisig.MAX_SIGNERS (32)"));
    }

    /// @notice A real broadcast requires the explicit signer list.
    function _requireRoleQuorumForBroadcast(RoleQuorum memory q, string memory prefix) internal pure {
        require(
            q.explicitSigners,
            string.concat(prefix, "_SIGNERS (explicit signer set) is required on a real broadcast: the base+i derivation is keyless test-only")
        );
    }

    /// @notice Deploy the `KnomosisRoleMultisig` for one role and check it
    ///         landed at the address the target already pinned.
    function _deployRoleMultisig(
        address target,
        bytes4[] memory selectors,
        RoleQuorum memory q,
        address predicted,
        string memory what
    ) internal returns (address) {
        KnomosisRoleMultisig m = new KnomosisRoleMultisig(target, selectors, q.signers, q.threshold);
        require(address(m) == predicted, string.concat(what, " multisig prediction mismatch"));
        return address(m);
    }

    function _networkName(uint256 id) internal pure returns (string memory) {
        if (id == 1) return "mainnet";
        if (id == 11_155_111) return "sepolia";
        if (id == 17_000) return "holesky";
        if (id == 31_337) return "anvil";
        return string.concat("chain-", vm.toString(id));
    }

    // ------------------------------------------------------------------
    // Deploy
    // ------------------------------------------------------------------

    /// @notice Deploy the full suite, verify the post-deploy invariants, and
    ///         emit the manifest.  Shared by `run()` and the local-devnet
    ///         wrapper `DeploySepoliaLocal`.
    function _deployAll(DeployConfig memory cfg) internal returns (Deployed memory d) {
        // PT.2: decode the policy table (reverting on a malformed or
        // non-canonical one) and commit to it, in simulation, before any
        // broadcast.
        cfg.policyTableHash = new PolicyTableChecker().commitment(cfg.policyTable);

        // A FUNCTIONAL AMM requires BOTH a BOLD leg and a non-zero seed ratio;
        // only then is the disaster-recovery multisig deployed + wired.
        bool functionalAmm = cfg.boldToken != address(0) && cfg.ammSeedRatioBps > 0;

        // The Liquity auto-trigger reads mainnet-pinned TroveManager oracles,
        // which do not exist off-mainnet; force it OFF anywhere but mainnet so
        // the bridge constructor's `LiquityOracleHasNoCode` guard cannot brick
        // the deploy.
        bool autoTrigger = cfg.enableLiquityAutoTrigger;
        if (autoTrigger && block.chainid != 1) {
            console.log("WARNING: forcing enableLiquityAutoCircuitTrigger OFF (non-mainnet chain)");
            autoTrigger = false;
        }

        address deployer = msg.sender;
        console.log("=== DeploySepolia: start ===");
        console.log("network:", cfg.network);
        console.log("chainId:", block.chainid);
        console.log("deployer:", deployer);
        console.log("BOLD enabled:", cfg.boldToken != address(0));
        console.log("functional AMM:", functionalAmm);

        vm.startBroadcast();

        // ---------------- Cluster A (bridge core) ----------------
        KnomosisIdentityRegistry registry = new KnomosisIdentityRegistry(cfg.versionTag);

        uint64 nA = vm.getNonce(deployer);
        address predB = vm.computeCreateAddress(deployer, nA);
        address predV = vm.computeCreateAddress(deployer, nA + 1);
        address predS = vm.computeCreateAddress(deployer, nA + 2);
        address predM = functionalAmm ? vm.computeCreateAddress(deployer, nA + 3) : address(0);
        // The BOLD role multisigs follow the AMM multisig (when present).
        bool boldEnabled = cfg.boldToken != address(0);
        uint64 nBoldRoles = nA + (functionalAmm ? 4 : 3);
        address predBoldBreaker =
            boldEnabled ? vm.computeCreateAddress(deployer, nBoldRoles) : address(0);
        address predBoldAdmin =
            boldEnabled ? vm.computeCreateAddress(deployer, nBoldRoles + 1) : address(0);
        // The step verifier, the admission check and the blob reader come
        // between the last of these and the inbox.
        address predInbox =
            vm.computeCreateAddress(deployer, nBoldRoles + (boldEnabled ? 2 : 0) + 3);
        KnomosisBridge bridge = new KnomosisBridge(
            KnomosisBridge.ConstructorArgs({
                knomosisVersionTag: cfg.versionTag,
                attestor: cfg.attestor,
                disputeVerifier: predV,
                sequencerStake: predS,
                migration: address(0),
                disputeWindowBlocks: cfg.disputeWindowBlocks,
                maxRedemptionWindowBlocks: cfg.maxRedemptionWindowBlocks,
                maxAttestationStaleBlocks: cfg.maxAttestationStaleBlocks,
                cooldownBlocks: cfg.cooldownBlocks,
                tvlCap: cfg.tvlCap,
                inbox: KnomosisInbox(predInbox),
                minFeeBps: cfg.minFeeBps,
                maxFeeBps: cfg.maxFeeBps,
                boldTokenAddress: cfg.boldToken,
                boldTvlCap: cfg.boldTvlCap,
                boldCircuitBreaker: predBoldBreaker,
                boldAdmin: predBoldAdmin,
                enableLiquityAutoCircuitTrigger: autoTrigger,
                ammSeedRatioBps: cfg.ammSeedRatioBps,
                ammDisasterRecovery: predM,
                erc20ResourceIds: new uint64[](0),
                erc20TokenAddrs: new address[](0)
            })
        );
        require(address(bridge) == predB, "bridge prediction mismatch");

        KnomosisDisputeVerifier verifier = new KnomosisDisputeVerifier(
            KnomosisDisputeVerifier.ConstructorArgs({
                knomosisVersionTag: cfg.versionTag,
                bridge: predB,
                sequencerStake: predS,
                migration: address(0),
                quorumThreshold: cfg.quorum,
                approvedAdjudicators: cfg.adjudicators,
                challengerBond: cfg.verifierChallengerBond
            })
        );
        require(address(verifier) == predV, "verifier prediction mismatch");

        KnomosisSequencerStake stake = new KnomosisSequencerStake(
            cfg.versionTag,
            cfg.sequencer,
            predV,
            predB,
            cfg.slashRatioBps,
            cfg.disputeWindowBlocks,
            BURN_ADDRESS
        );
        require(address(stake) == predS, "stake prediction mismatch");

        if (functionalAmm) {
            KnomosisAmmDisasterRecoveryMultisig m = new KnomosisAmmDisasterRecoveryMultisig(
                predB, cfg.ammMultisigSigners, cfg.ammMultisigThreshold
            );
            require(address(m) == predM, "multisig prediction mismatch");
            d.ammMultisig = address(m);
        }

        // BF.3: the two BOLD roles, each an M-of-N role multisig confined to
        // its own bridge functions.
        if (boldEnabled) {
            bytes4[] memory breakerSel = new bytes4[](2);
            breakerSel[0] = KnomosisBridge.closeBoldCircuit.selector;
            breakerSel[1] = KnomosisBridge.openBoldCircuit.selector;
            d.boldBreakerMultisig = _deployRoleMultisig(
                address(bridge), breakerSel, cfg.boldBreaker, predBoldBreaker, "BOLD breaker"
            );
            bytes4[] memory adminSel = new bytes4[](1);
            adminSel[0] = KnomosisBridge.setBoldTvlCap.selector;
            d.boldAdminMultisig = _deployRoleMultisig(
                address(bridge), adminSel, cfg.boldAdmin, predBoldAdmin, "BOLD admin"
            );
            require(
                bridge.boldCircuitBreaker() == d.boldBreakerMultisig, "bridge BOLD breaker mismatch"
            );
            require(bridge.boldAdmin() == d.boldAdminMultisig, "bridge BOLD admin mismatch");
        }

        // Post-deploy invariants (the bidirectional-reference symmetry the
        // cyclic constructors deliberately defer).
        require(verifier.assertConsistent(), "verifier.assertConsistent failed");
        require(stake.assertConsistent(), "stake.assertConsistent failed");
        require(bridge.migration() == address(0), "bridge.migration must be 0 at genesis");

        bytes32 deploymentId =
            keccak256(abi.encode(block.chainid, address(bridge), cfg.versionTag));
        require(deploymentId == bridge.deploymentId(), "deploymentId mismatch vs bridge");

        // ---------------- Cluster B (actions and roots on L1) ----------------
        KnomosisStepVMRoot stepVM = new KnomosisStepVMRoot();
        stepVM.assertConsistent();
        KnomosisAdmission admission = new KnomosisAdmission(cfg.policyTableHash, deploymentId);
        BlobActionSource source = new BlobActionSource();

        // The inbox asks the claim chain whether posting is paused, and the
        // chain reads the inbox, so the inbox pins the chain's predicted address.
        // The same goes for the sequencers' bond, which says who may post.
        // The bridge records deposits in the inbox, and pinned its address.
        address predChain = vm.computeCreateAddress(deployer, vm.getNonce(deployer) + 3);
        address predSeats = vm.computeCreateAddress(deployer, vm.getNonce(deployer) + 1);
        KnomosisInbox inbox = new KnomosisInbox(
            IKnomosisClaimChain(predChain), ISequencerSeats(predSeats), address(bridge)
        );
        require(address(inbox) == predInbox, "inbox prediction mismatch");
        KnomosisSequencerBond seats = new KnomosisSequencerBond(inbox, source);
        require(address(seats) == predSeats, "sequencer bond prediction mismatch");
        KnomosisRefuter refuter = new KnomosisRefuter(inbox, source, admission, stepVM);
        KnomosisClaimChain chain =
            new KnomosisClaimChain(inbox, refuter, cfg.claimBond, cfg.genesisStateCommit);
        require(address(chain) == predChain, "claim chain prediction mismatch");

        vm.stopBroadcast();

        d.registry = address(registry);
        d.bridge = address(bridge);
        d.disputeVerifier = address(verifier);
        d.sequencerStake = address(stake);
        d.stepVM = address(stepVM);
        d.admission = address(admission);
        d.actionSource = address(source);
        d.inbox = address(inbox);
        d.sequencerBond = address(seats);
        d.refuter = address(refuter);
        d.claimChain = address(chain);
        d.deploymentId = deploymentId;
        d.boldEnabled = boldEnabled;

        _logSummary(d);
        _writeManifest(cfg, d);
    }

    // ------------------------------------------------------------------
    // Reporting
    // ------------------------------------------------------------------

    function _logSummary(Deployed memory d) internal pure {
        console.log("=== DeploySepolia: complete ===");
        console.log("deploymentId:", vm.toString(d.deploymentId));
        console.log("KnomosisIdentityRegistry:  ", d.registry);
        console.log("KnomosisBridge:            ", d.bridge);
        console.log("KnomosisDisputeVerifier:   ", d.disputeVerifier);
        console.log("KnomosisSequencerStake:    ", d.sequencerStake);
        console.log("KnomosisAmmDisasterRecovery:", d.ammMultisig);
        console.log("BOLD breaker multisig:     ", d.boldBreakerMultisig);
        console.log("BOLD admin multisig:       ", d.boldAdminMultisig);
        console.log("KnomosisStepVMRoot:        ", d.stepVM);
        console.log("KnomosisAdmission:         ", d.admission);
        console.log("BlobActionSource:          ", d.actionSource);
        console.log("KnomosisInbox:             ", d.inbox);
        console.log("KnomosisSequencerBond:     ", d.sequencerBond);
        console.log("KnomosisRefuter:           ", d.refuter);
        console.log("KnomosisClaimChain:        ", d.claimChain);
    }

    /// @notice Emit the machine-readable deployment manifest that the L2
    ///         daemons + gateway + Licio client consume.  Requires the
    ///         `deployments/` directory (`make deploy-sepolia` mkdir's it) and
    ///         the `fs_permissions` read-write entry in `foundry.toml`.
    function _writeManifest(DeployConfig memory cfg, Deployed memory d) internal {
        // Nested `contracts` object (the claim chain serialized LAST so its return value
        // is the full object).
        string memory c = "contracts";
        vm.serializeAddress(c, "KnomosisIdentityRegistry", d.registry);
        vm.serializeAddress(c, "KnomosisBridge", d.bridge);
        vm.serializeAddress(c, "KnomosisDisputeVerifier", d.disputeVerifier);
        vm.serializeAddress(c, "KnomosisSequencerStake", d.sequencerStake);
        vm.serializeAddress(c, "KnomosisStepVMRoot", d.stepVM);
        vm.serializeAddress(c, "KnomosisAdmission", d.admission);
        vm.serializeAddress(c, "BlobActionSource", d.actionSource);
        vm.serializeAddress(c, "KnomosisInbox", d.inbox);
        vm.serializeAddress(c, "KnomosisSequencerBond", d.sequencerBond);
        vm.serializeAddress(c, "KnomosisRefuter", d.refuter);
        if (d.ammMultisig != address(0)) {
            vm.serializeAddress(c, "KnomosisAmmDisasterRecoveryMultisig", d.ammMultisig);
        }
        if (d.boldEnabled) {
            vm.serializeAddress(c, "KnomosisBoldCircuitBreakerMultisig", d.boldBreakerMultisig);
            vm.serializeAddress(c, "KnomosisBoldAdminMultisig", d.boldAdminMultisig);
        }
        string memory contractsJson = vm.serializeAddress(c, "KnomosisClaimChain", d.claimChain);

        // Nested `actors` object.
        string memory a = "actors";
        vm.serializeAddress(a, "attestor", cfg.attestor);
        vm.serializeAddress(a, "sequencer", cfg.sequencer);
        // The role holders are read back OFF THE DEPLOYED CONTRACTS: an
        // immutable read cannot drift from what was constructed.
        vm.serializeAddress(a, "boldCircuitBreaker", KnomosisBridge(payable(d.bridge)).boldCircuitBreaker());
        string memory actorsJson =
            vm.serializeAddress(a, "boldAdmin", KnomosisBridge(payable(d.bridge)).boldAdmin());

        // Top-level manifest.
        string memory root = "manifest";
        vm.serializeString(root, "network", cfg.network);
        vm.serializeUint(root, "chainId", block.chainid);
        vm.serializeBytes32(root, "deploymentId", d.deploymentId);
        vm.serializeBytes32(root, "knomosisVersionTag", cfg.versionTag);
        vm.serializeUint(root, "deployedAtBlock", block.number);
        vm.serializeAddress(root, "deployer", msg.sender);
        vm.serializeBool(root, "boldEnabled", d.boldEnabled);
        vm.serializeAddress(root, "boldToken", cfg.boldToken);
        vm.serializeBytes(root, "policyTable", cfg.policyTable);
        vm.serializeBytes32(root, "policyTableHash", cfg.policyTableHash);
        vm.serializeString(root, "contracts", contractsJson);
        string memory finalJson = vm.serializeString(root, "actors", actorsJson);

        vm.writeJson(finalJson, cfg.outPath);
        console.log("manifest written to:", cfg.outPath);
    }
}
