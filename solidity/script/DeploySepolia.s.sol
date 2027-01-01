// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Script} from "forge-std/Script.sol";
import {console2 as console} from "forge-std/console2.sol";

import {BlobActionSource} from "src/contracts/BlobActionSource.sol";
import {KnomosisAdmission} from "src/contracts/KnomosisAdmission.sol";
import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {KnomosisRefuter} from "src/contracts/KnomosisRefuter.sol";
import {KnomosisSequencerBond} from "src/contracts/KnomosisSequencerBond.sol";
import {KnomosisStepVMRoot} from "src/contracts/KnomosisStepVMRoot.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";
import {PolicyTableChecker} from "./PolicyTableChecker.sol";

/// @title DeploySepolia
/// @notice Deploys every L1 contract, each in a transaction of its own, to
///         Sepolia, mainnet or a local node, and writes the manifest
///         (`deployments/<network>.json`) that the L2 stack, the gateway and
///         the Licio client read.  Nobody holds a role on any of them: the
///         deployer has no more say after this than anyone else.
///
///         ```bash
///         make deploy-sepolia-dryrun   # in memory
///         make deploy-local            # to a local anvil
///         make deploy-sepolia          # docs/sepolia_deployment_runbook.md
///         ```
///
/// @dev    Forge runs the whole script before it broadcasts the first
///         transaction, so a value that a constructor refuses, or a manifest
///         that cannot be written, costs nothing.  Only what no constructor can
///         see is checked here: a number too large for its field, which the
///         cast would cut.
///
///         The bridge and the inbox name each other, the inbox and the claim
///         chain too, and the inbox and the sequencers' bond: each later
///         address is computed from the deployer's nonce, and compared once its
///         contract is there.
contract DeploySepolia is Script {
    /// @notice What a deployment is made from, read by `_readConfig`.
    struct DeployConfig {
        bytes32 versionTag;
        KnomosisBridge.Limit ethLimit;
        uint16 minFeeBps;
        uint16 maxFeeBps;
        /// @dev Zero for a bridge that takes ETH alone.
        address boldToken;
        KnomosisBridge.Limit boldLimit;
        uint16 ammSeedRatioBps;
        uint256 claimBond;
        /// @dev The root of the ledger before its first action.
        bytes32 genesisStateCommit;
        /// @dev The ledger's policy, in its canonical encoding, and its hash.
        bytes policyTable;
        bytes32 policyTableHash;
        string outPath;
        string network;
    }

    /// @notice What was deployed.
    struct Deployed {
        KnomosisBridge bridge;
        KnomosisStepVMRoot stepVM;
        KnomosisAdmission admission;
        BlobActionSource actionSource;
        KnomosisInbox inbox;
        KnomosisSequencerBond sequencerBond;
        KnomosisRefuter refuter;
        KnomosisClaimChain claimChain;
    }

    /// @notice The hash of the step verifier's code that `verification/` proves
    ///         right.  `verification/check.sh` compares it with the proofs.
    bytes32 internal constant PROVED_STEP_VM =
        0xbe491868ef319ca4d0c303ac912fa9a1585359ee3fdddb87bd8b553050ad92eb;

    /// @notice The same of its laws.
    bytes32 internal constant PROVED_STEP_LAWS =
        0xacd0f3530812e1cb1923fea071c480a6adb18626870f7a616dc88489eab89565;

    /// @notice The same of its law gate.
    bytes32 internal constant PROVED_LAW_GATE = bytes32(0);

    function run() external virtual {
        _deployAll(_readConfig());
    }

    /// @notice The configuration in the environment.  The genesis root and the
    ///         policy table have no default: a deployment must say what it
    ///         starts from and what it admits (`knomosis genesis-root`,
    ///         `knomosis policy-table`).
    function _readConfig() internal view returns (DeployConfig memory cfg) {
        cfg.versionTag = vm.envOr("KNOMOSIS_VERSION_TAG", keccak256("knomosis-sepolia-v1"));
        // docs/deployment_parameters.md §4 derives these: a start, and a tenth
        // of it more with each day of 7,200 blocks.
        cfg.ethLimit = _limit("KNOMOSIS_ETH_LIMIT", 100 ether);
        cfg.minFeeBps = _bps("KNOMOSIS_MIN_FEE_BPS", 0);
        cfg.maxFeeBps = _bps("KNOMOSIS_MAX_FEE_BPS", 5_000);
        cfg.boldToken = vm.envOr("KNOMOSIS_BOLD_TOKEN", address(0));
        cfg.boldLimit = _limit("KNOMOSIS_BOLD_LIMIT", 250_000 ether);
        cfg.ammSeedRatioBps = _bps("KNOMOSIS_AMM_SEED_RATIO_BPS", 0);
        // docs/planning/refutation_protocol_design.md derives the default.
        cfg.claimBond = vm.envOr("KNOMOSIS_CLAIM_BOND", uint256(17 ether));
        require(cfg.claimBond > 0, "KNOMOSIS_CLAIM_BOND is zero: a false claim would cost nothing");
        cfg.genesisStateCommit = vm.envBytes32("KNOMOSIS_GENESIS_STATE_COMMIT");
        cfg.policyTable = vm.envBytes("KNOMOSIS_POLICY_TABLE");
        cfg.network = _networkName(block.chainid);
        cfg.outPath = vm.envOr(
            "KNOMOSIS_MANIFEST_OUT", string.concat("deployments/", cfg.network, ".json")
        );
    }

    function _bps(string memory key, uint256 otherwise) internal view returns (uint16) {
        uint256 value = vm.envOr(key, otherwise);
        require(value <= type(uint16).max, string.concat(key, " does not fit its field"));
        // forge-lint: disable-next-line(unsafe-typecast)
        return uint16(value);
    }

    /// @notice The limit of an asset: `key` when deployed, and
    ///         `<key>_PER_BLOCK` more with each block.
    function _limit(string memory key, uint256 otherwise)
        internal
        view
        returns (KnomosisBridge.Limit memory)
    {
        uint256 start = vm.envOr(key, otherwise);
        key = string.concat(key, "_PER_BLOCK");
        uint256 perBlock = vm.envOr(key, start / 72_000);
        require(
            start <= type(uint128).max && perBlock <= type(uint128).max,
            string.concat(key, " or its start does not fit its field")
        );
        // forge-lint: disable-next-line(unsafe-typecast)
        return KnomosisBridge.Limit({start: uint128(start), perBlock: uint128(perBlock)});
    }

    function _networkName(uint256 id) internal pure returns (string memory) {
        if (id == 1) return "mainnet";
        if (id == 11_155_111) return "sepolia";
        if (id == 31_337) return "anvil";
        return string.concat("chain-", vm.toString(id));
    }

    /// @notice Deploy, check that the contracts name each other, and write the
    ///         manifest.
    function _deployAll(DeployConfig memory cfg) internal returns (Deployed memory d) {
        // Reverts on a table that is malformed or not canonical.
        cfg.policyTableHash = new PolicyTableChecker().commitment(cfg.policyTable);

        address deployer = msg.sender;
        vm.startBroadcast();
        uint64 nonce = vm.getNonce(deployer);
        KnomosisInbox inboxAt = KnomosisInbox(vm.computeCreateAddress(deployer, nonce + 5));
        ISequencerSeats seatsAt = ISequencerSeats(vm.computeCreateAddress(deployer, nonce + 6));
        IKnomosisClaimChain chainAt =
            IKnomosisClaimChain(vm.computeCreateAddress(deployer, nonce + 8));

        d.bridge = new KnomosisBridge(
            KnomosisBridge.ConstructorArgs({
                knomosisVersionTag: cfg.versionTag,
                ethLimit: cfg.ethLimit,
                inbox: inboxAt,
                minFeeBps: cfg.minFeeBps,
                maxFeeBps: cfg.maxFeeBps,
                boldTokenAddress: cfg.boldToken,
                boldLimit: cfg.boldLimit,
                ammSeedRatioBps: cfg.ammSeedRatioBps,
                erc20ResourceIds: new uint64[](0),
                erc20TokenAddrs: new address[](0),
                erc20Limits: new KnomosisBridge.Limit[](0)
            })
        );
        // The code that `make step-verifier` compiled.  What the compiler put
        // into this script for them can have other bytes.
        address laws = vm.deployCode("KnomosisStepLaws.sol:KnomosisStepLaws");
        address gate = vm.deployCode("KnomosisLawGate.sol:KnomosisLawGate");
        d.stepVM = KnomosisStepVMRoot(
            vm.deployCode("KnomosisStepVMRoot.sol:KnomosisStepVMRoot", abi.encode(laws, gate))
        );
        d.admission = new KnomosisAdmission(cfg.policyTableHash, d.bridge.deploymentId());
        d.actionSource = new BlobActionSource();
        d.inbox = new KnomosisInbox(chainAt, seatsAt, address(d.bridge));
        d.sequencerBond = new KnomosisSequencerBond(d.inbox, d.actionSource);
        d.refuter = new KnomosisRefuter(d.inbox, d.actionSource, d.admission, d.stepVM);
        d.claimChain =
            new KnomosisClaimChain(d.inbox, d.refuter, cfg.claimBond, cfg.genesisStateCommit);
        vm.stopBroadcast();

        require(d.inbox == inboxAt, "the inbox is not where the bridge looks for it");
        require(address(d.sequencerBond) == address(seatsAt), "the inbox names another bond");
        require(address(d.claimChain) == address(chainAt), "the inbox names another chain");
        require(address(d.stepVM).codehash == PROVED_STEP_VM, "not the proved step verifier");
        require(address(d.stepVM.laws()).codehash == PROVED_STEP_LAWS, "not the proved laws");
        require(address(d.stepVM.gate()).codehash == PROVED_LAW_GATE, "not the proved law gate");

        _writeManifest(cfg, d);
    }

    /// @notice Write the manifest.  Foundry may write under `deployments/`
    ///         alone (`fs_permissions` in `foundry.toml`).
    function _writeManifest(DeployConfig memory cfg, Deployed memory d) internal {
        string memory c = "contracts";
        vm.serializeAddress(c, "KnomosisBridge", address(d.bridge));
        vm.serializeAddress(c, "KnomosisStepLaws", address(d.stepVM.laws()));
        vm.serializeAddress(c, "KnomosisLawGate", address(d.stepVM.gate()));
        vm.serializeAddress(c, "KnomosisStepVMRoot", address(d.stepVM));
        vm.serializeAddress(c, "KnomosisAdmission", address(d.admission));
        vm.serializeAddress(c, "BlobActionSource", address(d.actionSource));
        vm.serializeAddress(c, "KnomosisInbox", address(d.inbox));
        vm.serializeAddress(c, "KnomosisSequencerBond", address(d.sequencerBond));
        vm.serializeAddress(c, "KnomosisRefuter", address(d.refuter));
        string memory contracts =
            vm.serializeAddress(c, "KnomosisClaimChain", address(d.claimChain));

        string memory root = "manifest";
        vm.serializeString(root, "network", cfg.network);
        vm.serializeUint(root, "chainId", block.chainid);
        vm.serializeBytes32(root, "deploymentId", d.bridge.deploymentId());
        vm.serializeBytes32(root, "knomosisVersionTag", cfg.versionTag);
        vm.serializeUint(root, "deployedAtBlock", block.number);
        vm.serializeAddress(root, "boldToken", cfg.boldToken);
        vm.serializeBytes(root, "policyTable", cfg.policyTable);
        vm.serializeBytes32(root, "policyTableHash", cfg.policyTableHash);
        string memory manifest = vm.serializeString(root, "contracts", contracts);
        vm.writeJson(manifest, cfg.outPath);
        console.log(manifest);
        console.log("manifest written to:", cfg.outPath);
    }
}
