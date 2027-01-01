// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {IKnomosisDepositInbox} from "src/interfaces/IKnomosisDepositInbox.sol";
import {ILiquityV2TroveManager} from "src/interfaces/ILiquityV2TroveManager.sol";

import {ReentrancyGuard} from "@openzeppelin/contracts/utils/ReentrancyGuard.sol";
import {SafeERC20} from "@openzeppelin/contracts/token/ERC20/utils/SafeERC20.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {IERC20Metadata} from "@openzeppelin/contracts/token/ERC20/extensions/IERC20Metadata.sol";
import {Math} from "@openzeppelin/contracts/utils/math/Math.sol";
import {Address} from "@openzeppelin/contracts/utils/Address.sol";

import {CBEDecode} from "src/lib/CBEDecode.sol";
import {ClaimClock} from "src/lib/ClaimClock.sol";
import {DealSteps} from "src/lib/DealSteps.sol";
import {RoomFields} from "src/lib/RoomFields.sol";
import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";
import {StepWrites} from "src/lib/StepWrites.sol";
import {SwapSteps} from "src/lib/SwapSteps.sol";

/// @title KnomosisBridge
/// @notice Holds what the ledger's users deposited, and pays what the settled
///         state roots of the claim chain say was withdrawn.
///
/// @dev    Nobody has a role here: no function asks who calls it, beyond
///         whose deposit or purchase it is.  What may change is fixed at
///         deployment, except that deposits of BOLD stop for good once
///         Liquity has shut a branch down, which anybody may report.
contract KnomosisBridge is ReentrancyGuard {
    using SafeERC20 for IERC20;

    // ------------------------------------------------------------------
    // Custom errors
    // ------------------------------------------------------------------

    /// @notice The deposit would lock more of its asset than may be now.
    error LimitReached(uint256 limit);
    error AlreadyRedeemed();
    error InvalidProof();
    error UnsupportedResource();
    error EthValueMismatch(uint256 expected, uint256 actual);
    /// @notice A withdrawal to the zero address is not paid.
    error InvalidRecipient();
    /// @notice A settled root owes more of an asset than is locked: a mistake
    ///         in the ledger, and never seen.
    error BridgeAccountingMismatch(uint256 locked, uint256 amountRequested);
    /// @notice Reverts when the constructor's resource map maps two
    ///         distinct resourceIds to the same ERC-20 token address
    ///         (audit-2: closes a misconfiguration where the same
    ///         token is double-counted).
    error DuplicateResourceToken(address token);
    /// @notice Reverts when an ERC-20 deposit receives a different
    ///         amount than declared (e.g. fee-on-transfer or
    ///         rebasing tokens).  Audit-2: the bridge cannot accept
    ///         such tokens at all because the L2 credit would
    ///         desync from the L1-locked value.
    error TransferAmountMismatch(uint256 declared, uint256 received);

    // ---- Workstream GP.5.1: user-chosen fee-split deposits ----

    /// @notice Reverts on a zero-value fee-split deposit.  Defends
    ///         against a degenerate-deposit DoS where an attacker
    ///         would otherwise consume the per-depositor `depositNonce`
    ///         indefinitely at zero cost.
    error ZeroDeposit();
    /// @notice The call has to bring at least this much: what is deposited
    ///         in ETH, and the inbox's fee.
    error ValueTooLow(uint256 needed);
    /// @notice Constructor guard: the inbox is the zero address.
    error ZeroInbox();
    /// @notice Reverts when the user-chosen fee is below the
    ///         deployment's immutable `minFeeBps` floor.
    error FeeBpsBelowMin(uint16 chosenFeeBps);
    /// @notice Reverts when the user-chosen fee is above the
    ///         deployment's immutable `maxFeeBps` ceiling.  The
    ///         boundary check fires before any fee arithmetic, so an
    ///         out-of-range value (e.g. `> 10000`) reverts here rather
    ///         than producing a malformed split.
    error FeeBpsAboveMax(uint16 chosenFeeBps);
    /// @notice Constructor guard: the deployment passed
    ///         `minFeeBps > maxFeeBps`, an empty admissible range.
    error MinFeeBpsExceedsMax(uint16 minFeeBps, uint16 maxFeeBps);
    /// @notice Constructor guard: the deployment passed a `maxFeeBps`
    ///         above the compile-time `MAX_FEE_BPS_CAP`.
    error MaxFeeBpsExceedsCap(uint16 maxFeeBps);
    // ---- Workstream GP.11.1: embedded ETH<->BOLD AMM ----

    /// @notice Constructor guard: the deployment passed an
    ///         `ammSeedRatioBps` above the compile-time
    ///         `MAX_AMM_SEED_RATIO_BPS` ceiling.  A higher ratio would
    ///         commit too large a fraction of every pool-fee deposit to
    ///         AMM liquidity, which buys the depositor no action budget.
    error AmmSeedRatioExceedsMax(uint16 ammSeedRatioBps);

    // ---- Workstream GP.5.4: BOLD deposits ----

    /// @notice Constructor guard: on MAINNET (chainid 1) a BOLD-enabled
    ///         deployment passed a `boldTokenAddress` other than the canonical
    ///         `BOLD_TOKEN_ADDRESS` compile-time pin.  (Off-mainnet an
    ///         operator-supplied `symbol()`-validated token is accepted
    ///         instead — see `boldToken`.  A deployment that does not support
    ///         BOLD passes `address(0)`, which disables the entry point and
    ///         skips this check.)
    error BoldTokenAddressMismatch(address provided);
    /// @notice Constructor guard: the BOLD token's `symbol()` returned a
    ///         string other than `EXPECTED_BOLD_SYMBOL`.
    ///         Defence-in-depth secondary check behind the address pin.
    error BoldTokenSymbolMismatch(string actualSymbol);
    /// @notice Constructor guard: the pinned BOLD token's `symbol()`
    ///         call reverted or returned undecodable data.  Treated as
    ///         a "this is not the BOLD token" signal.
    error BoldTokenSymbolUnavailable();
    /// @notice Constructor guard: on a BOLD-enabled deployment the
    ///         resource map may not register `RESOURCE_ID_BOLD` nor the
    ///         effective BOLD token (`boldToken`) — both are auto-bound by
    ///         the constructor (the `(RESOURCE_ID_BOLD -> boldToken)` entry
    ///         is installed automatically), so the deployer's map is for
    ///         OTHER tokens only.
    error BoldResourceReserved();
    // ---- Workstream GP.5.5: BOLD-specific safety hardening ----

    /// @notice BOLD is deposited after `boldCircuitClosed`.
    error BoldDepositPaused();
    /// @notice No branch of Liquity V2 is known to be shut down, and one
    ///         could not be read.
    error LiquityV2ReadFailed();
    /// @notice No branch of Liquity V2 is shut down.
    error NoLiquityBranchShutdown();
    /// @notice Constructor guard: a mainnet deployment accepts BOLD, but one
    ///         of the pinned Liquity V2 TroveManagers has no code.
    error LiquityOracleHasNoCode(address troveManager);

    // ------------------------------------------------------------------
    // Constitutional / immutable parameters
    // ------------------------------------------------------------------

    bytes32 public immutable knomosisVersionTag;
    bytes32 public immutable deploymentId;

    /// @notice Where deposits are recorded for the ledger to credit.
    IKnomosisDepositInbox public immutable inbox;

    /// @notice The block of the deployment, from which every limit rises.
    uint256 public immutable openedAt;

    /// @notice Immutable deployment lower bound on the user-chosen fee
    ///         (basis points).  Typically 0 (allow purely-balance
    ///         deposits) or a small positive value (force a minimum
    ///         pool contribution).  Validated `<= maxFeeBps` in the
    ///         constructor.  Workstream GP.5.1.
    uint16 public immutable minFeeBps;
    /// @notice Immutable deployment upper bound on the user-chosen fee
    ///         (basis points).  Capped above by `MAX_FEE_BPS_CAP`.
    ///         Workstream GP.5.1.
    uint16 public immutable maxFeeBps;
    /// @notice Whether this deployment accepts BOLD.
    ///         `true` iff the constructor received a non-zero
    ///         `boldTokenAddress` (which on mainnet must equal the canonical
    ///         `BOLD_TOKEN_ADDRESS` pin, and on any other chain must be an
    ///         operator-supplied token that passes the code + symbol
    ///         cross-check; see `boldToken`).  Workstream GP.5.4.
    bool public immutable boldEnabled;

    /// @notice The effective BOLD ERC-20 token this deployment settles on.
    ///         `address(0)` when BOLD is disabled.  On Ethereum mainnet
    ///         (chainid 1) this is constrained by the constructor to equal
    ///         the canonical `BOLD_TOKEN_ADDRESS` pin; on any other chain (a
    ///         testnet such as Sepolia, or a local devnet) it is the
    ///         operator-supplied, `symbol()`-validated chain-native BOLD
    ///         token.  Every runtime BOLD path (deposit, swap, withdrawal,
    ///         resource binding) resolves the token through this immutable so
    ///         the contract is chain-portable without weakening the mainnet
    ///         authenticity pin.  Workstream GP.5.4.
    address public immutable boldToken;

    /// @notice Compile-time fraction (in basis points) of every pool-fee
    ///         deposit that flows to AMM liquidity rather than the gas
    ///         pool, whose ETH is the users' action budgets.  Set once at
    ///         deployment time and immutable thereafter; e.g. 5000 bps =
    ///         50% of each fee deposit seeds AMM liquidity and 50% goes
    ///         to the gas pool.  Validated `<= MAX_AMM_SEED_RATIO_BPS`
    ///         in the constructor.  A value of 0 disables the pool at
    ///         construction (no deposit ever seeds the L2 reserve
    ///         actor, so the L2 swap's minimum-liquidity floor refuses
    ///         every trade), preserving the pre-v1.3 behaviour
    ///         exactly.  Workstream GP.11.1.
    uint16 public immutable ammSeedRatioBps;

    /// @notice The resource id 0 is reserved for native ETH; all
    ///         other resource ids are looked up via the immutable
    ///         resource map below.  The runtime adaptor establishes
    ///         the (resourceId → ERC-20 address) bijection at
    ///         deployment time and bakes it into the constructor.
    uint64 public constant RESOURCE_ID_NATIVE_ETH = 0;

    /// @notice ResourceId for BOLD (the Liquity V2 stablecoin).
    ///         Workstream GP.5.4.
    /// @dev    When BOLD is enabled the constructor AUTO-BINDS
    ///         `(RESOURCE_ID_BOLD -> boldToken)` in the resource map (and
    ///         reserves both from the deployer's map), so L1 BOLD
    ///         withdrawals via `withdrawWithProof` — which reads
    ///         the token of the resource id — always resolve to the
    ///         effective BOLD token (the `boldToken` immutable) with no
    ///         deployer action and no way to misconfigure.  (On
    ///         mainnet `boldToken == BOLD_TOKEN_ADDRESS`; off-mainnet it is
    ///         the operator-supplied token — see `boldToken`.)
    uint64 public constant RESOURCE_ID_BOLD = 1;

    // ---- Fee-split compile-time caps (Workstreams GP.5.1 / GP.5.2).
    //      Each cap below is constitutional; its rationale and the
    //      governance constraint live in the per-constant NatSpec. ----

    /// @notice Compile-time hard cap on a deployment's `maxFeeBps`
    ///         constructor argument (5000 bps = 50%).  Past 50% a
    ///         "fee" stops being a reasonable English-language label,
    ///         and a higher cap only widens the footgun: a user
    ///         fat-fingering `chosenFeeBps = 9000` would gift 90% of
    ///         their bridged value to the gas pool.  Deployments
    ///         typically set `maxFeeBps` far lower (e.g. 1000 = 10%)
    ///         for realistic UX.
    /// @dev    Constitutional cap; a change is a Genesis-Plan §13.6
    ///         amendment, pinned in source by
    ///         `scripts/audit_compile_time_caps.sh` and at runtime by
    ///         `BridgeFeeSplit.t.sol::test_compileTimeCaps_pinned`.
    uint16 public constant MAX_FEE_BPS_CAP = 5000;

    // ---- Embedded-AMM compile-time caps (Workstream GP.11.1) ----

    /// @notice Compile-time hard cap on the AMM seed ratio (8000 bps =
    ///         80%).  At the cap only 20% of a deposit's fee buys action
    ///         budget; the rest is AMM liquidity.  Enforced on `ammSeedRatioBps` at
    ///         construction (`AmmSeedRatioExceedsMax` otherwise).
    /// @dev    Constitutional cap; a change is a Genesis-Plan §13.6
    ///         amendment, pinned in source by
    ///         `scripts/audit_compile_time_caps.sh` and at runtime by
    ///         `AmmStorage.t.sol::test_ammCompileTimeCaps_pinned`.
    uint16 public constant MAX_AMM_SEED_RATIO_BPS = 8000;

    // ---- BOLD constitutional pins (Workstream GP.5.4) ----

    /// @notice Compile-time pin on the canonical Ethereum-MAINNET Liquity V2
    ///         BOLD token address.  On mainnet (chainid 1) a BOLD-enabled
    ///         deployment's constructor reverts (`BoldTokenAddressMismatch`)
    ///         if the deployer passes any other address — the mainnet
    ///         authenticity guard is unconditional.  On any OTHER chain (a
    ///         testnet such as Sepolia, or a local devnet) there is no
    ///         canonical mainnet BOLD, so the operator supplies a chain-native
    ///         BOLD token that is authenticated by the code-presence +
    ///         `symbol() == "BOLD"` cross-check instead; the effective token
    ///         is then held in the `boldToken` immutable and every runtime
    ///         BOLD path resolves through it.
    /// @dev    Constitutional MAINNET pin; changing the VALUE is a Genesis-Plan
    ///         §13.6 amendment (two-reviewer rule) and is pinned at runtime by
    ///         `BoldDeposit.t.sol::test_boldConstants_pinned`.  The
    ///         chain-conditional relaxation (mainnet-pinned, testnet
    ///         operator-supplied) is itself a §13.6 amendment; see
    ///         `docs/deployment_parameters.md` §4.
    address public constant BOLD_TOKEN_ADDRESS = 0x6440f144b7e50D6a8439336510312d2F54beB01D;

    /// @notice Compile-time pin on the expected BOLD token symbol.  A
    ///         BOLD-enabled deployment's constructor cross-checks the
    ///         effective `boldToken.symbol()` against this string
    ///         (defence-in-depth behind the address check — and the sole
    ///         authenticity check off-mainnet, where there is no address pin).
    /// @dev    Constitutional pin; changing it is a Genesis-Plan §13.6
    ///         amendment (two-reviewer rule) and is pinned at runtime by
    ///         `BoldDeposit.t.sol::test_boldConstants_pinned`.
    string public constant EXPECTED_BOLD_SYMBOL = "BOLD";

    // ---- BOLD safety-hardening constants (Workstream GP.5.5) ----

    /// @notice Compile-time pin on the canonical Liquity V2 ETH-branch
    ///         `TroveManager` contract address.  Source of the
    ///         `shutdownTime` reading consumed by
    ///         `closeBoldCircuitIfAnyLiquityBranchShutdown`.
    /// @dev    Constitutional pin; changing it is a Genesis-Plan §13.6
    ///         amendment (two-reviewer rule), pinned in source by
    ///         `scripts/audit_compile_time_caps.sh` and at runtime by
    ///         `BoldCircuitBreaker.t.sol::test_troveManagerConstants_pinned`.
    ///         The `forgefmt: disable-next-line` directive keeps the
    ///         declaration on a single line so the source-level audit
    ///         gate's regex (which matches on single lines) finds it
    ///         even though the full text exceeds the file's
    ///         `line_length = 100` formatting budget.
    // forgefmt: disable-next-line
    address public constant LIQUITY_V2_TROVE_MANAGER_ETH = 0x7bcb64B2c9206a5B699eD43363f6F98D4776Cf5A;
    /// @notice Compile-time pin on the canonical Liquity V2 wstETH-branch
    ///         `TroveManager` contract address.  See
    ///         `LIQUITY_V2_TROVE_MANAGER_ETH`.
    /// @dev    Constitutional pin; same governance as above.
    // forgefmt: disable-next-line
    address public constant LIQUITY_V2_TROVE_MANAGER_WSTETH = 0xA2895d6A3bf110561Dfe4b71cA539d84e1928B22;
    /// @notice Compile-time pin on the canonical Liquity V2 rETH-branch
    ///         `TroveManager` contract address.  See
    ///         `LIQUITY_V2_TROVE_MANAGER_ETH`.
    /// @dev    Constitutional pin; same governance as above.
    // forgefmt: disable-next-line
    address public constant LIQUITY_V2_TROVE_MANAGER_RETH = 0xb2B2ABEb5C357a234363FF5D180912D319e3e19e;

    // ------------------------------------------------------------------
    // Mutable state
    // ------------------------------------------------------------------

    /// @notice Per-depositor counter; ensures `receiptHash`
    ///         determinism within a block.
    mapping(address => uint64) public depositNonce;

    /// @notice One bit per withdrawal that was paid.
    mapping(uint256 word => uint256 bits) private _redeemed;

    /// @notice Whether deposits of BOLD have stopped, for good.  Nothing
    ///         else stops with them: BOLD is still paid out, and ETH goes in
    ///         and out.  Anybody closes it once Liquity V2 has shut a
    ///         branch down (`closeBoldCircuitIfAnyLiquityBranchShutdown`).
    bool public boldCircuitClosed;

    // ------------------------------------------------------------------
    // The assets, their limits and what is locked
    // ------------------------------------------------------------------

    /// @notice How much of an asset may be locked: `start` when the bridge is
    ///         deployed, and `perBlock` more with each block of L1.
    /// @dev    The two have 128 bits, so no limit reaches 2^192 while block
    ///         numbers fit in 63 bits.  The inbox numbers deposits in 64, so
    ///         all there will ever be come to less than 2^256 of an asset,
    ///         and the ledger can credit each.
    struct Limit {
        uint128 start;
        uint128 perBlock;
    }

    /// @dev What the bridge knows of one resource id.
    struct Asset {
        Limit limit;
        // Deposits less withdrawals.
        uint256 locked;
        // Zero for ether, and where there is no asset.
        address token;
    }

    /// @dev Written by the constructor, but for `locked`.
    mapping(uint64 resourceId => Asset) private _assets;

    /// @notice The token of a resource id: zero for ether, and for an id that
    ///         this deployment does not have.
    function resourceToken(uint64 resourceId) external view returns (address) {
        return _assets[resourceId].token;
    }

    /// @notice How much of an asset is locked: deposits less withdrawals.
    function lockedOf(uint64 resourceId) external view returns (uint256) {
        return _assets[resourceId].locked;
    }

    /// @notice How much of an asset may be locked in this block.  A deposit
    ///         above it is refused.  A withdrawal asks for no limit.
    function limitOf(uint64 resourceId) public view returns (uint256) {
        Limit storage limit = _assets[resourceId].limit;
        return limit.start + (block.number - openedAt) * limit.perBlock;
    }

    // ------------------------------------------------------------------
    // Constructor
    // ------------------------------------------------------------------

    struct ConstructorArgs {
        bytes32 knomosisVersionTag;
        Limit ethLimit;
        IKnomosisDepositInbox inbox;
        // Workstream GP.5.1 fee-split parameters.
        uint16 minFeeBps;
        uint16 maxFeeBps;
        // Workstream GP.5.4 BOLD parameters.  `boldTokenAddress ==
        // address(0)` opts OUT of BOLD (skips the BOLD
        // construction checks); a non-zero value is
        // chain-conditional (§13.6): on mainnet it must equal the canonical
        // `BOLD_TOKEN_ADDRESS` pin, off-mainnet it is an operator-supplied
        // `symbol()`-validated token (see `boldToken`).
        address boldTokenAddress;
        Limit boldLimit;
        // Workstream GP.11.1 embedded-AMM parameter.  Fraction (bps) of
        // each pool-fee deposit routed to AMM liquidity; validated
        // `<= MAX_AMM_SEED_RATIO_BPS`.  0 disables the AMM (preserving the
        // pre-v1.3 behaviour), so pre-GP.11.1 deployment shapes pass 0.
        uint16 ammSeedRatioBps;
        uint64[] erc20ResourceIds;
        address[] erc20TokenAddrs;
        Limit[] erc20Limits;
    }

    constructor(ConstructorArgs memory args) {
        if (address(args.inbox) == address(0)) revert ZeroInbox();

        // ---- Fee-split parameter validation (Workstream GP.5.1) ----
        if (args.minFeeBps > args.maxFeeBps) {
            revert MinFeeBpsExceedsMax(args.minFeeBps, args.maxFeeBps);
        }
        if (args.maxFeeBps > MAX_FEE_BPS_CAP) {
            revert MaxFeeBpsExceedsCap(args.maxFeeBps);
        }

        // ---- Embedded-AMM seed-ratio validation (Workstream GP.11.1) ----
        // The seed ratio is bounded above by the constitutional
        // MAX_AMM_SEED_RATIO_BPS so a deployment cannot commit so much of
        // each fee deposit to AMM liquidity that it buys next to no
        // budget.  0 is admissible and disables the AMM (no deposit seeds
        // the reserves), preserving the pre-v1.3 behaviour exactly.
        if (args.ammSeedRatioBps > MAX_AMM_SEED_RATIO_BPS) {
            revert AmmSeedRatioExceedsMax(args.ammSeedRatioBps);
        }
        // ---- BOLD opt-in validation (Workstream GP.5.4) ----
        // A deployment opts into BOLD by passing a non-zero
        // BOLD token (on mainnet the canonical BOLD_TOKEN_ADDRESS, off-mainnet
        // an operator-supplied symbol-validated token); passing address(0)
        // disables BOLD (so the bridge still deploys on chains without BOLD,
        // and every pre-GP.5.4 ETH-only deployment shape keeps working
        // unchanged).
        // When BOLD is enabled, the address pin is the primary
        // authenticity check and the symbol() cross-check is the
        // secondary defence-in-depth check; both must pass.
        //
        // The result is computed into a local and assigned to the
        // `boldEnabled` immutable once, below — Solidity 0.8.20 forbids
        // assigning an immutable inside an `if`.
        bool boldEnabled_ = (args.boldTokenAddress != address(0));
        if (boldEnabled_) {
            // Chain-conditional authenticity pin.  On Ethereum mainnet
            // (chainid 1) the BOLD token MUST be the canonical constitutional
            // `BOLD_TOKEN_ADDRESS` — the production guard is preserved
            // byte-for-byte (on mainnet `boldToken == BOLD_TOKEN_ADDRESS` and
            // every BOLD path is identical to the pre-amendment contract).
            // On any OTHER chain (a testnet such as Sepolia, or a local
            // devnet) there is no canonical mainnet BOLD, so the operator
            // supplies a chain-native BOLD token, authenticated by the
            // retained code-presence + `symbol() == "BOLD"` cross-check
            // below.  This keeps the contract chain-portable without weakening
            // the mainnet pin.  See docs/deployment_parameters.md §4.
            if (block.chainid == 1 && args.boldTokenAddress != BOLD_TOKEN_ADDRESS) {
                revert BoldTokenAddressMismatch(args.boldTokenAddress);
            }
            // Explicit code-presence check.  Solidity's `try` on a
            // return-value external call reverts WITHOUT data (not via the
            // catch) when the target has no code, so check up front and
            // map the no-code case onto the same `BoldTokenSymbolUnavailable`
            // signal as a reverting / undecodable `symbol()`.
            if (args.boldTokenAddress.code.length == 0) {
                revert BoldTokenSymbolUnavailable();
            }
            // The symbol() call is wrapped in try/catch because an
            // arbitrary token at the pinned address could revert or
            // return undecodable data; any failure is treated as "this
            // is not BOLD".  In production the address pin already
            // guarantees authenticity, so this is belt-and-braces.
            try IERC20Metadata(args.boldTokenAddress).symbol() returns (string memory sym) {
                if (keccak256(bytes(sym)) != keccak256(bytes(EXPECTED_BOLD_SYMBOL))) {
                    revert BoldTokenSymbolMismatch(sym);
                }
            } catch {
                revert BoldTokenSymbolUnavailable();
            }
        }

        if (boldEnabled_) {
            // Where BOLD is the real one, so is what tells that it has failed.
            if (block.chainid == 1) {
                _requireCode(LIQUITY_V2_TROVE_MANAGER_ETH);
                _requireCode(LIQUITY_V2_TROVE_MANAGER_WSTETH);
                _requireCode(LIQUITY_V2_TROVE_MANAGER_RETH);
            }
        }

        // ---- Pin every immutable
        knomosisVersionTag = args.knomosisVersionTag;
        openedAt = block.number;
        inbox = args.inbox;
        minFeeBps = args.minFeeBps;
        maxFeeBps = args.maxFeeBps;
        boldEnabled = boldEnabled_;
        // The effective BOLD token (address(0) when disabled).  On mainnet
        // this equals BOLD_TOKEN_ADDRESS (enforced above); off-mainnet it is
        // the operator-supplied, symbol-validated token.  Every runtime BOLD
        // path reads this immutable rather than the mainnet constant.
        boldToken = args.boldTokenAddress;
        // Workstream GP.11.1 — validated `<= MAX_AMM_SEED_RATIO_BPS` above.
        ammSeedRatioBps = args.ammSeedRatioBps;

        deploymentId = keccak256(abi.encode(block.chainid, address(this), args.knomosisVersionTag));

        // ---- Wire the resource map
        // The arrays must be the same length; resource id 0 is
        // reserved for ETH and cannot be reassigned.
        if (
            args.erc20ResourceIds.length != args.erc20TokenAddrs.length
                || args.erc20ResourceIds.length != args.erc20Limits.length
        ) {
            revert UnsupportedResource();
        }
        _assets[RESOURCE_ID_NATIVE_ETH].limit = args.ethLimit;
        for (uint256 i = 0; i < args.erc20ResourceIds.length; ++i) {
            uint64 rid = args.erc20ResourceIds[i];
            address tok = args.erc20TokenAddrs[i];
            if (rid == RESOURCE_ID_NATIVE_ETH || tok == address(0)) {
                revert UnsupportedResource();
            }
            if (_assets[rid].token != address(0)) revert UnsupportedResource();
            // Audit-2: reject duplicate token addresses.  The
            // (resourceId → token) map must be a bijection so the
            // L2 ↔ L1 ledger stays in 1:1 correspondence.  Without
            // this check, two resourceIds could fund the same
            // token, splitting accounting at the L2 level.
            for (uint256 j = 0; j < i; ++j) {
                if (args.erc20TokenAddrs[j] == tok) {
                    revert DuplicateResourceToken(tok);
                }
            }
            // BOLD reserves RESOURCE_ID_BOLD + the effective `boldToken`
            // (Workstream GP.5.4).  On a BOLD-enabled deployment both are
            // auto-bound below, so the deployer's map is for OTHER tokens
            // only: registering resourceId 1 (any token) or BOLD at any id
            // is rejected.  This forecloses two divergence classes —
            // resourceId 1 -> non-BOLD (the end of BOLD deposits would stop
            // the wrong token) and BOLD -> id != 1 (two ids mapping to BOLD).  (When
            // BOLD is disabled, resourceId 1 is an ordinary ERC-20 slot and
            // this guard is inert.)
            if (boldEnabled_ && (rid == RESOURCE_ID_BOLD || tok == args.boldTokenAddress)) {
                revert BoldResourceReserved();
            }
            _assets[rid].token = tok;
            _assets[rid].limit = args.erc20Limits[i];
        }

        // Auto-bind BOLD to RESOURCE_ID_BOLD when enabled.  The reserve
        // guard above guarantees the deployer left resourceId 1 free, so
        // this is the sole writer of that slot: BOLD withdrawals via
        // `withdrawWithProof`
        // always resolve to the effective BOLD token (the `boldToken`
        // immutable), with no deployer action required and no way to
        // misconfigure.
        if (boldEnabled_) {
            _assets[RESOURCE_ID_BOLD].token = args.boldTokenAddress;
            _assets[RESOURCE_ID_BOLD].limit = args.boldLimit;
        }
    }

    /// @dev A constructor has to know that what it relies on is there.
    function _requireCode(address troveManager) private view {
        if (troveManager.code.length == 0) revert LiquityOracleHasNoCode(troveManager);
    }

    // ------------------------------------------------------------------
    // E.1.1 Deposit entry points
    //
    // The inbox gives every deposit its place in the ledger's action list,
    // for a fee in ETH on top of the deposit.  `inbox.depositFee(baseFee)`
    // tells it.
    // What a call brings above both goes back.
    // ------------------------------------------------------------------

    event DepositInitiated(
        address indexed depositor,
        uint64 indexed resourceId,
        address token,
        uint256 amount,
        uint64 depositorNonce,
        bytes32 receiptHash
    );

    /// @notice Deposit `amount` of native ETH for the caller's account.
    function depositETH(uint256 amount) external payable nonReentrant {
        uint256 left = _pay(amount);
        _refund(_registerDeposit(RESOURCE_ID_NATIVE_ETH, address(0), amount, left));
    }

    /// @notice Deposit an ERC-20 token.  `amount` is debited from
    ///         `msg.sender` to this contract via `safeTransferFrom`.
    ///         The bridge measures the actual received amount
    ///         (balance-delta) and rejects if it differs from
    ///         `amount` — fee-on-transfer / rebasing / deflationary
    ///         tokens are NOT supported because the L2 credit
    ///         would desync from the L1-locked value.
    /// @param  forBudget how much ETH buys action budget, as a fee deposit
    ///         that credits the caller nothing else and pays the inbox a
    ///         second fee: budget is priced in ETH, so a depositor of
    ///         another asset would otherwise arrive unable to act.
    function depositERC20(uint64 resourceId, IERC20 token, uint256 amount, uint256 forBudget)
        external
        payable
        nonReentrant
    {
        uint256 left = _pay(forBudget);
        if (boldEnabled && resourceId == RESOURCE_ID_BOLD && boldCircuitClosed) {
            revert BoldDepositPaused();
        }
        if (address(token) == address(0) || _assets[resourceId].token != address(token)) {
            revert UnsupportedResource();
        }
        // Balance-delta accounting: measure pre and post balance
        // and assert the actual transfer amount equals `amount`.
        // This rejects fee-on-transfer / rebasing tokens whose
        // received amount differs from the declared amount.
        uint256 balBefore = token.balanceOf(address(this));
        token.safeTransferFrom(msg.sender, address(this), amount);
        uint256 balAfter = token.balanceOf(address(this));
        // Underflow-safe: balAfter ≥ balBefore is enforced by
        // SafeERC20 on a successful transfer.
        uint256 received;
        unchecked {
            received = balAfter - balBefore;
        }
        if (received != amount) {
            revert TransferAmountMismatch(amount, received);
        }
        left = _registerDeposit(resourceId, address(token), amount, left);
        if (forBudget > 0) left = _registerDepositWithFee(0, forBudget, left);
        _refund(left);
    }

    /// @dev What the call brings above `amount`.
    function _pay(uint256 amount) private view returns (uint256 left) {
        if (msg.value < amount) revert ValueTooLow(amount);
        unchecked {
            left = msg.value - amount;
        }
    }

    /// @dev Give back what nothing was paid with.  The last thing a call does.
    function _refund(uint256 left) private {
        if (left > 0) Address.sendValue(payable(msg.sender), left);
    }

    /// @dev Record the caller's deposit in the inbox and pay its fee out of
    ///      `left`, never out of what is locked here.
    /// @return what is left after it.
    function _recordInInbox(
        uint64 resourceId,
        uint256 userAmount,
        uint256 poolAmount,
        uint256 seedAmount,
        uint256 left
    ) private returns (uint256) {
        uint256 fee = inbox.depositFee(block.basefee);
        if (left < fee) revert ValueTooLow(msg.value - left + fee);
        inbox.deposit{value: fee}(msg.sender, resourceId, userAmount, poolAmount, seedAmount);
        unchecked {
            return left - fee;
        }
    }

    /// @dev Count a deposit, if its asset's limit has room for it.
    function _lock(uint64 resourceId, uint256 amount) private {
        uint256 limit = limitOf(resourceId);
        uint256 locked = _assets[resourceId].locked + amount;
        if (locked > limit) revert LimitReached(limit);
        _assets[resourceId].locked = locked;
    }

    /// @notice Common deposit bookkeeping.  Computes the canonical
    ///         `receiptHash` (matching Lean `DepositId`), bumps the
    ///         per-depositor counter, counts what is locked, emits, and records
    ///         the deposit in the inbox.
    /// @param  left what the call brought besides the deposit.
    /// @return what is left of it.
    function _registerDeposit(uint64 resourceId, address token, uint256 amount, uint256 left)
        internal
        returns (uint256)
    {
        if (amount == 0) revert ZeroDeposit();
        _lock(resourceId, amount);

        uint64 nonce = depositNonce[msg.sender];
        bytes32 receiptHash =
            keccak256(abi.encode(deploymentId, msg.sender, resourceId, token, amount, nonce));
        unchecked {
            depositNonce[msg.sender] = nonce + 1;
        }
        emit DepositInitiated(msg.sender, resourceId, token, amount, nonce, receiptHash);
        return _recordInInbox(resourceId, amount, 0, 0, left);
    }

    // ------------------------------------------------------------------
    // GP.5.1 Fee-split deposit entry points
    // ------------------------------------------------------------------

    /// @notice Emitted when a deposit pays the gas pool.  ETH only.
    ///         On L2 `userAmount` is credited to the depositor;
    ///         `ammSeedAmount` of the pool fee goes to the swap pool's
    ///         reserve and the rest to the gas pool; and the depositor
    ///         is credited one unit of action budget for each whole
    ///         gwei the gas pool keeps.
    /// @dev    `receiptHash` binds the `deploymentId`, the ETH resource
    ///         id and every other emitted field, so a replayed event
    ///         with modified fields, or one replayed against another
    ///         deployment, hashes differently.  Seven words, where a
    ///         plain deposit's receipt binds six, so the two kinds
    ///         cannot share a receipt.
    event DepositWithFeeInitiated(
        address indexed sender,
        uint256 userAmount,
        uint256 poolAmount,
        uint256 ammSeedAmount,
        uint64 depositorNonce,
        bytes32 receiptHash
    );

    /// @notice Deposit native ETH with a user-chosen fee split.  The
    ///         caller picks `chosenFeeBps` within the deployment's
    ///         immutable `[minFeeBps, maxFeeBps]` range; the fee
    ///         (`poolAmount`) accrues to the gas pool and the remainder
    ///         (`userAmount`) is credited to the caller on L2, with the
    ///         action budget the fee buys.
    /// @param  amount       What is split, in wei.
    /// @param  chosenFeeBps The fee in basis points (1/10000).  Must
    ///         lie in `[minFeeBps, maxFeeBps]`.
    function depositETHWithFee(uint256 amount, uint16 chosenFeeBps)
        external
        payable
        nonReentrant
    {
        if (amount == 0) revert ZeroDeposit();
        if (chosenFeeBps < minFeeBps) revert FeeBpsBelowMin(chosenFeeBps);
        if (chosenFeeBps > maxFeeBps) revert FeeBpsAboveMax(chosenFeeBps);

        uint256 left = _pay(amount);

        // Floor division.  poolAmount = floor(amount * chosenFeeBps / 10000)
        // <= floor(amount * maxFeeBps / 10000) <= floor(amount * 5000 / 10000)
        // = floor(amount / 2) <= amount, because maxFeeBps <= MAX_FEE_BPS_CAP =
        // 5000 (constructor-enforced) and chosenFeeBps <= maxFeeBps
        // (checked above).  Hence userAmount = amount - poolAmount >= 0, so
        // the subtraction is safe under `unchecked`.  The checked
        // multiply amount * chosenFeeBps cannot overflow for any realistic
        // value (ETH supply ~ 2^87 wei); a hypothetical overflow
        // reverts rather than wrapping silently.
        uint256 poolAmount = (amount * uint256(chosenFeeBps)) / 10_000;
        uint256 userAmount;
        unchecked {
            userAmount = amount - poolAmount;
        }

        _refund(_registerDepositWithFee(userAmount, poolAmount, left));
    }

    /// @notice Fee deposit bookkeeping: holds the whole deposit against
    ///         ether's limit, computes the swap pool's seed, bumps the
    ///         per-depositor nonce, emits the receipt and records the
    ///         deposit in the inbox.
    /// @dev    The receipt binds `ammSeedAmount` as an INDEPENDENT
    ///         field because it is not a function of `poolAmount` and
    ///         `ammSeedRatioBps` alone: `_ammSeedSplit` also returns
    ///         zero without BOLD.
    ///         An ingestor reads it from the event.
    /// @param  left what the call brought besides the deposit.
    /// @return what is left of it.
    function _registerDepositWithFee(uint256 userAmount, uint256 poolAmount, uint256 left)
        internal
        returns (uint256)
    {
        // The whole deposit counts, however it is split.
        _lock(RESOURCE_ID_NATIVE_ETH, userAmount + poolAmount);

        // The seed stays in this contract's general escrow, already
        // counted in what is locked; it backs the L2 reserve
        // actor's balance.
        uint256 ammSeedAmount = _ammSeedSplit(poolAmount);

        uint64 nonce = depositNonce[msg.sender];
        bytes32 receiptHash = keccak256(
            abi.encode(
                deploymentId,
                msg.sender,
                RESOURCE_ID_NATIVE_ETH,
                userAmount,
                poolAmount,
                ammSeedAmount,
                nonce
            )
        );
        unchecked {
            depositNonce[msg.sender] = nonce + 1;
        }
        emit DepositWithFeeInitiated(
            msg.sender, userAmount, poolAmount, ammSeedAmount, nonce, receiptHash
        );
        return _recordInInbox(RESOURCE_ID_NATIVE_ETH, userAmount, poolAmount, ammSeedAmount, left);
    }

    /// @notice Workstream GP.11.2 as re-cut by Workstream SB (the
    ///         L2-primary pool topology): compute the AMM-liquidity SEED
    ///         SPLIT of a pool fee — without accruing any L1 reserve.
    ///         The seed leg is credited ON L2: the L2 `depositWithFee`
    ///         law's third leg credits `Bridge.ammReserveActor` with the
    ///         `ammSeedAmount` this function reports (read from the
    ///         canonical `DepositWithFeeInitiated` event, bound in the
    ///         receipt hash), and the wei itself stays in this contract's
    ///         GENERAL ESCROW backing that L2 balance — counted
    ///         as locked like any deposit.  (The excised L1 books
    ///         are gone; the L2 reserve actor's balances ARE the pool.)
    /// @param  poolAmount  The pool fee to split.
    /// @return ammSeedAmount  `floor(poolAmount * ammSeedRatioBps / 10000)`
    ///                     (`0` when the AMM is disabled or the seed floors
    ///                     to zero).
    ///                     The free-pool remainder is
    ///                     `poolAmount - ammSeedAmount`.
    /// @dev    `ammSeedRatioBps <= MAX_AMM_SEED_RATIO_BPS = 8000 < 10000`
    ///         (constructor-enforced), so `ammSeedAmount <= poolAmount` and
    ///         the free-pool remainder is non-negative.  The `poolAmount *
    ///         ratio` multiply uses checked arithmetic: physically
    ///         unreachable to overflow (`poolAmount` is bounded by
    ///         ether's limit, `ratio <= 8000`), and a hypothetical
    ///         overflow reverts rather than wrapping.
    /// @dev    `view` is the structural enforcement of the non-accrual:
    ///         the compiler refuses any storage write here, so the
    ///         L2-primary topology cannot silently regress.  `internal`
    ///         (not `private`) so a test harness can drive all branches
    ///         directly.
    function _ammSeedSplit(uint256 poolAmount) internal view returns (uint256 ammSeedAmount) {
        uint16 ratio = ammSeedRatioBps;
        // AMM disabled at construction: the entire poolAmount is free pool.
        if (ratio == 0) {
            return 0;
        }
        // The AMM is an ETH<->BOLD pair: with BOLD disabled it can NEVER
        // swap, so a seed split would only divert ETH fees toward a
        // reserve actor that can never trade them back.  A BOLD-disabled
        // deployment therefore splits NOTHING regardless of the
        // configured ratio — the whole poolAmount goes to the gas pool.
        if (!boldEnabled) {
            return 0;
        }
        ammSeedAmount = (poolAmount * uint256(ratio)) / 10_000;
    }

    // ------------------------------------------------------------------
    // E.1.3 Withdrawal redemption
    // ------------------------------------------------------------------

    /// @notice A withdrawal was paid, to its recipient or to its buyer.
    event WithdrawalRedeemed(
        uint64 indexed wdId,
        address indexed recipient,
        uint64 indexed resourceId,
        uint256 amount,
        uint256 period
    );

    /// @notice Somebody bought what `record` stands for.  Whether the ledger
    ///         has such a withdrawal shows only once its period has settled.
    event WithdrawalSold(
        uint64 indexed wdId, address indexed buyer, bytes32 indexed record, uint256 price
    );

    error NotOnSale();
    error AlreadySold();
    /// @dev The highest fee now is `highest`.
    error FeeTooHigh(uint256 highest);
    /// @dev This chain does not have the block that the buyer saw, or nothing
    ///      kept the withdrawal's turn from changing after it.
    error WrongBlock();

    /// @notice Blocks in which the fee of a sale rises: an hour.
    uint256 public constant SALE_RISE_BLOCKS = 300;

    /// @notice A withdrawal as the ledger records it, under its number:
    ///         Lean's `PendingWithdrawal`.
    struct PendingWithdrawal {
        uint64 resourceId;
        address recipientL1;
        uint256 amount;
        uint256 maxFee;
        uint64 position;
        uint64 wdId;
    }

    /// @notice Who bought a withdrawal, by its record.
    mapping(bytes32 record => address) public buyerOf;

    /// @notice Buy a withdrawal: its recipient gets the amount less `fee` now,
    ///         from the caller, and the bridge will pay the caller.
    /// @dev    Lean's `PayoutBook.act`.  The bridge cannot say yet whether the
    ///         ledger has the withdrawal.  The caller has to know that from the
    ///         blobs of all turns up to the withdrawal's, and pays for nothing
    ///         if it is wrong.
    /// @param  wd     the withdrawal.
    /// @param  fee    what the caller keeps, at most `highestFee(wd)`.
    /// @param  number a block of L1, one of the last 256, that comes after
    ///         everything that could still change the withdrawal's turn.
    /// @param  named  its hash: the sale fails on a chain that has another.
    function buyWithdrawal(
        PendingWithdrawal calldata wd,
        uint256 fee,
        uint256 number,
        bytes32 named
    ) external payable nonReentrant {
        if (inbox.CHAIN().closed() != 0) revert ChainIsClosed();
        if (wd.recipientL1 == address(0)) revert InvalidRecipient();
        if (isRedeemed(wd.wdId)) revert AlreadyRedeemed();
        bytes32 record = recordOf(wd);
        if (buyerOf[record] != address(0)) revert AlreadySold();
        if (
            number + 1 < inbox.START() + ClaimClock.turnCloses(_turnOf(wd)) || named == 0
                || blockhash(number) != named
        ) revert WrongBlock();
        uint256 highest = highestFee(wd);
        if (fee > highest) revert FeeTooHigh(highest);

        buyerOf[record] = msg.sender;
        uint256 price = wd.amount - fee;
        emit WithdrawalSold(wd.wdId, msg.sender, record, price);
        if (wd.resourceId == RESOURCE_ID_NATIVE_ETH) {
            if (msg.value != price) revert EthValueMismatch(price, msg.value);
            Address.sendValue(payable(wd.recipientL1), price);
        } else {
            if (msg.value != 0) revert EthValueMismatch(0, msg.value);
            _tokenOf(wd.resourceId).safeTransferFrom(msg.sender, wd.recipientL1, price);
        }
    }

    /// @notice The highest fee that a buyer of a withdrawal may keep in this
    ///         block: Lean's `saleFee`.
    function highestFee(PendingWithdrawal calldata wd) public view returns (uint256) {
        uint256 turn = _turnOf(wd);
        uint256 opens = ClaimClock.turnCloses(turn);
        // The first block in which the period could settle.
        uint256 ends =
            ClaimClock.periodCloses(turn / ClaimClock.PERIOD_TURNS) + ClaimClock.STAND_BLOCKS;
        uint256 now_ = block.number - inbox.START();
        if (now_ < opens || ends <= now_) revert NotOnSale();
        uint256 limit = Math.min(wd.maxFee, wd.amount);
        uint256 top = opens + SALE_RISE_BLOCKS;
        return now_ < top
            ? Math.mulDiv(limit, now_ - opens, SALE_RISE_BLOCKS)
            : Math.mulDiv(limit, ends - now_, ends - top);
    }

    /// @notice What stands for a withdrawal: the hash of what its cell holds.
    function recordOf(PendingWithdrawal calldata wd) public pure returns (bytes32) {
        return keccak256(
            StepWrites.derivePendingCellValue(
                wd.resourceId,
                abi.encodePacked(wd.recipientL1),
                wd.amount,
                wd.maxFee,
                wd.position,
                wd.wdId
            )
        );
    }

    /// @dev The turn a withdrawal was made in.
    function _turnOf(PendingWithdrawal calldata wd) private pure returns (uint256) {
        return wd.position / ClaimClock.TURN_SLOTS;
    }

    /// @dev The token of a resource that is not ETH.
    function _tokenOf(uint64 resourceId) private view returns (IERC20) {
        address token = _assets[resourceId].token;
        if (token == address(0)) revert UnsupportedResource();
        return IERC20(token);
    }

    /// @notice Pay a withdrawal to its buyer, and to its recipient if it has
    ///         none.  Anybody may call this.
    /// @dev    The check is Lean's `withdrawalOpens`: what passes is exactly
    ///         what the ledger recorded (`withdrawal_claim_sound`), and every
    ///         withdrawal in the ledger passes (`withdrawal_claim_complete`).
    ///         A withdrawal stays in the ledger, so any later settled period
    ///         shows it too.
    /// @param  period a settled period, one of the last 128.
    /// @param  wd     the withdrawal.
    /// @param  proof  opens its cell under the period's state root.
    function withdrawWithProof(
        uint256 period,
        PendingWithdrawal calldata wd,
        SmtMultiVerifier.Proof calldata proof
    ) external nonReentrant {
        // Some tokens let a transfer to the zero address pass.
        if (wd.recipientL1 == address(0)) revert InvalidRecipient();
        if (isRedeemed(wd.wdId)) revert AlreadyRedeemed();

        // The record names its own cell.
        bytes32 key = StepWrites.cellKey(StepWrites.CELL_BRIDGE_PENDING, wd.wdId, 0);
        bytes32 record = recordOf(wd);
        bytes32 leaf = SmtMultiVerifier.leafHash(key, record);
        if (SmtMultiVerifier.rootOf(key, leaf, proof) != inbox.CHAIN().confirmedStateRoot(period)) {
            revert InvalidProof();
        }

        _redeemed[wd.wdId >> 8] |= uint256(1) << (wd.wdId & 0xff);
        address owner = buyerOf[record];
        if (owner == address(0)) owner = wd.recipientL1;
        _release(wd.resourceId, owner, wd.amount);
        emit WithdrawalRedeemed(wd.wdId, owner, wd.resourceId, wd.amount, period);
    }

    /// @dev Pay out something that was locked.  The ledger owes no more of an
    ///      asset than was deposited, so there is enough while the settled
    ///      roots are true (`chain_solvent`, `exit_covered`).
    function _release(uint64 resourceId, address to, uint256 amount) private {
        uint256 locked = _assets[resourceId].locked;
        if (locked < amount) revert BridgeAccountingMismatch(locked, amount);
        unchecked {
            _assets[resourceId].locked = locked - amount;
        }
        if (resourceId == RESOURCE_ID_NATIVE_ETH) {
            Address.sendValue(payable(to), amount);
        } else {
            _tokenOf(resourceId).safeTransfer(to, amount);
        }
    }

    /// @notice Whether a withdrawal has been paid.
    function isRedeemed(uint64 wdId) public view returns (bool) {
        return (_redeemed[wdId >> 8] >> (wdId & 0xff)) & 1 != 0;
    }

    // ------------------------------------------------------------------
    // The exit
    //
    // Once the claim chain is closed for good (`KnomosisClaimChain.close`),
    // everybody is paid what the last settled state owes them: Lean's
    // `ExitClaim` (`LegalKernel/Runtime/Exit.lean`).  Withdrawals in it are
    // paid by `withdrawWithProof`, as before.
    //
    // Anybody may make these calls, for anybody.  An account's money goes to
    // the address that the inbox gave the account's number to, `owner`, and a
    // room's to the address in its charter.  Then `owner` counts for nothing,
    // and the last of the openings is the room's cell.
    // ------------------------------------------------------------------

    /// @notice A cell's value under the last settled root.
    struct Opening {
        bytes value;
        SmtMultiVerifier.Proof proof;
    }

    /// @notice The exit paid a claim.  `claim` is the key of the cell it is
    ///         about: a balance's, a budget's, an order's, or that of the
    ///         credit that a deposit never got.  For a party of a deal it is
    ///         the hash of the deal's key and the party.
    event ExitPaid(
        bytes32 indexed claim, address indexed to, uint64 indexed resourceId, uint256 amount
    );

    /// @notice Nothing is sold any more.
    error ChainIsClosed();
    /// @notice There is no exit while the claim chain is open.
    error ChainIsOpen();
    /// @notice The last settled state owes nothing by that claim, or it was
    ///         paid.
    error NothingOwed();
    /// @notice The account is not that address's, or belongs to nobody on L1.
    error NotTheOwner();
    /// @notice The inbox has no such deposit.
    error NoSuchDeposit();
    /// @notice The claim takes so many openings.
    error WrongOpenings(uint256 expected);

    /// @notice Whether the exit has paid a claim.
    mapping(bytes32 claim => bool) public exitPaid;

    /// @notice Pay an account's balance of a resource.
    /// @param  openings the balance's cell.
    function exitBalance(
        uint64 resourceId,
        uint64 account,
        address owner,
        Opening[] calldata openings
    ) external nonReentrant {
        (bytes32 cell, address to) =
            _claim(StepWrites.CELL_BALANCE, resourceId, account, account, owner, openings, 1);
        _payExit(cell, to, resourceId, StepWrites.decodeAmount(openings[0].value));
    }

    /// @notice Pay an account's unspent action budget: a gwei for each unit.
    /// @param  openings the budget's cell.
    function exitBudget(uint64 account, address owner, Opening[] calldata openings)
        external
        nonReentrant
    {
        (bytes32 cell, address to) =
            _claim(StepWrites.CELL_BUDGET, account, 0, account, owner, openings, 1);
        _payExit(
            cell, to, RESOURCE_ID_NATIVE_ETH, StepWrites.decodeCounter(openings[0].value) * 1 gwei
        );
    }

    /// @notice Pay a swap order that was not settled what its round pays it.
    ///         Every round in a settled state is over.
    /// @param  round    the round's number.
    /// @param  from     the resource the order paid in: 0 or 1.
    /// @param  openings the order's cell and the round's.
    function exitOrder(
        uint64 round,
        uint64 from,
        uint64 account,
        address owner,
        Opening[] calldata openings
    ) external nonReentrant {
        (bytes32 cell, address to) = _claim(
            StepWrites.CELL_SWAP + 2, uint256(round) << 64 | from, account, account, owner, openings, 2
        );
        _open(StepWrites.CELL_SWAP + 1, round, 0, openings[1]);
        if (openings[0].value.length == 0 || openings[1].value.length == 0) revert NothingOwed();
        uint256 amount = SwapSteps.orderPays(openings[1].value, openings[0].value, from);
        _payExit(cell, to, from == 0 ? RESOURCE_ID_BOLD : RESOURCE_ID_NATIVE_ETH, amount);
    }

    /// @notice Pay a party of an open deal what it gets: by the deal's result
    ///         if that was final when the settled turns ended, and else as if
    ///         nobody had decided.
    /// @param  payer    the deal's payer, whose number it has.
    /// @param  number   the deal's number.
    /// @param  party    who is paid: 0 the payer, 1 the payee, 2 whoever
    ///                  appealed, who gets what is left of the bond.
    /// @param  account  the party's account.
    /// @param  openings the deal's cell.
    function exitDeal(
        uint64 payer,
        uint64 number,
        DealSteps.Party party,
        uint64 account,
        address owner,
        Opening[] calldata openings
    ) external nonReentrant {
        (bytes32 cell, address to) = _claim(
            StepWrites.CELL_DEAL + 3, uint256(payer) << 64 | number, 0, account, owner, openings, 1
        );
        if (openings[0].value.length == 0) revert NothingOwed();
        // Turns are counted in blocks.
        // forge-lint: disable-next-line(unsafe-typecast)
        uint64 next = uint64(inbox.CHAIN().marker() * ClaimClock.PERIOD_TURNS);
        (uint64 resourceId, uint64 owed, uint256 amount) =
            DealSteps.dueAt(openings[0].value, next, party);
        if (owed != account) revert NothingOwed();
        // Each party is paid once.
        _payExit(keccak256(abi.encode(cell, party)), to, resourceId, amount);
    }

    /// @notice Give back a deposit that the last settled state has not
    ///         credited.
    /// @param  turn     the turn it was recorded for, as the inbox logged it.
    /// @param  first    its slot there, counted from the first of the deposits'.
    /// @param  openings the deposit counter's cell.
    function exitDeposit(
        uint256 turn,
        uint256 first,
        IKnomosisDepositInbox.Deposit calldata d,
        address owner,
        Opening[] calldata openings
    ) external nonReentrant {
        if (!inbox.hasDeposit(turn, first, d)) revert NoSuchDeposit();
        (bytes32 cell, address to) =
            _claim(StepWrites.CELL_BRIDGE_NEXT_DEPOSIT, 0, 0, d.account, owner, openings, 1);
        // The ledger credits them in order.
        if (d.id < StepWrites.decodeCounter(openings[0].value)) revert NothingOwed();
        // Only ether has a part for the pool.
        _payExit(keccak256(abi.encode(cell, d.id)), to, d.forPool == 0 ? d.resource : RESOURCE_ID_NATIVE_ETH, d.forOwner + d.forPool);
    }

    /// @dev Open the cell a claim is about, the first of `openings`, and say
    ///      who is paid for `account`.  Its own cells are the first `cells`.
    function _claim(
        uint8 kind,
        uint256 keyA,
        uint256 keyB,
        uint64 account,
        address owner,
        Opening[] calldata openings,
        uint256 cells
    ) private view returns (bytes32 cell, address to) {
        if (inbox.CHAIN().closed() == 0) revert ChainIsOpen();
        bool isRoom = account >= RoomFields.FIRST_TREASURY;
        if (isRoom) ++cells;
        if (openings.length != cells) revert WrongOpenings(cells);
        cell = _open(kind, keyA, keyB, openings[0]);
        if (isRoom) {
            Opening calldata room = openings[cells - 1];
            _open(StepWrites.CELL_ROOM, RoomFields.roomOf(account), 0, room);
            // The address is behind the registrar, the steward and the hash of
            // the charter.
            if (room.value.length != 0) (to,) = CBEDecode.readAddressExact(room.value, 59);
        } else if (account != 0 && inbox.accountOf(owner) == account) {
            // Accounts 0 to 3 are the ledger's own.  The inbox gives nobody
            // their numbers, and says 0 of an address without one.
            to = owner;
        }
        if (to == address(0)) revert NotTheOwner();
    }

    /// @dev Check that a cell has a value under the last settled root.
    function _open(uint8 kind, uint256 keyA, uint256 keyB, Opening calldata opening)
        private
        view
        returns (bytes32 key)
    {
        key = StepWrites.cellKey(kind, keyA, keyB);
        bytes32 leaf = StepWrites.cellLeaf(kind, key, opening.value);
        if (SmtMultiVerifier.rootOf(key, leaf, opening.proof) != inbox.CHAIN().lastStateRoot()) {
            revert InvalidProof();
        }
    }

    /// @dev Pay a claim, once.
    function _payExit(bytes32 claim, address to, uint64 resourceId, uint256 amount) private {
        if (amount == 0 || exitPaid[claim]) revert NothingOwed();
        exitPaid[claim] = true;
        _release(resourceId, to, amount);
        emit ExitPaid(claim, to, resourceId, amount);
    }

    // ------------------------------------------------------------------
    // The end of BOLD deposits
    // ------------------------------------------------------------------

    /// @notice Deposits of BOLD have ended.  `shutdownBranch` is a Liquity V2
    ///         branch that was shut down, at `branchShutdownTime`.
    event BoldCircuitClosed(
        uint256 timestamp, address indexed shutdownBranch, uint256 branchShutdownTime
    );

    /// @notice Anybody stops deposits of BOLD, for good, once a Liquity V2
    ///         collateral branch says it was shut down: its oracle failed,
    ///         say, or its collateral is worth too little.
    /// @dev    A branch that can't be read hides none of the others.  The
    ///         reads are static calls, so a branch changes nothing here.
    ///         Where Liquity V2 is not, this always reverts.
    function closeBoldCircuitIfAnyLiquityBranchShutdown() external {
        if (boldCircuitClosed) return;
        address[3] memory branches = [
            LIQUITY_V2_TROVE_MANAGER_ETH,
            LIQUITY_V2_TROVE_MANAGER_WSTETH,
            LIQUITY_V2_TROVE_MANAGER_RETH
        ];
        bool unread = false;
        for (uint256 i = 0; i < 3; ++i) {
            (bool ok, uint256 t) = _readLiquityShutdownTime(branches[i]);
            if (!ok) {
                unread = true;
            } else if (t != 0) {
                boldCircuitClosed = true;
                emit BoldCircuitClosed(block.timestamp, branches[i], t);
                return;
            }
        }
        if (unread) revert LiquityV2ReadFailed();
        revert NoLiquityBranchShutdown();
    }

    /// @dev When a branch was shut down, and 0 if it was not.  A call that
    ///      reverts, or gives anything but one word, reads nothing.
    function _readLiquityShutdownTime(address troveManager)
        private
        view
        returns (bool ok, uint256 time)
    {
        bytes memory data;
        // The gas it may use bounds what it can return.
        // forge-lint: disable-start(return-bomb)
        (ok, data) = troveManager.staticcall{gas: LIQUITY_ORACLE_READ_GAS}(
            abi.encodeCall(ILiquityV2TroveManager.shutdownTime, ())
        );
        // forge-lint: disable-end(return-bomb)
        ok = ok && data.length == 32;
        if (ok) time = abi.decode(data, (uint256));
    }

    /// @notice Gas forwarded to each Liquity-V2 TroveManager `shutdownTime`
    ///         read in `_readLiquityShutdownTime`.  Generous for a public
    ///         storage getter (~3-5k in practice); bounds the
    ///         malicious-TroveManager griefing surface.  Constitutional
    ///         tuning constant; pinned by the GP.5.2 audit gate (source
    ///         tripwire) AND at runtime by
    ///         `BoldCircuitBreaker.t.sol::test_liquityOracleReadGas_pinned`.
    ///         `public` so off-chain monitors / keeper bots can query it
    ///         programmatically without having to read the source.
    uint256 public constant LIQUITY_ORACLE_READ_GAS = 100_000;

    // ------------------------------------------------------------------
    // ETH receive — only via depositETH; reject bare transfers
    // ------------------------------------------------------------------

    /// @notice Reject bare ETH transfers; users must call
    ///         `depositETH()` so the receipt is registered.
    receive() external payable {
        revert("KnomosisBridge: bare ETH transfers not allowed; use depositETH()");
    }
}
