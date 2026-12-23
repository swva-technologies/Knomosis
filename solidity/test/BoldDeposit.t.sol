// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {Test} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {SmtVerifier} from "src/lib/SmtVerifier.sol";
import {BoldTestSupport} from "test/utils/BoldTestSupport.sol";
import {DepositEventDecoder} from "test/utils/DepositEventDecoder.sol";
import {
    MockBold,
    FeeOnTransferBold,
    WrongSymbolBold,
    RevertingSymbolBold,
    ReturnsFalseBold
} from "test/utils/MockBold.sol";
import {WithdrawalFlowHarness} from "test/utils/WithdrawalFlowHarness.sol";
import {freeInbox} from "./utils/FreeInbox.sol";

/// @title BoldDepositTest
/// @notice BOLD through the bridge: the constructor's authenticity
///         checks, the reserved resource id, deposits by `depositERC20`,
///         the action budget bought by ETH sent along, and the
///         round trip out through `withdrawWithProof`.
///
/// @dev    On mainnet BOLD's address is a compile-time pin, so a mock is
///         placed there with `vm.etch` before each deployment.  The etch
///         copies runtime code and resets storage, hence `MockBold`'s
///         `pure` `symbol()` and the mint after it.
contract BoldDepositTest is Test, DepositEventDecoder, WithdrawalFlowHarness, BoldTestSupport {
    address private alice = address(0xA1);

    /// @dev Mirror of `KnomosisBridge.RESOURCE_ID_BOLD`.
    uint64 private constant RESOURCE_BOLD = 1;

    /// @dev Attestor key for the withdrawal test, which signs a root.
    uint256 private constant ATTESTOR_PK = 0xA77E5709;

    /// @dev The roles a BOLD-enabled deployment requires.  The circuit
    ///      breaker's own suite is `BoldCircuitBreaker.t.sol`.
    address private constant BOLD_BREAKER = address(0xB12E6B6E);
    address private constant BOLD_ADMIN = address(0xAD814);
    address private constant AMM_DR = address(0xA33D6);

    function setUp() public {
        _etchBold();
    }

    /// @notice Deploy with a chosen BOLD token, TVL ceiling and map of
    ///         other ERC-20s.  The swap pool is on, so a deposit that
    ///         seeded it would show.
    function _deploy(
        address boldAddr,
        uint256 tvlCap,
        uint64[] memory rids,
        address[] memory toks
    ) internal returns (KnomosisBridge) {
        return new KnomosisBridge(
            KnomosisBridge.ConstructorArgs({
                knomosisVersionTag: keccak256("knomosis-bold-deposit-test"),
                attestor: vm.addr(ATTESTOR_PK),
                disputeVerifier: address(0xDEAD),
                sequencerStake: address(0xBEEF),
                migration: address(0),
                disputeWindowBlocks: 100,
                maxRedemptionWindowBlocks: 50,
                maxAttestationStaleBlocks: 200,
                cooldownBlocks: 50,
                tvlCap: tvlCap,
                inbox: freeInbox(),
                minFeeBps: 0,
                maxFeeBps: 5000,
                boldTokenAddress: boldAddr,
                boldTvlCap: tvlCap,
                boldCircuitBreaker: BOLD_BREAKER,
                boldAdmin: BOLD_ADMIN,
                enableLiquityAutoCircuitTrigger: false,
                ammSeedRatioBps: 5000,
                ammDisasterRecovery: AMM_DR,
                erc20ResourceIds: rids,
                erc20TokenAddrs: toks
            })
        );
    }

    /// @notice No other ERC-20 and no TVL ceiling.
    function _deployToken(address boldAddr) internal returns (KnomosisBridge) {
        return _deploy(boldAddr, 2 ** 192, new uint64[](0), new address[](0));
    }

    /// @notice One extra resource and no TVL ceiling.
    function _deployWithResource(address boldAddr, uint64 rid, address tok)
        internal
        returns (KnomosisBridge)
    {
        uint64[] memory rids = new uint64[](1);
        rids[0] = rid;
        address[] memory toks = new address[](1);
        toks[0] = tok;
        return _deploy(boldAddr, 2 ** 192, rids, toks);
    }

    /// @notice Deposit `amount` BOLD as alice with `value` wei alongside.
    ///         The prank precedes the one external call, so a caller can
    ///         arm `vm.expectRevert` immediately before.
    function _deposit(KnomosisBridge bridge, uint256 amount, uint256 value) internal {
        vm.prank(alice);
        bridge.depositERC20{value: value}(RESOURCE_BOLD, MockBold(BOLD), amount, value);
    }

    // ------------------------------------------------------------------
    // Constant pins
    // ------------------------------------------------------------------

    /// @notice Pin the BOLD constitutional constants against the local
    ///         mirror + the documented values, and confirm `boldEnabled`
    ///         reflects the constructor's opt-in.
    function test_boldConstants_pinned() public {
        KnomosisBridge bridge = _deployToken(BOLD);
        // THE pin.  `BOLD` is `BoldTestSupport`'s literal — the test
        // tree's only copy — and this is the one assertion standing
        // between it and the deployed constant.  Two independently
        // written values with one comparison between them; the raw
        // literal that used to sit here as a second assertion was the
        // same value a third time, so it could only ever have agreed.
        assertEq(bridge.BOLD_TOKEN_ADDRESS(), BOLD, "BOLD_TOKEN_ADDRESS pin");
        assertEq(bridge.RESOURCE_ID_BOLD(), RESOURCE_BOLD, "RESOURCE_ID_BOLD");
        assertEq(bridge.RESOURCE_ID_BOLD(), 1, "RESOURCE_ID_BOLD == 1");
        assertEq(
            keccak256(bytes(bridge.EXPECTED_BOLD_SYMBOL())),
            keccak256(bytes("BOLD")),
            "EXPECTED_BOLD_SYMBOL"
        );
        assertTrue(bridge.boldEnabled(), "boldEnabled true for a BOLD deployment");
    }

    // ------------------------------------------------------------------
    // Deposits
    // ------------------------------------------------------------------

    /// @notice A plain BOLD deposit locks the full amount, in both TVL
    ///         counters, and pays the gas pool nothing.
    function testFuzz_deposit_locksTheFullAmount(uint256 amount) public {
        amount = (amount % 1e30) + 1;
        KnomosisBridge bridge = _deployToken(BOLD);
        _mintApprove(bridge, alice, amount);

        vm.recordLogs();
        _deposit(bridge, amount, 0);
        Vm.Log[] memory logs = vm.getRecordedLogs();

        assertEq(_countDeposits(logs, PLAIN_SIG), 1, "one plain deposit");
        assertEq(_countDeposits(logs, FEE_SIG), 0, "no fee deposit without ETH");
        assertEq(MockBold(BOLD).balanceOf(address(bridge)), amount, "bridge holds the BOLD");
        assertEq(bridge.totalLockedValue(), amount, "TVL");
        assertEq(bridge.boldTotalLockedValue(), amount, "BOLD TVL");
        assertEq(bridge.depositNonce(alice), 1, "one nonce");
    }

    /// @notice ETH sent along is a second deposit, all of it pool fee,
    ///         so the depositor arrives with action budget.  Each deposit
    ///         takes its own nonce, and the ETH counts toward the global
    ///         TVL but not BOLD's.
    function testFuzz_deposit_ethAlongBuysBudget(uint256 amount, uint256 value) public {
        amount = (amount % 1e30) + 1;
        value = (value % 1e24) + 1;
        KnomosisBridge bridge = _deployToken(BOLD);
        _mintApprove(bridge, alice, amount);
        vm.deal(alice, value);

        vm.recordLogs();
        _deposit(bridge, amount, value);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        assertEq(_countDeposits(logs, PLAIN_SIG), 1, "one plain deposit");
        assertEq(_countDeposits(logs, FEE_SIG), 1, "one fee deposit");

        DepositReceipt memory r = _findDepositReceipt(logs);
        assertEq(r.sender, alice, "credited to the depositor");
        assertEq(r.userAmount, 0, "no ETH credited to the user");
        assertEq(r.poolAmount, value, "all of it is fee");
        assertEq(r.ammSeedAmount, value / 2, "the seed ratio applies as to any fee");
        assertEq(r.nonce, 1, "the BOLD deposit took nonce 0");
        assertEq(r.receiptHash, _receiptHashOf(bridge.deploymentId(), r), "receipt");

        assertEq(address(bridge).balance, value, "bridge holds the ETH");
        assertEq(bridge.totalLockedValue(), amount + value, "TVL counts both");
        assertEq(bridge.boldTotalLockedValue(), amount, "BOLD TVL counts BOLD only");
        assertEq(bridge.depositNonce(alice), 2, "two nonces");
    }

    /// @notice The global cap sees the ETH too, and the whole deposit
    ///         reverts with it.
    function test_revert_deposit_ethAlongPastTheCap() public {
        KnomosisBridge bridge = _deploy(BOLD, 1 ether, new uint64[](0), new address[](0));
        _mintApprove(bridge, alice, 1 ether);
        vm.deal(alice, 1);
        vm.expectRevert(KnomosisBridge.TvlCapReached.selector);
        _deposit(bridge, 1 ether, 1);
        assertEq(MockBold(BOLD).balanceOf(alice), 1 ether, "BOLD returned with the revert");
    }

    /// @notice Another asset's deposit also carries budget, and does not
    ///         touch BOLD's counter.
    function test_depositERC20_ethAlong_otherAsset() public {
        MockBold tok = new MockBold();
        KnomosisBridge bridge = _deployWithResource(BOLD, 7, address(tok));
        tok.mint(alice, 5);
        vm.deal(alice, 3);
        vm.prank(alice);
        tok.approve(address(bridge), 5);
        vm.prank(alice);
        bridge.depositERC20{value: 3}(7, tok, 5, 3);
        assertEq(bridge.totalLockedValue(), 8, "TVL counts both");
        assertEq(bridge.boldTotalLockedValue(), 0, "BOLD TVL untouched");
        assertEq(bridge.depositNonce(alice), 2, "two nonces");
    }

    /// @notice With BOLD disabled its id is an ordinary unregistered one.
    function test_revert_deposit_boldDisabled() public {
        KnomosisBridge bridge = _deployToken(address(0));
        assertFalse(bridge.boldEnabled(), "BOLD disabled");
        vm.expectRevert(KnomosisBridge.UnsupportedResource.selector);
        _deposit(bridge, 1 ether, 0);
    }

    bytes32 private constant PLAIN_SIG =
        keccak256("DepositInitiated(address,uint64,address,uint256,uint64,bytes32)");
    bytes32 private constant FEE_SIG =
        keccak256("DepositWithFeeInitiated(address,uint256,uint256,uint256,uint64,bytes32)");

    function _countDeposits(Vm.Log[] memory logs, bytes32 sig) private pure returns (uint256 n) {
        for (uint256 i = 0; i < logs.length; i++) {
            if (logs[i].topics.length != 0 && logs[i].topics[0] == sig) n++;
        }
    }

    // ------------------------------------------------------------------
    // Constructor BOLD-authenticity guards
    // ------------------------------------------------------------------

    function test_revert_constructor_boldAddressMismatch() public {
        // On MAINNET (chainid 1) the canonical BOLD_TOKEN_ADDRESS pin is
        // UNCONDITIONAL: any other non-zero boldTokenAddress reverts.  The
        // chain-conditional relaxation only applies off-mainnet (see the
        // companion below), so force the mainnet path here.
        vm.chainId(1);
        address wrong = address(0x1234);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.BoldTokenAddressMismatch.selector, wrong));
        _deployToken(wrong);
    }

    /// @notice The chain-conditional relaxation (GP.5.4 §13.6 amendment): on
    ///         a NON-mainnet chain (here Sepolia, 11155111) there is no
    ///         canonical mainnet BOLD, so the operator supplies a chain-native
    ///         BOLD token.  A NON-pin address is ACCEPTED as long as it has
    ///         code and `symbol() == "BOLD"`; the effective token is exposed
    ///         via `boldToken()` and bound to `RESOURCE_ID_BOLD`.  The mainnet
    ///         authenticity pin (asserted above) is unaffected.
    function test_constructor_boldAcceptsOperatorTokenOffMainnet() public {
        vm.chainId(11_155_111);
        MockBold sepoliaBold = new MockBold(); // code present, symbol() == "BOLD"
        address tok = address(sepoliaBold);
        assertTrue(tok != BOLD, "companion must use a NON-pin address");
        KnomosisBridge b = _deployToken(tok);
        assertTrue(b.boldEnabled(), "BOLD enabled off-mainnet with an operator token");
        assertEq(b.boldToken(), tok, "effective boldToken is the operator-supplied token");
        assertEq(b.resourceToken(RESOURCE_BOLD), tok, "BOLD resource bound to the operator token");
    }

    /// @notice The mainnet ACCEPT branch: at chainid 1 the canonical
    ///         BOLD_TOKEN_ADDRESS pin is REQUIRED, and a construction WITH the
    ///         pinned token succeeds.  The effective `boldToken` IS the pin, so
    ///         every runtime BOLD path on mainnet is byte-identical to the
    ///         pre-amendment contract.  (`setUp()` already etched a conformant
    ///         MockBold at the pinned address.)
    function test_constructor_boldAcceptsPinnedTokenOnMainnet() public {
        vm.chainId(1);
        KnomosisBridge b = _deployToken(BOLD);
        assertTrue(b.boldEnabled(), "BOLD enabled at chainid 1 with the canonical pin");
        assertEq(b.boldToken(), BOLD, "effective boldToken is the canonical pin on mainnet");
        assertEq(b.resourceToken(RESOURCE_BOLD), BOLD, "BOLD resource bound to the pin on mainnet");
    }

    function test_revert_constructor_boldSymbolMismatch() public {
        // BOLD address pin passes, but symbol() != "BOLD".
        WrongSymbolBold impl = new WrongSymbolBold();
        vm.etch(BOLD, address(impl).code);
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.BoldTokenSymbolMismatch.selector, "NOTBOLD")
        );
        _deployToken(BOLD);
    }

    function test_revert_constructor_boldSymbolReverts() public {
        // symbol() reverts -> caught -> BoldTokenSymbolUnavailable.
        RevertingSymbolBold impl = new RevertingSymbolBold();
        vm.etch(BOLD, address(impl).code);
        vm.expectRevert(KnomosisBridge.BoldTokenSymbolUnavailable.selector);
        _deployToken(BOLD);
    }

    function test_revert_constructor_boldNoCodeAtPin() public {
        // No code at the pinned address -> symbol() call to empty code
        // reverts -> caught -> BoldTokenSymbolUnavailable.
        vm.etch(BOLD, hex"");
        vm.expectRevert(KnomosisBridge.BoldTokenSymbolUnavailable.selector);
        _deployToken(BOLD);
    }

    // ------------------------------------------------------------------
    // RESOURCE_ID_BOLD reservation + auto-binding
    // ------------------------------------------------------------------

    function test_boldAutoBindsResourceId1() public {
        // BOLD enabled + empty resource map: the constructor auto-binds
        // (RESOURCE_ID_BOLD -> BOLD_TOKEN_ADDRESS), so BOLD withdrawals
        // resolve to the canonical token with no deployer action.
        KnomosisBridge bridge = _deployToken(BOLD);
        assertTrue(bridge.boldEnabled(), "boldEnabled");
        assertEq(bridge.resourceToken(RESOURCE_BOLD), BOLD, "resourceId 1 auto-bound to BOLD");
    }

    function test_boldDisabled_resourceId1_unbound() public {
        // BOLD disabled: no auto-binding; resourceId 1 is an ordinary
        // (here unregistered) slot.
        KnomosisBridge bridge = _deployToken(address(0));
        assertEq(bridge.resourceToken(RESOURCE_BOLD), address(0), "no auto-bind when BOLD disabled");
    }

    function test_revert_constructor_boldResourceId1Reserved_nonBoldToken() public {
        // BOLD enabled + deployer tries to map resourceId 1 to a NON-BOLD
        // token: reserved -> revert (the id is auto-bound to BOLD).
        vm.expectRevert(KnomosisBridge.BoldResourceReserved.selector);
        _deployWithResource(BOLD, 1, address(0xC0FFEE));
    }

    function test_revert_constructor_boldResourceId1Reserved_evenBoldToken() public {
        // BOLD enabled + deployer tries to map resourceId 1 to BOLD
        // itself: still reserved (the id is auto-bound; the deployer must
        // not register it) -> revert.
        vm.expectRevert(KnomosisBridge.BoldResourceReserved.selector);
        _deployWithResource(BOLD, 1, BOLD);
    }

    function test_revert_constructor_boldTokenAtOtherResourceId() public {
        // BOLD enabled + deployer tries to register BOLD at a DIFFERENT
        // resourceId: reserved -> revert (BOLD lives only at id 1, so two
        // ids can never map to BOLD).
        vm.expectRevert(KnomosisBridge.BoldResourceReserved.selector);
        _deployWithResource(BOLD, 5, BOLD);
    }

    function test_boldEnabled_otherResourcesStillRegister() public {
        // BOLD enabled + deployer registers an unrelated ERC-20 at id 7:
        // accepted (only id 1 / BOLD are reserved), and BOLD is still
        // auto-bound at id 1.
        KnomosisBridge bridge = _deployWithResource(BOLD, 7, address(0xC0FFEE));
        assertEq(bridge.resourceToken(7), address(0xC0FFEE), "other ERC-20 registers");
        assertEq(bridge.resourceToken(RESOURCE_BOLD), BOLD, "BOLD auto-bound at id 1");
    }

    function test_constructor_disabledBold_resourceId1_anyToken_ok() public {
        // BOLD disabled: resourceId 1 is an ordinary ERC-20 slot, so the
        // reservation is inert and any non-zero token is accepted.
        KnomosisBridge bridge = _deployWithResource(address(0), 1, address(0xC0FFEE));
        assertTrue(!bridge.boldEnabled(), "boldEnabled false on opt-out");
        assertEq(bridge.resourceToken(RESOURCE_BOLD), address(0xC0FFEE), "rid 1 = chosen token when disabled");
    }

    function test_depositERC20_resourceId1_okWhenBoldDisabled() public {
        // When BOLD is disabled, resourceId 1 is an ordinary ERC-20 slot.
        MockBold genericTok = new MockBold();
        KnomosisBridge bridge = _deployWithResource(address(0), RESOURCE_BOLD, address(genericTok));
        assertTrue(!bridge.boldEnabled(), "BOLD disabled");

        genericTok.mint(alice, 5 ether);
        vm.prank(alice);
        genericTok.approve(address(bridge), 5 ether);
        vm.prank(alice);
        bridge.depositERC20(RESOURCE_BOLD, genericTok, 5 ether, 0);
        assertEq(
            genericTok.balanceOf(address(bridge)),
            5 ether,
            "generic ERC-20 at id 1 deposits normally when BOLD is off"
        );
    }

    // ------------------------------------------------------------------
    // Non-conformant BOLD token reverts
    // ------------------------------------------------------------------

    function test_revert_feeOnTransferBold() public {
        // A fee-on-transfer BOLD (1-wei skim) passes the symbol check but
        // trips the deposit's balance-delta guard.
        FeeOnTransferBold impl = new FeeOnTransferBold();
        vm.etch(BOLD, address(impl).code);
        KnomosisBridge bridge = _deployToken(BOLD);

        _mintApprove(bridge, alice, 100);
        // Deposit 100: bridge expects 100 received but only 99 arrives.
        vm.expectRevert(
            abi.encodeWithSelector(
                KnomosisBridge.TransferAmountMismatch.selector, uint256(100), uint256(99)
            )
        );
        _deposit(bridge, 100, 0);
    }

    function test_revert_returnsFalseBold() public {
        // transferFrom returns false without moving tokens -> SafeERC20
        // reverts (the deposit fails closed; no phantom credit).
        ReturnsFalseBold impl = new ReturnsFalseBold();
        vm.etch(BOLD, address(impl).code);
        KnomosisBridge bridge = _deployToken(BOLD);

        _mintApprove(bridge, alice, 1 ether);
        // SafeERC20 reverts with SafeERC20FailedOperation; any revert is
        // sufficient -- the deposit must not succeed.
        vm.expectRevert();
        _deposit(bridge, 1 ether, 0);

        // No state changed: TVL still zero, nonce unchanged.
        assertEq(bridge.totalLockedValue(), 0, "no TVL on failed transfer");
        assertEq(bridge.depositNonce(alice), 0, "no nonce bump on failed transfer");
    }

    function test_revert_revokedAllowance() public {
        // Mint but do NOT approve: transferFrom reverts on insufficient
        // allowance, so the whole deposit reverts.
        KnomosisBridge bridge = _deployToken(BOLD);
        MockBold(BOLD).mint(alice, 1 ether);
        vm.expectRevert();
        _deposit(bridge, 1 ether, 0);
        assertEq(bridge.totalLockedValue(), 0, "no TVL on missing allowance");
    }

    function test_revert_insufficientBalance() public {
        // Approve but never mint: transferFrom reverts on insufficient
        // balance.
        KnomosisBridge bridge = _deployToken(BOLD);
        vm.prank(alice);
        MockBold(BOLD).approve(address(bridge), 1 ether);
        vm.expectRevert();
        _deposit(bridge, 1 ether, 0);
        assertEq(bridge.totalLockedValue(), 0, "no TVL on insufficient balance");
    }

    function test_feeOnTransfer_isolatedToBold_ethUnaffected() public {
        // Even with a fee-on-transfer BOLD etched, the ETH leg is
        // independent and still works (the BOLD failure is contained).
        FeeOnTransferBold impl = new FeeOnTransferBold();
        vm.etch(BOLD, address(impl).code);
        KnomosisBridge bridge = _deployToken(BOLD);
        vm.deal(alice, 1 ether);
        vm.prank(alice);
        bridge.depositETHWithFee{value: 1 ether}(1 ether, 100);
        assertEq(bridge.totalLockedValue(), 1 ether, "ETH leg unaffected by BOLD token quirk");
    }

    // ------------------------------------------------------------------
    // End-to-end deposit -> escrow -> withdraw lifecycle
    // ------------------------------------------------------------------

    /// @notice Full BOLD lifecycle: a BOLD deposit escrows BOLD
    ///         in the bridge, the sequencer's attested state root carries
    ///         a BOLD withdrawal leaf, and after finalisation
    ///         `withdrawWithProof` pays the recipient the BOLD out of the
    ///         auto-bound `(RESOURCE_ID_BOLD -> BOLD_TOKEN_ADDRESS)` slot.
    ///         Proves the withdrawal side resolves BOLD correctly (closing
    ///         the deposit/withdraw symmetry) and that a redeemed leaf
    ///         cannot be replayed.
    function test_e2e_boldDepositThenWithdraw() public {
        KnomosisBridge bridge = _deployToken(BOLD);
        // The auto-bound resource map is what makes BOLD withdrawals work.
        assertEq(bridge.resourceToken(RESOURCE_BOLD), BOLD, "BOLD auto-bound at id 1");

        // (1) Deposit: alice bridges 1 BOLD -> 1 BOLD escrowed.
        _mintApprove(bridge, alice, 1 ether);
        _deposit(bridge, 1 ether, 0);
        assertEq(MockBold(BOLD).balanceOf(address(bridge)), 1 ether, "bridge escrowed 1 BOLD");
        assertEq(bridge.totalLockedValue(), 1 ether, "TVL == deposit");

        // (2) Build a BOLD withdrawal leaf (resourceId 1) for `recipient`,
        //     with the canonical all-empty (default-sibling) proof at SMT
        //     index 0, and compute its root.
        address recipient = address(0xBEEFCAFE);
        uint64 wAmount = 400_000;
        uint64 idx = 0;
        bytes memory leaf = _encodeWithdrawalLeaf(
            // l2LogIndex DELIBERATELY differs from the tree position: the
            // two counters diverge in production, and the L1 used to
            // bind the proof index to this one.
            RESOURCE_BOLD, recipient, wAmount, idx + 7, idx);
        bytes[] memory siblings = SmtVerifier.emptyProofSiblings();
        bytes32 root = SmtVerifier.recomputeRoot(uint256(idx), leaf, siblings);

        // (3) Attestor submits the state root (any caller; the signature is
        //     what's checked), then the dispute window elapses.
        uint64 atLogIndexHigh = 1;
        bridge.submitStateRoot(root, atLogIndexHigh, _signStateRootAs(ATTESTOR_PK, bridge, root, atLogIndexHigh));
        vm.roll(vm.getBlockNumber() + 100); // == disputeWindowBlocks
        assertTrue(bridge.isStateRootFinalised(atLogIndexHigh), "state root finalised");

        // (4) Redeem: recipient receives `wAmount` BOLD; bridge + TVL debit.
        bytes memory proofBlob = _encodeWithdrawalProof(leaf, idx, siblings);
        assertEq(MockBold(BOLD).balanceOf(recipient), 0, "recipient starts with no BOLD");
        bridge.withdrawWithProof(atLogIndexHigh, proofBlob, leaf);
        assertEq(MockBold(BOLD).balanceOf(recipient), wAmount, "recipient redeemed BOLD");
        assertEq(
            MockBold(BOLD).balanceOf(address(bridge)),
            1 ether - wAmount,
            "bridge BOLD debited by withdrawal"
        );
        assertEq(bridge.totalLockedValue(), 1 ether - wAmount, "TVL debited by withdrawal");

        // (5) Replay of the same leaf is rejected.
        vm.expectRevert(KnomosisBridge.AlreadyRedeemed.selector);
        bridge.withdrawWithProof(atLogIndexHigh, proofBlob, leaf);
    }
}
