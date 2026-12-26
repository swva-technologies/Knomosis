// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";

import {BoldTestSupport} from "./utils/BoldTestSupport.sol";
import {boldArgs} from "./utils/BridgeArgs.sol";
import {OpenChain} from "./utils/OpenChain.sol";
import {SettledWithdrawal} from "./utils/SettledWithdrawal.sol";

/// @notice A recipient whose code runs when it gets ether.
contract Greedy {
    KnomosisBridge private immutable BRIDGE;
    bytes private _again;
    bool private _refuses;

    constructor(KnomosisBridge bridge) {
        BRIDGE = bridge;
    }

    function refuse(bool refuses) external {
        _refuses = refuses;
    }

    function tryAgain(bytes calldata call_) external {
        _again = call_;
    }

    receive() external payable {
        require(!_refuses, "no");
        if (_again.length != 0) {
            (bool ok,) = address(BRIDGE).call{value: msg.value}(_again);
            require(ok, "no");
        }
    }
}

/// @title WithdrawalSaleTest
/// @notice What `buyWithdrawal` takes, what it refuses, and whom the bridge
///         pays afterwards.
/// @dev    `test/CrossCheck/WithdrawalSale.t.sol` holds both to Lean's model.
contract WithdrawalSaleTest is BoldTestSupport, SettledWithdrawal {
    uint64 private constant BOLD_RESOURCE = 1;
    address private constant RECIPIENT = address(0xE7B1);
    address private constant BUYER = address(0xB1);
    uint256 private constant AMOUNT = 1 ether;
    uint256 private constant MAX_FEE = 0.003 ether;

    /// @dev The withdrawals here are of turn 0.
    uint256 private constant OPENS = 55;
    uint256 private constant TOP = OPENS + 300;
    uint256 private constant ENDS = 1825 + 50_400;

    KnomosisBridge private bridge;
    uint256 private period;
    KnomosisBridge.PendingWithdrawal private wd;
    SmtMultiVerifier.Proof private proof;

    function setUp() public {
        _etchBold();
        bridge = new KnomosisBridge(boldArgs(BOLD));
        vm.deal(address(this), 10 ether);
        bridge.depositETH{value: 10 ether}(10 ether);
        _pend(0, RECIPIENT);
        vm.deal(BUYER, 10 ether);
        vm.roll(TOP);
    }

    /// @dev Another withdrawal.  The chain of these tests settles at once, and
    ///      the bridge does not ask when.
    function _pend(uint64 resource, address recipient) private {
        (, wd, proof) = _settleWithdrawal(bridge, resource, recipient, AMOUNT, 0);
        wd.maxFee = MAX_FEE;
        period = OpenChain(address(bridge.inbox())).settle(this.rootWith(wd, proof));
    }

    /// @dev Buy at a fee, on the block before this one.
    function _buy(uint256 fee, uint256 value, bytes memory refusal) private {
        uint256 number = vm.getBlockNumber() - 1;
        KnomosisBridge.PendingWithdrawal memory it = wd;
        if (refusal.length != 0) vm.expectRevert(refusal);
        vm.prank(BUYER);
        // forge-lint: disable-next-line(environment-read-across-mutation)
        bridge.buyWithdrawal{value: value}(it, fee, number, blockhash(number));
    }

    function _selector(bytes4 error_) private pure returns (bytes memory) {
        return abi.encodeWithSelector(error_);
    }

    function test_theFeeRisesForAnHourAndFallsToNothing() public {
        assertEq(bridge.SALE_RISE_BLOCKS(), 300);
        uint256[2][6] memory cases = [
            [OPENS, 0],
            [OPENS + 1, MAX_FEE / 300],
            [OPENS + 150, MAX_FEE / 2],
            [TOP, MAX_FEE],
            [TOP + (ENDS - TOP) / 2, MAX_FEE / 2],
            [ENDS - 1, MAX_FEE / (ENDS - TOP)]
        ];
        for (uint256 i = 0; i < cases.length; ++i) {
            vm.roll(cases[i][0]);
            assertEq(bridge.highestFee(wd), cases[i][1]);
        }
        vm.roll(OPENS - 1);
        vm.expectRevert(KnomosisBridge.NotOnSale.selector);
        bridge.highestFee(wd);
        vm.roll(ENDS);
        vm.expectRevert(KnomosisBridge.NotOnSale.selector);
        bridge.highestFee(wd);
    }

    /// @notice The fee is part of the amount, whatever the owner signed, and
    ///         no number is too large for it.
    function test_theFeeIsNeverMoreThanTheAmount(uint256 amount, uint256 maxFee, uint256 number)
        public
    {
        KnomosisBridge.PendingWithdrawal memory it = wd;
        (it.amount, it.maxFee) = (amount, maxFee);
        vm.roll(bound(number, OPENS, ENDS - 1));
        uint256 fee = bridge.highestFee(it);
        assertLe(fee, amount);
        assertLe(fee, maxFee);
    }

    function test_theBuyerPaysNowAndIsPaidLater() public {
        vm.expectEmit(address(bridge));
        emit KnomosisBridge.WithdrawalSold(wd.wdId, BUYER, bridge.recordOf(wd), AMOUNT - MAX_FEE);
        _buy(MAX_FEE, AMOUNT - MAX_FEE, "");
        assertEq(RECIPIENT.balance, AMOUNT - MAX_FEE);
        assertEq(BUYER.balance, 9 ether + MAX_FEE);
        assertEq(bridge.lockedOf(0), 10 ether, "a sale is no payment");

        _buy(0, AMOUNT, _selector(KnomosisBridge.AlreadySold.selector));

        vm.expectEmit(address(bridge));
        emit KnomosisBridge.WithdrawalRedeemed(wd.wdId, BUYER, 0, AMOUNT, period);
        bridge.withdrawWithProof(period, wd, proof);
        assertEq(BUYER.balance, 10 ether + MAX_FEE);
        assertEq(RECIPIENT.balance, AMOUNT - MAX_FEE);
    }

    function test_aTokenChangesHandsTheSameWay() public {
        _mintApprove(bridge, address(this), 2 ether);
        bridge.depositERC20(BOLD_RESOURCE, IERC20(BOLD), 2 ether, 0);
        _pend(BOLD_RESOURCE, RECIPIENT);

        _buy(0, 1, abi.encodeWithSelector(KnomosisBridge.EthValueMismatch.selector, 0, 1));
        _mintApprove(bridge, BUYER, 2 ether);
        _buy(1000, 0, "");
        assertEq(IERC20(BOLD).balanceOf(RECIPIENT), AMOUNT - 1000);
        bridge.withdrawWithProof(period, wd, proof);
        assertEq(IERC20(BOLD).balanceOf(BUYER), 2 ether + 1000);

        _pend(99, RECIPIENT);
        _buy(0, 0, _selector(KnomosisBridge.UnsupportedResource.selector));
    }

    function test_refusesWhatDoesNotFit() public {
        _buy(
            MAX_FEE + 1,
            AMOUNT - MAX_FEE - 1,
            abi.encodeWithSelector(KnomosisBridge.FeeTooHigh.selector, MAX_FEE)
        );
        _buy(
            5,
            AMOUNT,
            abi.encodeWithSelector(KnomosisBridge.EthValueMismatch.selector, AMOUNT - 5, AMOUNT)
        );
        vm.roll(ENDS);
        _buy(0, AMOUNT, _selector(KnomosisBridge.NotOnSale.selector));
        vm.roll(TOP);
        bridge.withdrawWithProof(period, wd, proof);
        _buy(0, AMOUNT, _selector(KnomosisBridge.AlreadyRedeemed.selector));
        _pend(0, address(0));
        _buy(0, AMOUNT, _selector(KnomosisBridge.InvalidRecipient.selector));
    }

    /// @notice The buyer names a block after the last that could change the
    ///         turn, and this chain must have it.
    function test_namesABlockOfThisChain() public {
        vm.roll(OPENS + 1);
        vm.deal(address(this), AMOUNT);
        KnomosisBridge.PendingWithdrawal memory it = wd;
        for (uint256 i = 0; i < 3; ++i) {
            (uint256 number, bytes32 named) = i == 0
                ? (OPENS - 2, blockhash(OPENS - 2))
                : i == 1 ? (OPENS, bytes32(uint256(1))) : (OPENS + 1, bytes32(0));
            vm.expectRevert(KnomosisBridge.WrongBlock.selector);
            bridge.buyWithdrawal{value: AMOUNT}(it, 0, number, named);
        }
        bridge.buyWithdrawal{value: AMOUNT}(it, 0, OPENS - 1, blockhash(OPENS - 1));
        assertEq(bridge.buyerOf(bridge.recordOf(it)), address(this));
    }

    /// @notice A record that differs in any field, such as one that names an
    ///         older turn or a higher fee, is another withdrawal.  Whoever buys
    ///         it paid for nothing, and the true one is as it was.
    function test_aSaleOfWhatNeverHappenedCostsOnlyItsBuyer(uint256 which) public {
        KnomosisBridge.PendingWithdrawal memory it = wd;
        which %= 4;
        if (which == 0) wd.position += 1;
        else if (which == 1) wd.maxFee = AMOUNT;
        else if (which == 2) wd.amount = 2 ether;
        else wd.wdId += 1;
        uint256 fee = bridge.highestFee(wd);
        _buy(fee, wd.amount - fee, "");
        KnomosisBridge.PendingWithdrawal memory bought = wd;
        vm.expectRevert(KnomosisBridge.InvalidProof.selector);
        bridge.withdrawWithProof(period, bought, proof);

        uint256 had = RECIPIENT.balance;
        bridge.withdrawWithProof(period, it, proof);
        assertEq(RECIPIENT.balance, had + AMOUNT);
    }

    /// @notice A recipient that refuses the money keeps its withdrawal, and one
    ///         that calls the bridge again gains nothing.
    function test_aRecipientThatRunsCodeGainsNothing() public {
        Greedy recipient = new Greedy(bridge);
        _pend(0, address(recipient));
        recipient.tryAgain(
            abi.encodeCall(bridge.buyWithdrawal, (wd, 0, TOP - 1, blockhash(TOP - 1)))
        );
        bytes memory failed = abi.encodeWithSignature("Error(string)", "no");
        _buy(0, AMOUNT, failed);
        recipient.tryAgain(abi.encodeCall(bridge.withdrawWithProof, (period, wd, proof)));
        vm.expectRevert(failed);
        bridge.withdrawWithProof(period, wd, proof);
        recipient.tryAgain("");
        recipient.refuse(true);
        _buy(0, AMOUNT, failed);
        assertEq(bridge.buyerOf(bridge.recordOf(wd)), address(0));
        recipient.refuse(false);
        _buy(0, AMOUNT, "");
    }
}
