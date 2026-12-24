// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Vm} from "forge-std/Vm.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisDepositInbox} from "src/interfaces/IKnomosisDepositInbox.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {SlotReader} from "src/lib/SlotReader.sol";
import {InboxTestBase} from "./utils/InboxTestBase.sol";
import {MockERC20} from "./utils/MockERC20.sol";

/// @title KnomosisInboxDepositsTest
/// @notice The bridge and the inbox together: every deposit gets a place, and
///         only what is one.
contract KnomosisInboxDepositsTest is InboxTestBase {
    uint256 internal constant CAP = 1_000_000 ether;
    uint64 internal constant TOKEN = 7;

    KnomosisBridge internal vault;
    MockERC20 internal token;
    address internal ann = makeAddr("ann");
    address internal ben = makeAddr("ben");

    function setUp() public override {
        // The base puts the inbox and the chain before the bridge.
        token = new MockERC20("Token", "TKN");
        bridge = vm.computeCreateAddress(address(this), vm.getNonce(address(this)) + 3);
        super.setUp();
        KnomosisBridge.ConstructorArgs memory a;
        a.knomosisVersionTag = "deposits";
        a.attestor = address(1);
        a.disputeVerifier = address(2);
        a.sequencerStake = address(3);
        a.disputeWindowBlocks = 100;
        a.maxAttestationStaleBlocks = 100;
        a.tvlCap = CAP;
        a.inbox = inbox;
        a.maxFeeBps = 5000;
        a.erc20ResourceIds = new uint64[](1);
        a.erc20ResourceIds[0] = TOKEN;
        a.erc20TokenAddrs = new address[](1);
        a.erc20TokenAddrs[0] = address(token);
        vault = new KnomosisBridge(a);
        assertEq(address(vault), bridge);
        vm.fee(1 gwei);
        vm.deal(ann, 1000 ether);
        vm.deal(ben, 1000 ether);
    }

    /// @dev Behind an external call, so that it reads calldata.
    function read(bytes calldata short) external pure returns (bool, uint8, bytes memory) {
        return SlotReader.readAction(short);
    }

    /// The deposits the last calls logged, and that each is what its record
    /// says.
    function _deposited() internal returns (KnomosisInbox.Entry[] memory out, bytes[] memory acts) {
        Vm.Log[] memory logs = vm.getRecordedLogs();
        uint256 count = 0;
        for (uint256 i = 0; i < logs.length; ++i) {
            if (logs[i].topics[0] == KnomosisInbox.Deposited.selector) ++count;
        }
        out = new KnomosisInbox.Entry[](count);
        acts = new bytes[](count);
        count = 0;
        for (uint256 i = 0; i < logs.length; ++i) {
            if (logs[i].topics[0] != KnomosisInbox.Deposited.selector) continue;
            (out[count], acts[count]) = abi.decode(logs[i].data, (KnomosisInbox.Entry, bytes));
            assertEq(uint256(logs[i].topics[1]), out[count].turn);
            assertEq(out[count].content, keccak256(acts[count]));
            assertEq(out[count].slots, 1);
            assertEq(out[count].account, 0, "the bridge's");
            ++count;
        }
    }

    function _assertAction(bytes memory short, uint8 kind, bytes memory fields) internal view {
        (bool found, uint8 read_, bytes memory got) = this.read(short);
        assertTrue(found);
        assertEq(read_, kind);
        assertEq(got, fields);
    }

    // ------------------------------------------------------ What is recorded

    function test_a_deposit_of_ether_is_credited_to_the_callers_account() public {
        uint256 fee = inbox.depositFee();
        assertEq(fee, 20_000 gwei);
        vm.recordLogs();
        vm.prank(ann);
        vault.depositETH{value: 5 ether}(3 ether);
        (KnomosisInbox.Entry[] memory e, bytes[] memory acts) = _deposited();
        assertEq(e.length, 1);
        assertEq(inbox.accountOf(ann), 4);
        _assertAction(
            acts[0], 13, abi.encodePacked(uint64(0), uint64(4), uint256(3 ether), uint64(0))
        );
        assertEq(address(vault).balance, 3 ether, "the bridge holds the deposit");
        assertEq(vault.totalLockedValue(), 3 ether);
        assertEq(address(inbox).balance, fee, "and the inbox its fee");
        assertEq(ann.balance, 1000 ether - 3 ether - fee, "the rest went back");
    }

    function test_a_deposit_with_a_fee_buys_budget() public {
        vm.recordLogs();
        vm.prank(ann);
        vault.depositETHWithFee{value: 2 ether}(1 ether, 1000);
        (, bytes[] memory acts) = _deposited();
        _assertAction(
            acts[0],
            19,
            abi.encodePacked(
                uint64(4), uint256(0.9 ether), uint256(0.1 ether), uint64(0), uint256(0)
            )
        );
    }

    /// A deposit with no fee is a plain one, as Lean's `L1Deposit.action` has it.
    function test_a_fee_of_nothing_is_no_fee() public {
        vm.recordLogs();
        vm.prank(ann);
        vault.depositETHWithFee{value: 2 ether}(1 ether, 0);
        (, bytes[] memory acts) = _deposited();
        _assertAction(
            acts[0], 13, abi.encodePacked(uint64(0), uint64(4), uint256(1 ether), uint64(0))
        );
    }

    function test_a_token_with_budget_is_two_deposits() public {
        token.mint(ann, 50);
        vm.startPrank(ann);
        token.approve(address(vault), 50);
        vm.recordLogs();
        vault.depositERC20{value: 1 ether}(TOKEN, token, 50, 0.5 ether);
        vm.stopPrank();
        (KnomosisInbox.Entry[] memory e, bytes[] memory acts) = _deposited();
        assertEq(e.length, 2);
        assertEq(e[0].first, 0);
        assertEq(e[1].first, 1);
        _assertAction(acts[0], 13, abi.encodePacked(TOKEN, uint64(4), uint256(50), uint64(0)));
        _assertAction(
            acts[1],
            19,
            abi.encodePacked(uint64(4), uint256(0), uint256(0.5 ether), uint64(1), uint256(0))
        );
        assertEq(ann.balance, 1000 ether - 0.5 ether - 2 * 20_000 gwei);
    }

    /// The largest deposit there can be still fits one slot.
    function testFuzz_a_deposit_reads_back(uint256 user, uint256 pool, uint256 seed, uint64 r)
        public
    {
        pool = bound(pool, 0, type(uint256).max - user);
        seed = bound(seed, 0, pool);
        vm.fee(0);
        vm.recordLogs();
        vm.prank(address(vault));
        inbox.deposit(ann, r, user, pool, seed);
        (, bytes[] memory acts) = _deposited();
        assertLe(acts[0].length, 123);
        if (pool == 0) {
            _assertAction(acts[0], 13, abi.encodePacked(r, uint64(4), user, uint64(0)));
        } else {
            _assertAction(acts[0], 19, abi.encodePacked(uint64(4), user, pool, uint64(0), seed));
        }
    }

    // -------------------------------------------------------- Where it stands

    /// Queue, deposits and a posting in one turn, each after the other.
    function test_deposits_come_after_the_queue_and_before_the_posting() public {
        _drawFor(1);
        _goto(61 * 30);
        vm.recordLogs();
        vm.startPrank(ann);
        vault.depositETH{value: 2 ether}(1 ether);
        inbox.enqueue{value: 1 ether}(new bytes(123 * 9), type(uint256).max);
        vault.depositETH{value: 2 ether}(1 ether);
        vm.stopPrank();
        (KnomosisInbox.Entry[] memory e,) = _deposited();
        assertEq(e[1].turn, 64);
        assertEq(e[1].first, 1);
        _post(64, 16);
        _goto(65 * 30 + 25);

        assertEq(inbox.slots(64), 16 + 8 + 16);
        for (uint256 i = 0; i < 2; ++i) {
            IKnomosisInbox.Batch memory b = inbox.batch(64, 16 + i, abi.encode(e[i]));
            assertFalse(b.posted);
            assertEq(b.content, e[i].content);
            assertEq(b.account, 0);
            assertEq(b.first, 16 + i);
            assertEq(b.end, 17 + i);
        }
        _assertEmpty(9, 16);
        _assertEmpty(18, 24);
        IKnomosisInbox.Batch memory posted = inbox.batch(64, 24, _record(64));
        assertTrue(posted.posted);
        assertEq(posted.first, 24);
        assertEq(posted.end, 40);
        // A deposit is none of the queue's entries, and has one slot.
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.batch(64, 0, abi.encode(e[0]));
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.batch(64, 17, abi.encode(e[0]));
    }

    function _assertEmpty(uint256 first, uint256 end) internal view {
        IKnomosisInbox.Batch memory gap = inbox.batch(64, first, "");
        assertFalse(gap.posted);
        assertEq(gap.content, 0);
        assertEq(gap.first, first);
        assertEq(gap.end, end);
    }

    /// Neither range crowds the other out.
    function test_a_flood_of_deposits_leaves_the_queue_alone() public {
        for (uint256 i = 0; i < 97; ++i) {
            vm.prank(ann);
            vault.depositETH{value: 1 ether}(1);
        }
        assertEq(inbox.slots(3), 96);
        assertEq(inbox.slots(4), 8);
        assertEq(inbox.depositFee(), 20_000 gwei * 9 / 8);
        (uint256 turn, uint256 first, uint256 fee) = inbox.quote(1);
        assertEq(turn, 3);
        assertEq(first, 0);
        assertEq(fee, 20_000 gwei);
    }

    // ------------------------------------------------------- What is refused

    function test_only_the_bridge_records_a_deposit() public {
        vm.prank(ann);
        vm.expectRevert(KnomosisInbox.NotBridge.selector);
        inbox.deposit{value: 1 ether}(ann, 0, 1 ether, 0, 0);
    }

    /// The fee comes from the caller and never from what the bridge holds.
    function test_the_fee_is_never_paid_from_deposits() public {
        vm.prank(ann);
        vault.depositETH{value: 10 ether}(9 ether);
        uint256 fee = inbox.depositFee();
        vm.startPrank(ben);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.ValueTooLow.selector, 1 ether + fee));
        vault.depositETH{value: 1 ether}(1 ether);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.ValueTooLow.selector, 1 ether + fee));
        vault.depositETHWithFee{value: 1 ether + fee - 1}(1 ether, 100);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.ValueTooLow.selector, 1 ether));
        vault.depositETH{value: 1 ether - 1}(1 ether);
        vault.depositETH{value: 1 ether + fee}(1 ether);
        vm.stopPrank();
        token.mint(ben, 1);
        vm.startPrank(ben);
        token.approve(address(vault), 1);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.ValueTooLow.selector, 1 + 2 * fee));
        vault.depositERC20{value: 1 + 2 * fee - 1}(TOKEN, token, 1, 1);
        vm.stopPrank();
        assertEq(address(vault).balance, 10 ether);
        assertEq(vault.totalLockedValue(), 10 ether);
    }

    function test_nothing_is_no_deposit() public {
        vm.startPrank(ann);
        vm.expectRevert(KnomosisBridge.ZeroDeposit.selector);
        vault.depositETH{value: 1 ether}(0);
        vm.expectRevert(KnomosisBridge.ZeroDeposit.selector);
        vault.depositERC20{value: 1 ether}(TOKEN, token, 0, 0.5 ether);
        vm.stopPrank();
    }

    /// No deposit is taken that nothing could credit any more.
    function test_a_closed_chain_takes_nothing() public {
        vm.prank(ann);
        inbox.enqueue{value: 1 ether}(hex"0301", type(uint256).max);
        _goto(32 * DAY);
        chain.close();
        vm.startPrank(ann);
        vm.expectRevert(KnomosisInbox.ChainIsClosed.selector);
        vault.depositETH{value: 2 ether}(1 ether);
        vm.expectRevert(KnomosisInbox.ChainIsClosed.selector);
        inbox.enqueue{value: 1 ether}(hex"0301", type(uint256).max);
        vm.stopPrank();
    }

    function test_the_constructor_wants_an_inbox_and_a_cap_the_ledger_can_hold() public {
        KnomosisBridge.ConstructorArgs memory a;
        a.attestor = address(1);
        a.disputeVerifier = address(2);
        a.sequencerStake = address(3);
        a.disputeWindowBlocks = 100;
        a.maxAttestationStaleBlocks = 100;
        vm.expectRevert(KnomosisBridge.ZeroInbox.selector);
        new KnomosisBridge(a);
        a.inbox = IKnomosisDepositInbox(address(4));
        a.tvlCap = 2 ** 192 + 1;
        vm.expectRevert(KnomosisBridge.TvlCapTooHigh.selector);
        new KnomosisBridge(a);
        a.tvlCap = 2 ** 192;
        new KnomosisBridge(a);
    }
}
