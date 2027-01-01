// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {IKnomosisDepositInbox} from "src/interfaces/IKnomosisDepositInbox.sol";
import {IKnomosisRefuter} from "src/interfaces/IKnomosisRefuter.sol";
import {ClaimClock} from "src/lib/ClaimClock.sol";
import {L1Root} from "src/lib/L1Root.sol";
import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";

import {BoldTestSupport} from "./utils/BoldTestSupport.sol";
import {boldArgs} from "./utils/BridgeArgs.sol";
import {ClaimTestBase} from "./utils/ClaimTestBase.sol";
import {MockBold} from "./utils/MockBold.sol";
import {SettledWithdrawal} from "./utils/SettledWithdrawal.sol";
import {TestInbox} from "./utils/TestInbox.sol";

/// @notice The ledger, as far as money goes: what each asset's accounts hold
///         together, and the root after each turn.  It is the bridge's inbox,
///         so a deposit is credited as the bridge records it, and it answers
///         for the refuter, which knows the true roots.
contract Ledger is IKnomosisDepositInbox, IKnomosisRefuter {
    TestInbox private immutable INBOX;
    uint256 public immutable START;
    IKnomosisClaimChain public CHAIN;
    mapping(uint64 resource => uint256) public held;
    mapping(uint256 turn => bytes32) public rootAfter;

    constructor(TestInbox inbox) {
        INBOX = inbox;
        START = inbox.START();
    }

    function setChain(IKnomosisClaimChain chain) external {
        CHAIN = chain;
    }

    function depositFee(uint256) external pure returns (uint256) {
        return 0;
    }

    // Only the exit asks for these.
    function accountOf(address) external pure returns (uint64) {
        return 0;
    }

    function hasDeposit(uint256, uint256, Deposit calldata) external pure returns (bool) {
        return false;
    }

    function deposit(address, uint64 resource, uint256 forOwner, uint256 forPool, uint256)
        external
        payable
    {
        held[resource] += forOwner;
        held[0] += forPool;
    }

    /// @notice A turn whose only action withdraws `amount`.
    function withdraw(uint256 turn, uint64 resource, uint256 amount, bytes32 root) external {
        held[resource] -= amount;
        rootAfter[turn] = root;
        INBOX.record(turn, 1);
    }

    function refuted(uint256 turn, uint256, bytes32 pre, bytes32 post, bytes calldata)
        external
        view
        returns (bool)
    {
        return post != (INBOX.slots(turn) == 0 ? pre : rootAfter[turn]);
    }
}

/// @title BridgeInvariantsTest
/// @notice Random deposits, withdrawals, claims true and false, refutations
///         and sales, against the real bridge and the real claim chain.  The
///         bridge never pays out more of an asset than was deposited, and
///         keeps what the ledger owes.  Lean's `chain_solvent` says the same
///         of the ledger.
/// @dev    What the invariants rest on is that every false claim is refuted
///         while it stands: `settle` does so before it goes on.  The state of
///         a period holds the one withdrawal of that period.
contract BridgeInvariantsTest is ClaimTestBase, BoldTestSupport, SettledWithdrawal {
    struct Made {
        uint256 period;
        KnomosisBridge.PendingWithdrawal wd;
        // Not of the ledger, but of a false claim.
        bool invented;
        address buyer;
        bool paid;
    }

    uint64 private constant ETH = 0;
    uint64 private constant BOLD_ID = 1;

    KnomosisBridge private bridge;
    Ledger private ledger;
    uint256 private honest;

    Made[] private made;
    // The claims of the periods from `chain.marker()` on, and the root after
    // the last one.
    mapping(uint256 period => KnomosisClaimChain.Claim) private trueClaim;
    mapping(uint256 period => KnomosisClaimChain.Claim[]) private falseClaims;
    bytes32 private last;
    uint256 private nextPeriod;

    mapping(uint64 resource => uint256) private deposited;
    mapping(uint64 resource => uint256) private paid;
    mapping(uint64 resource => uint256) private owed;
    uint256 private burnt;

    function setUp() public override {
        _toBlock(FIRST_BLOCK);
        _etchBold();
        inbox = new TestInbox();
        ledger = new Ledger(inbox);
        bytes32 genesis = bytes32((GENESIS << 8) | 2);
        chain = new KnomosisClaimChain(inbox, ledger, BOND, genesis);
        ledger.setChain(chain);
        start = chain.START();
        last = L1Root.pack(genesis);

        KnomosisBridge.ConstructorArgs memory args = boldArgs(BOLD);
        args.inbox = ledger;
        args.ethLimit = KnomosisBridge.Limit({start: 100 ether, perBlock: 0.001 ether});
        args.boldLimit = KnomosisBridge.Limit({start: 1000 ether, perBlock: 1 ether});
        bridge = new KnomosisBridge(args);

        vm.deal(alice, BOND);
        honest = _lock(alice);

        bytes4[] memory calls = new bytes4[](7);
        calls[0] = this.depositEth.selector;
        calls[1] = this.depositBold.selector;
        calls[2] = this.makePeriod.selector;
        calls[3] = this.refute.selector;
        calls[4] = this.settle.selector;
        calls[5] = this.sell.selector;
        calls[6] = this.withdraw.selector;
        targetSelector(FuzzSelector({addr: address(this), selectors: calls}));
        targetContract(address(this));
    }

    // ----------------------------------------------------- What must hold

    function invariant_the_bridge_pays_no_more_than_was_deposited() public view {
        _solvent(ETH, address(bridge).balance);
        _solvent(BOLD_ID, MockBold(BOLD).balanceOf(address(bridge)));
    }

    function _solvent(uint64 resource, uint256 balance) private view {
        assertLe(paid[resource], deposited[resource], "no more than was deposited");
        assertEq(balance, deposited[resource] - paid[resource], "the rest is here");
        assertEq(bridge.lockedOf(resource), balance, "and counted");
        assertEq(balance, ledger.held(resource) + owed[resource], "and owed");
        assertLe(balance, bridge.limitOf(resource), "within the limit");
    }

    /// @notice The random calls reach what they are about: one of each.
    function test_every_step_is_taken() public {
        depositEth(10 ether, 1000);
        depositBold(20 ether, 1 ether);
        makePeriod(ETH, 4 ether, true);
        makePeriod(BOLD_ID, 5 ether, true);
        vm.roll(vm.getBlockNumber() + 200);
        for (uint256 i = 0; i < 4; ++i) {
            sell(i, 0);
            assertTrue(made[i].buyer != address(0), "sold");
        }
        refute(0);
        settle();
        settle();
        assertEq(burnt, 2, "both false claims are gone");
        for (uint256 i = 0; i < 4; ++i) {
            withdraw(i);
            assertEq(made[i].paid, !made[i].invented);
        }
        assertEq(paid[ETH], made[0].wd.amount);
        assertEq(paid[BOLD_ID], made[2].wd.amount);
        invariant_the_bridge_pays_no_more_than_was_deposited();
    }

    // ------------------------------------------------------------- The steps

    function depositEth(uint256 amount, uint16 feeBps) public {
        uint256 room = bridge.limitOf(ETH) - bridge.lockedOf(ETH);
        if (room == 0) return;
        amount = bound(amount, 1, room);
        deposited[ETH] += amount;
        vm.deal(bob, amount);
        vm.prank(bob);
        bridge.depositETHWithFee{value: amount}(amount, uint16(bound(feeBps, 0, 5000)));
    }

    /// @notice BOLD, with ETH alongside for the action budget.
    function depositBold(uint256 amount, uint256 value) public {
        uint256 room = bridge.limitOf(BOLD_ID) - bridge.lockedOf(BOLD_ID);
        if (room == 0) return;
        amount = bound(amount, 1, room);
        value = bound(value, 0, bridge.limitOf(ETH) - bridge.lockedOf(ETH));
        deposited[BOLD_ID] += amount;
        deposited[ETH] += value;
        _mintApprove(bridge, bob, amount);
        vm.deal(bob, value);
        vm.prank(bob);
        bridge.depositERC20{value: value}(BOLD_ID, MockBold(BOLD), amount, value);
    }

    /// @notice A period in which somebody withdraws, and its claim.  With
    ///         `lie`, also a claim of one in which somebody else withdraws
    ///         what is not theirs.
    function makePeriod(uint64 resource, uint256 amount, bool lie) public {
        resource %= 2;
        if (ledger.held(resource) == 0) return;
        uint256 now_ = vm.getBlockNumber() - start;
        uint256 period = nextPeriod;
        if (now_ >= _closes(period)) period = (now_ - 25) / PERIOD - 1;
        else _goto(_closes(period));
        nextPeriod = period + 1;

        amount = bound(amount, 1, ledger.held(resource));
        bytes32 root = _make(period, resource, amount, false);
        ledger.withdraw(period * 60 + 59, resource, amount, L1Root.pack(root));
        owed[resource] += amount;
        if (lie) {
            bytes32 other = _make(period, resource, bridge.lockedOf(resource), true);
            address liar = makeAddr("liar");
            vm.deal(liar, BOND);
            falseClaims[period].push(
                _claim(liar, _lock(liar), period, uint256(last), _roots(L1Root.pack(other)))
            );
        }
        trueClaim[period] = _claim(alice, honest, period, uint256(last), _roots(L1Root.pack(root)));
        last = L1Root.pack(root);
    }

    /// @notice Refute the newest false claim of a period.
    function refute(uint256 which) public {
        uint256 marker = chain.marker();
        if (nextPeriod <= marker) return;
        uint256 period = bound(which, marker, nextPeriod - 1);
        if (falseClaims[period].length == 0) return;
        KnomosisClaimChain.Claim memory k = falseClaims[period][falseClaims[period].length - 1];
        falseClaims[period].pop();
        chain.refute(k, _seg(59, 0), _open(k, 58), _open(k, 59), "");
        assertFalse(chain.isClaim(k), "refuted");
        ++burnt;
    }

    /// @notice Settle the next period with something in it, a week after its
    ///         claim.
    function settle() public {
        uint256 period = chain.marker();
        if (nextPeriod <= period) return;
        while (!inbox.hasBatch(period)) {
            chain.settleEmpty();
            ++period;
        }
        while (falseClaims[period].length != 0) {
            refute(period);
        }
        KnomosisClaimChain.Claim memory k = trueClaim[period];
        uint256 over = k.since + STAND;
        if (vm.getBlockNumber() < start + over) _goto(over);
        _settle(k);
    }

    /// @notice Sell a withdrawal.  The buyer may have been lied to.
    function sell(uint256 which, uint256 fee) public {
        if (made.length == 0) return;
        Made storage it = made[bound(which, 0, made.length - 1)];
        uint256 ends = _closes(it.period) + STAND;
        if (it.buyer != address(0) || vm.getBlockNumber() >= start + ends) return;
        fee = bound(fee, 0, bridge.highestFee(it.wd));
        uint256 price = it.wd.amount - fee;
        it.buyer = makeAddr("buyer");
        uint256 number = vm.getBlockNumber() - 1;
        uint256 value;
        if (it.wd.resourceId == ETH) {
            value = price;
            vm.deal(it.buyer, price);
        } else {
            _mintApprove(bridge, it.buyer, price);
        }
        uint256 before = _balance(it.wd.resourceId, it.wd.recipientL1);
        vm.prank(it.buyer);
        bridge.buyWithdrawal{value: value}(it.wd, fee, number, blockhash(number));
        assertEq(_balance(it.wd.resourceId, it.wd.recipientL1), before + price);
    }

    /// @notice Ask for a withdrawal's money.  Once its period has settled it
    ///         is paid, to its buyer if it has one, and only once; an invented
    ///         one never is.
    function withdraw(uint256 which) public {
        uint256 marker = chain.marker();
        if (made.length == 0) return;
        Made storage it = made[bound(which, 0, made.length - 1)];
        // L1 has forgotten that root; the ledger's later states hold the
        // withdrawal still, but those of this test do not.
        if (it.period + ClaimClock.RING_PERIODS < marker) return;
        SmtMultiVerifier.Proof memory proof = _alone();
        address owner = it.buyer == address(0) ? it.wd.recipientL1 : it.buyer;
        uint256 before = _balance(it.wd.resourceId, owner);
        if (it.paid) {
            vm.expectRevert(KnomosisBridge.AlreadyRedeemed.selector);
        } else if (it.period >= marker) {
            vm.expectRevert();
        } else if (it.invented) {
            vm.expectRevert(KnomosisBridge.InvalidProof.selector);
        } else {
            it.paid = true;
            paid[it.wd.resourceId] += it.wd.amount;
            owed[it.wd.resourceId] -= it.wd.amount;
            before += it.wd.amount;
        }
        bridge.withdrawWithProof(it.period, it.wd, proof);
        assertEq(_balance(it.wd.resourceId, owner), before);
    }

    // ------------------------------------------------------------- Helpers

    function _balance(uint64 resource, address who) private view returns (uint256) {
        return resource == ETH ? who.balance : MockBold(BOLD).balanceOf(who);
    }

    /// @dev A withdrawal in the last turn of a period, and the root of the
    ///      state that holds it.
    function _make(uint256 period, uint64 resource, uint256 amount, bool invented)
        private
        returns (bytes32)
    {
        Made storage it = made.push();
        it.period = period;
        it.invented = invented;
        it.wd = KnomosisBridge.PendingWithdrawal({
            resourceId: resource,
            recipientL1: makeAddr(invented ? "thief" : "recipient"),
            amount: amount,
            maxFee: amount / 100,
            position: uint64((period * 60 + 59) * ClaimClock.TURN_SLOTS),
            wdId: uint64(made.length)
        });
        return this.rootWith(it.wd, _alone());
    }

    /// @dev The proof of a cell that is alone in its state.
    function _alone() private pure returns (SmtMultiVerifier.Proof memory proof) {
        proof.gapMask = new bytes(32);
    }

    /// @dev The roots of a period in which only the last turn does something.
    function _roots(bytes32 end) private view returns (uint256[] memory out) {
        out = new uint256[](60);
        for (uint256 i = 0; i < 59; ++i) {
            out[i] = uint256(last);
        }
        out[59] = uint256(end);
    }
}
