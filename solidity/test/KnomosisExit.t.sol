// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Vm} from "forge-std/Vm.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisDepositInbox} from "src/interfaces/IKnomosisDepositInbox.sol";
import {CBEEncode} from "src/lib/CBEEncode.sol";
import {DealSteps} from "src/lib/DealSteps.sol";
import {L1Root} from "src/lib/L1Root.sol";
import {RoomFields} from "src/lib/RoomFields.sol";
import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";
import {StepWrites} from "src/lib/StepWrites.sol";

import {BoldTestSupport} from "./utils/BoldTestSupport.sol";
import {boldArgs} from "./utils/BridgeArgs.sol";
import {InboxTestBase} from "./utils/InboxTestBase.sol";
import {MockBold} from "./utils/MockBold.sol";
import {StateTree} from "./utils/StateTree.sol";

/// @title KnomosisExitTest
/// @notice The bridge, the inbox and the claim chain together, from the first
///         deposit to the last payment after the chain is closed.
/// @dev    `CrossCheck/ExitClaim.t.sol` holds what a claim is worth to Lean's
///         `ExitClaim.shown`.
contract KnomosisExitTest is InboxTestBase, BoldTestSupport, StateTree {
    uint64 private constant ETH = 0;
    uint64 private constant BOLD_ID = 1;
    uint64 private constant ROOM = 9;
    uint64 private constant TREASURY = RoomFields.FIRST_TREASURY + ROOM;
    uint64 private constant ROUND = 5;
    /// What was deposited of each asset, beside the deposit at the end.
    uint256 private constant ETH_HELD = 6 ether;
    uint256 private constant BOLD_HELD = 100 ether;

    KnomosisBridge private vault;
    address private ann = makeAddr("ann");
    address private ben = makeAddr("ben");
    address private carl = makeAddr("carl");
    address private friends = makeAddr("friends");
    uint64 private annsAccount;
    uint64 private bensAccount;

    /// The cells of the last settled state.
    Entry[] private state;
    KnomosisBridge.PendingWithdrawal private withdrawal =
        KnomosisBridge.PendingWithdrawal(ETH, carl, 0.5 ether, 0, 7, 0);

    /// A deposit as the inbox logged it.
    struct Made {
        uint256 turn;
        uint256 first;
        IKnomosisDepositInbox.Deposit deposit;
    }

    /// The deposit that no settled state credits.
    Made private late;
    /// How many deposits the state has counted.
    uint64 private counted;

    function setUp() public override {
        _etchBold();
        recorder = vm.computeCreateAddress(address(this), vm.getNonce(address(this)) + 3);
        super.setUp();
        KnomosisBridge.ConstructorArgs memory a = boldArgs(BOLD);
        a.inbox = inbox;
        vault = new KnomosisBridge(a);
        assertEq(address(vault), recorder);
        vm.fee(1 gwei);
        vm.deal(ann, 100 ether);
        vm.deal(ben, 100 ether);
        _mintApprove(vault, ben, 1000 ether);
    }

    /// The ledger starts with its counter of deposits, at none.
    function _genesis() internal override returns (bytes32) {
        _hold(StepWrites.CELL_BRIDGE_NEXT_DEPOSIT, 0, 0, CBEEncode.uintValue(0));
        return _root(state, 256);
    }

    // ------------------------------------------------------------ The state

    function _hold(uint8 kind, uint256 keyA, uint256 keyB, bytes memory value) private {
        bytes32 key = StepWrites.cellKey(kind, keyA, keyB);
        state.push(Entry(SmtMultiVerifier.pathIndex(key), keccak256(value)));
    }

    function _balance(uint256 amount) private pure returns (bytes memory) {
        return CBEEncode.amountValue(amount);
    }

    function _round() private pure returns (bytes memory) {
        return bytes.concat(
            _balance(10 ether), _balance(20 ether), _balance(0), _balance(0), CBEEncode.uintValue(1)
        );
    }

    function _room() private view returns (bytes memory) {
        return bytes.concat(
            CBEEncode.uintValue(annsAccount),
            CBEEncode.uintValue(bensAccount),
            CBEEncode.bytesValue(abi.encodePacked(keccak256("charter"))),
            CBEEncode.bytesValue(abi.encodePacked(friends)),
            "the rest"
        );
    }

    /// A deal that nobody has decided: Ben's 0.3 ether for Ann's work, of which
    /// she gets 0.12 if nobody does.
    function _deal() private view returns (bytes memory) {
        bytes memory terms = bytes.concat(
            CBEEncode.bytesValue(abi.encodePacked(keccak256("terms"))),
            CBEEncode.uintValue(ETH),
            CBEEncode.uintValue(bensAccount),
            CBEEncode.uintValue(bensAccount),
            CBEEncode.uintValue(annsAccount),
            CBEEncode.uintValue(ROOM),
            _balance(0.3 ether),
            _balance(0.12 ether),
            CBEEncode.uintValue(1e6),
            _balance(0)
        );
        bytes memory noRound = abi.encodePacked(uint8(0x04), uint64(0));
        // Opened in turn 5, when the pool had 100 places, and accepted.
        terms = bytes.concat(terms, CBEEncode.uintValue(5), CBEEncode.uintValue(100));
        return bytes.concat(
            terms, CBEEncode.uintValue(1), _balance(0), _balance(0), CBEEncode.uintValue(0),
            noRound, noRound
        );
    }

    /// What a cell says, with the honest proof of it.
    function _opening(uint8 kind, uint256 keyA, uint256 keyB, bytes memory value)
        private
        returns (KnomosisBridge.Opening memory)
    {
        bytes32 key = StepWrites.cellKey(kind, keyA, keyB);
        Entry[] memory opened = new Entry[](1);
        opened[0] = Entry(SmtMultiVerifier.pathIndex(key), 0);
        return KnomosisBridge.Opening(value, _proofOf(state, opened));
    }

    function _one(uint8 kind, uint256 keyA, uint256 keyB, bytes memory value)
        private
        returns (KnomosisBridge.Opening[] memory openings)
    {
        openings = new KnomosisBridge.Opening[](1);
        openings[0] = _opening(kind, keyA, keyB, value);
    }

    function _two(KnomosisBridge.Opening memory a, KnomosisBridge.Opening memory b)
        private
        pure
        returns (KnomosisBridge.Opening[] memory openings)
    {
        openings = new KnomosisBridge.Opening[](2);
        (openings[0], openings[1]) = (a, b);
    }

    // ------------------------------------------------------------ The story

    /// The deposit that the last call logged.
    function _logged(uint64 id, uint64 account, uint64 resource, uint256 owner, uint256 pool)
        private
        returns (Made memory made)
    {
        Vm.Log[] memory logs = vm.getRecordedLogs();
        for (uint256 i = 0; i < logs.length; ++i) {
            if (logs[i].topics[0] != KnomosisInbox.Deposited.selector) continue;
            (KnomosisInbox.Entry memory entry,) =
                abi.decode(logs[i].data, (KnomosisInbox.Entry, bytes));
            made = Made(
                entry.turn,
                entry.first,
                IKnomosisDepositInbox.Deposit(id, account, resource, owner, pool, 0)
            );
        }
        assertTrue(inbox.hasDeposit(made.turn, made.first, made.deposit), "the inbox has it");
    }

    function _deposit(uint64 id) private returns (Made memory) {
        vm.recordLogs();
        vm.prank(ann);
        vault.depositETHWithFee{value: 2 ether}(1 ether, 1000);
        return _logged(id, inbox.accountOf(ann), ETH, 0.9 ether, 0.1 ether);
    }

    /// Deposits, a first period that settles, and one more deposit.
    function _live() private {
        bytes32 genesis = chain.lastStateRoot();
        delete state;
        counted = 2;
        vm.prank(ann);
        vault.depositETH{value: ETH_HELD + 1 ether}(ETH_HELD);
        vm.prank(ben);
        vault.depositERC20{value: 1 ether}(BOLD_ID, IERC20(BOLD), BOLD_HELD, 0);
        (annsAccount, bensAccount) = (inbox.accountOf(ann), inbox.accountOf(ben));

        _hold(StepWrites.CELL_BALANCE, ETH, annsAccount, _balance(3 ether));
        _hold(StepWrites.CELL_BALANCE, BOLD_ID, bensAccount, _balance(60 ether));
        _hold(StepWrites.CELL_BUDGET, annsAccount, 0, CBEEncode.uintValue(1e9));
        _hold(StepWrites.CELL_BALANCE, ETH, TREASURY, _balance(0.25 ether));
        _hold(StepWrites.CELL_ROOM, ROOM, 0, _room());
        _hold(StepWrites.CELL_SWAP + 1, ROUND, 0, _round());
        _hold(StepWrites.CELL_SWAP + 2, uint256(ROUND) << 64, bensAccount, _balance(1 ether));
        _hold(StepWrites.CELL_DEAL + 3, uint256(bensAccount) << 64 | 1, 0, _deal());
        _hold(StepWrites.CELL_BRIDGE_NEXT_DEPOSIT, 0, 0, CBEEncode.uintValue(counted));
        _hold(
            StepWrites.CELL_BRIDGE_PENDING,
            0,
            0,
            StepWrites.derivePendingCellValue(ETH, abi.encodePacked(carl), 0.5 ether, 0, 7, 0)
        );
        _claimAndSettle(0, 1, L1Root.pack(genesis), L1Root.pack(_root(state, 256)));
        assertEq(chain.lastStateRoot(), _root(state, 256));
        late = _deposit(2);
    }

    /// Close the chain in the first block that lets anybody.
    function _close() private {
        uint256 over = (late.turn / 60 + 1) * PERIOD + 23 * DAY;
        uint256 stuck = over + 8 * DAY;
        while (chain.marker() < late.turn / 60) chain.settleEmpty();
        _goto(over);
        chain.giveNotice();
        _goto(stuck - 1);
        vm.expectRevert(KnomosisClaimChain.CannotClose.selector);
        chain.close();
        _goto(stuck);
        chain.close();
    }

    // ----------------------------------------------------------- The claims

    function _payAnn() private {
        vault.exitBalance(
            ETH, annsAccount, ann, _one(StepWrites.CELL_BALANCE, ETH, annsAccount, _balance(3 ether))
        );
    }

    function _payBen() private {
        vault.exitBalance(
            BOLD_ID,
            bensAccount,
            ben,
            _one(StepWrites.CELL_BALANCE, BOLD_ID, bensAccount, _balance(60 ether))
        );
    }

    function _payBudget() private {
        vault.exitBudget(
            annsAccount, ann, _one(StepWrites.CELL_BUDGET, annsAccount, 0, CBEEncode.uintValue(1e9))
        );
    }

    function _payRoom() private {
        vault.exitBalance(
            ETH,
            TREASURY,
            address(0),
            _two(
                _opening(StepWrites.CELL_BALANCE, ETH, TREASURY, _balance(0.25 ether)),
                _opening(StepWrites.CELL_ROOM, ROOM, 0, _room())
            )
        );
    }

    function _payOrder() private {
        vault.exitOrder(
            ROUND,
            ETH,
            bensAccount,
            ben,
            _two(
                _opening(
                    StepWrites.CELL_SWAP + 2, uint256(ROUND) << 64, bensAccount, _balance(1 ether)
                ),
                _opening(StepWrites.CELL_SWAP + 1, ROUND, 0, _round())
            )
        );
    }

    function _payDeal(DealSteps.Party party, uint64 account, address owner) private {
        vault.exitDeal(
            bensAccount,
            1,
            party,
            account,
            owner,
            _one(StepWrites.CELL_DEAL + 3, uint256(bensAccount) << 64 | 1, 0, _deal())
        );
    }

    function _payDeposit() private {
        vault.exitDeposit(
            late.turn,
            late.first,
            late.deposit,
            ann,
            _one(StepWrites.CELL_BRIDGE_NEXT_DEPOSIT, 0, 0, CBEEncode.uintValue(counted))
        );
    }

    function _payWithdrawal() private {
        vault.withdrawWithProof(0, withdrawal, _opening(StepWrites.CELL_BRIDGE_PENDING, 0, 0, "").proof);
    }

    // ------------------------------------------------------------ Everybody

    function _pay(uint256 which) private {
        if (which == 0) _payWithdrawal();
        else if (which == 1) _payAnn();
        else if (which == 2) _payBen();
        else if (which == 3) _payBudget();
        else if (which == 4) _payRoom();
        else if (which == 5) _payOrder();
        else if (which == 6) _payDeposit();
        else if (which == 7) _payDeal(DealSteps.Party.Payer, bensAccount, ben);
        else _payDeal(DealSteps.Party.Payee, annsAccount, ann);
    }

    /// Everybody is paid once, in whatever order they ask and whoever asks
    /// for them.
    /// forge-config: default.fuzz.runs = 32
    function testFuzz_a_closed_chain_pays_everybody_once(uint256 seed) public {
        _live();
        _close();
        uint256 annHad = ann.balance;
        uint256 benHad = MockBold(BOLD).balanceOf(ben);
        uint256 benHadEther = ben.balance;
        uint256[9] memory rest = [uint256(0), 1, 2, 3, 4, 5, 6, 7, 8];
        for (uint256 left = rest.length; left > 0; --left) {
            uint256 i = uint256(keccak256(abi.encode(seed, left))) % left;
            _pay(rest[i]);
            vm.expectRevert(
                rest[i] == 0
                    ? KnomosisBridge.AlreadyRedeemed.selector
                    : KnomosisBridge.NothingOwed.selector
            );
            _pay(rest[i]);
            rest[i] = rest[left - 1];
        }
        // Three, a budget of a billion gwei, the deposit with its fee, and her
        // share of the deal.
        assertEq(ann.balance - annHad, 3 ether + 1 ether + 1 ether + 0.12 ether);
        // The rest of the deal, and a tenth of it that was for a jury.
        assertEq(ben.balance - benHadEther, 0.18 ether + 0.03 ether);
        // Sixty, and for one ether two BOLD, less the fee.
        assertEq(MockBold(BOLD).balanceOf(ben) - benHad, 60 ether + 1.994 ether);
        assertEq(friends.balance, 0.25 ether);
        assertEq(carl.balance, 0.5 ether);
        // What has no owner on L1 stays.
        assertEq(vault.lockedOf(ETH), ETH_HELD + 1 ether - 6.08 ether);
        assertEq(address(vault).balance, vault.lockedOf(ETH));
        assertEq(vault.lockedOf(BOLD_ID), BOLD_HELD - 61.994 ether);
    }

    /// A chain in which nobody ever claimed anything gives back what was
    /// deposited.
    function test_a_chain_without_claims_gives_deposits_back() public {
        late = _deposit(0);
        annsAccount = inbox.accountOf(ann);
        _close();
        assertEq(chain.lastStateRoot(), _root(state, 256));
        uint256 had = ann.balance;
        _payDeposit();
        assertEq(ann.balance - had, 1 ether);
        assertEq(address(vault).balance, 0);
        vm.expectRevert(KnomosisBridge.NothingOwed.selector);
        _payDeposit();
    }

    /// Two claims that neither settle nor are refuted do not keep the money.
    function test_rivals_do_not_keep_a_chain_open() public {
        _live();
        uint256 period = late.turn / 60;
        while (chain.marker() < period) chain.settleEmpty();
        _goto((period + 1) * PERIOD + 30);
        for (uint256 i = 0; i < 2; ++i) {
            vm.deal(odd, BOND);
            vm.startPrank(odd);
            uint256 bond = chain.lockBond{value: BOND}();
            vm.blobhashes(_blobs(i, 1));
            uint256 seen = block.number - 1;
            chain.claim(
                bond, period, L1Root.pack(chain.lastStateRoot()), seen, blockhash(seen), true
            );
            vm.stopPrank();
        }
        _close();
        for (uint256 i = 0; i < 9; ++i) _pay(i);
    }

    // ------------------------------------------------------------- Refusals

    function test_an_open_chain_pays_nothing_but_withdrawals() public {
        _live();
        for (uint256 i = 1; i < 9; ++i) {
            vm.expectRevert(KnomosisBridge.ChainIsOpen.selector);
            _pay(i);
        }
        _payWithdrawal();
    }

    function test_a_closed_chain_sells_no_withdrawal() public {
        _live();
        _close();
        vm.deal(ben, 1 ether);
        vm.prank(ben);
        vm.expectRevert(KnomosisBridge.ChainIsClosed.selector);
        vault.buyWithdrawal{value: 0.5 ether}(withdrawal, 0, 0, 0);
    }

    /// Only the address that the inbox gave a number to is paid for it.
    function test_nobody_else_is_paid() public {
        _live();
        _close();
        KnomosisBridge.Opening[] memory openings =
            _one(StepWrites.CELL_BALANCE, ETH, annsAccount, _balance(3 ether));
        vm.expectRevert(KnomosisBridge.NotTheOwner.selector);
        vault.exitBalance(ETH, annsAccount, ben, openings);
        vm.expectRevert(KnomosisBridge.NotTheOwner.selector);
        vault.exitBalance(ETH, annsAccount, carl, openings);
        // An address without an account has the number 0, and that is the
        // ledger's own.
        openings = _one(StepWrites.CELL_BALANCE, ETH, 0, _balance(0));
        vm.expectRevert(KnomosisBridge.NotTheOwner.selector);
        vault.exitBalance(ETH, 0, carl, openings);
        // Neither has a room that does not exist an address.
        openings = _two(
            _opening(StepWrites.CELL_BALANCE, ETH, TREASURY + 1, _balance(0)),
            _opening(StepWrites.CELL_ROOM, ROOM + 1, 0, "")
        );
        vm.expectRevert(KnomosisBridge.NotTheOwner.selector);
        vault.exitBalance(ETH, TREASURY + 1, ann, openings);
    }

    /// A deal pays its parties, and who never appealed is none.
    function test_a_deal_pays_its_parties_alone() public {
        _live();
        _close();
        vm.expectRevert(KnomosisBridge.NothingOwed.selector);
        _payDeal(DealSteps.Party.Payee, bensAccount, ben);
        vm.expectRevert(KnomosisBridge.NotTheOwner.selector);
        _payDeal(DealSteps.Party.Payee, annsAccount, ben);
        vm.expectRevert(KnomosisBridge.NothingOwed.selector);
        _payDeal(DealSteps.Party.Appellant, annsAccount, ann);
    }

    function test_a_claim_shows_exactly_its_cells() public {
        _live();
        _close();
        KnomosisBridge.Opening[] memory openings =
            _one(StepWrites.CELL_BALANCE, ETH, TREASURY, _balance(0.25 ether));
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.WrongOpenings.selector, 2));
        vault.exitBalance(ETH, TREASURY, address(0), openings);
        openings = _two(
            _opening(StepWrites.CELL_BALANCE, ETH, annsAccount, _balance(3 ether)),
            _opening(StepWrites.CELL_ROOM, ROOM, 0, _room())
        );
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.WrongOpenings.selector, 1));
        vault.exitBalance(ETH, annsAccount, ann, openings);
        openings = _one(StepWrites.CELL_BALANCE, ETH, annsAccount, _balance(4 ether));
        vm.expectRevert(KnomosisBridge.InvalidProof.selector);
        vault.exitBalance(ETH, annsAccount, ann, openings);
    }

    function test_only_a_deposit_that_was_not_credited_goes_back() public {
        _live();
        // The first of all, which the settled state has.
        Made memory made;
        made.deposit = IKnomosisDepositInbox.Deposit(0, annsAccount, ETH, ETH_HELD, 0, 0);
        while (!inbox.hasDeposit(made.turn, made.first, made.deposit)) {
            if (++made.first == 64) (made.turn, made.first) = (made.turn + 1, 0);
        }
        _close();
        KnomosisBridge.Opening[] memory openings =
            _one(StepWrites.CELL_BRIDGE_NEXT_DEPOSIT, 0, 0, CBEEncode.uintValue(counted));
        vm.expectRevert(KnomosisBridge.NothingOwed.selector);
        vault.exitDeposit(made.turn, made.first, made.deposit, ann, openings);

        for (uint256 i = 0; i < 5; ++i) {
            Made memory other = late;
            if (i == 0) ++other.turn;
            else if (i == 1) ++other.first;
            else if (i == 2) ++other.deposit.forOwner;
            else if (i == 3) other.deposit.account = bensAccount;
            else other.first += 1 << 128;
            vm.expectRevert(KnomosisBridge.NoSuchDeposit.selector);
            vault.exitDeposit(other.turn, other.first, other.deposit, ann, openings);
        }
    }
}
