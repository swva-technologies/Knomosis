// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {Vm} from "forge-std/Vm.sol";
import {BlobActionSource} from "src/contracts/BlobActionSource.sol";
import {KnomosisAdmission} from "src/contracts/KnomosisAdmission.sol";
import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {KnomosisRefuter} from "src/contracts/KnomosisRefuter.sol";
import {KnomosisLawGate} from "src/contracts/KnomosisLawGate.sol";
import {KnomosisStepLaws} from "src/contracts/KnomosisStepLaws.sol";
import {KnomosisStepVMRoot} from "src/contracts/KnomosisStepVMRoot.sol";
import {IActionSource} from "src/interfaces/IActionSource.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {ClaimClock} from "src/lib/ClaimClock.sol";
import {ClaimTestBase} from "./ClaimTestBase.sol";
import {SegmentCases} from "./SegmentCases.sol";
import {TestInbox} from "./TestInbox.sol";

/// @notice A cheatcode that `Vm` does not list yet: nothing of an account has
///         been read in this transaction.
interface Cooler {
    function cool(address target) external;
}

/// @notice Checks a real opening of two cells, the most a segment needs, and
///         then says that the blob held what a test told it.
/// @dev    What it holds is the code of a contract, which costs next to
///         nothing to read, so a refutation pays what the opening costs.
contract MeteredSource is IActionSource {
    BlobActionSource private immutable BLOBS = new BlobActionSource();
    bytes32 private immutable OPENED;
    uint256 private immutable FIRST;
    address private held;

    constructor(bytes32 opened, uint256 firstCell) {
        OPENED = opened;
        FIRST = 16 * firstCell;
    }

    function reader() external view returns (address) {
        return address(BLOBS);
    }

    function hold(bytes calldata data) external {
        bytes memory code = abi.encodePacked(hex"61", uint16(data.length), hex"80600a3d393df3", data);
        address place;
        assembly ("memory-safe") {
            place := create(0, add(code, 32), mload(code))
        }
        held = place;
    }

    function slots(bytes32, uint256 first, uint256 count, bytes calldata opening)
        external
        view
        returns (bytes32[] memory elements)
    {
        BLOBS.slots(OPENED, FIRST + 15, count, opening);
        elements = new bytes32[](4 * count);
        address place = held;
        assembly ("memory-safe") {
            extcodecopy(place, add(elements, 32), mul(128, first), shl(5, mload(elements)))
        }
    }
}

/// @title RefutationMeter
/// @notice Refutes a claim with a segment of
///         `LegalKernel/Test/Gen/DearSegments.lean`, on the contracts L1
///         runs, and says what the transaction takes.
/// @dev    Two things are not a transaction's own.  The roots of the claim
///         are in a made-up blob, so the precompile's 50,000 gas for each of
///         the two openings are added.  The slots are in one as well, and
///         `MeteredSource` opens real cells of another in their place.
///         A transaction with blobs can't be isolated, so the call is made
///         from inside the test, with everything cold, and what a transaction
///         costs by itself is added.
abstract contract RefutationMeter is ClaimTestBase, SegmentCases {
    /// @dev What the point evaluation precompile costs (EIP-4844).
    uint256 private constant POINT_GAS = 50_000;

    KnomosisRefuter internal refuter;
    MeteredSource private source;
    bytes private opening;

    function setUp() public virtual override {
        string memory json = vm.readFile("test/CrossCheck/fixtures/blob_cells.json");
        assertEq(vm.parseJsonUint(json, ".cases[2].cells"), 2, "two cells");
        opening = vm.parseJsonBytes(json, ".cases[2].opening");
        source = new MeteredSource(
            vm.parseJsonBytes32(json, ".cases[2].versionedHash"),
            vm.parseJsonUint(json, ".cases[2].firstCell")
        );
        vm.deal(alice, 10_000 ether);
        vm.roll(5_000_000);
        inbox = new TestInbox();
        start = vm.getBlockNumber();
    }

    /// The contracts, for the deployment that a segment is of.
    function _deploy(SegmentCase memory c) private {
        refuter = new KnomosisRefuter(
            inbox,
            source,
            new KnomosisAdmission(this.hashOfTable(c.policyTable), c.deploymentId),
            new KnomosisStepVMRoot(new KnomosisStepLaws(), new KnomosisLawGate())
        );
        chain = new KnomosisClaimChain(inbox, refuter, BOND, bytes32((GENESIS << 8) | 2));
        for (uint256 i = 0; i < c.draws.length; ++i) {
            inbox.setDraw(c.draws[i].period, c.draws[i].random);
        }
        inbox.record(c.turn, (c.segment + 1) * ClaimClock.SEGMENT_SLOTS);
        _goto(_closes(c.turn / 60));
    }

    /// Refute a claim that is false after the segment.
    function _refute(SegmentCase memory c, string memory group, string memory name)
        internal
        returns (uint256 gas, bytes memory data)
    {
        bytes memory witness = _witness(c);
        uint256 place = _place(c);
        KnomosisClaimChain.Claim memory k = _claimOf(c, uint256(c.post));
        bytes memory pre = _open(k, place - 60);
        bytes memory post = _open(k, place);
        vm.expectRevert(KnomosisClaimChain.NothingShown.selector);
        chain.refute(k, _seg(c.turn % 60, c.segment), pre, post, witness);

        k = _claimOf(c, uint256(c.post) ^ 1);
        pre = _open(k, place - 60);
        post = _open(k, place);
        data = abi.encodeCall(chain.refute, (k, _seg(c.turn % 60, c.segment), pre, post, witness));
        gas = _run(address(chain), data, 2 * POINT_GAS, group, name);
    }

    /// Run the first `count` slots of the segment by themselves.
    function _advance(SegmentCase memory c, uint256 count, string memory group, string memory name)
        internal
        returns (uint256 gas, bytes memory data)
    {
        bytes memory witness = _witness(c);
        data = abi.encodePacked(
            abi.encodeWithSelector(
                KnomosisRefuter.advance.selector, c.turn, c.segment, c.pre, count, uint256(160)
            ),
            // The witness without the offset it begins with.
            this.tail(witness, 32)
        );
        gas = _run(address(refuter), data, 0, group, name);
        (, bytes32 root) = refuter.reached(c.turn, c.segment, c.pre, count);
        assertEq(root, c.marks[count].root, string.concat(name, ": root"));
    }

    function tail(bytes calldata data, uint256 from) external pure returns (bytes memory) {
        return data[from:];
    }

    function _run(
        address to,
        bytes memory data,
        uint256 more,
        string memory group,
        string memory name
    ) private returns (uint256 gas) {
        KnomosisStepVMRoot step = refuter.STEP();
        address[7] memory all = [
            address(chain), address(refuter), address(inbox), address(source), source.reader(),
            address(refuter.ADMISSION()), address(step)
        ];
        for (uint256 i = 0; i < all.length; ++i) {
            Cooler(address(vm)).cool(all[i]);
        }
        Cooler(address(vm)).cool(address(step.laws()));
        // The precompiles are always warm, and so is what is called.
        (bool ok,) = to.call(data);
        Vm.Gas memory used = vm.lastCallGas();
        assertTrue(ok, name);
        uint256 calldataGas = 0;
        for (uint256 i = 0; i < data.length; ++i) {
            calldataGas += data[i] == 0 ? 4 : 16;
        }
        gas = 21_000 + calldataGas + used.gasTotalUsed + more;
        vm.snapshotValue(group, name, gas);
    }

    /// The place in its period's roots of the one after the segment.
    function _place(SegmentCase memory c) private pure returns (uint256) {
        return c.turn % 60 + 60 * c.segment;
    }

    /// A claim of the segment's period with the root before the segment and
    /// `after_` after it.
    function _claimOf(SegmentCase memory c, uint256 after_)
        private
        returns (KnomosisClaimChain.Claim memory)
    {
        uint256 place = _place(c);
        uint256[] memory roots = new uint256[](place + 1);
        roots[place - 60] = uint256(c.pre);
        roots[place] = after_;
        return _claim(alice, _lock(alice), c.turn / 60, GENESIS, roots);
    }

    /// What the refuter needs to run the segment.
    function _witness(SegmentCase memory c) private returns (bytes memory) {
        if (address(refuter) == address(0)) _deploy(c);
        assertEq(_sign(c), c.steps.length, "steps");
        KnomosisRefuter.Shown[] memory shown = new KnomosisRefuter.Shown[](c.pieces.length);
        for (uint256 i = 0; i < shown.length; ++i) {
            Piece memory p = c.pieces[i];
            if (p.kind == 1) source.hold(p.data);
            shown[i] = KnomosisRefuter.Shown(
                inbox.addBatch(
                    c.turn,
                    IKnomosisInbox.Batch(
                        p.kind == 1, keccak256(p.data), uint64(p.account), p.first, p.end,
                        p.sharing, p.gasUsed, p.baseFee, p.blobBaseFee, p.placeFee, false
                    )
                ),
                p.kind == 1 ? opening : p.data
            );
        }
        return abi.encode(KnomosisRefuter.Witness(0, c.policyTable, shown, c.steps));
    }
}
