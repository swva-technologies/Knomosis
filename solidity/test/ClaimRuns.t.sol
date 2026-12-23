// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {IKnomosisRefuter} from "src/interfaces/IKnomosisRefuter.sol";
import {BlobDomain} from "src/lib/BlobDomain.sol";
import {CrossCheckFramework} from "./CrossCheck/Framework.t.sol";

/// @notice The inbox of a run.  Which batches are taken is Lean's word.
contract RunInbox is IKnomosisInbox {
    mapping(uint256 => uint256) internal _slots;
    mapping(uint256 => bool) public hasBatch;
    mapping(uint256 => uint256) public reposted;

    error Overwritten();

    function record(uint256 turn, uint256 count) external {
        _slots[turn] += count;
        hasBatch[turn / 60] = true;
    }

    function postAgain(uint256 period, uint256 inBlock) external {
        reposted[period] = inBlock;
    }

    function slots(uint256 turn) external view returns (uint256) {
        if (_slots[turn + 128 * 60] != 0) revert Overwritten();
        return _slots[turn];
    }
}

/// @notice The refuter of a run: a segment of a turn with a batch adds one.
contract RunRefuter is IKnomosisRefuter {
    RunInbox internal immutable INBOX;

    constructor(RunInbox inbox) {
        INBOX = inbox;
    }

    function refuted(uint256 turn, uint256, bytes32 pre, bytes32 post, bytes calldata)
        external
        view
        returns (bool)
    {
        return uint256(post) != uint256(pre) + (INBOX.slots(turn) == 0 ? 0 : 1);
    }
}

/// @title ClaimRunsTest
/// @notice `KnomosisClaimChain` does what `LegalKernel/FaultProof/ClaimChain.lean`
///         does, on the random runs of `LegalKernel/Test/Gen/ClaimRuns.lean`:
///         it takes the same transactions, and all that can be seen of it
///         after each is the same.
/// @dev    Roots are numbers and blobs are made up: the precompile is told
///         what each element is.  A transaction in a block before the last
///         one's cannot happen on L1 and is skipped.
contract ClaimRunsTest is CrossCheckFramework {
    struct ClaimView {
        uint256 bond;
        uint256 period;
        uint256 start;
        uint256 elements;
        uint256 oldest;
        uint256 since;
        uint256[] rivals;
    }

    struct ChainView {
        uint256 marker;
        uint256 root;
        uint256 settledIn;
        uint256 nextBond;
        uint256[] bonds;
        ClaimView[] claims;
        uint256 closed;
        uint256 slots;
        uint256 reposted;
    }

    struct ClaimStep {
        uint256 inBlock;
        uint256 kind;
        uint256[] numbers;
        uint256[] elements;
        uint256 taken;
        ChainView chain;
    }

    /// What the claims of one bond are kept under.
    struct Known {
        uint256 bond;
        uint256 period;
    }

    uint256 internal constant BOND = 1 ether;
    uint256 internal constant NOT_A_ROOT = 1 << 248;

    // State of a run; a run is a call that is undone.
    RunInbox internal inbox;
    KnomosisClaimChain internal chain;
    uint256 internal start;
    uint256 internal blobs;
    mapping(bytes32 blob => uint256[]) internal held;
    mapping(uint256 bond => mapping(uint256 period => KnomosisClaimChain.Claim)) internal records;
    mapping(uint256 bond => mapping(uint256 period => uint256[])) internal shown;
    Known[] internal known;
    mapping(uint256 period => bytes32[]) internal settledBlobs;
    uint256[] internal none;

    uint256[12] internal taken;
    uint256[12] internal refused;

    receive() external payable {}

    function test_generated_runs_match_lean() public {
        string memory path = vm.envOr("KNOMOSIS_CLAIM_RUN_FILE", string(""));
        if (bytes(path).length == 0) {
            _skipWithReason("KNOMOSIS_CLAIM_RUN_FILE is not set");
            return;
        }
        vm.deal(address(this), 1_000_000 ether);
        uint256 runs = 0;
        while (this.next(path, runs)) ++runs;
        assertEq(runs, vm.envUint("KNOMOSIS_CLAIM_RUN_COUNT"), "runs in the file");
        for (uint256 i = 0; i < 12; ++i) {
            assertGt(taken[i], 0, string.concat("never taken: ", vm.toString(i)));
            assertGt(refused[i], 0, string.concat("never refused: ", vm.toString(i)));
        }
    }

    /// The next line of the file, in a call of its own, whose memory goes
    /// with it.
    function next(string calldata path, uint256 number) external returns (bool) {
        string memory line = vm.readLine(path);
        if (bytes(line).length == 0) return false;
        uint256 snapshot = vm.snapshotState();
        (uint256[12] memory t, uint256[12] memory r) =
            this.run(number, abi.decode(vm.parseBytes(line), (ClaimStep[])));
        vm.revertToStateAndDelete(snapshot);
        for (uint256 i = 0; i < 12; ++i) {
            taken[i] += t[i];
            refused[i] += r[i];
        }
        return true;
    }

    function run(uint256 number, ClaimStep[] calldata steps)
        external
        returns (uint256[12] memory t, uint256[12] memory r)
    {
        vm.roll(5_000_000);
        start = vm.getBlockNumber();
        inbox = new RunInbox();
        chain = new KnomosisClaimChain(inbox, new RunRefuter(inbox), BOND, bytes32(uint256(2)));
        uint256 last = 0;
        for (uint256 i = 0; i < steps.length; ++i) {
            ClaimStep calldata step = steps[i];
            string memory where_ = _where(number, i, step.kind);
            if (step.inBlock < last) {
                assertEq(step.taken, 0, string.concat(where_, "a block back"));
                continue;
            }
            vm.roll(start + step.inBlock);
            bool ok = _send(step, i == 0 ? step.chain : steps[i - 1].chain);
            assertEq(ok, step.taken == 1, string.concat(where_, "taken"));
            if (ok) {
                last = step.inBlock;
                ++t[step.kind];
            } else {
                ++r[step.kind];
            }
            _compare(step.chain, where_);
        }
    }

    function _where(uint256 number, uint256 i, uint256 kind) internal pure returns (string memory) {
        return string.concat(
            "run ",
            vm.toString(number),
            ", step ",
            vm.toString(i),
            ", kind ",
            vm.toString(kind),
            ": "
        );
    }

    // ---------------------------------------------------------- Transactions

    /// Send a transaction; `before` is the chain it finds.
    function _send(ClaimStep calldata step, ChainView calldata before) internal returns (bool) {
        uint256[] calldata n = step.numbers;
        uint256 inBlock = step.inBlock;
        if (step.kind == 0 || step.kind == 1) {
            if (step.taken == 1) {
                if (step.kind == 0) inbox.record(n[0], n[1]);
                else inbox.postAgain(n[0], inBlock);
            }
            return step.taken == 1;
        }
        if (step.kind == 2) return _call(BOND, abi.encodeCall(chain.lockBond, ()));
        if (step.kind == 3) return _claim(n[0], n[1], n[2], n[3] == 1, step.elements, inBlock);
        if (step.kind == 4) {
            KnomosisClaimChain.Claim memory k = records[n[3]][n[1]];
            // A claim that is not there still has a period.
            k.period = n[1];
            if (!_call(
                    0,
                    abi.encodeCall(chain.join, (n[0], bytes32(n[2]), k, _tip(), blockhash(_tip())))
                )) return false;
            _keep(KnomosisClaimChain.Claim(n[0], n[1], bytes32(n[2]), k.blobs, k.oldest, inBlock));
            return true;
        }
        if (step.kind == 5) {
            KnomosisClaimChain.Claim memory k = records[n[0]][n[1]];
            return _call(
                0,
                abi.encodeCall(
                    chain.refute,
                    (
                        k,
                        KnomosisClaimChain.Segment(n[2], n[3]),
                        _open(k.blobs, _placeBefore(n[1], n[2], n[3])),
                        _open(k.blobs, n[2] + 60 * n[3]),
                        ""
                    )
                )
            );
        }
        if (step.kind == 6) {
            KnomosisClaimChain.Claim memory k = records[n[0]][n[2]];
            KnomosisClaimChain.Claim memory l = records[n[1]][n[2]];
            uint256 place = n[3] + 60 * n[4];
            if (!_call(
                    0,
                    abi.encodeCall(
                        chain.showRival,
                        (
                            k,
                            l,
                            KnomosisClaimChain.Segment(n[3], n[4]),
                            _open(k.blobs, place),
                            _open(l.blobs, place)
                        )
                    )
                )) return false;
            shown[n[0]][n[2]].push(n[1]);
            return true;
        }
        if (step.kind == 7) {
            return _call(0, abi.encodeCall(chain.burnStart, (records[n[0]][n[1]])));
        }
        if (step.kind == 8) {
            KnomosisClaimChain.Claim memory k = records[n[0]][n[1]];
            uint256 place = n[2] + 60 * n[3];
            bytes32[] memory other = settledBlobs[n[1]];
            return _call(
                0,
                abi.encodeCall(
                    chain.burnSettled,
                    (
                        k,
                        KnomosisClaimChain.Segment(n[2], n[3]),
                        _open(k.blobs, place),
                        other,
                        _open(other, place)
                    )
                )
            );
        }
        if (step.kind == 9) {
            if (n.length == 0) return _call(0, abi.encodeCall(chain.settleEmpty, ()));
            uint256 period = before.marker;
            KnomosisClaimChain.Claim memory k = records[n[0]][period];
            uint256 place = _placeBefore(period + 1, 0, 0);
            if (!_call(
                    0, abi.encodeCall(chain.settle, (k, _open(k.blobs, place), shown[n[0]][period]))
                )) return false;
            settledBlobs[period] = k.blobs;
            delete shown[n[0]][period];
            return true;
        }
        if (step.kind == 10) return _call(0, abi.encodeCall(chain.release, (n[0])));
        return _call(0, abi.encodeCall(chain.close, ()));
    }

    function _call(uint256 value, bytes memory data) internal returns (bool ok) {
        (ok,) = address(chain).call{value: value}(data);
    }

    function _tip() internal view returns (uint256) {
        return vm.getBlockNumber() - 1;
    }

    /// Claim, or add blobs to the claim that waits for them.
    function _claim(
        uint256 bond,
        uint256 period,
        uint256 from,
        bool last,
        uint256[] calldata elements,
        uint256 inBlock
    ) internal returns (bool ok) {
        bytes32[] memory more = _blobs(elements);
        vm.blobhashes(more);
        KnomosisClaimChain.Claim memory k = records[bond][period];
        uint256 since = last ? inBlock : 0;
        if (chain.isClaim(k) && k.since == 0 && k.start == bytes32(from)) {
            ok = _call(0, abi.encodeCall(chain.addBlobs, (k, last)));
            bytes32[] memory all = new bytes32[](k.blobs.length + more.length);
            for (uint256 i = 0; i < all.length; ++i) {
                all[i] = i < k.blobs.length ? k.blobs[i] : more[i - k.blobs.length];
            }
            k.blobs = all;
            k.since = since;
        } else {
            ok = _call(
                0,
                abi.encodeCall(
                    chain.claim, (bond, period, bytes32(from), _tip(), blockhash(_tip()), last)
                )
            );
            k = KnomosisClaimChain.Claim(bond, period, bytes32(from), more, inBlock, since);
        }
        if (ok) _keep(k);
    }

    function _keep(KnomosisClaimChain.Claim memory k) internal {
        if (records[k.bond][k.period].blobs.length == 0) known.push(Known(k.bond, k.period));
        records[k.bond][k.period] = k;
    }

    // ----------------------------------------------------------------- Blobs

    /// Blobs that hold some elements, one at least.
    function _blobs(uint256[] calldata elements) internal returns (bytes32[] memory out) {
        out = new bytes32[](elements.length == 0 ? 1 : (elements.length + 4095) / 4096);
        for (uint256 i = 0; i < out.length; ++i) {
            out[i] = keccak256(abi.encode("blob", ++blobs));
            uint256 end = 4096 * (i + 1);
            held[out[i]] = elements[4096 * i:end < elements.length ? end : elements.length];
        }
    }

    /// An opening of the element at a place, which the precompile accepts.
    function _open(bytes32[] memory of_, uint256 place) internal returns (bytes memory opening) {
        if (place / 4096 >= of_.length) return "";
        bytes32 blob = of_[place / 4096];
        uint256 index = place % 4096;
        // In the file 0 is no root, and a root is one more than its number.
        uint256 value = index < held[blob].length ? held[blob][index] : 0;
        opening = abi.encodePacked(value == 0 ? NOT_A_ROOT : value - 1, blob, index, uint256(0));
        vm.mockCall(
            address(0x0a),
            abi.encodePacked(blob, BlobDomain.point(index), opening),
            abi.encode(uint256(4096), BlobDomain.R)
        );
    }

    /// The place of the last segment before one.
    function _placeBefore(uint256 period, uint256 turn, uint256 segment)
        internal
        view
        returns (uint256)
    {
        if (segment != 0) return turn + 60 * (segment - 1);
        if (period == 0 && turn == 0) return 0;
        uint256 slots = 0;
        try inbox.slots(period * 60 + turn - 1) returns (uint256 found) {
            slots = found;
        } catch {}
        return (turn + 59) % 60 + 60 * (slots == 0 ? 0 : (slots - 1) / 8);
    }

    // ------------------------------------------------------------- Comparing

    function _compare(ChainView calldata c, string memory where_) internal view {
        assertEq(chain.marker(), c.marker, string.concat(where_, "marker"));
        if (c.marker != 0) {
            assertEq(
                chain.confirmedStateRoot(c.marker - 1),
                bytes32((c.root << 8) | 2),
                string.concat(where_, "root")
            );
        }
        assertEq(chain.nextBond(), c.nextBond, string.concat(where_, "next bond"));
        assertEq(chain.closed(), c.closed, string.concat(where_, "closed"));
        for (uint256 bond = 0; bond < c.nextBond; ++bond) {
            (address owner,) = chain.bonds(bond);
            assertEq(owner != address(0), _has(c.bonds, bond), string.concat(where_, "bond"));
        }
        uint256 live = 0;
        for (uint256 i = 0; i < known.length; ++i) {
            if (chain.isClaim(records[known[i].bond][known[i].period])) ++live;
        }
        assertEq(live, c.claims.length, string.concat(where_, "claims"));
        for (uint256 i = 0; i < c.claims.length; ++i) {
            ClaimView calldata v = c.claims[i];
            KnomosisClaimChain.Claim memory k = records[v.bond][v.period];
            assertTrue(chain.isClaim(k), string.concat(where_, "claim"));
            assertEq(k.start, bytes32(v.start), string.concat(where_, "start"));
            assertEq(k.oldest, v.oldest, string.concat(where_, "oldest"));
            assertEq(k.since, v.since == 0 ? 0 : v.since - 1, string.concat(where_, "since"));
            if (v.period >= c.marker) {
                assertEq(
                    chain.rivalCount(v.bond, v.period),
                    v.rivals.length,
                    string.concat(where_, "rivals")
                );
            }
        }
    }

    function _has(uint256[] calldata xs, uint256 x) internal pure returns (bool) {
        for (uint256 i = 0; i < xs.length; ++i) {
            if (xs[i] == x) return true;
        }
        return false;
    }
}
