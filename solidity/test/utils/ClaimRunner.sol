// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {BlobDomain} from "src/lib/BlobDomain.sol";
import {ClaimClock} from "src/lib/ClaimClock.sol";
import {L1Root} from "src/lib/L1Root.sol";
import {CrossCheckFramework} from "../CrossCheck/Framework.t.sol";

/// @title ClaimRunner
/// @notice Replays random runs of a claim chain from Lean: the contract takes
///         the same transactions, and all that can be seen of it after each is
///         the same.
/// @dev    A claim's blobs are made up: the precompile is told what each
///         element is.  A transaction before the last one cannot happen on
///         L1 and is skipped.
abstract contract ClaimRunner is CrossCheckFramework {
    /// One more than the block, and the time; both 0 for none.
    struct Moment {
        uint256 inBlock;
        uint256 time;
    }

    struct ClaimView {
        uint256 bond;
        uint256 period;
        uint256 start;
        uint256 elements;
        uint256 oldest;
        Moment since;
        uint256[] rivals;
    }

    struct ChainView {
        uint256 marker;
        uint256 root;
        uint256 settledIn;
        uint256 nextBond;
        uint256[] bonds;
        ClaimView[] claims;
        uint256 stuckAt;
        Moment notice;
        Moment closed;
        uint256 slots;
        uint256 reposted;
    }

    struct ClaimStep {
        uint256 inBlock;
        uint256 time;
        uint256 kind;
        uint256[] numbers;
        uint256[] elements;
        uint256 taken;
        ChainView chain;
        bytes more;
    }

    /// What the contracts are deployed with, and the transactions.
    struct Run {
        bytes deployed;
        ClaimStep[] steps;
    }

    /// What the claims of one bond are kept under.
    struct Known {
        uint256 bond;
        uint256 period;
    }

    uint256 internal constant BOND = 1 ether;
    uint256 internal constant BLANK = 1 << 248;
    uint256 internal constant FIRST_TIME = 1_800_000_000;

    // State of a run; a run is a call that is undone.
    IKnomosisInbox internal inbox;
    KnomosisClaimChain internal chain;
    uint256 internal start;
    uint256 internal blobs;
    /// The moment of the last transaction taken.
    uint256 internal lastBlock;
    uint256 internal lastTime;
    mapping(bytes32 blob => uint256[]) internal held;
    mapping(uint256 bond => mapping(uint256 period => KnomosisClaimChain.Claim)) internal records;
    mapping(uint256 bond => mapping(uint256 period => uint256[])) internal shown;
    Known[] internal known;
    mapping(uint256 period => bytes32[]) internal settledBlobs;
    uint256[] internal none;

    uint256[13] internal taken;
    uint256[13] internal refused;

    receive() external payable {}

    /// Deploy the inbox and the chain, in one block.
    function _deploy(bytes calldata deployed) internal virtual;

    /// Send what the inbox gets.  `inBlock` is the block of the run.
    function _toInbox(ClaimStep calldata step) internal virtual returns (bool);

    /// What the refuter gets.
    function _witness(ClaimStep calldata step) internal virtual returns (bytes memory);

    /// Replay all runs of a file.
    function _replay(string memory file, string memory count) internal {
        string memory path = vm.envOr(file, string(""));
        if (bytes(path).length == 0) {
            _skipWithReason(string.concat(file, " is not set"));
            return;
        }
        vm.deal(address(this), 1_000_000 ether);
        uint256 runs = 0;
        while (this.next(path, runs)) ++runs;
        assertEq(runs, vm.envUint(count), "runs in the file");
        for (uint256 i = 0; i < 13; ++i) {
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
        (uint256[13] memory t, uint256[13] memory r) =
            this.run(number, abi.decode(vm.parseBytes(line), (Run)));
        vm.revertToStateAndDelete(snapshot);
        for (uint256 i = 0; i < 13; ++i) {
            taken[i] += t[i];
            refused[i] += r[i];
        }
        return true;
    }

    function run(uint256 number, Run calldata all)
        external
        returns (uint256[13] memory t, uint256[13] memory r)
    {
        vm.roll(5_000_000);
        start = vm.getBlockNumber();
        _deploy(all.deployed);
        lastBlock = 0;
        lastTime = 0;
        for (uint256 i = 0; i < all.steps.length; ++i) {
            _replayed(number, i, all.steps, t, r);
        }
    }

    function _replayed(
        uint256 number,
        uint256 i,
        ClaimStep[] calldata steps,
        uint256[13] memory t,
        uint256[13] memory r
    ) internal {
        ClaimStep calldata step = steps[i];
        string memory where_ = _where(number, i, step.kind);
        if (step.inBlock < lastBlock || step.time < lastTime) {
            assertEq(step.taken, 0, string.concat(where_, "back in time"));
            return;
        }
        vm.roll(start + step.inBlock);
        vm.warp(FIRST_TIME + step.time);
        bool ok = _send(step, i == 0 ? step.chain : steps[i - 1].chain);
        assertEq(ok, step.taken == 1, string.concat(where_, "taken"));
        if (ok) {
            (lastBlock, lastTime) = (step.inBlock, step.time);
            ++t[step.kind];
        } else {
            ++r[step.kind];
        }
        _compare(step.chain, lastBlock, where_);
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
        if (step.kind == 0 || step.kind == 1) return _toInbox(step);
        if (step.kind == 2) return _call(BOND, abi.encodeCall(chain.lockBond, ()));
        if (step.kind == 3) return _claim(n[0], n[1], n[2], n[3] == 1, step.elements, inBlock);
        if (step.kind == 4) {
            KnomosisClaimChain.Claim memory k = records[n[3]][n[1]];
            // A claim that is not there still has a period.
            k.period = n[1];
            if (!_call(
                    0,
                    // forge-lint: disable-next-line(environment-read-across-mutation)
                    abi.encodeCall(chain.join, (n[0], bytes32(n[2]), k, _tip(), blockhash(_tip())))
                )) return false;
            _keep(KnomosisClaimChain.Claim(n[0], n[1], bytes32(n[2]), k.blobs, k.oldest, inBlock, _time()));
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
                        _witness(step)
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
        if (step.kind == 11) return _call(0, abi.encodeCall(chain.giveNotice, ()));
        return _call(0, abi.encodeCall(chain.close, ()));
    }

    function _time() internal view returns (uint256) {
        return vm.getBlockTimestamp();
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
            (k.since, k.time) = (since, last ? _time() : 0);
        } else {
            ok = _call(
                0,
                abi.encodeCall(
                    // forge-lint: disable-next-line(environment-read-across-mutation)
                    chain.claim, (bond, period, bytes32(from), _tip(), blockhash(_tip()), last)
                )
            );
            k = KnomosisClaimChain.Claim(bond, period, bytes32(from), more, inBlock, since, last ? _time() : 0);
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
        // In the file 0 is blank, and any other is one more than its number.
        uint256 value = index < held[blob].length ? held[blob][index] : 0;
        opening = abi.encodePacked(value == 0 ? BLANK : value - 1, blob, index, uint256(0));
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
        return (turn + 59) % 60 + 60 * (ClaimClock.segments(slots) - 1);
    }

    // ------------------------------------------------------------- Comparing

    /// `last` is the block of the last transaction taken.
    function _compare(ChainView calldata c, uint256 last, string memory where_) internal view {
        assertEq(inbox.slots(last / 30), c.slots, string.concat(where_, "slots"));
        assertEq(inbox.reposted(c.marker), c.reposted, string.concat(where_, "reposted"));
        assertEq(chain.marker(), c.marker, string.concat(where_, "marker"));
        if (c.marker != 0) {
            assertEq(
                chain.confirmedStateRoot(c.marker - 1),
                L1Root.whole(bytes32(c.root)),
                string.concat(where_, "root")
            );
        }
        assertEq(chain.nextBond(), c.nextBond, string.concat(where_, "next bond"));
        assertEq(
            chain.closed(),
            c.closed.inBlock == 0 ? 0 : FIRST_TIME + c.closed.time,
            string.concat(where_, "closed")
        );
        if (c.stuckAt != 0) {
            (uint128 period, uint64 inBlock, uint64 time) = chain.notice();
            assertEq(period, c.stuckAt - 1, string.concat(where_, "notice"));
            assertEq(inBlock, c.notice.inBlock - 1, string.concat(where_, "its block"));
            assertEq(time, FIRST_TIME + c.notice.time, string.concat(where_, "its time"));
        }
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
            bool whole = v.since.inBlock != 0;
            assertEq(k.since, whole ? v.since.inBlock - 1 : 0, string.concat(where_, "since"));
            assertEq(k.time, whole ? FIRST_TIME + v.since.time : 0, string.concat(where_, "time"));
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
