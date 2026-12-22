// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {CrossCheckFramework} from "./Framework.t.sol";
import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";

/// @title MultiProofCrossCheck
/// @notice The Solidity consumer of `smt_multi_proof.json`: the merged
///         walk against Lean's roots, and the forgeries both refuse.
///
/// @dev    Each probe is a real state, a real frontier, the proof Lean
///         builds from it and the two roots that proof serves.  The path
///         order is derived here from the published keys, so the bit
///         reversal is cross-checked too.
contract MultiProofCrossCheck is CrossCheckFramework {
    string internal constant FIXTURE_NAME = "smt_multi_proof.json";

    /// @notice The walk behind a calldata boundary.
    function walk(
        SmtMultiVerifier.Cell[] calldata cells,
        SmtMultiVerifier.Proof calldata proof
    ) external pure returns (bytes32 preRoot, bytes32 postRoot) {
        return SmtMultiVerifier.roots(cells, proof);
    }

    /// @dev Probe `i`'s JSON path.
    function _probe(uint256 i) private pure returns (string memory) {
        return string.concat(".probes[", vm.toString(i), "]");
    }

    /// @dev A probe's opened cells.
    function _cells(string memory raw, string memory p)
        private
        pure
        returns (SmtMultiVerifier.Cell[] memory cells)
    {
        uint256 n = vm.parseJsonUint(raw, string.concat(p, ".cellCount"));
        cells = new SmtMultiVerifier.Cell[](n);
        for (uint256 i = 0; i < n; ++i) {
            string memory c = string.concat(p, ".cells[", vm.toString(i), "]");
            cells[i] = SmtMultiVerifier.Cell({
                path: SmtMultiVerifier.pathIndex(
                    vm.parseJsonBytes32(raw, string.concat(c, ".smtKeyHex"))),
                pre: vm.parseJsonBytes32(raw, string.concat(c, ".preLeafHex")),
                post: vm.parseJsonBytes32(raw, string.concat(c, ".postLeafHex"))
            });
        }
    }

    /// @notice The corpus is the one this suite reads, and nothing was
    ///         dropped from it.
    function test_fixture_header_shape() public view {
        string memory raw = readFixture(FIXTURE_NAME);
        assertEq(
            vm.parseJsonString(raw, ".identifier"), "knomosis/smt-multi-proof/v2", "identifier");
        assertEq(vm.parseJsonUint(raw, ".count"), 8, "probe count");
        assertEq(vm.parseJsonUint(raw, ".refusalCount"), 3, "refusal count");
        _requireKeccakLinked(raw, ".isKeccak256Linked");
    }

    /// @notice **Every probe's proof walks to both of its roots.**
    function test_every_probe_folds_to_both_of_its_roots() public {
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".count");
        for (uint256 i = 0; i < n; ++i) {
            string memory p = _probe(i);
            string memory name = vm.parseJsonString(raw, string.concat(p, ".name"));
            beginEntry(name);
            SmtMultiVerifier.Cell[] memory cells = _cells(raw, p);
            SmtMultiVerifier.Proof memory proof = loadTreeProof(raw, string.concat(p, ".proof"));
            for (uint256 c = 0; c + 1 < cells.length; ++c) {
                checkLt(cells[c].path, cells[c + 1].path, "published in path order");
            }
            bytes32 want = vm.parseJsonBytes32(raw, string.concat(p, ".preStateRootHex"));
            try this.walk(cells, proof) returns (bytes32 preRoot, bytes32 postRoot) {
                checkEq(preRoot, want, "pre-state root");
                checkEq(
                    postRoot,
                    vm.parseJsonBytes32(raw, string.concat(p, ".postStateRootHex")),
                    "post-state root");
                checkTrue(preRoot != postRoot, "the two roots coincide");
            } catch (bytes memory err) {
                recordFailure(string.concat("reverted ", describeRevert(err)));
                continue;
            }
            // A flipped leaf bit does not reach the root.
            cells[0].pre ^= bytes32(uint256(1) << 8);
            try this.walk(cells, proof) returns (bytes32 preRoot, bytes32) {
                checkTrue(preRoot != want, "a tampered leaf reached the root");
            } catch {}
        }
    }

    /// @notice The corpus reaches the walk's three sources of a sibling:
    ///         the proof, the empty hash, and a witness.
    function test_corpus_exercises_every_gap_source() public view {
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".count");
        bool siblings;
        bool none;
        bool witnesses;
        for (uint256 i = 0; i < n; ++i) {
            SmtMultiVerifier.Proof memory proof =
                loadTreeProof(raw, string.concat(_probe(i), ".proof"));
            if (proof.siblings.length > 0) siblings = true;
            else none = true;
            if (proof.witnesses.length > 0) witnesses = true;
        }
        assertTrue(siblings, "no probe reads a sibling");
        assertTrue(none, "no probe has only empty siblings");
        assertTrue(witnesses, "no probe opens a witness");
    }

    /// @notice **A live cell cannot be opened as absent.**  Each refusal
    ///         claims an absent value for a cell whose neighbour is a
    ///         lone leaf, its own or another's, without naming that leaf.
    function test_every_forged_absence_is_refused() public {
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".refusalCount");
        for (uint256 i = 0; i < n; ++i) {
            string memory r = string.concat(".refusals[", vm.toString(i), "]");
            beginEntry(vm.parseJsonString(raw, string.concat(r, ".name")));
            SmtMultiVerifier.Cell[] memory cells = new SmtMultiVerifier.Cell[](1);
            cells[0].path = SmtMultiVerifier.pathIndex(
                vm.parseJsonBytes32(raw, string.concat(r, ".smtKeyHex")));
            try this.walk(cells, loadTreeProof(raw, string.concat(r, ".proof"))) returns (
                bytes32, bytes32
            ) {
                recordFailure("the forgery was accepted");
            } catch (bytes memory err) {
                checkTrue(
                    revertSelector(err) == SmtMultiVerifier.MultiProofLoneLeaf.selector,
                    "refused for the lone leaf");
            }
        }
    }
}
