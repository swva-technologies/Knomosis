// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity 0.8.36;

import {CrossCheckFramework} from "./Framework.t.sol";
import {CBEEncode} from "src/lib/CBEEncode.sol";
import {AmmMath} from "src/lib/AmmMath.sol";
import {StepWrites} from "src/lib/StepWrites.sol";

/// @title StepVMCrossCheckProxy
/// @notice **An external boundary for the libraries this corpus walks.**
///
/// @dev    Library calls are internal, so a revert inside one ends the
///         walk that made it — which on a corpus of many entries means
///         one bad entry hides the rest.  Reaching them through a contract makes
///         the revert catchable, and gives the `vm.expectRevert` controls
///         the call boundary they need.
///
///         A contract rather than a wrapper per function on the test
///         itself: nine near-identical `*External` methods buried the
///         tests they sat among, and the repo already spells this
///         pattern as a proxy (`MultiProofCrossCheckProxy`).  One
///         collaborator whose whole reason for existing is legible from
///         its name beats nine methods that each have to explain
///         themselves.
contract StepVMCrossCheckProxy {
    /// @dev `expectRevert` needs an external call boundary.
    function encodeUint(uint256 n) external pure returns (bytes memory) {
        return CBEEncode.uintValue(n);
    }

    /// @dev ...and likewise for the amount head.
    function encodeAmount(uint256 n) external pure returns (bytes memory) {
        return CBEEncode.amountValue(n);
    }

    /// @dev The byte-string encoder, completing the pair the
    ///      `expectRevert` controls already needed.
    function encodeBytes(bytes calldata payload)
        external
        pure
        returns (bytes memory)
    {
        return CBEEncode.bytesValue(payload);
    }

    /// @dev `expectRevert` needs an external call boundary.
    function deriveCounter(bytes memory pre) external pure returns (bytes memory) {
        return StepWrites.deriveCounterCellValue(pre);
    }

    /// @dev Calldata boundaries for the two field-passthrough
    ///      derivations.
    function deriveRegistryFromFields(bytes calldata fields)
        external
        pure
        returns (bytes memory)
    {
        return StepWrites.deriveRegistryFromFields(fields);
    }

    /// @dev ...and the policy one, which is the fields verbatim.
    function deriveDeclaredPolicy(bytes calldata fields)
        external
        pure
        returns (bytes memory)
    {
        return StepWrites.deriveDeclaredPolicyCellValue(fields);
    }

    /// @dev Calldata boundary for the dispatch.
    function deriveWriteSet(
        uint8 actionKind,
        bytes calldata fields,
        uint64 signer,
        uint64 poster,
        uint256 nextWdIdPre
    ) external pure returns (StepWrites.Cell[] memory) {
        return StepWrites.deriveWriteSet(actionKind, fields, signer, poster, nextWdIdPre);
    }

    /// @dev Both round trips behind ONE boundary: they are asserted
    ///      together and a half-completed pair says nothing useful.
    function roundTrip(uint64 n)
        external
        pure
        returns (uint256 asUint, uint256 asAmount)
    {
        asUint = StepWrites.decodeCounter(CBEEncode.uintValue(n));
        asAmount = StepWrites.decodeAmount(CBEEncode.amountValue(n));
    }

    /// @dev The absence marker and its own classification, behind one
    ///      boundary — `isCanonicallyAbsent` reads the value
    ///      `canonicalAbsentValue` produced, so they cannot be
    ///      meaningfully separated.
    function canonicalAbsence(uint8 cellKind)
        external
        pure
        returns (bytes memory value, bool classified)
    {
        value = StepWrites.canonicalAbsentValue(cellKind);
        classified = StepWrites.isCanonicallyAbsent(cellKind, value);
    }

}
contract StepVMCrossCheck is CrossCheckFramework {
    /// @dev The external boundary for the libraries this corpus walks.
    StepVMCrossCheckProxy internal proxy = new StepVMCrossCheckProxy();

    string internal constant FIXTURE_NAME = "step_vm.json";

    /// @notice The corpus's `reserveSwap` quotes are priced at the L1's
    ///         fee.
    function test_the_swap_fee_is_the_l1s() public view {
        string memory raw = readFixture(FIXTURE_NAME);
        // The ONE swap-fee constant: the Lean value the corpus's
        // kind-25 quotes were priced with must be the L1's.
        assertEq(
            vm.parseJsonUint(raw, ".reserveSwapFeeBps"),
            AmmMath.SWAP_FEE_BPS,
            "SB: reserveSwap fee bps pinned across the stacks"
        );
    }

    /// @notice **The bespoke-hash byte-equivalence driver is gone.**
    ///
    /// @dev    It walked every happy fixture, called
    ///         `KnomosisStepVM.executeStep`, and asserted byte
    ///         equality against Lean's `expectedStepVMCommitHex`.
    ///         Both sides agreed on all 170 — and neither value was a
    ///         state root, so the agreement said nothing about the
    ///         only property the fault-proof game needs.  Two
    ///         implementations of the same wrong thing concurring.
    ///
    ///         `CrossCheck/StepVMRootMulti.t.sol` is what replaced it:
    ///         it drives `KnomosisStepVMRoot.executeStepToRootMulti`
    ///         against the root Lean's `stepMultiPostRoot` reaches, so
    ///         both sides are state roots.  The corpus's per-entry columns that
    ///         survive here — the action-kind dispatch, the field
    ///         layouts, the cell-proof shapes — are the L1 CALLDATA
    ///         contract, which the new verifier reads unchanged.


    /// @notice SVC.5.e+: cell-proof schema invariants are
    ///         enforced via two paths and don't need a separate
    ///         Solidity-side iteration:
    ///
    ///         1. Lean-side: `crosscheck-step-vm`'s
    ///            `"SVC.5.e+: every happy fixture's cellProofs
    ///            has cellKind ≤ 6"` and the byte-pinning
    ///            invariants on the fixture's JSON output.
    ///         2. Solidity-side: `executeStep`'s outer loop
    ///            checks `cellProofs[i].witnessCommit ==
    ///            preStateCommit` and reverts on mismatch
    ///            (`BadCellProof`).  Combined with the
    ///            `_findBalanceCellProof` lookups, malformed
    ///            cells force a revert during the
    ///            byte-equivalence driver below — making any
    ///            schema regression observable as a failing
    ///            assertion.
    ///
    ///         The separate per-cell schema test was removed
    ///         to satisfy Yul's stack-depth bound under
    ///         `via_ir = true`.

    /// @notice **The CBE value encoders agree byte-for-byte.**
    ///
    ///         The foundation of the state-root flip: once
    ///         `executeStep` computes cell VALUES rather than hashing
    ///         them, it must produce each in its canonical CBE byte
    ///         form, because the SMT leaf is hashed over those bytes.
    ///         A value that is numerically right and byte-wrong
    ///         re-walks to a different root and makes the honest
    ///         sequencer's root unreachable — a liveness failure that
    ///         looks exactly like a fraudulent submission.
    ///
    ///         Two hazards this catches that inspection would not.
    ///         The CBE head is LITTLE-endian while `actionFieldsForL1`
    ///         is big-endian, so both orders live in this contract and
    ///         a flipped encoder still produces a plausible 9-byte
    ///         value.  And the widths are FIXED rather than minimal, so
    ///         a "helpfully" compact encoder would give two encodings
    ///         of one number — and an SMT leaf must be a function of
    ///         the value alone.
    function test_cbeEncoders_match_lean() public {
        if (!fixtureExists(FIXTURE_NAME)) {
            _skipWithReason("fixture missing");
            return;
        }
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".cbeEncoderGoldensCount");
        assertGt(n, 0, "the corpus must carry encoder goldens");
        for (uint256 i = 0; i < n; i++) {
            beginEntry(string.concat("#", vm.toString(i)));
            string memory base =
                string.concat(".cbeEncoderGoldens[", vm.toString(i), "]");
            string memory kind =
                vm.parseJsonString(raw, string.concat(base, ".kind"));
            bytes memory expected =
                vm.parseJsonBytes(raw, string.concat(base, ".encodedHex"));
            bytes32 kindHash = keccak256(bytes(kind));
            if (kindHash == keccak256("uint")) {
                uint256 v = vm.parseJsonUint(raw, string.concat(base, ".valueHex"));
                try proxy.encodeUint(v) returns (bytes memory got) {
                    checkEq(got, expected,
                        string.concat("uint encoder mismatch at ", base));
                } catch (bytes memory err) {
                    recordFailure(
                        string.concat("uintValue reverted ", describeRevert(err)));
                }
            } else if (kindHash == keccak256("amount")) {
                uint256 v = vm.parseJsonUint(raw, string.concat(base, ".valueHex"));
                try proxy.encodeAmount(v) returns (bytes memory got) {
                    checkEq(got, expected,
                        string.concat("amount encoder mismatch at ", base));
                } catch (bytes memory err) {
                    recordFailure(
                        string.concat("amountValue reverted ", describeRevert(err)));
                }
            } else if (kindHash == keccak256("bytes")) {
                bytes memory payload =
                    vm.parseJsonBytes(raw, string.concat(base, ".payloadHex"));
                try proxy.encodeBytes(payload) returns (bytes memory got) {
                    checkEq(got, expected,
                        string.concat("bytes encoder mismatch at ", base));
                } catch (bytes memory err) {
                    recordFailure(
                        string.concat("bytesValue reverted ", describeRevert(err)));
                }
            } else {
                revert(string.concat("unknown golden kind at ", base));
            }
        }
    }

    /// @notice The encoders are the DECODERS' inverse, and refuse
    ///         values they cannot represent.
    ///
    /// @dev    The corpus pins Lean-vs-Solidity; this pins
    ///         Solidity-vs-Solidity, which the corpus cannot: an
    ///         encoder and decoder that were wrong the same way would
    ///         agree with each other, but not with Lean, and vice
    ///         versa.  Both directions together are what make the
    ///         round-trip meaningful.
    function test_cbeEncoders_reject_overwide_and_roundtrip() public {
        // A uint at 2^64 does not fit its 8-byte payload.  Reverting
        // rather than truncating is the point: a silent truncation is
        // how a balance above the width would encode as its low bits
        // and hash to the leaf for a DIFFERENT balance.
        vm.expectRevert(
            abi.encodeWithSelector(CBEEncode.CBEValueTooWide.selector, 1 << 64, 8));
        proxy.encodeUint(1 << 64);
        // The amount head has NO such rejection, and that is the point
        // rather than an omission: its width is the EVM word, so every
        // `uint256` fits and there is nothing to reject.  Closing C-3
        // meant making the ceiling unreachable, not merely far away —
        // a head that can refuse a value is a head a value can be
        // truncated by.
        assertEq(
            CBEEncode.amountValue(type(uint256).max).length,
            33,
            "the widest possible amount still encodes"
        );
        // ...and the largest representable value of each width does NOT
        // revert, so the bound is rejecting only what it must.
        assertEq(CBEEncode.uintValue(type(uint64).max).length, 9, "uint max encodes");
        assertEq(CBEEncode.amountValue(type(uint128).max).length, 33, "amount max encodes");
        // Round-trip against the step VM's own decoders — the ones
        // the fold reads proven cell values through, so an encoder
        // that disagreed with them would build a leaf no opening
        // verifies.
        uint64[4] memory probes = [uint64(0), 1, 0xFF, type(uint64).max];
        for (uint256 i = 0; i < probes.length; i++) {
            beginEntry(string.concat("#", vm.toString(i)));
            try proxy.roundTrip(probes[i]) returns (uint256 asUint, uint256 asAmount) {
                checkEq(asUint, uint256(probes[i]), "uint round-trip");
                checkEq(asAmount, uint256(probes[i]), "amount round-trip");
            } catch (bytes memory err) {
                recordFailure(
                    string.concat("encode/decode round trip reverted ",
                        describeRevert(err)));
            }
        }
    }

    /// @notice **The two cells every step writes are derived identically
    ///         on both stacks.**
    ///
    /// @dev    The budget half is where a mirror could diverge, because
    ///         the branch is not local to the target: the signer's
    ///         funds decide whether any actor is credited, and the
    ///         credited actor differs per variant.  The goldens cover a
    ///         signer who can pay, one who can pay only out of the
    ///         action's own credit, and one who cannot.
    function test_uniformWrites_match_lean() public {
        if (!fixtureExists(FIXTURE_NAME)) {
            _skipWithReason("fixture missing");
            return;
        }
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".uniformWriteGoldensCount");
        assertGt(n, 0, "the corpus must carry uniform-write goldens");
        for (uint256 i = 0; i < n; i++) {
            _assertUniformWrite(raw,
                string.concat(".uniformWriteGoldens[", vm.toString(i), "]"));
        }
    }

    /// @dev One golden.  Extracted to keep the driver's stack shallow
    ///      under `via_ir`.
    function _assertUniformWrite(string memory raw, string memory base)
        internal
        pure
    {
        // The nonce: `pre + 1`, on every variant.
        assertEq(
            StepWrites.deriveCounterCellValue(
                vm.parseJsonBytes(raw, string.concat(base, ".noncePreHex"))),
            vm.parseJsonBytes(raw, string.concat(base, ".noncePostHex")),
            string.concat("nonce derivation mismatch at ", base)
        );
        // The budget: the signer's, the target's, and what moves them.
        assertEq(
            StepWrites.deriveBudgetCellValue(
                vm.parseJsonBytes(raw, string.concat(base, ".signerBudgetPreHex")),
                vm.parseJsonBytes(raw, string.concat(base, ".targetBudgetPreHex")),
                StepWrites.BudgetMoves({
                    recipient: uint64(
                        vm.parseJsonUint(raw, string.concat(base, ".creditRecipient"))),
                    units: vm.parseJsonUint(raw, string.concat(base, ".creditUnits")),
                    signer: uint64(vm.parseJsonUint(raw, string.concat(base, ".signer"))),
                    charge: vm.parseJsonUint(raw, string.concat(base, ".charge"))
                        + vm.parseJsonUint(raw, string.concat(base, ".sold")),
                    poster: uint64(vm.parseJsonUint(raw, string.concat(base, ".poster"))),
                    pay: vm.parseJsonUint(raw, string.concat(base, ".pay"))
                }),
                uint64(vm.parseJsonUint(raw, string.concat(base, ".target")))
            ),
            vm.parseJsonBytes(raw, string.concat(base, ".targetBudgetPostHex")),
            string.concat("budget derivation mismatch at ", base)
        );
    }

    /// @notice The derivations are fail-closed on a malformed cell.
    ///
    /// @dev    Not a default, and the distinction is the point: a nonce
    ///         defaulting to zero is a replay.  A trailing byte is
    ///         rejected too — a cell holds exactly one encoded value,
    ///         and accepting padding would let two distinct bundles
    ///         derive the same write.
    function test_uniformWrites_are_fail_closed() public {
        vm.expectRevert(StepWrites.MalformedCellValue.selector);
        proxy.deriveCounter(hex"");
        vm.expectRevert(StepWrites.MalformedCellValue.selector);
        proxy.deriveCounter(hex"FF0000000000000000");   // wrong tag
        vm.expectRevert(StepWrites.MalformedCellValue.selector);
        proxy.deriveCounter(hex"000000000000000000" hex"00"); // trailing byte
        // ...and the well-formed value still derives, so the checks
        // above are rejecting what they name rather than everything.
        assertEq(
            proxy.deriveCounter(CBEEncode.uintValue(41)),
            CBEEncode.uintValue(42),
            "a well-formed nonce cell must still derive"
        );
    }

    /// @notice **The per-variant balance derivations agree.**
    ///
    ///         Each golden carries the proven pre-balances and the
    ///         post-values Lean's `VerifierWrites` derives, including
    ///         the three cases a happy-path corpus never reaches: a
    ///         self-transfer (the credit reads the DEBITED state, so
    ///         the net change is zero), a failing precondition (both
    ///         cells keep their pre-values — the case the deployed
    ///         step VM REVERTS on), and a same-actor chain (the payer
    ///         IS the pool actor).
    ///
    ///         The base state is populated on two resources.  Over an
    ///         empty one every probe would start from zero, the
    ///         transfer would fail its precondition, and the goldens
    ///         would agree with a mirror that did nothing at all — a
    ///         vacuous golden reads as coverage.
    function test_balanceWrites_match_lean() public {
        if (!fixtureExists(FIXTURE_NAME)) {
            _skipWithReason("fixture missing");
            return;
        }
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".balanceWriteGoldensCount");
        assertGt(n, 0, "the corpus must carry balance goldens");
        for (uint256 i = 0; i < n; i++) {
            _assertBalanceWrite(raw,
                string.concat(".balanceWriteGoldens[", vm.toString(i), "]"));
        }
    }

    /// @dev One balance golden.  Extracted to keep the driver's stack
    ///      shallow under `via_ir`.
    function _assertBalanceWrite(string memory raw, string memory base)
        internal
        pure
    {
        string memory kind = vm.parseJsonString(raw, string.concat(base, ".kind"));
        uint256 xPre = vm.parseJsonUint(raw, string.concat(base, ".xPre"));
        uint256 yPre = vm.parseJsonUint(raw, string.concat(base, ".yPre"));
        uint64 x = uint64(vm.parseJsonUint(raw, string.concat(base, ".x")));
        uint64 y = uint64(vm.parseJsonUint(raw, string.concat(base, ".y")));
        uint256 amountA = vm.parseJsonUint(raw, string.concat(base, ".amountA"));
        uint256 xPost = vm.parseJsonUint(raw, string.concat(base, ".xPost"));
        uint256 yPost = vm.parseJsonUint(raw, string.concat(base, ".yPost"));

        uint256 gotX;
        uint256 gotY = yPre;
        bytes32 k = keccak256(bytes(kind));
        if (k == keccak256("transfer")) {
            (, gotX, gotY) =
                StepWrites.deriveTransferBalances(xPre, yPre, x, y, amountA);
        } else if (k == keccak256("credit")) {
            (, gotX) = StepWrites.deriveCreditBalance(xPre, amountA);
        } else if (k == keccak256("debit")) {
            (, gotX) = StepWrites.deriveDebitBalance(xPre, amountA);
        } else if (k == keccak256("deposit")) {
            (, gotX) = StepWrites.deriveDepositBalance(xPre, amountA);
        } else {
            revert(string.concat("unknown balance golden kind at ", base));
        }
        assertEq(gotX, xPost, string.concat("x post mismatch at ", base));
        assertEq(gotY, yPost, string.concat("y post mismatch at ", base));
    }

    /// @notice **The action-field-derived cells agree.**
    ///
    ///         Registry, revoked policy, and the two bridge records —
    ///         cells whose post-values come from the action's own
    ///         fields.  Cheap to derive and easy to get subtly wrong:
    ///         the registry value rides the CBE byte-string encoder (so
    ///         a present-EMPTY key stays distinguishable from an absent
    ///         one, and registration is an admissibility gate), a
    ///         revoke emits the ABSENT marker rather than an encoded
    ///         empty policy, and the two records are concatenations
    ///         whose components use DIFFERENT heads — uint, amount and
    ///         byte-string — so a uniform encoder would produce
    ///         plausible bytes for the wrong leaf.
    function test_recordWrites_match_lean() public {
        if (!fixtureExists(FIXTURE_NAME)) {
            _skipWithReason("fixture missing");
            return;
        }
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".recordWriteGoldensCount");
        assertGt(n, 0, "the corpus must carry record goldens");
        for (uint256 i = 0; i < n; i++) {
            _assertRecordWrite(raw,
                string.concat(".recordWriteGoldens[", vm.toString(i), "]"));
        }
    }

    /// @dev One record golden.  Extracted for stack depth under
    ///      `via_ir`.
    function _assertRecordWrite(string memory raw, string memory base)
        internal
        view
    {
        string memory kind = vm.parseJsonString(raw, string.concat(base, ".kind"));
        bytes memory payload =
            vm.parseJsonBytes(raw, string.concat(base, ".payloadHex"));
        bytes memory expected =
            vm.parseJsonBytes(raw, string.concat(base, ".encodedHex"));
        uint256 a = vm.parseJsonUint(raw, string.concat(base, ".a"));
        uint256 b = vm.parseJsonUint(raw, string.concat(base, ".b"));
        uint256 c = vm.parseJsonUint(raw, string.concat(base, ".c"));
        uint256 d = vm.parseJsonUint(raw, string.concat(base, ".d"));

        bytes32 k = keccak256(bytes(kind));
        bytes memory got;
        if (k == keccak256("registry")) {
            got = CBEEncode.bytesValue(payload);
        } else if (k == keccak256("revokedPolicy")) {
            got = StepWrites.deriveRevokedPolicyCellValue();
        } else if (k == keccak256("registryFromFields")) {
            // `payload` is the ACTION FIELDS here; the slice is the
            // library's, so a layout change fails rather than looking
            // silently correct.
            got = proxy.deriveRegistryFromFields(payload);
        } else if (k == keccak256("declaredPolicy")) {
            got = proxy.deriveDeclaredPolicy(payload);
        } else if (k == keccak256("consumed")) {
            got = StepWrites.deriveConsumedCellValue(a, b);
        } else if (k == keccak256("pending")) {
            got = StepWrites.derivePendingCellValue(
                a, payload, b, vm.parseJsonUint(raw, string.concat(base, ".e")), c, d
            );
        } else {
            revert(string.concat("unknown record golden kind at ", base));
        }
        assertEq(got, expected, string.concat("record mismatch at ", base));
    }

    /// @notice The withdrawal counter advances by one, like the nonce.
    /// @dev    Its PRE-value is what names the pending cell, so a reset
    ///         counter would let a later withdrawal overwrite an
    ///         earlier one's entry.
    function test_nextWdIdWrite_advances_by_one() public view {
        assertEq(
            StepWrites.deriveCounterCellValue(CBEEncode.uintValue(4)),
            CBEEncode.uintValue(5),
            "the withdrawal counter must advance by one"
        );
    }

    /// @notice **The canonical-absence markers agree, per cell kind.**
    ///
    ///         `stateCellEntries` DROPS a cell whose value is the
    ///         canonically-absent one, so "this value means absent" and
    ///         "this key is not in the tree" are the SAME condition —
    ///         and the leaf a cell hashes to branches on it.  A stack
    ///         that disagreed here would hash an absent cell as a
    ///         present one holding zero, reach a leaf the other stack
    ///         never computes, and walk to a root the honest sequencer
    ///         cannot reproduce.
    ///
    ///         The markers are NOT uniform, which is why this is a
    ///         golden rather than a constant: balances and the bridge
    ///         amount scalars carry the 33-byte AMOUNT head, counters
    ///         and flags the 9-byte UINT head, the record cells are
    ///         genuinely empty.  Getting a kind's head wrong
    ///         produces plausible-looking zero bytes of the wrong
    ///         length.
    function test_canonicalAbsentValues_match_lean() public {
        if (!fixtureExists(FIXTURE_NAME)) {
            _skipWithReason("fixture missing");
            return;
        }
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".absentValueGoldensCount");
        assertGt(n, 0, "the corpus must carry absence goldens");
        for (uint256 i = 0; i < n; i++) {
            beginEntry(string.concat("#", vm.toString(i)));
            string memory base =
                string.concat(".absentValueGoldens[", vm.toString(i), "]");
            uint8 cellKind =
                uint8(vm.parseJsonUint(raw, string.concat(base, ".cellKind")));
            // Cell kinds 7 to 12 (what the bridge once mirrored of L1) and
            // 14 (a stored action cost) are permanent holes — a corpus carrying one has drifted.
            checkTrue(
                (cellKind < 7 || cellKind > 12) && cellKind != 14,
                string.concat("retired cell kind in the corpus at ", base)
            );
            bytes memory expected =
                vm.parseJsonBytes(raw, string.concat(base, ".absentValueHex"));
            try proxy.canonicalAbsence(cellKind) returns (
                bytes memory got, bool classified
            ) {
                checkEq(got, expected, string.concat("absence mismatch at ", base));
                checkTrue(
                    classified,
                    string.concat("the marker must classify as absent at ", base)
                );
            } catch (bytes memory err) {
                recordFailure(
                    string.concat("canonicalAbsentValue reverted ", describeRevert(err)));
            }
        }
        // 19 assigned cell kinds (0..18) less those seven.
        assertEq(n, 12, "every live cell kind must be covered");
    }

    /// @notice A NON-marker value is not classified as absent.
    ///
    /// @dev    The negative control for the test above, and it is the
    ///         direction that matters: `isCanonicallyAbsent` returning
    ///         true too eagerly would erase a present cell from the
    ///         tree, which is a state change no write declared.  A
    ///         balance of one, and the marker of a DIFFERENT kind, both
    ///         have to fail.
    function test_canonicalAbsence_rejects_present_values() public pure {
        assertFalse(
            StepWrites.isCanonicallyAbsent(0, CBEEncode.amountValue(1)),
            "a balance of one is present"
        );
        // Kind 1 is a nonce (uint head); kind 0's marker is the amount
        // head.  Same numeric zero, different width — so a length-blind
        // comparison would call this absent.
        assertFalse(
            StepWrites.isCanonicallyAbsent(1, StepWrites.canonicalAbsentValue(0)),
            "another kind's marker is not this kind's absence"
        );
        assertFalse(
            StepWrites.isCanonicallyAbsent(2, CBEEncode.bytesValue("")),
            "an encoded EMPTY registry entry is present, not absent"
        );
    }

    /// @notice **The write SET agrees, per variant, on real field
    ///         bytes.**
    ///
    ///         A verifier re-derives which cells an action writes and
    ///         rejects a bundle naming different ones; without that a
    ///         responder could omit a write and fold to a root where
    ///         that cell never moved.  The goldens carry the ACTUAL
    ///         `actionFieldsForL1` bytes, so a field-offset slip fails
    ///         here rather than being reasoned about — and offsets are
    ///         exactly where a mirror goes silently wrong, since the
    ///         layouts are big-endian with mixed widths and a
    ///         one-field slip still decodes to a plausible actor id.
    function test_writeSet_matches_lean() public {
        if (!fixtureExists(FIXTURE_NAME)) {
            _skipWithReason("fixture missing");
            return;
        }
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".writeSetGoldensCount");
        assertGt(n, 0, "the corpus must carry write-set goldens");
        for (uint256 i = 0; i < n; i++) {
            this.assertWriteSetExternal(raw,
                string.concat(".writeSetGoldens[", vm.toString(i), "]"));
        }
    }

    /// @dev External so `fields` arrives in calldata.
    function assertWriteSetExternal(string calldata raw, string calldata base)
        external
    {
        uint8 kind =
            uint8(vm.parseJsonUint(raw, string.concat(base, ".actionKindByte")));
        // Adjudicability comes from Lean, not from a constant here, so
        // the two predicates are PINNED rather than restated — a
        // variant excluded on one stack and not the other fails at this
        // line instead of silently adjudicating one-sided.
        bool adjudicable =
            vm.parseJsonBool(raw, string.concat(base, ".adjudicable"));
        assertEq(
            StepWrites.isAdjudicable(kind), adjudicable,
            string.concat("adjudicability at ", base)
        );
        if (!adjudicable) {
            // The write set exists on the Lean side and is deliberately
            // unreachable on the L1 one.  Nothing further to compare.
            assertGt(
                vm.parseJsonUint(raw, string.concat(base, ".cellCount")), 0,
                string.concat("a refused variant still has a Lean write set at ",
                    base)
            );
            return;
        }
        StepWrites.Cell[] memory got = proxy.deriveWriteSet(
            kind,
            vm.parseJsonBytes(raw, string.concat(base, ".actionFieldsHex")),
            uint64(vm.parseJsonUint(raw, string.concat(base, ".signerNat"))),
            uint64(vm.parseJsonUint(raw, string.concat(base, ".posterNat"))),
            vm.parseJsonUint(raw, string.concat(base, ".nextWdIdPre"))
        );
        uint256 m = vm.parseJsonUint(raw, string.concat(base, ".cellCount"));
        assertEq(got.length, m, string.concat("cell count at ", base));
        for (uint256 j = 0; j < got.length; j++) {
            beginEntry(string.concat("#", vm.toString(j)));
            string memory c =
                string.concat(base, ".cells[", vm.toString(j), "]");
            checkEq(uint256(got[j].kind),
                vm.parseJsonUint(raw, string.concat(c, ".cellKind")),
                string.concat("cellKind at ", c));
            checkEq(got[j].keyA, vm.parseJsonUint(raw, string.concat(c, ".keyA")),
                string.concat("keyA at ", c));
            checkEq(got[j].keyB, vm.parseJsonUint(raw, string.concat(c, ".keyB")),
                string.concat("keyB at ", c));
        }
    }

    /// @notice The bulk pair and the retired kinds are refused, and
    ///         only those.
    /// @dev    The deployment decision made executable.  A gate never
    ///         observed to fire is indistinguishable from an absent
    ///         one, so both directions are checked.
    function test_writeSet_refuses_the_bulk_pair_and_the_retired_kinds() public {
        // Long enough for EVERY adjudicable kind's `_need` floor: the
        // widest is `depositWithFee` at 112 bytes.
        bytes memory fields = new bytes(112);
        uint8[12] memory refused = [6, 7, 8, 9, 10, 11, 17, 18, 21, 22, 23, 24];
        for (uint256 i = 0; i < refused.length; i++) {
            vm.expectRevert(abi.encodeWithSelector(
                StepWrites.ActionNotAdjudicable.selector, refused[i]));
            proxy.deriveWriteSet(refused[i], fields, 7, 6, 0);
        }
        // An unknown kind is refused too — a new `Action` constructor
        // must be considered rather than defaulting into the
        // kernel-identity family.  33 is the first unassigned index.
        vm.expectRevert(
            abi.encodeWithSelector(StepWrites.ActionNotAdjudicable.selector, uint8(33)));
        proxy.deriveWriteSet(33, fields, 7, 6, 0);
        // ...and every adjudicable kind still derives.
        for (uint8 k = 0; k <= StepWrites.MAX_ACTION_KIND; k++) {
            beginEntry(string.concat("#", vm.toString(k)));
            if (!StepWrites.isAdjudicable(k)) continue;
            checkGe(proxy.deriveWriteSet(k, fields, 7, 6, 0).length, 3,
                "every adjudicable kind writes at least three budgets and nonces");
        }
    }


    /* ---------------------------------------------------------- */
    /* Revert tolerance                                           */
    /* ---------------------------------------------------------- */

    /// @notice Name the errors this corpus's libraries declare.
    function describeRevert(bytes memory err)
        internal
        pure
        override
        returns (string memory)
    {
        bytes4 s = revertSelector(err);
        if (s == StepWrites.FrontierMissingCell.selector) return "FrontierMissingCell";
        if (s == StepWrites.ActionNotAdjudicable.selector) return "ActionNotAdjudicable";
        if (s == StepWrites.ActionFieldsTooShort.selector) return "ActionFieldsTooShort";
        if (s == StepWrites.MalformedCellValue.selector) return "MalformedCellValue";
        if (s == CBEEncode.CBEValueTooWide.selector) return "CBEValueTooWide";
        return super.describeRevert(err);
    }

    /// @notice **Every error these libraries declare has a name above.**
    function test_every_declared_error_is_described() public {
        string[] memory artifacts = new string[](2);
        artifacts[0] = "out/StepWrites.sol/StepWrites.json";
        artifacts[1] = "out/CBEEncode.sol/CBEEncode.json";
        assertEveryDeclaredErrorIsDescribed(artifacts);
    }

}
