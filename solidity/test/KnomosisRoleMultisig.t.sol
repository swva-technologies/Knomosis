// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity 0.8.36;

import {Test} from "forge-std/Test.sol";
import {KnomosisRoleMultisig} from "src/contracts/KnomosisRoleMultisig.sol";
import {KnomosisStateRootSubmission} from "src/contracts/KnomosisStateRootSubmission.sol";

/// @title KnomosisRoleMultisigTest
/// @notice BF.3: the M-of-N multisig that holds a reversible emergency
///         role.  Constructor hygiene, the selector allow-list, per-calldata
///         proposals, expiry, revocation, revert bubbling, and the
///         end-to-end case where the multisig IS a real
///         `KnomosisStateRootSubmission`'s `submissionBreaker`, so one key
///         can no longer halt or resume submission.
contract KnomosisRoleMultisigTest is Test {
    address private constant SEQUENCER = address(0xBEEF);
    address private constant GAME = address(0xC0DE);
    address private constant STRANGER = address(0xDEAD);

    address private constant S1 = address(0x5101);
    address private constant S2 = address(0x5102);
    address private constant S3 = address(0x5103);

    KnomosisStateRootSubmission private registry;
    KnomosisRoleMultisig private ms;

    bytes private HALT;
    bytes private RESUME;

    function setUp() public {
        HALT = abi.encodeWithSelector(KnomosisStateRootSubmission.haltSubmissions.selector);
        RESUME = abi.encodeWithSelector(KnomosisStateRootSubmission.resumeSubmissions.selector);
        // The registry pins its breaker at construction, so deploy it
        // against the multisig's predicted address, then the multisig
        // against the deployed registry (the DeploySepolia order).
        address predMs = vm.computeCreateAddress(address(this), vm.getNonce(address(this)) + 1);
        registry = new KnomosisStateRootSubmission(
            1 ether,
            100,
            10,
            5,
            SEQUENCER,
            GAME,
            bytes32(uint256(0xCAFE)),
            50,
            bytes32(uint256(0x6E0E515)),
            1000,
            predMs
        );
        ms = new KnomosisRoleMultisig(address(registry), _breakerSelectors(), _signers(), 2);
        assertEq(address(ms), predMs, "multisig prediction");
        assertEq(registry.submissionBreaker(), address(ms), "multisig holds the role");
    }

    function _signers() private pure returns (address[] memory s) {
        s = new address[](3);
        s[0] = S1;
        s[1] = S2;
        s[2] = S3;
    }

    function _breakerSelectors() private pure returns (bytes4[] memory sel) {
        sel = new bytes4[](2);
        sel[0] = KnomosisStateRootSubmission.haltSubmissions.selector;
        sel[1] = KnomosisStateRootSubmission.resumeSubmissions.selector;
    }

    // ------------------------------------------------------------------
    // End to end: the multisig is the submission breaker
    // ------------------------------------------------------------------

    /// @notice One signer cannot halt; the second confirmation halts in the
    ///         same transaction, and resume needs its own quorum.
    function test_quorumHaltsAndResumes() public {
        vm.prank(S1);
        ms.confirm(HALT);
        assertFalse(registry.submissionsHalted(), "one key cannot halt");
        assertEq(ms.confirmations(HALT), 1);

        vm.prank(S2);
        ms.confirm(HALT);
        assertTrue(registry.submissionsHalted(), "quorum halts");
        assertEq(ms.confirmations(HALT), 0, "executed proposal resets");

        vm.prank(S3);
        ms.confirm(RESUME);
        assertTrue(registry.submissionsHalted(), "one key cannot resume");
        vm.prank(S1);
        ms.confirm(RESUME);
        assertFalse(registry.submissionsHalted(), "quorum resumes");

        // The same call can be confirmed again for a later incident.
        vm.prank(S2);
        ms.confirm(HALT);
        vm.prank(S3);
        ms.confirm(HALT);
        assertTrue(registry.submissionsHalted(), "halt is repeatable");
    }

    /// @notice A signer key acting alone on the target is refused there.
    function test_signerCannotCallTargetDirectly() public {
        vm.prank(S1);
        vm.expectRevert(KnomosisStateRootSubmission.NotSubmissionBreaker.selector);
        registry.haltSubmissions();
    }

    /// @notice The target's revert is bubbled and rolls back the finishing
    ///         confirmation, so the quorum can retry.
    function test_targetRevertRollsBackTheConfirmation() public {
        vm.prank(S1);
        ms.confirm(RESUME); // not halted: the finishing call will revert
        vm.prank(S2);
        vm.expectRevert(
            abi.encodeWithSelector(
                KnomosisRoleMultisig.CallFailed.selector,
                abi.encodeWithSelector(KnomosisStateRootSubmission.HaltStateUnchanged.selector)
            )
        );
        ms.confirm(RESUME);
        assertEq(ms.confirmations(RESUME), 1, "only the first confirmation stands");
        assertFalse(ms.hasConfirmed(RESUME, S2), "the reverted confirmation is gone");
    }

    // ------------------------------------------------------------------
    // Proposals, expiry, revocation
    // ------------------------------------------------------------------

    /// @notice Confirmations of different calldata never combine.
    function test_proposalsAreIndependent() public {
        vm.prank(S1);
        ms.confirm(HALT);
        vm.prank(S2);
        ms.confirm(RESUME);
        // Two signers, but one confirmation per proposal: nothing ran.
        assertFalse(registry.submissionsHalted(), "HALT still has one confirmation");
        assertEq(ms.confirmations(HALT), 1);
        assertEq(ms.confirmations(RESUME), 1);
    }

    /// @notice A confirmation after the window discards the stale round.
    function test_staleConfirmationsExpire() public {
        vm.prank(S1);
        ms.confirm(HALT);
        vm.warp(block.timestamp + ms.CONFIRMATION_WINDOW() + 1);
        assertTrue(ms.roundExpired(HALT));
        vm.prank(S2);
        ms.confirm(HALT);
        assertFalse(registry.submissionsHalted(), "stale + fresh do not combine");
        assertEq(ms.confirmations(HALT), 1, "fresh round holds one");
        assertFalse(ms.hasConfirmed(HALT, S1), "stale confirmation discarded");
        vm.prank(S1);
        ms.confirm(HALT);
        assertTrue(registry.submissionsHalted(), "fresh quorum executes");
    }

    /// @notice A revoked confirmation does not count.
    function test_revokeWithdrawsAConfirmation() public {
        vm.prank(S1);
        ms.confirm(HALT);
        vm.prank(S1);
        ms.revoke(HALT);
        assertEq(ms.confirmations(HALT), 0);
        vm.prank(S2);
        ms.confirm(HALT);
        assertFalse(registry.submissionsHalted(), "revoked confirmation does not count");
        vm.prank(S3);
        vm.expectRevert(KnomosisRoleMultisig.NothingToRevoke.selector);
        ms.revoke(HALT);
    }

    /// @notice Double confirmation, strangers and unlisted selectors are refused.
    function test_refusals() public {
        vm.prank(S1);
        ms.confirm(HALT);
        vm.prank(S1);
        vm.expectRevert(KnomosisRoleMultisig.AlreadyConfirmed.selector);
        ms.confirm(HALT);

        vm.prank(STRANGER);
        vm.expectRevert(KnomosisRoleMultisig.NotSigner.selector);
        ms.confirm(HALT);

        bytes4 getter = bytes4(keccak256("submissionBreaker()"));
        bytes memory other = abi.encodeWithSelector(getter);
        vm.prank(S1);
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisRoleMultisig.SelectorNotAllowed.selector, getter)
        );
        ms.confirm(other);

        vm.prank(S1);
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisRoleMultisig.SelectorNotAllowed.selector, bytes4(0))
        );
        ms.confirm(hex"0102");
    }

    // ------------------------------------------------------------------
    // Constructor hygiene
    // ------------------------------------------------------------------

    function test_constructor_refusesOneOfN() public {
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisRoleMultisig.ThresholdBelowMinimum.selector, 1)
        );
        new KnomosisRoleMultisig(address(registry), _breakerSelectors(), _signers(), 1);
    }

    function test_constructor_refusesUnreachableQuorum() public {
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisRoleMultisig.ThresholdExceedsSignerCount.selector, 4, 3)
        );
        new KnomosisRoleMultisig(address(registry), _breakerSelectors(), _signers(), 4);
    }

    function test_constructor_refusesCodelessOrZeroTarget() public {
        vm.expectRevert(KnomosisRoleMultisig.ZeroTarget.selector);
        new KnomosisRoleMultisig(address(0), _breakerSelectors(), _signers(), 2);
        vm.expectRevert(KnomosisRoleMultisig.TargetHasNoCode.selector);
        new KnomosisRoleMultisig(address(0x1234), _breakerSelectors(), _signers(), 2);
    }

    function test_constructor_refusesBadSigners() public {
        address[] memory s = _signers();
        s[2] = S1;
        vm.expectRevert(abi.encodeWithSelector(KnomosisRoleMultisig.DuplicateSigner.selector, S1));
        new KnomosisRoleMultisig(address(registry), _breakerSelectors(), s, 2);

        s = _signers();
        s[1] = address(0);
        vm.expectRevert(KnomosisRoleMultisig.ZeroSigner.selector);
        new KnomosisRoleMultisig(address(registry), _breakerSelectors(), s, 2);

        s = _signers();
        s[0] = address(registry);
        vm.expectRevert(
            abi.encodeWithSelector(
                KnomosisRoleMultisig.SignerCannotConfirm.selector, address(registry)
            )
        );
        new KnomosisRoleMultisig(address(registry), _breakerSelectors(), s, 2);
    }

    function test_constructor_refusesBadSelectors() public {
        vm.expectRevert(abi.encodeWithSelector(KnomosisRoleMultisig.BadSelectorCount.selector, 0));
        new KnomosisRoleMultisig(address(registry), new bytes4[](0), _signers(), 2);

        bytes4[] memory sel = new bytes4[](2);
        sel[0] = KnomosisStateRootSubmission.haltSubmissions.selector;
        sel[1] = KnomosisStateRootSubmission.haltSubmissions.selector;
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisRoleMultisig.DuplicateSelector.selector, sel[0])
        );
        new KnomosisRoleMultisig(address(registry), sel, _signers(), 2);
    }

    function test_views() public view {
        assertEq(ms.target(), address(registry));
        assertEq(ms.threshold(), 2);
        assertEq(ms.signerCount(), 3);
        assertEq(ms.signers()[1], S2);
        assertEq(ms.selectors().length, 2);
        assertTrue(ms.isAllowedSelector(KnomosisStateRootSubmission.haltSubmissions.selector));
        assertTrue(ms.isSigner(S3));
        assertFalse(ms.isSigner(STRANGER));
    }
}
