// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity 0.8.36;

import {Test} from "forge-std/Test.sol";
import {KnomosisRoleMultisig} from "src/contracts/KnomosisRoleMultisig.sol";

/// @notice Something one role may halt and resume.
contract Switch {
    error NotOperator();
    error Unchanged();

    address public immutable operator;
    bool public halted;

    constructor(address operator_) {
        operator = operator_;
    }

    function halt() external {
        _set(true);
    }

    function resume() external {
        _set(false);
    }

    function _set(bool to) private {
        if (msg.sender != operator) revert NotOperator();
        if (halted == to) revert Unchanged();
        halted = to;
    }
}

/// @title KnomosisRoleMultisigTest
/// @notice BF.3: the M-of-N multisig that holds a reversible emergency
///         role.  Constructor hygiene, the selector allow-list, per-calldata
///         proposals, expiry, revocation, revert bubbling, and the case
///         where the multisig is the one operator of its target, so one
///         key can neither halt nor resume it.
contract KnomosisRoleMultisigTest is Test {
    address private constant STRANGER = address(0xDEAD);

    address private constant S1 = address(0x5101);
    address private constant S2 = address(0x5102);
    address private constant S3 = address(0x5103);

    Switch private target;
    KnomosisRoleMultisig private ms;

    bytes private HALT;
    bytes private RESUME;

    function setUp() public {
        HALT = abi.encodeWithSelector(Switch.halt.selector);
        RESUME = abi.encodeWithSelector(Switch.resume.selector);
        // The target pins its operator at construction, so deploy it
        // against the multisig's predicted address, then the multisig
        // against the deployed target (the DeploySepolia order).
        address predMs = vm.computeCreateAddress(address(this), vm.getNonce(address(this)) + 1);
        target = new Switch(predMs);
        ms = new KnomosisRoleMultisig(address(target), _operatorSelectors(), _signers(), 2);
        assertEq(address(ms), predMs, "multisig prediction");
        assertEq(target.operator(), address(ms), "multisig holds the role");
    }

    function _signers() private pure returns (address[] memory s) {
        s = new address[](3);
        s[0] = S1;
        s[1] = S2;
        s[2] = S3;
    }

    function _operatorSelectors() private pure returns (bytes4[] memory sel) {
        sel = new bytes4[](2);
        sel[0] = Switch.halt.selector;
        sel[1] = Switch.resume.selector;
    }

    // ------------------------------------------------------------------
    // End to end: the multisig operates the target
    // ------------------------------------------------------------------

    /// @notice One signer cannot halt; the second confirmation halts in the
    ///         same transaction, and resume needs its own quorum.
    function test_quorumHaltsAndResumes() public {
        vm.prank(S1);
        ms.confirm(HALT);
        assertFalse(target.halted(), "one key cannot halt");
        assertEq(ms.confirmations(HALT), 1);

        vm.prank(S2);
        ms.confirm(HALT);
        assertTrue(target.halted(), "quorum halts");
        assertEq(ms.confirmations(HALT), 0, "executed proposal resets");

        vm.prank(S3);
        ms.confirm(RESUME);
        assertTrue(target.halted(), "one key cannot resume");
        vm.prank(S1);
        ms.confirm(RESUME);
        assertFalse(target.halted(), "quorum resumes");

        // The same call can be confirmed again for a later incident.
        vm.prank(S2);
        ms.confirm(HALT);
        vm.prank(S3);
        ms.confirm(HALT);
        assertTrue(target.halted(), "halt is repeatable");
    }

    /// @notice A signer key acting alone on the target is refused there.
    function test_signerCannotCallTargetDirectly() public {
        vm.prank(S1);
        vm.expectRevert(Switch.NotOperator.selector);
        target.halt();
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
                abi.encodeWithSelector(Switch.Unchanged.selector)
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
        assertFalse(target.halted(), "HALT still has one confirmation");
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
        assertFalse(target.halted(), "stale + fresh do not combine");
        assertEq(ms.confirmations(HALT), 1, "fresh round holds one");
        assertFalse(ms.hasConfirmed(HALT, S1), "stale confirmation discarded");
        vm.prank(S1);
        ms.confirm(HALT);
        assertTrue(target.halted(), "fresh quorum executes");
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
        assertFalse(target.halted(), "revoked confirmation does not count");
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

        bytes4 getter = bytes4(keccak256("operator()"));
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
        new KnomosisRoleMultisig(address(target), _operatorSelectors(), _signers(), 1);
    }

    function test_constructor_refusesUnreachableQuorum() public {
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisRoleMultisig.ThresholdExceedsSignerCount.selector, 4, 3)
        );
        new KnomosisRoleMultisig(address(target), _operatorSelectors(), _signers(), 4);
    }

    function test_constructor_refusesCodelessOrZeroTarget() public {
        vm.expectRevert(KnomosisRoleMultisig.ZeroTarget.selector);
        new KnomosisRoleMultisig(address(0), _operatorSelectors(), _signers(), 2);
        vm.expectRevert(KnomosisRoleMultisig.TargetHasNoCode.selector);
        new KnomosisRoleMultisig(address(0x1234), _operatorSelectors(), _signers(), 2);
    }

    function test_constructor_refusesBadSigners() public {
        address[] memory s = _signers();
        s[2] = S1;
        vm.expectRevert(abi.encodeWithSelector(KnomosisRoleMultisig.DuplicateSigner.selector, S1));
        new KnomosisRoleMultisig(address(target), _operatorSelectors(), s, 2);

        s = _signers();
        s[1] = address(0);
        vm.expectRevert(KnomosisRoleMultisig.ZeroSigner.selector);
        new KnomosisRoleMultisig(address(target), _operatorSelectors(), s, 2);

        s = _signers();
        s[0] = address(target);
        vm.expectRevert(
            abi.encodeWithSelector(
                KnomosisRoleMultisig.SignerCannotConfirm.selector, address(target)
            )
        );
        new KnomosisRoleMultisig(address(target), _operatorSelectors(), s, 2);
    }

    function test_constructor_refusesBadSelectors() public {
        vm.expectRevert(abi.encodeWithSelector(KnomosisRoleMultisig.BadSelectorCount.selector, 0));
        new KnomosisRoleMultisig(address(target), new bytes4[](0), _signers(), 2);

        bytes4[] memory sel = new bytes4[](2);
        sel[0] = Switch.halt.selector;
        sel[1] = Switch.halt.selector;
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisRoleMultisig.DuplicateSelector.selector, sel[0])
        );
        new KnomosisRoleMultisig(address(target), sel, _signers(), 2);
    }

    function test_views() public view {
        assertEq(ms.target(), address(target));
        assertEq(ms.threshold(), 2);
        assertEq(ms.signerCount(), 3);
        assertEq(ms.signers()[1], S2);
        assertEq(ms.selectors().length, 2);
        assertTrue(ms.isAllowedSelector(Switch.halt.selector));
        assertTrue(ms.isSigner(S3));
        assertFalse(ms.isSigner(STRANGER));
    }
}
