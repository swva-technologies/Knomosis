// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Test} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";
import {KnomosisAdmission} from "src/contracts/KnomosisAdmission.sol";
import {CBEEncode} from "src/lib/CBEEncode.sol";
import {Approval, LedgerAction, Limits} from "src/lib/LedgerAction.sol";
import {Secp256k1} from "src/lib/Secp256k1.sol";
import {SignInput} from "src/lib/SignInput.sol";
import {StepWrites} from "src/lib/StepWrites.sol";

/// @title KnomosisAdmissionTest
/// @notice What `KnomosisAdmission` asks of a signature and of the table it
///         is given.
///
/// @dev    The ledger's rules are checked against Lean on the generated
///         corpus (`StepVMRootMulti.t.sol`), where every signature is
///         good.  Here the action is one no rule refuses, a freeze, so the
///         signature decides.
contract KnomosisAdmissionTest is Test {
    uint256 private constant SECRET = 0xA11CE;
    uint64 private constant SIGNER = 7;
    uint64 private constant NONCE = 5;
    bytes32 private constant DEPLOYMENT = keccak256("a deployment");
    uint8 private constant FREEZE = 3;

    /// @dev A table that allows everything: no rows, a default rule with no
    ///      grants that allows every other kind, and no bar on bulk kinds.
    bytes private table = bytes.concat(
        _arrayOf(0), _arrayOf(0), CBEEncode.uintValue(1), CBEEncode.uintValue(0));
    bytes private fields = abi.encodePacked(uint64(1));
    bytes private key;
    KnomosisAdmission private admission;

    function setUp() public {
        admission = new KnomosisAdmission(_hash(table), DEPLOYMENT);
        Vm.Wallet memory w = vm.createWallet(SECRET);
        key = abi.encodePacked(w.publicKeyY % 2 == 0 ? bytes1(0x02) : bytes1(0x03), w.publicKeyX);
    }

    function test_a_good_signature_is_admitted() public view {
        assertTrue(_admits(_signature(SECRET, NONCE, DEPLOYMENT), _keyCell()));
    }

    function test_another_signature_is_refused() public view {
        bytes memory cell = _keyCell();
        assertFalse(_admits(_signature(SECRET + 1, NONCE, DEPLOYMENT), cell), "another key");
        assertFalse(_admits(_signature(SECRET, NONCE + 1, DEPLOYMENT), cell), "another nonce");
        assertFalse(_admits(_signature(SECRET, NONCE, bytes32(0)), cell), "another deployment");
    }

    function test_a_signature_out_of_form_is_refused() public view {
        bytes memory cell = _keyCell();
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(SECRET, _digest(NONCE, DEPLOYMENT));
        assertFalse(_admits(abi.encodePacked(r, s), cell), "too short");
        assertFalse(_admits(abi.encodePacked(r, s, v, v), cell), "too long");
        assertFalse(_admits(abi.encodePacked(r, s, v - 27), cell), "v of 0 or 1");
        // The same signature's other form, which `ecrecover` accepts.
        bytes32 high = bytes32(Secp256k1.N - uint256(s));
        assertEq(ecrecover(_digest(NONCE, DEPLOYMENT), 55 - v, r, high), vm.addr(SECRET));
        assertFalse(_admits(abi.encodePacked(r, high, 55 - v), cell), "high s");
        // `ecrecover` finds nobody.
        assertFalse(_admits(abi.encodePacked(bytes32(0), s, v), cell), "no signer");
    }

    function test_a_signer_with_no_usable_key_is_refused() public view {
        bytes memory signature = _signature(SECRET, NONCE, DEPLOYMENT);
        assertFalse(_admits(signature, ""), "no key");
        assertFalse(_admits(signature, CBEEncode.bytesValue("")), "an empty key");
        bytes memory cell = _keyCell();
        cell[1] = 0x20;
        assertFalse(_admits(signature, cell), "a head that names another length");
        // No point of the curve has this x.
        cell = CBEEncode.bytesValue(abi.encodePacked(bytes1(0x02), uint256(5)));
        assertFalse(_admits(signature, cell), "off the curve");
    }

    function test_a_signer_who_cannot_pay_is_refused() public view {
        bytes memory signature = _signature(SECRET, NONCE, DEPLOYMENT);
        assertFalse(admission.admits(
            table, LedgerAction(FREEZE, fields, SIGNER, false, 2, SIGNER, 1, false), _approval(signature), 0,
            _cells(_keyCell())));
    }

    function test_the_signer_s_limits_hold() public view {
        Approval memory approval = _approval(_signature(SECRET, NONCE, DEPLOYMENT));
        assertTrue(_admitsAt(approval, 1, 3271), "at both limits");
        assertFalse(_admitsAt(approval, 2, 0), "dearer");
        assertFalse(_admitsAt(approval, 1, 3272), "a turn late");
        // Nobody can move a limit: the signature is over it.
        approval.limits.maxCharge = 2;
        assertFalse(_admitsAt(approval, 1, 0), "another highest charge");
        approval.limits = Limits(1, 1, false);
        assertFalse(_admitsAt(approval, 1, 0), "another last turn");
    }

    function test_a_relay_only_action_is_refused_when_posted() public view {
        Limits memory limits = Limits(1, 0, true);
        (uint8 v, bytes32 r, bytes32 s) =
            vm.sign(SECRET, this.digest(fields, NONCE, limits, DEPLOYMENT));
        assertFalse(_admitsAt(Approval(abi.encodePacked(r, s, v), limits), 1, 0));
    }

    function _admitsAt(Approval memory approval, uint256 charge, uint256 index)
        private
        view
        returns (bool)
    {
        StepWrites.OpenedCell[] memory cells = _cells(_keyCell());
        cells[1].preValue = CBEEncode.uintValue(2);
        return admission.admits(
            table, LedgerAction(FREEZE, fields, SIGNER, false, charge, SIGNER, 1, false), approval, index, cells);
    }

    function test_a_bulk_action_is_refused() public view {
        assertFalse(admission.admits(
            table, LedgerAction(6, new bytes(48), SIGNER, false, 1, SIGNER, 1, false),
            _approval(_signature(SECRET, NONCE, DEPLOYMENT)), 0,
            _cells(_keyCell())));
    }

    function test_another_table_is_not_judged() public {
        bytes memory other = bytes.concat(
            _arrayOf(0), _arrayOf(0), CBEEncode.uintValue(1), CBEEncode.uintValue(1));
        vm.expectRevert(abi.encodeWithSelector(
            KnomosisAdmission.PolicyTableMismatch.selector, _hash(table), _hash(other)));
        admission.admits(
            other, LedgerAction(FREEZE, fields, SIGNER, false, 1, SIGNER, 1, false),
            _approval(new bytes(65)), 0, _cells(_keyCell()));
    }

    function _admits(bytes memory signature, bytes memory keyCell) private view returns (bool) {
        return admission.admits(
            table, LedgerAction(FREEZE, fields, SIGNER, false, 1, SIGNER, 1, false), _approval(signature), 0, _cells(keyCell));
    }

    /// @dev An approval that costs no more than 1 and runs in the first turn.
    function _approval(bytes memory signature) private pure returns (Approval memory) {
        return Approval(signature, Limits(1, 0, false));
    }

    /// @dev The four cells a freeze opens where its signer posted it: the
    ///      signer's nonce, budget, key and policy.
    function _cells(bytes memory keyCell)
        private
        pure
        returns (StepWrites.OpenedCell[] memory cells)
    {
        cells = new StepWrites.OpenedCell[](4);
        cells[0] = StepWrites.OpenedCell(
            StepWrites.CELL_NONCE, SIGNER, 0, CBEEncode.uintValue(NONCE));
        cells[1] = StepWrites.OpenedCell(StepWrites.CELL_BUDGET, SIGNER, 0, CBEEncode.uintValue(1));
        cells[2] = StepWrites.OpenedCell(StepWrites.CELL_REGISTRY, SIGNER, 0, keyCell);
        cells[3] = StepWrites.OpenedCell(StepWrites.CELL_LOCAL_POLICY, SIGNER, 0, "");
    }

    /// @dev The registry cell of the signer's own key.
    function _keyCell() private view returns (bytes memory) {
        return CBEEncode.bytesValue(key);
    }

    function _signature(uint256 secret, uint64 nonce, bytes32 deployment)
        private
        view
        returns (bytes memory)
    {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(secret, _digest(nonce, deployment));
        return abi.encodePacked(r, s, v);
    }

    function _digest(uint64 nonce, bytes32 deployment) private view returns (bytes32) {
        return this.digest(fields, nonce, Limits(1, 0, false), deployment);
    }

    function digest(
        bytes calldata actionFields,
        uint64 nonce,
        Limits calldata limits,
        bytes32 deployment
    )
        external
        pure
        returns (bytes32)
    {
        return SignInput.signingDigest(
            FREEZE, actionFields, SIGNER, nonce, limits, abi.encodePacked(deployment));
    }

    function _hash(bytes memory encoding) private pure returns (bytes32) {
        return keccak256(bytes.concat("knomosis/policy-table/v1", encoding));
    }

    /// @dev The head of a list of `n`.
    function _arrayOf(uint8 n) private pure returns (bytes memory) {
        return bytes.concat(bytes1(0x04), bytes1(n), new bytes(7));
    }
}
