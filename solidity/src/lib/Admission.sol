// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {ActionSignature} from "./ActionSignature.sol";
import {CBEDecode} from "./CBEDecode.sol";
import {ClaimClock} from "./ClaimClock.sol";
import {Approval, LedgerAction, Limits} from "./LedgerAction.sol";
import {PolicyTableDecode} from "./PolicyTableDecode.sol";
import {RoomFields} from "./RoomFields.sol";
import {StepPlan} from "./StepPlan.sol";
import {StepWrites} from "./StepWrites.sol";

/// @title Admission
/// @notice Whether the ledger admits an action, decided from the cells a
///         step opens and the deployment's policy table: Lean's
///         `FaultProof.verifierAdmissible`
///         (`LegalKernel/FaultProof/VerifierAdmission.lean`, Genesis Plan
///         §15B).
///
/// @dev    The ledger leaves an action it does not admit out of account:
///         no cell moves, the nonce and the budget included.  So a dispute
///         asks this first, and runs the step only where the answer is
///         yes.
///
///         The caller has proved the cells against a state root, and that
///         they are the ones the step opens (`KnomosisStepVMRoot`).  The
///         action's fields are those of its kind, as `SlotReader` gives
///         them.  On those inputs nothing here reverts.
library Admission {
    /// @dev What the rules ask an action's fields about.  The three
    ///      accounts and the amount are there only for the kinds that have
    ///      them.
    struct Facts {
        /// @dev Whether the action names one resource, and which.
        bool onResource;
        uint64 resource;
        /// @dev Whether it acts for an account that a grant can bind to the
        ///      signer.
        bool hasPrincipal;
        /// @dev The account it debits or gives a key; that of a
        ///      registration cannot be bound.
        uint64 principal;
        /// @dev Whether a second party gives or takes, and which.
        bool hasCounterparty;
        uint64 counterparty;
        /// @dev Whether an account is credited on the one resource, and
        ///      which.
        bool hasRecipient;
        uint64 recipient;
        /// @dev Whether an amount moves on the one resource, and how much.
        bool hasAmount;
        uint256 amount;
    }

    /* The clauses of a local policy.  Mirrors
       `Encoding.LocalPolicyClause.encode`. */
    uint64 private constant DENY_TAGS = 0;
    uint64 private constant REQUIRE_RECIPIENT = 1;
    uint64 private constant CAP_AMOUNT = 2;
    uint64 private constant ALLOW_TOP_UP = 3;

    /// @notice Whether the ledger admits the action.
    /// @param  table        the deployment's policy table.
    /// @param  deploymentId the deployment's id.
    /// @param  action       the action.
    /// @param  approval     its signer's approval; a queued one has none.
    /// @param  logIndex     its position in the log.
    /// @param  opened       the cells the step opens.
    /// @return whether it does.
    function admits(
        PolicyTableDecode.Table memory table,
        bytes32 deploymentId,
        LedgerAction calldata action,
        Approval calldata approval,
        uint256 logIndex,
        StepWrites.OpenedCell[] calldata opened
    ) internal view returns (bool) {
        (uint8 kind, uint64 signer) = (action.kind, action.signer);
        if (!StepWrites.isAdjudicable(kind)) return false;
        Facts memory facts = _facts(kind, action.fields);
        return _tablePermits(table, kind, signer, facts)
            && _ownPolicyPermits(kind, signer, facts, opened)
            && _bridgeRules(kind, action.fields, signer, opened)
            && _treasuriesSafe(kind, signer, facts) && _applies(action, logIndex, opened)
            && (action.queued || _withinLimits(action, logIndex, approval.limits)
                && ActionSignature.valid(
                deploymentId, kind, action.fields, signer, approval,
                StepWrites.openedValue(opened, StepWrites.CELL_REGISTRY, signer, 0),
                StepWrites.openedValue(opened, StepWrites.CELL_NONCE, signer, 0)));
    }

    /// @dev Whether an action is still what its signer agreed to.  Mirrors
    ///      `Authority.limitsGate`.
    function _withinLimits(LedgerAction calldata action, uint256 logIndex, Limits calldata limits)
        private
        pure
        returns (bool)
    {
        return action.charge <= limits.maxCharge
            && logIndex / ClaimClock.TURN_SLOTS <= limits.lastTurn
            && (action.relayed || !limits.relayOnly);
    }

    /// @dev Whether the action's law applies, every field it writes fits,
    ///      and the signer can pay for it.
    function _applies(
        LedgerAction calldata action,
        uint256 logIndex,
        StepWrites.OpenedCell[] calldata opened
    ) private pure returns (bool) {
        StepPlan.Plan memory plan = StepPlan.planStep(
            action, logIndex,
            StepWrites.deriveWriteSet(
                action.kind, action.fields, action.signer, action.poster,
                StepWrites.openedNextWdId(opened)),
            opened);
        return plan.fits && plan.applies && StepWrites.canPay(
            StepWrites.openedValue(opened, StepWrites.CELL_BUDGET, action.signer, 0), plan.budget);
    }

    /* ---------------------------------------------------------- */
    /* The deployment's table                                     */
    /* ---------------------------------------------------------- */

    /// @dev Mirrors `Authority.PolicyTable.permits`.  The two bulk kinds,
    ///      which a table can refuse as such, are not adjudicable.
    function _tablePermits(
        PolicyTableDecode.Table memory table,
        uint8 kind,
        uint64 signer,
        Facts memory facts
    ) private pure returns (bool) {
        PolicyTableDecode.Rule memory rule = table.defaultRule;
        for (uint256 i = 0; i < table.rows.length; i++) {
            if (table.rows[i].signer == signer) rule = table.rows[i].rule;
        }
        for (uint256 i = 0; i < rule.grants.length; i++) {
            if (rule.grants[i].kind == kind) return _grantAllows(rule.grants[i], signer, facts);
        }
        return rule.otherKinds;
    }

    /// @dev Mirrors `Authority.KindGrant.allows`.
    function _grantAllows(PolicyTableDecode.Grant memory grant, uint64 signer, Facts memory facts)
        private
        pure
        returns (bool)
    {
        if (grant.hasResources && facts.onResource && !_has(grant.resources, facts.resource)) {
            return false;
        }
        if (grant.selfBound && !(facts.hasPrincipal && facts.principal == signer)) return false;
        if (grant.hasCounterparties
            && !(facts.hasCounterparty && _has(grant.counterparties, facts.counterparty))) {
            return false;
        }
        // A deposit's amount is what L1 locked, so a cap says nothing of it.
        if (!facts.hasAmount || grant.kind == 13) return true;
        for (uint256 i = 0; i < grant.caps.length; i++) {
            if (grant.capResources[i] == facts.resource) return facts.amount <= grant.caps[i];
        }
        return true;
    }

    function _has(uint64[] memory list, uint64 value) private pure returns (bool found) {
        for (uint256 i = 0; i < list.length && !found; i++) found = list[i] == value;
    }

    /* ---------------------------------------------------------- */
    /* The policies accounts declare                              */
    /* ---------------------------------------------------------- */

    /// @dev Whether the policy the signer declared lets it sign this.
    ///      Declaring and revoking one are always allowed.  Mirrors
    ///      `Authority.localPolicyPermits`.
    function _ownPolicyPermits(
        uint8 kind,
        uint64 signer,
        Facts memory facts,
        StepWrites.OpenedCell[] calldata opened
    ) private pure returns (bool permits) {
        if (kind == 15 || kind == 16) return true;
        (permits,) = _readPolicy(
            StepWrites.openedValue(opened, StepWrites.CELL_LOCAL_POLICY, signer, 0),
            kind, signer, facts);
    }

    /// @dev What a declared policy says of an action: whether its owner may
    ///      sign it, and whether its owner lets `signer` buy budget for it.
    ///      An account that declared none may sign anything.  Mirrors
    ///      `Authority.LocalPolicyClause.permits` and
    ///      `Authority.delegatedTopUpConsentBool`.
    function _readPolicy(bytes calldata policy, uint8 kind, uint64 signer, Facts memory facts)
        private
        pure
        returns (bool permits, bool consents)
    {
        permits = true;
        if (policy.length == 0) return (permits, consents);
        (uint64 clauses, uint256 offset) = CBEDecode.readArrayHead(policy, 0);
        for (uint256 i = 0; i < clauses; i++) {
            uint64 clause;
            (clause, offset) = CBEDecode.readUint(policy, offset);
            bool listed;
            if (clause == DENY_TAGS) {
                (listed, offset) = _listed(policy, offset, kind);
                if (listed) permits = false;
                continue;
            }
            if (clause == ALLOW_TOP_UP) {
                (listed, offset) = _listed(policy, offset, signer);
                if (listed) consents = true;
                continue;
            }
            // The other two are about one resource.
            uint64 resource;
            (resource, offset) = CBEDecode.readUint(policy, offset);
            bool concerned = facts.onResource && facts.resource == resource;
            if (clause == CAP_AMOUNT) {
                uint256 most;
                (most, offset) = CBEDecode.readAmount(policy, offset);
                if (concerned && facts.hasAmount && facts.amount > most) permits = false;
            } else {
                (listed, offset) = _listed(policy, offset, facts.recipient);
                if (concerned && facts.hasRecipient && !listed) permits = false;
            }
        }
    }

    /// @dev Whether the list of numbers at `offset` holds `value`, and where
    ///      the list ends.
    function _listed(bytes calldata data, uint256 offset, uint64 value)
        private
        pure
        returns (bool found, uint256 next)
    {
        uint64 count;
        (count, next) = CBEDecode.readArrayHead(data, offset);
        for (uint256 i = 0; i < count; i++) {
            uint64 item;
            (item, next) = CBEDecode.readUint(data, next);
            if (item == value) found = true;
        }
    }

    /* ---------------------------------------------------------- */
    /* The ledger's own rules                                     */
    /* ---------------------------------------------------------- */

    /// @dev What the bridge, the swap pool and a purchase of budget ask for
    ///      beside their laws.  Mirrors `Bridge.BridgeAdmissibleWith` and
    ///      `Authority.topUpGate`.
    function _bridgeRules(
        uint8 kind,
        bytes calldata fields,
        uint64 signer,
        StepWrites.OpenedCell[] calldata opened
    ) private pure returns (bool) {
        if (kind == 25) return !_poolDisabled(opened);
        if (kind == 20) {
            if (signer == StepWrites.GAS_POOL_ACTOR) return false;
            uint64 recipient = _uint64(fields, 0);
            if (recipient == signer) return true;
            Facts memory none;
            (, bool consents) = _readPolicy(
                StepWrites.openedValue(opened, StepWrites.CELL_LOCAL_POLICY, recipient, 0),
                kind, signer, none);
            return consents;
        }
        if (kind != 12 && kind != 13 && kind != 19 && kind != 24) return true;
        if (signer != StepWrites.BRIDGE_ACTOR) return false;
        if (kind == 24) {
            return _uint64(fields, 40) == StepWrites.AMM_RESERVE_ACTOR
                && _uint64(fields, 48) == StepWrites.GAS_POOL_ACTOR && _poolDisabled(opened);
        }
        // An account's first key, or a deposit nobody was credited for.
        return (
            kind == 12
                ? StepWrites.openedValue(opened, StepWrites.CELL_REGISTRY, _uint64(fields, 0), 0)
                : StepWrites.openedValue(
                    opened, StepWrites.CELL_BRIDGE_CONSUMED,
                    _uint64(fields, kind == 13 ? 48 : 72), 0)
        ).length == 0;
    }

    function _poolDisabled(StepWrites.OpenedCell[] calldata opened) private pure returns (bool) {
        return StepWrites.decodeCounter(
            StepWrites.openedValue(opened, StepWrites.CELL_AMM_DISABLED, 0, 0)) != 0;
    }

    /// @dev Whether the action leaves every room's treasury alone: only an
    ///      enacted payout takes money from one, and nothing gives it a
    ///      key.  Mirrors `Authority.Action.controls`; a sweep of the swap
    ///      pool names a fixed account, which `_bridgeRules` has checked.
    function _treasuriesSafe(uint8 kind, uint64 signer, Facts memory facts)
        private
        pure
        returns (bool)
    {
        if (kind == 20) return signer < RoomFields.FIRST_TREASURY;
        // The reserve a swap names pays the other leg.
        if (kind == 25 && facts.counterparty >= RoomFields.FIRST_TREASURY) return false;
        return facts.principal < RoomFields.FIRST_TREASURY;
    }

    /* ---------------------------------------------------------- */
    /* Fields                                                     */
    /* ---------------------------------------------------------- */

    /// @dev Mirrors `Authority.Action.resource?`, `Action.principal?`,
    ///      `Action.counterparty?` and `Action.amount?`.
    function _facts(uint8 kind, bytes calldata fields) private pure returns (Facts memory facts) {
        if (kind == 25) {
            // reserveSwap: user @16, reserveActor @88.
            (facts.hasPrincipal, facts.principal) = (true, _uint64(fields, 16));
            (facts.hasCounterparty, facts.counterparty) = (true, _uint64(fields, 88));
            return facts;
        }
        if (kind == 4 || kind == 12) {
            // replaceKey and registerIdentity: actor @0.
            (facts.hasPrincipal, facts.principal) = (kind == 4, _uint64(fields, 0));
            return facts;
        }
        if (kind > 14) return facts;
        // The rest name a resource first.
        (facts.onResource, facts.resource) = (true, _uint64(fields, 0));
        if (kind == 3) return facts;
        // transfer: sender @8, receiver @16, amount @24; the others: an
        // account @8, amount @16.
        uint64 account = _uint64(fields, 8);
        facts.hasAmount = true;
        facts.amount = StepWrites.readFieldUint(fields, kind == 0 ? 24 : 16, 32);
        if (kind == 0 || kind == 2 || kind == 14) {
            (facts.hasPrincipal, facts.principal) = (true, account);
            if (kind != 0) return facts;
            account = _uint64(fields, 16);
            (facts.hasCounterparty, facts.counterparty) = (true, account);
        }
        (facts.hasRecipient, facts.recipient) = (true, account);
    }

    /// @dev The account or resource at `offset` in packed fields.
    function _uint64(bytes calldata fields, uint256 offset) private pure returns (uint64) {
        return uint64(StepWrites.readFieldUint(fields, offset, 8));
    }
}
