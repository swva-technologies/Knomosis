// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEEncode} from "../lib/CBEEncode.sol";
import {LedgerAction} from "../lib/LedgerAction.sol";
import {KnomosisStepLaws} from "./KnomosisStepLaws.sol";
import {SmtMultiVerifier} from "../lib/SmtMultiVerifier.sol";
import {StepPlan} from "../lib/StepPlan.sol";
import {StepWrites} from "../lib/StepWrites.sol";

/// @title KnomosisStepVMRoot
/// @notice **The step VM that returns a state ROOT** — the fault
///         proof's last word.
///
/// @dev    This replaced `KnomosisStepVM`, whose `executeStep`
///         returned a bespoke per-variant hash — its own header said
///         the value "is NOT byte-identical to" a
///         `commitExtendedState` one.  The game fed it a state root
///         and compared the result to another state root, so the
///         comparison never succeeded and an honest sequencer lost
///         every game it correctly defended.  This contract computes
///         the other side: a post-state root, by folding the step's
///         proven cell writes into the pre-state root.
///
///         **The verifier derives the write list; it does not accept
///         one.**  Lean's honest bundle reads its post-values off
///         `productionApplyBudget` — the SEQUENCER's computation.  A
///         verifier holding only the pre-root and a submitted bundle
///         has neither the post-state nor a reason to trust the values,
///         so folding what it is handed would let a responder choose
///         the resulting root.  Here every value is re-derived:
///
///           * the cell LIST from `StepWrites.deriveWriteSet`, whose
///             frontier is checked against the submitted one as a SET,
///             so a responder cannot omit a write and fold to a root
///             where that cell never moved;
///           * each cell's VALUE from `StepWrites` / `StepPlan`, which
///             are `productionApplyBudget` re-expressed cell-locally
///             and pinned cross-stack per kind.
///
///         **The bundle is a DEDUPLICATING PRE-ROOT MULTIPROOF.**  Every
///         cell is opened once against the pre-root, sharing one
///         sibling list; the aggregate is compared to the pre-root
///         once.  A chained arrangement shipped first — one opening per
///         WRITE, each against the running root — and was retired here:
///         it cost a full second walk for a cell written twice (a
///         self-transfer, which anyone can submit), made bundle ORDER
///         part of consensus, and padded a short proof rather than
///         refusing it.
///
///         **A failing precondition is a no-op, not a revert.**  Every
///         derivation evaluates the law's precondition and returns the
///         pre-values when it fails, because `step_impl` is
///         `if pre then apply_impl else id`.  A revert would be no
///         answer: a false root over such a step could not be refuted.
///         Reverts here are reserved for a MALFORMED
///         submission (a bundle naming the wrong cells, an opening that
///         does not verify), which is a submission failure rather than
///         a state-transition outcome.
///
///         Mirrors Lean's `stepMultiPostRoot` / `verifierPostRootMulti`;
///         pinned cross-stack by the corpus's `multiProofGoldens`.
contract KnomosisStepVMRoot {
    /// @notice Maximum opened cells in one step's frontier.
    uint256 public constant MAX_CELL_OPENINGS =
        SmtMultiVerifier.MAX_OPENED_CELLS;

    /// @notice Field-buffer length `widestFrontier` probes with —
    ///         comfortably past the longest layout `actionFieldsForL1`
    ///         produces (`depositWithFee`'s 112 bytes).
    uint256 internal constant PROBE_FIELD_BYTES = 160;

    /// @notice The frontier names a cell the write set does not, at a
    ///         position where only a write set cell can appear.
    error WriteSetMismatch(uint256 index);

    /// @notice The frontier's size is not the one the key set implies.
    error FrontierLengthMismatch(uint256 expected, uint256 got);

    /// @notice The multiproof's PRE side does not reproduce the
    ///         submitted pre-state root.
    error PreRootMismatch(bytes32 expected, bytes32 got);

    /// @notice Create the contract with the laws of rooms and swap rounds.
    constructor() {
        // The assertion is about the creation itself.
        // forge-lint: disable-next-line(assert-state-change)
        assert(new KnomosisStepLaws() == laws());
    }

    /// @notice The laws of rooms and swap rounds: the first contract that this
    ///         one created, hence at the address of its nonce 1.
    /// @dev    Computed, because an immutable would make the deployed bytes
    ///         differ between deployments, and proofs are about fixed bytes.
    function laws() public view returns (KnomosisStepLaws) {
        return KnomosisStepLaws(
            address(uint160(uint256(keccak256(abi.encodePacked(hex"d694", address(this), hex"01")))))
        );
    }

    /* ---------------------------------------------------------- */
    /* External: assertConsistent                                 */
    /* ---------------------------------------------------------- */

    /// @notice Deploy-time self-check, called by the deploy scripts.
    ///
    /// @dev    The cap has to exceed the widest frontier any adjudicable
    ///         variant produces, doubled: each opened cell can bring one
    ///         witness.  A cap below that would refuse honest bundles,
    ///         which on a terminal step costs the responsible party the
    ///         game.  The width is asked of the write set itself.
    function assertConsistent() external view {
        require(
            SmtMultiVerifier.MAX_OPENED_CELLS
                >= 2 * this.widestFrontier(new bytes(PROBE_FIELD_BYTES)),
            "CellOpeningCapTooLow"
        );
    }

    /// @notice The widest frontier any adjudicable action can produce:
    ///         the largest write set plus read set over the frozen
    ///         kinds, repeats counted.
    ///
    /// @dev    `probeFields` is a zero buffer long enough to satisfy
    ///         every variant's field-length requirement.  Only the
    ///         sets' LENGTHS are read, and those are functions of
    ///         the action kind alone, so degenerate values are as
    ///         informative as real ones here.  The one exception is
    ///         `enact`, whose payout writes a cell more than the zero
    ///         buffer's charter, and is still narrower than a swap order.
    ///
    ///         Separate from `assertConsistent` because `deriveWriteSet`
    ///         takes `calldata` and a no-argument `pure` function has
    ///         none to give it; `assertConsistent` reaches this through
    ///         a `staticcall` on itself.
    ///
    /// @param  probeFields a zero buffer of at least `PROBE_FIELD_BYTES`.
    /// @return widest      the largest frontier size.
    function widestFrontier(bytes calldata probeFields)
        external
        pure
        returns (uint256 widest)
    {
        require(probeFields.length >= PROBE_FIELD_BYTES, "ProbeFieldsTooShort");
        for (uint8 k = 0; k <= StepWrites.MAX_ACTION_KIND; k++) {
            if (!StepWrites.isAdjudicable(k)) continue;
            uint256 n =
                StepWrites.deriveWriteSet(k, probeFields, 0, 0, 0).length
                    + StepWrites.deriveReadSet(k, probeFields, 0).length;
            if (n > widest) widest = n;
        }
    }

    /* ---------------------------------------------------------- */
    /* External: executeStepToRootMulti                            */
    /* ---------------------------------------------------------- */

    /// @notice Execute one kernel step against a DEDUPLICATING PRE-ROOT
    ///         MULTIPROOF and return the post-state root.
    ///
    /// @dev    Four properties of opening every cell against one root:
    ///
    ///           * **One root check, not `m`.**  Every cell is opened
    ///             against the pre-root, and the aggregate PRE fold is
    ///             compared to it once.  No intermediate root is
    ///             materialised, so none is trusted.
    ///           * **Order carries no information.**  The verifier
    ///             sorts by path index, so a permuted bundle yields the
    ///             identical root and `_preStateValue`'s
    ///             first-occurrence rule has nothing left to
    ///             disambiguate — lookup is by cell identity, which is
    ///             what it always meant.
    ///           * **A duplicate is not representable.**  Strict
    ///             ascent after the sort is the distinctness check, so
    ///             a bundle carrying one cell twice fails before any
    ///             hashing.
    ///           * **The proof's shape is derived from the key set**,
    ///             so a proof of any other shape is refused.
    ///
    ///         The cells the step only reads are in the frontier like
    ///         the rest.  They keep the value they were opened with.
    ///
    ///         Mirrors Lean's `verifierPostRootMulti` / `stepMultiPostRoot`;
    ///         pinned cross-stack by the corpus's `multiProofGoldens`.
    ///
    /// @param preStateRoot the pre-state's published root.
    /// @param action       the action, whose kind the fault proof
    ///                     adjudicates.
    /// @param position   the disputed slot's position on L1.
    /// @param opened       the frontier: the cells the step writes and
    ///                     the cells it reads, deduplicated, in ANY
    ///                     order.
    /// @param proof        their proof against `preStateRoot`.
    /// @return postStateRoot the root the merged fold reaches.
    /// @return applies      whether the action's law applies, every field it
    ///                      writes fits, and its signer can pay.  Where it does
    ///                      not, the ledger refuses the action and stays at the
    ///                      pre-state.
    function executeStepToRootMulti(
        bytes32 preStateRoot,
        LedgerAction calldata action,
        uint256 position,
        StepWrites.OpenedCell[] calldata opened,
        SmtMultiVerifier.Proof calldata proof
    ) external view returns (bytes32 postStateRoot, bool applies) {
        // 1. The cells the step writes and then those it only reads,
        //    re-derived.  `nextWdIdPre` comes from the
        //    bundle because it names WHICH pending cell `withdraw` writes — and a lie
        //    about it is caught the same way: `.bridgeNextWdId` is
        //    itself opened, so its claimed pre-value enters the PRE
        //    fold and a wrong one moves the aggregate off the root.
        (StepWrites.Cell[] memory cells, uint256 writes) = _frontier(action, StepWrites.openedNextWdId(opened));

        // 2. The frontier: those cells, deduplicated.  Checked as a SET — every required cell is
        //    opened, and the counts agree — which with the strict
        //    ascent enforced inside the walk is set equality.
        _requireFrontier(cells, opened);

        // 3. One merged walk producing both roots.  Every sibling is the
        //    root of a subtree holding no opened cell, so the writes
        //    cannot move it and both sides share the proof.
        StepPlan.Plan memory plan = StepPlan.planStep(laws(), action, position, cells, opened);
        applies = plan.applies;
        bytes32 preRoot;
        (preRoot, postStateRoot) = SmtMultiVerifier.roots(
            _leaves(cells, writes, opened, action, position, plan),
            proof
        );
        if (preRoot != preStateRoot) revert PreRootMismatch(preStateRoot, preRoot);
    }

    /* ---------------------------------------------------------- */
    /* Internals — the multiproof path                            */
    /* ---------------------------------------------------------- */

    /// @dev The write set followed by the read set, and the write set's
    ///      length.  The writes lead, so a cell that is in both is found
    ///      among them.
    function _frontier(LedgerAction calldata action, uint256 nextWdIdPre)
        private
        pure
        returns (StepWrites.Cell[] memory cells, uint256 writes)
    {
        StepWrites.Cell[] memory written = StepWrites.deriveWriteSet(
            action.kind, action.fields, action.signer, action.poster, nextWdIdPre);
        StepWrites.Cell[] memory read =
            StepWrites.deriveReadSet(action.kind, action.fields, action.signer);
        writes = written.length;
        cells = new StepWrites.Cell[](writes + read.length);
        for (uint256 i = 0; i < writes; i++) cells[i] = written[i];
        for (uint256 i = 0; i < read.length; i++) cells[writes + i] = read[i];
    }

    /// @dev Where a cell first appears among the first `end` of `cells`,
    ///      or `end` when it is not one of them.
    function _firstIndex(
        StepWrites.Cell[] memory cells,
        uint256 end,
        uint8 kind,
        uint256 keyA,
        uint256 keyB
    ) private pure returns (uint256 i) {
        while (i < end
            && (cells[i].kind != kind || cells[i].keyA != keyA || cells[i].keyB != keyB)) i++;
    }

    /// @dev How many DISTINCT cells the step's frontier holds.
    function _frontierSize(StepWrites.Cell[] memory cells)
        private
        pure
        returns (uint256 n)
    {
        for (uint256 i = 0; i < cells.length; i++) {
            if (_firstIndex(cells, i, cells[i].kind, cells[i].keyA, cells[i].keyB) == i) n++;
        }
    }

    /// @dev The opened set is exactly the step's frontier.
    ///
    ///      Membership plus equal cardinality gives set equality once
    ///      the opened cells are known distinct — which the walk
    ///      enforces by requiring strict ascent.  Checking membership
    ///      alone would let a responder pad the bundle with an extra
    ///      cell; checking the count alone would let them swap one.
    function _requireFrontier(
        StepWrites.Cell[] memory cells,
        StepWrites.OpenedCell[] calldata opened
    ) private pure {
        uint256 want = _frontierSize(cells);
        if (opened.length != want) {
            revert FrontierLengthMismatch(want, opened.length);
        }
        for (uint256 i = 0; i < cells.length; i++) {
            if (StepWrites.findOpened(opened, cells[i].kind, cells[i].keyA, cells[i].keyB)
                == type(uint256).max) {
                revert StepWrites.FrontierMissingCell(i);
            }
        }
    }

    /// @dev Each opened cell's leaf before and after the step.
    function _leaves(
        StepWrites.Cell[] memory cells,
        uint256 writes,
        StepWrites.OpenedCell[] calldata opened,
        LedgerAction calldata action,
        uint256 position,
        StepPlan.Plan memory plan
    ) private pure returns (SmtMultiVerifier.Cell[] memory leaves) {
        uint256 m = opened.length;
        leaves = new SmtMultiVerifier.Cell[](m);

        for (uint256 i = 0; i < m; i++) {
            uint8 kind = opened[i].cellKind;
            bytes32 key = StepWrites.cellKey(kind, opened[i].keyA, opened[i].keyB);
            bytes memory newValue = plan.fits && _firstIndex(
                cells, writes, kind, opened[i].keyA, opened[i].keyB) < writes
                ? _deriveValueMulti(i, cells, opened, action, position, plan)
                : opened[i].preValue;
            leaves[i] = SmtMultiVerifier.Cell({
                path: SmtMultiVerifier.pathIndex(key),
                pre: StepWrites.cellLeaf(kind, key, opened[i].preValue),
                post: StepWrites.cellLeaf(kind, key, newValue)
            });
        }
    }

    /// @dev Opened cell `i`'s post-value, derived from proven
    ///      pre-values and the action's own fields.
    ///
    ///      The cell arrives by identity, so a balance finds its place in
    ///      the plan by matching the write set's own balance cells, which
    ///      follow the poster's budget.  At an alias two of them name one
    ///      cell, and the plan has the same value for both.
    function _deriveValueMulti(
        uint256 i,
        StepWrites.Cell[] memory cells,
        StepWrites.OpenedCell[] calldata opened,
        LedgerAction calldata action,
        uint256 position,
        StepPlan.Plan memory plan
    ) private pure returns (bytes memory) {
        bytes calldata actionFields = action.fields;
        uint8 kind = opened[i].cellKind;
        if (kind == StepWrites.CELL_BALANCE) {
            uint256[3] memory balances = [plan.newBal0, plan.newBal1, plan.newBal2];
            for (uint256 j = 0; j < 3 && j + 1 < cells.length; j++) {
                StepWrites.Cell memory cell = cells[j + 1];
                if (cell.kind == kind && cell.keyA == opened[i].keyA
                    && cell.keyB == opened[i].keyB) {
                    return CBEEncode.amountValue(balances[j]);
                }
            }
            // Unreachable: `_requireFrontier` admitted this cell, so it
            // is in the frontier, and only those three are balances.
            revert WriteSetMismatch(i);
        }
        if (kind >= StepWrites.CELL_ROOM) return plan.records[kind - StepWrites.CELL_ROOM];
        if (kind == StepWrites.CELL_BUDGET) {
            return StepWrites.deriveBudgetCellValue(
                StepWrites.openedValue(opened, StepWrites.CELL_BUDGET, action.signer, 0),
                // The key of a budget cell is an account.
                // forge-lint: disable-next-line(unsafe-typecast)
                opened[i].preValue, plan.budget, uint64(opened[i].keyA)
            );
        }
        if (kind == StepWrites.CELL_REGISTRY) {
            return StepWrites.deriveRegistryFromFields(actionFields);
        }
        if (kind == StepWrites.CELL_LOCAL_POLICY) {
            return action.kind == 15
                ? StepWrites.deriveDeclaredPolicyCellValue(actionFields)
                : StepWrites.deriveRevokedPolicyCellValue();
        }
        if (kind == StepWrites.CELL_BRIDGE_CONSUMED) {
            return _deriveConsumed(action.kind, actionFields);
        }
        if (kind == StepWrites.CELL_BRIDGE_PENDING) {
            // withdraw: r @0, sender @8, amount @16 (32), the
            // 20-byte L1 address @48, maxFee @68 (32).
            // The withdrawal id is the CELL KEY.  It is the
            // verifier's own — `deriveWriteSet` builds this cell from
            // the proven `.bridgeNextWdId` value, and the frontier is
            // checked against that write set — so binding the leaf's
            // claimed id to it cannot be steered by the responder.
            return StepWrites.derivePendingCellValue(
                StepWrites.readFieldUint(actionFields, 0, 8),
                actionFields[48:68],
                StepWrites.readFieldUint(actionFields, 16, 32),
                StepWrites.readFieldUint(actionFields, 68, 32),
                position,
                opened[i].keyA
            );
        }
        // A queued action uses no nonce.
        if (kind == StepWrites.CELL_NONCE && action.queued) return opened[i].preValue;
        // The nonce and the withdrawal counter.
        return StepWrites.deriveCounterCellValue(opened[i].preValue);
    }

    /// @dev The consumed-deposit record: the resource and the whole
    ///      amount locked.
    function _deriveConsumed(uint8 actionKind, bytes calldata fields)
        private
        pure
        returns (bytes memory)
    {
        if (actionKind == 13) {
            // deposit: r @0, amount @16 (32).
            return StepWrites.deriveConsumedCellValue(
                StepWrites.readFieldUint(fields, 0, 8),
                StepWrites.readFieldUint(fields, 16, 32)
            );
        }
        // depositWithFee: userAmount @8 (32), poolAmount @40 (32), and
        // `StepPlan` has checked their sum.
        return StepWrites.deriveConsumedCellValue(
            0,
            StepWrites.readFieldUint(fields, 8, 32)
                + StepWrites.readFieldUint(fields, 40, 32)
        );
    }
}
