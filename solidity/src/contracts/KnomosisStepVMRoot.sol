// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEEncode} from "../lib/CBEEncode.sol";
import {SmtMultiVerifier} from "../lib/SmtMultiVerifier.sol";
import {RoomFields} from "../lib/RoomFields.sol";
import {RoomSteps} from "../lib/RoomSteps.sol";
import {StepPlan} from "../lib/StepPlan.sol";
import {StepWrites} from "../lib/StepWrites.sol";

/// @title KnomosisStepVMRoot
/// @notice **The step VM that returns a state ROOT** — the fault
///         proof's terminal adjudicator.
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
///         `if pre then apply_impl else id`.  Reverting would not be a
///         verdict: the terminal step is callable only by whoever's
///         turn it is, so any reverting input costs the responsible
///         party the game by timeout — and the turn can land on the
///         challenger.  Reverts here are reserved for a MALFORMED
///         submission (a bundle naming the wrong cells, an opening that
///         does not verify), which is a submission failure rather than
///         a state-transition outcome.
///
///         Mirrors Lean's `stepMultiPostRoot` / `verifierPostRootMulti`;
///         pinned cross-stack by the corpus's `multiProofGoldens`.
contract KnomosisStepVMRoot {
    /// @notice One opened cell in a MULTIPROOF bundle: its identity and
    ///         its PRE-state value, and no proof of its own.
    ///
    /// @dev    `preValue` is not trusted: it enters the walk that has to
    ///         reproduce the pre-state root.
    struct OpenedCell {
        /// @dev The cell-kind discriminator (0..18, less the holes 7 and 8).
        uint8 cellKind;
        /// @dev First key: resource / actor / depositId / withdrawal id.
        uint256 keyA;
        /// @dev Second key; balance cells only, where it is the actor.
        uint256 keyB;
        /// @dev The cell's PRE-state value.
        bytes preValue;
    }

    /// @notice The action-cost cell kind.  Every step reads it and none
    ///         moves it.
    uint8 internal constant CELL_ACTION_COST = 14;
    /// @notice The nonce cell kind.
    uint8 internal constant CELL_NONCE = 1;
    /// @notice The balance cell kind.
    uint8 internal constant CELL_BALANCE = 0;
    /// @notice The registry cell kind.
    uint8 internal constant CELL_REGISTRY = 2;
    /// @notice The local-policy cell kind.
    uint8 internal constant CELL_LOCAL_POLICY = 3;
    /// @notice The consumed-deposit cell kind.
    uint8 internal constant CELL_BRIDGE_CONSUMED = 4;
    /// @notice The pending-withdrawal cell kind.
    uint8 internal constant CELL_BRIDGE_PENDING = 5;
    /// @notice The withdrawal-counter cell kind.
    uint8 internal constant CELL_BRIDGE_NEXT_WD_ID = 6;
    /// @notice The action-budget cell kind.
    uint8 internal constant CELL_BUDGET = 13;

    /// @notice Maximum opened cells in one step's frontier.
    uint256 public constant MAX_CELL_OPENINGS =
        SmtMultiVerifier.MAX_OPENED_CELLS;

    /// @notice The first of the four room cell kinds, a room; then a
    ///         role, a proposal and a vote.
    uint8 internal constant CELL_ROOM = 15;
    /// @notice The first room action kind.
    uint8 internal constant FIRST_ROOM_ACTION = 26;

    /// @notice The size of a compressed secp256k1 key, the one length a
    ///         registered key may have.  Mirrors `compressedKeySize`.
    uint256 internal constant COMPRESSED_KEY_SIZE = 33;

    /// @dev The most bytes a declared policy may encode to.  Lean's
    ///      `Authority.LocalPolicy.MAX_POLICY_ENCODE_BYTES`.
    uint256 internal constant MAX_POLICY_ENCODE_BYTES = 1024;

    /// @notice Field-buffer length `widestFrontier` probes with —
    ///         comfortably past the longest layout `actionFieldsForL1`
    ///         produces (`depositWithFee`'s 112 bytes).
    uint256 internal constant PROBE_FIELD_BYTES = 160;

    /// @notice The frontier names a cell the write set does not, at a
    ///         position where only a write set cell can appear.
    error WriteSetMismatch(uint256 index);

    /// @notice A cell the step's frontier requires is not opened.
    /// @param  index its position in the write set followed by the read
    ///         set.
    error FrontierMissingCell(uint256 index);

    /// @notice The frontier's size is not the one the key set implies.
    error FrontierLengthMismatch(uint256 expected, uint256 got);

    /// @notice The multiproof's PRE side does not reproduce the
    ///         submitted pre-state root.
    error PreRootMismatch(bytes32 expected, bytes32 got);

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
    ///         buffer's charter, and is still narrower than a swap.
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
                StepWrites.deriveWriteSet(k, probeFields, 0, 0).length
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
    /// @param actionKind   the frozen `Action` dispatcher index.
    /// @param actionFields the variant's L1 field bytes.
    /// @param signer       the action's signer.
    /// @param l2LogIndex   the disputed entry's log index.
    /// @param opened       the frontier: the cells the step writes and
    ///                     the cells it reads, deduplicated, in ANY
    ///                     order.
    /// @param proof        their proof against `preStateRoot`.
    /// @return postStateRoot the root the merged fold reaches.
    function executeStepToRootMulti(
        bytes32 preStateRoot,
        uint8 actionKind,
        bytes calldata actionFields,
        uint64 signer,
        uint256 l2LogIndex,
        OpenedCell[] calldata opened,
        SmtMultiVerifier.Proof calldata proof
    ) external pure returns (bytes32 postStateRoot) {
        // 1. The cells the step writes and then those it only reads,
        //    re-derived.  `nextWdIdPre` comes from the
        //    bundle because it names WHICH pending cell `withdraw` writes — and a lie
        //    about it is caught the same way: `.bridgeNextWdId` is
        //    itself opened, so its claimed pre-value enters the PRE
        //    fold and a wrong one moves the aggregate off the root.
        (StepWrites.Cell[] memory cells, uint256 writes) = _frontier(
            actionKind, actionFields, signer, _nextWdIdPreMulti(opened));

        // 2. The frontier: those cells, deduplicated.  Checked as a SET — every required cell is
        //    opened, and the counts agree — which with the strict
        //    ascent enforced inside the walk is set equality.
        _requireFrontier(cells, opened);

        // 3. One merged walk producing both roots.  Every sibling is the
        //    root of a subtree holding no opened cell, so the writes
        //    cannot move it and both sides share the proof.
        bytes32 preRoot;
        (preRoot, postStateRoot) = SmtMultiVerifier.roots(
            _leaves(cells, writes, opened, actionKind, actionFields, signer, l2LogIndex),
            proof
        );
        if (preRoot != preStateRoot) revert PreRootMismatch(preStateRoot, preRoot);
    }

    /* ---------------------------------------------------------- */
    /* Internals — the multiproof path                            */
    /* ---------------------------------------------------------- */

    /// @dev The proven `.bridgeNextWdId` pre-value, or zero when the
    ///      frontier does not open that cell.
    function _nextWdIdPreMulti(OpenedCell[] calldata opened)
        private
        pure
        returns (uint256)
    {
        for (uint256 i = 0; i < opened.length; i++) {
            if (opened[i].cellKind == CELL_BRIDGE_NEXT_WD_ID) {
                return StepWrites.decodeCounter(opened[i].preValue);
            }
        }
        return 0;
    }

    /// @dev The position of a cell in the opened set, or
    ///      `type(uint256).max`.
    function _findOpened(
        OpenedCell[] calldata opened,
        uint8 kind,
        uint256 keyA,
        uint256 keyB
    ) private pure returns (uint256) {
        for (uint256 i = 0; i < opened.length; i++) {
            if (opened[i].cellKind == kind && opened[i].keyA == keyA
                && opened[i].keyB == keyB) {
                return i;
            }
        }
        return type(uint256).max;
    }

    /// @dev A cell's proven PRE-value, looked up by identity.  Reverts
    ///      rather than defaulting: `_requireFrontier` has already
    ///      established the cell is opened, so a miss here is a bug in
    ///      this contract and not a submission a responder can make.
    function _openedValue(
        OpenedCell[] calldata opened,
        uint8 kind,
        uint256 keyA,
        uint256 keyB
    ) private pure returns (bytes calldata) {
        uint256 i = _findOpened(opened, kind, keyA, keyB);
        if (i == type(uint256).max) revert FrontierMissingCell(i);
        return opened[i].preValue;
    }

    /// @dev The write set followed by the read set, and the write set's
    ///      length.  The writes lead, so a cell that is in both is found
    ///      among them.
    function _frontier(
        uint8 actionKind,
        bytes calldata actionFields,
        uint64 signer,
        uint256 nextWdIdPre
    ) private pure returns (StepWrites.Cell[] memory cells, uint256 writes) {
        StepWrites.Cell[] memory written =
            StepWrites.deriveWriteSet(actionKind, actionFields, signer, nextWdIdPre);
        StepWrites.Cell[] memory read =
            StepWrites.deriveReadSet(actionKind, actionFields, signer);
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
        OpenedCell[] calldata opened
    ) private pure {
        uint256 want = _frontierSize(cells);
        if (opened.length != want) {
            revert FrontierLengthMismatch(want, opened.length);
        }
        for (uint256 i = 0; i < cells.length; i++) {
            if (_findOpened(opened, cells[i].kind, cells[i].keyA, cells[i].keyB)
                == type(uint256).max) {
                revert FrontierMissingCell(i);
            }
        }
    }

    /// @dev Each opened cell's leaf before and after the step.
    function _leaves(
        StepWrites.Cell[] memory cells,
        uint256 writes,
        OpenedCell[] calldata opened,
        uint8 actionKind,
        bytes calldata actionFields,
        uint64 signer,
        uint256 l2LogIndex
    ) private pure returns (SmtMultiVerifier.Cell[] memory leaves) {
        uint256 m = opened.length;
        leaves = new SmtMultiVerifier.Cell[](m);
        bytes memory costValue =
            _openedValue(opened, CELL_ACTION_COST, 0, 0);
        StepPlan.Plan memory plan;
        (plan.creditRecipient, plan.creditUnits) =
            StepPlan.planCredit(actionKind, actionFields);
        bool fits = _writesFit(actionKind, actionFields, opened, plan);
        if (fits) _planMulti(plan, actionKind, actionFields, signer, cells, opened);
        if (actionKind >= FIRST_ROOM_ACTION) {
            _planRooms(plan.rooms, actionKind, actionFields, signer, l2LogIndex, opened);
        }

        for (uint256 i = 0; i < m; i++) {
            uint8 kind = opened[i].cellKind;
            bytes32 key = StepWrites.cellKey(kind, opened[i].keyA, opened[i].keyB);
            bytes memory newValue = fits && _firstIndex(
                cells, writes, kind, opened[i].keyA, opened[i].keyB) < writes
                ? _deriveValueMulti(
                    i, cells, opened, actionKind, actionFields,
                    signer, l2LogIndex, costValue, plan)
                : opened[i].preValue;
            leaves[i] = SmtMultiVerifier.Cell({
                path: SmtMultiVerifier.pathIndex(key),
                pre: StepWrites.cellLeaf(kind, key, opened[i].preValue),
                post: StepWrites.cellLeaf(kind, key, newValue)
            });
        }
    }

    /// @dev Whether every field the action writes stays under the
    ///      fixed-width head it is encoded with, and a declared policy
    ///      under its size limit.  Where one does not, the
    ///      whole step is a no-op, nonce and budget included: the runtime
    ///      refuses the action, so no honest log holds it.
    ///
    ///      Mirrors `Authority.widthGateAt`.  Of `Action.fieldsBounded`
    ///      only the policy size and the sum a fee deposit records need a
    ///      check here: `actionFields` reads every other field at its
    ///      head's own width.
    function _writesFit(
        uint8 actionKind,
        bytes calldata actionFields,
        OpenedCell[] calldata opened,
        StepPlan.Plan memory plan
    ) private pure returns (bool) {
        // replaceKey, registerIdentity: an actor id, then the key.
        if (actionKind == 4 || actionKind == 12) {
            return actionFields.length == 8 + COMPRESSED_KEY_SIZE;
        }
        // declareLocalPolicy: the fields are the encoded policy.
        if (actionKind == 15) {
            return actionFields.length <= MAX_POLICY_ENCODE_BYTES;
        }
        if (actionKind == 14) {
            return _nextWdIdPreMulti(opened) < type(uint64).max;
        }
        if (actionKind == 19) {
            if (!StepWrites.creditFits(
                    StepWrites.readFieldUint(actionFields, 8, 32),
                    StepWrites.readFieldUint(actionFields, 40, 32))) return false;
        } else if (actionKind != 20) {
            return true;
        }
        // Units that fit no cell are refused before the cell is read.
        if (plan.creditUnits > type(uint64).max) return false;
        return StepWrites.decodeCounter(
            _openedValue(opened, CELL_BUDGET, plan.creditRecipient, 0)
        ) + plan.creditUnits <= type(uint64).max;
    }

    /// @dev The plan's balances, over PRE-STATE balance values read BY
    ///      CELL.  Positions 0..3 of the WRITE SET are the balance
    ///      cells the plan's four slots belong to — position 3 exists
    ///      only for `reserveSwap` (kind 25), the four-balance-cell
    ///      variant, and position 2 for it plus `depositWithFee`'s
    ///      three-leg split (kind 19, Workstream SB); every other
    ///      kind's plan is the familiar pair plus pass-through.
    function _planMulti(
        StepPlan.Plan memory plan,
        uint8 actionKind,
        bytes calldata actionFields,
        uint64 signer,
        StepWrites.Cell[] memory cells,
        OpenedCell[] calldata opened
    ) private pure {
        uint256 pre0 = _balancePreAt(cells, opened, 0);
        uint256 pre1 = _balancePreAt(cells, opened, 1);
        uint256 pre2 = _balancePreAt(cells, opened, 2);
        uint256 pre3 = _balancePreAt(cells, opened, 3);
        (plan.newBal0, plan.newBal1, plan.newBal2, plan.newBal3) =
            StepPlan.planBalances4(
                actionKind, actionFields, signer, pre0, pre1, pre2, pre3);
    }

    /// @dev The room cells after a room action.  The action's fields and
    ///      every room cell have to be encodings, whatever the law decides.
    function _planRooms(
        bytes[4] memory rooms,
        uint8 actionKind,
        bytes calldata actionFields,
        uint64 signer,
        uint256 l2LogIndex,
        OpenedCell[] calldata opened
    ) private pure {
        RoomFields.actionWords(actionKind, actionFields);
        for (uint256 i = 0; i < opened.length; i++) {
            uint8 kind = opened[i].cellKind;
            if (kind < CELL_ROOM) continue;
            RoomFields.requireCell(kind, opened[i].preValue);
            // A step opens at most one cell of each kind.
            rooms[kind - CELL_ROOM] = opened[i].preValue;
        }
        RoomSteps.run(rooms, actionKind, actionFields, signer, l2LogIndex);
    }

    /// @dev Write-set position `i`'s proven pre-value when it is a
    ///      balance cell, else zero (the plan ignores that slot).
    function _balancePreAt(
        StepWrites.Cell[] memory cells,
        OpenedCell[] calldata opened,
        uint256 i
    ) private pure returns (uint256) {
        return cells.length > i && cells[i].kind == CELL_BALANCE
            ? StepWrites.decodeAmount(
                _openedValue(opened, CELL_BALANCE, cells[i].keyA, cells[i].keyB))
            : 0;
    }

    /// @dev Opened cell `i`'s post-value, derived from proven
    ///      pre-values and the action's own fields.
    ///
    ///      The chained twin selects the balance slot by the write
    ///      set's POSITION; here the cell arrives by identity, so the
    ///      slot is found by matching against `cells[0]` / `cells[1]`.
    ///      Those are the same two cells the plan was computed from,
    ///      which is what keeps the two paths' arithmetic identical
    ///      even at an alias, where both positions name one cell and
    ///      the plan's two slots hold the same value.
    function _deriveValueMulti(
        uint256 i,
        StepWrites.Cell[] memory cells,
        OpenedCell[] calldata opened,
        uint8 actionKind,
        bytes calldata actionFields,
        uint64 signer,
        uint256 l2LogIndex,
        bytes memory costValue,
        StepPlan.Plan memory plan
    ) private pure returns (bytes memory) {
        uint8 kind = opened[i].cellKind;
        if (kind == CELL_BALANCE) {
            if (cells.length > 0 && cells[0].kind == CELL_BALANCE
                && cells[0].keyA == opened[i].keyA && cells[0].keyB == opened[i].keyB) {
                return CBEEncode.amountValue(plan.newBal0);
            }
            if (cells.length > 1 && cells[1].kind == CELL_BALANCE
                && cells[1].keyA == opened[i].keyA && cells[1].keyB == opened[i].keyB) {
                return CBEEncode.amountValue(plan.newBal1);
            }
            if (cells.length > 2 && cells[2].kind == CELL_BALANCE
                && cells[2].keyA == opened[i].keyA && cells[2].keyB == opened[i].keyB) {
                return CBEEncode.amountValue(plan.newBal2);
            }
            if (cells.length > 3 && cells[3].kind == CELL_BALANCE
                && cells[3].keyA == opened[i].keyA && cells[3].keyB == opened[i].keyB) {
                return CBEEncode.amountValue(plan.newBal3);
            }
            // Unreachable: `_requireFrontier` admitted this cell, so it
            // is in the frontier, and only positions 0..3 are
            // balances.
            revert WriteSetMismatch(i);
        }
        if (kind >= CELL_ROOM) return plan.rooms[kind - CELL_ROOM];
        if (kind == CELL_BUDGET) {
            return StepWrites.deriveBudgetCellValue(
                costValue,
                _openedValue(opened, CELL_BUDGET, signer, 0),
                opened[i].preValue,
                signer, uint64(opened[i].keyA),
                plan.creditRecipient, plan.creditUnits
            );
        }
        if (kind == CELL_REGISTRY) {
            return StepWrites.deriveRegistryFromFields(actionFields);
        }
        if (kind == CELL_LOCAL_POLICY) {
            return actionKind == 15
                ? StepWrites.deriveDeclaredPolicyCellValue(actionFields)
                : StepWrites.deriveRevokedPolicyCellValue();
        }
        if (kind == CELL_BRIDGE_CONSUMED) {
            return _deriveConsumed(actionKind, actionFields);
        }
        if (kind == CELL_BRIDGE_PENDING) {
            // withdraw: r @0, sender @8, amount @16 (32), then the
            // 20-byte L1 address at @48.
            // The withdrawal id is the CELL KEY.  It is the
            // verifier's own — `deriveWriteSet` builds this cell from
            // the proven `.bridgeNextWdId` value, and the frontier is
            // checked against that write set — so binding the leaf's
            // claimed id to it cannot be steered by the responder.
            return StepWrites.derivePendingCellValue(
                StepWrites.readFieldUint(actionFields, 0, 8),
                actionFields[48:68],
                StepWrites.readFieldUint(actionFields, 16, 32),
                l2LogIndex,
                opened[i].keyA
            );
        }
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
        // `_writesFit` has checked their sum.
        return StepWrites.deriveConsumedCellValue(
            0,
            StepWrites.readFieldUint(fields, 8, 32)
                + StepWrites.readFieldUint(fields, 40, 32)
        );
    }
}
