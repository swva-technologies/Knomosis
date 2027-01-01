// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEDecode} from "./CBEDecode.sol";
import {CBEEncode} from "./CBEEncode.sol";
import {DealSteps} from "./DealSteps.sol";
import {RoomFields} from "./RoomFields.sol";
import {SmtMultiVerifier} from "./SmtMultiVerifier.sol";

/// @title StepWrites
/// @notice The L1 mirror of `LegalKernel.FaultProof.VerifierWrites` —
///         each written cell's new value DERIVED from the proven
///         pre-values, in canonical CBE bytes.
///
/// @dev    **Why derived and not supplied.**  The terminal step folds a
///         list of writes into the pre-root.  A fold over writes the
///         RESPONDER supplies is not adjudication: a party free to
///         choose the new values folds to a root of their choosing and
///         wins every game.
///
///         Two cells are written by every action, the signer's nonce
///         and its action budget; the rest vary by action.  Each
///         derivation has a `*_correct` theorem in Lean against the
///         state the sequencer publishes.
library StepWrites {
    /* The kinds of cell a step names on its own.  Mirrors
       `FaultProof.CellTag.kindIndex`. */

    /// @notice A balance: a resource and an account.
    uint8 internal constant CELL_BALANCE = 0;
    /// @notice An account's nonce.
    uint8 internal constant CELL_NONCE = 1;
    /// @notice An account's key.
    uint8 internal constant CELL_REGISTRY = 2;
    /// @notice The policy an account declared.
    uint8 internal constant CELL_LOCAL_POLICY = 3;
    /// @notice A deposit that was credited.
    uint8 internal constant CELL_BRIDGE_CONSUMED = 4;
    /// @notice A withdrawal that waits to be paid.
    uint8 internal constant CELL_BRIDGE_PENDING = 5;
    /// @notice The number of the next withdrawal.
    uint8 internal constant CELL_BRIDGE_NEXT_WD_ID = 6;
    /// @notice An account's budget.
    uint8 internal constant CELL_BUDGET = 13;
    /// @notice The first of the four room cell kinds, a room; then a
    ///         role, a proposal and a vote.
    uint8 internal constant CELL_ROOM = 15;

    /// @notice The first of the three swap cell kinds, the pool; then a
    ///         round and an order.
    uint8 internal constant CELL_SWAP = 19;

    /// @notice The first of the five deal cell kinds, a jury pool; then a
    ///         juror's place, an account's count of deals, a deal and a
    ///         ballot.
    uint8 internal constant CELL_DEAL = 22;

    /// @notice The first of the cell kinds of the laws under a room's votes:
    ///         its agent; then a budget of the agent, the open payment to all
    ///         members, and the last one that a member was paid.
    uint8 internal constant CELL_LAW = 27;

    /// @notice Whether an action orders a swap or pays one out.
    function isSwapAction(uint8 actionKind) internal pure returns (bool) {
        return actionKind == 33 || actionKind == 34;
    }

    /// @notice Whether an action is about a jury pool or a deal.
    function isDealAction(uint8 actionKind) internal pure returns (bool) {
        return actionKind >= 35 && actionKind <= 42;
    }

    /// @notice Whether an action is a room's.
    function isRoomAction(uint8 actionKind) internal pure returns (bool) {
        return actionKind >= 26 && actionKind <= 31;
    }

    /// @notice Whether an action is a room's agent's, or pays its members.
    function isAgentAction(uint8 actionKind) internal pure returns (bool) {
        return actionKind >= 43 && actionKind <= 47;
    }

    /// @notice Whether `KnomosisLawGate` has a say about an action: Lean's
    ///         `Action.lawWrites` names a record.
    /// @param  actionKind the action's kind.
    /// @param  fields its fields.
    function isGated(uint8 actionKind, bytes calldata fields) internal pure returns (bool) {
        return isAgentAction(actionKind)
            || (actionKind == 31 && _cbeUint(fields, RoomFields.EFFECT_AT) >= RoomFields.AGENT);
    }

    /// @notice One opened cell in a MULTIPROOF bundle: its identity and
    ///         its PRE-state value, and no proof of its own.
    ///
    /// @dev    `preValue` is not trusted: it enters the walk that has to
    ///         reproduce the pre-state root.
    struct OpenedCell {
        /// @dev The cell-kind discriminator (0..30, less the holes 7 to 12 and 14).
        uint8 cellKind;
        /// @dev First key: resource / actor / depositId / withdrawal id.
        uint256 keyA;
        /// @dev Second key; balance cells only, where it is the actor.
        uint256 keyB;
        /// @dev The cell's PRE-state value.
        bytes preValue;
    }

    /// @notice A cell value did not decode as the shape its kind
    ///         requires.
    /// @dev    Fail-closed, and deliberately not a default: a nonce
    ///         defaulting to zero is a replay.
    error MalformedCellValue();

    /// @notice The bridge actor.
    ///         Mirrors `LegalKernel.Bridge.bridgeActor`.
    uint64 internal constant BRIDGE_ACTOR = 0;

    /// @notice The gas pool actor, which every budget purchase pays.
    ///         Mirrors `LegalKernel.Bridge.gasPoolActor`.
    uint64 internal constant GAS_POOL_ACTOR = 1;

    /// @notice The court, which holds the money of every open deal.
    ///         Mirrors `LegalKernel.Bridge.courtActor`.
    uint64 internal constant COURT_ACTOR = 2;

    /// @notice How many wei buy one unit of action budget: one gwei.
    ///         Mirrors `LegalKernel.Authority.weiPerBudgetUnit`.
    uint256 internal constant WEI_PER_BUDGET_UNIT = 1 gwei;

    /// @notice The canonical AMM reserve actor — the seed leg's target
    ///         (Workstream SB).  Mirrors `LegalKernel.Bridge.ammReserveActor`,
    ///         which the compiled `Laws.depositWithFee` pins as its
    ///         reserve parameter, so the verifier hard-codes the same
    ///         identity rather than reading one from calldata.
    uint64 internal constant AMM_RESERVE_ACTOR = 3;

    /// @notice CBE uint head width: tag + 8 little-endian bytes.
    uint256 internal constant CBE_UINT_LEN = 9;

    /// @notice CBE amount head width: tag + 32 little-endian bytes.
    ///         The width is the EVM word, so no balance this verifier
    ///         can hold is one the head cannot carry (finding C-3).
    uint256 internal constant CBE_AMOUNT_LEN = 33;

    /* ---------------------------------------------------------- */
    /* Decoding                                                   */
    /* ---------------------------------------------------------- */

    /// @dev The 32 bytes from `offset` on, least significant first.
    function _readLittleEndian(bytes memory data, uint256 offset)
        private
        pure
        returns (uint256)
    {
        uint256 word;
        assembly ("memory-safe") {
            word := mload(add(add(data, 0x20), offset))
        }
        return SmtMultiVerifier.reverseBytes(word);
    }

    /// @notice Decode a counter cell: a nonce, the withdrawal counter,
    ///         or a budget.
    /// @dev    The residual must be EMPTY: a cell holds exactly one
    ///         encoded value, so trailing bytes mean the responder
    ///         appended something, and accepting them would let two
    ///         distinct bundles derive the same write.
    function decodeCounter(bytes memory value) internal pure returns (uint256) {
        if (!isCounter(value)) revert MalformedCellValue();
        // The counter has eight bytes.
        // forge-lint: disable-next-line(unsafe-typecast)
        return uint64(_readLittleEndian(value, 1));
    }

    /// @notice Whether a cell value encodes a counter.
    function isCounter(bytes memory value) internal pure returns (bool) {
        return value.length == CBE_UINT_LEN && uint8(value[0]) == CBEEncode.CBE_TAG_UINT;
    }

    /// @notice Decode a balance cell.
    ///
    /// @dev    The 33-byte sibling of `decodeCounter`, with a SEPARATE
    ///         tag: a balance and a counter holding the same number are
    ///         different cell values, which is what stops a proof
    ///         opening one from being replayed as the other.
    ///
    ///         The canonically-ABSENT balance decodes here too — it is
    ///         the amount head over zero, not an empty buffer — so a
    ///         step crediting a fresh actor reads its pre-value through
    ///         this function like any other.
    function decodeAmount(bytes memory value) internal pure returns (uint256) {
        if (value.length != CBE_AMOUNT_LEN) revert MalformedCellValue();
        if (uint8(value[0]) != CBEEncode.CBE_TAG_AMOUNT) revert MalformedCellValue();
        return _readLittleEndian(value, 1);
    }

    /// @notice Read a big-endian unsigned integer of `width` bytes from
    ///         the action fields.
    ///
    /// @dev    The action-field reader, BIG-endian — the CBE heads are
    ///         little-endian and both orders live in this library, so
    ///         the two are named apart rather than sharing one.  Widths
    ///         are 8 for identifiers and 32 for amounts, per
    ///         `actionFieldsForL1`; a caller passing the wrong one
    ///         still decodes to a plausible number, which is why the
    ///         offsets are pinned by `writeSetGoldens` over the ACTUAL
    ///         field bytes rather than reasoned about.  `deriveWriteSet`
    ///         has checked that the fields are long enough for their
    ///         kind.
    function readFieldUint(bytes calldata fields, uint256 offset, uint256 width)
        internal
        pure
        returns (uint256)
    {
        return uint256(bytes32(fields[offset:offset + width])) >> (256 - 8 * width);
    }

    /* ---------------------------------------------------------- */
    /* The counter cells                                          */
    /* ---------------------------------------------------------- */

    /// @notice A counter's post-value: `pre + 1`.
    /// @dev    Every action writes the signer's nonce this way, and
    ///         `withdraw` the withdrawal counter.  The pending cell is
    ///         keyed by that counter's PRE-value, so a reset would let
    ///         a later withdrawal overwrite an earlier one.  Mirrors
    ///         `VerifierWrites.deriveCounterCellValue`.
    function deriveCounterCellValue(bytes memory preValue)
        internal
        pure
        returns (bytes memory)
    {
        return CBEEncode.uintValue(decodeCounter(preValue) + 1);
    }

    /// @notice What a step does to budgets, in units.
    /// @dev    Mirrors `Authority.nextBudgets`: the purchase is credited,
    ///         then the signer is charged, then the poster is paid.
    struct BudgetMoves {
        /// @dev Whom the action buys budget for, and how many units; none
        ///      where that is zero.
        uint64 recipient;
        uint256 units;
        /// @dev Who pays, and what: the slots and the units it sells.
        uint64 signer;
        uint256 charge;
        /// @dev Whoever posted the action, and what it gets.
        uint64 poster;
        uint256 pay;
    }

    /// @notice Whether the signer can pay, its own purchase included.
    /// @param  signerValue the signer's budget cell value.
    /// @param  m           what the step does to budgets.
    function canPay(bytes memory signerValue, BudgetMoves memory m) internal pure returns (bool) {
        return decodeCounter(signerValue) + (m.recipient == m.signer ? m.units : 0) >= m.charge;
    }

    /// @notice An actor's budget after a step.
    ///
    /// @dev    Mirrors `VerifierWrites.deriveBudgetCellValue`.  A signer
    ///         who cannot pay leaves EVERY budget as it was, so a
    ///         derivation reading the target's cell alone would credit a
    ///         recipient on a step nobody paid for.
    ///
    ///         The caller has checked that the credits fit the cell
    ///         (`Authority.budgetCreditFits`), so nothing here wraps.
    /// @param  signerValue the signer's budget cell value.
    /// @param  targetValue the actor's own.
    /// @param  m           what the step does to budgets.
    /// @param  target      the actor.
    function deriveBudgetCellValue(
        bytes memory signerValue,
        bytes memory targetValue,
        BudgetMoves memory m,
        uint64 target
    ) internal pure returns (bytes memory) {
        uint256 post = decodeCounter(targetValue);
        if (canPay(signerValue, m)) {
            if (target == m.recipient) post += m.units;
            if (target == m.poster) post += m.pay;
            if (target == m.signer) post -= m.charge;
        }
        return CBEEncode.uintValue(post);
    }

    /* ---------------------------------------------------------- */
    /* Balance cells                                              */
    /* ---------------------------------------------------------- */

    /// @dev Two things every balance derivation below does.
    ///
    ///      **The precondition is EVALUATED, not asserted.**
    ///      `step_impl` is `if pre then apply_impl else id`, so an
    ///      action whose precondition fails advances no balance and its
    ///      cells keep their pre-values.  A revert would not be a verdict.
    ///      Each derivation says first whether the law applies, which
    ///      admission asks for.
    ///
    ///      **The chained pair reads the already-written state.**  Five
    ///      variants write `x` then write `y` reading the DEBITED
    ///      state; when `x == y` the second read sees the first write,
    ///      and that case is reachable in every one of them (a
    ///      self-transfer, a signer who is the pool actor).

    /// @notice `transfer`: debit the sender, credit the receiver.
    /// @dev    Mirrors `VerifierWrites.deriveTransferBalances`.  The
    ///         self-transfer branch is §4.11's read-after-debit: the
    ///         law debits then reads the receiver from the debited
    ///         state, so when the two coincide the net change is zero.
    ///         Debiting and crediting independently would move the root
    ///         on a self-transfer, which any actor can submit cheaply.
    /// @notice The C-3 ceiling on a credit, as the L1 evaluates it.
    ///
    /// @dev    Mirrors `Laws.AmountBounded`: `bal + amount <
    ///         Laws.maxAmount`.  `maxAmount` is `2^256` — the EVM word
    ///         — so on this side the conjunct is EXACTLY "the sum does
    ///         not wrap a `uint256`", and no `MAX_AMOUNT` constant is
    ///         needed or even representable.  That is why the Lean
    ///         ceiling was set to the word width rather than to some
    ///         round number below it.
    ///
    ///         `unchecked` is load-bearing.  Solidity's checked
    ///         arithmetic REVERTS on overflow, and a revert is not a
    ///         no-op: `step_impl` is `if pre then apply_impl else id`,
    ///         so an over-ceiling credit must leave the cells alone,
    ///         not abort the step.  A reverting verifier would refuse
    ///         to adjudicate a step the L2 correctly no-opped.
    function creditFits(uint256 bal, uint256 amount)
        internal
        pure
        returns (bool)
    {
        unchecked { return bal + amount >= bal; }
    }

    function deriveTransferBalances(
        uint256 senderBal,
        uint256 receiverBal,
        uint64 sender,
        uint64 receiver,
        uint256 amount
    ) internal pure returns (bool applies, uint256 newSender, uint256 newReceiver) {
        // The ceiling reads the receiver from the POST-DEBIT state,
        // exactly as `Laws.transfer`'s conjunct does: on a
        // self-transfer the credited value is `senderBal`, not
        // `senderBal + amount`, so bounding against the pre-state
        // would refuse a step that moves no cell at all.
        if (amount > 0 && amount <= senderBal) {
            if (sender == receiver) return (true, senderBal, senderBal);
            if (creditFits(receiverBal, amount)) {
                return (true, senderBal - amount, receiverBal + amount);
            }
        }
        return (false, senderBal, receiverBal);
    }

    /// @notice `withdraw`: debit under a sufficiency check.
    function deriveDebitBalance(uint256 bal, uint256 amount)
        internal
        pure
        returns (bool applies, uint256 newBal)
    {
        applies = amount > 0 && amount <= bal;
        newBal = applies ? bal - amount : bal;
    }

    /// @notice `deposit`: a credit with no positivity clause.
    /// @dev    A bridge deposit's admissibility is settled by the
    ///         bridge gate (the consumed-deposit cell, L1's record), not
    ///         by the kernel transition, so `Laws.deposit.pre` asks only
    ///         that the sum fits: a zero deposit is taken, and must not
    ///         silently do nothing.
    function deriveDepositBalance(uint256 bal, uint256 amount)
        internal
        pure
        returns (bool applies, uint256 newBal)
    {
        applies = creditFits(bal, amount);
        newBal = applies ? bal + amount : bal;
    }

    /// @notice `depositWithFee` (Workstream SB three-leg): credit the
    ///         recipient, then the pool's NET share
    ///         `poolAmount − seedAmount`, then the reserve's
    ///         `seedAmount`, each leg reading the already-written
    ///         state.
    /// @dev    Mirrors `VerifierWrites.deriveDepositWithFeeBalances` /
    ///         `deriveChainTriple`.  The evaluated precondition is the
    ///         law's four conjuncts — the C-3 ceiling per leg plus
    ///         `seedAmount ≤ poolAmount` — and a failing conjunct
    ///         returns all three pre-values (the no-op branch), never
    ///         a truncated split.
    ///
    ///         **The seed bound is checked before the subtraction.**
    ///         Lean's conjunct 2 reads the pool leg through `Nat`'s
    ///         truncated `poolAmount - seedAmount`; checked `uint256`
    ///         subtraction would REVERT on an over-seed split, and a
    ///         revert is not a no-op verdict.  Evaluating the
    ///         `seedAmount ≤ poolAmount` conjunct first is
    ///         semantics-preserving — the CONJUNCTION is false either
    ///         way — and keeps the arithmetic wrap-free.
    ///
    ///         A recipient who IS the pool or the reserve is a chain
    ///         branch, not an assumption: the later leg reads the
    ///         earlier write, and the published value for the earlier
    ///         cell is the LAST write landing on it.
    function deriveDepositWithFeeBalances(
        uint256 recipientBal,
        uint256 poolBal,
        uint256 reserveBal,
        uint64 recipient,
        uint256 userAmount,
        uint256 poolAmount,
        uint256 seedAmount
    )
        internal
        pure
        returns (bool applies, uint256 newRecipient, uint256 newPool, uint256 newReserve)
    {
        if (!creditFits(recipientBal, userAmount)
                || seedAmount > poolAmount) {
            return (false, recipientBal, poolBal, reserveBal);
        }
        uint256 net = poolAmount - seedAmount;
        uint256 nx = recipientBal + userAmount;
        uint256 r2 = recipient == GAS_POOL_ACTOR ? nx : poolBal;
        if (!creditFits(r2, net)) return (false, recipientBal, poolBal, reserveBal);
        uint256 ny = r2 + net;
        uint256 r3 = recipient == AMM_RESERVE_ACTOR ? nx : reserveBal;
        if (!creditFits(r3, seedAmount)) {
            return (false, recipientBal, poolBal, reserveBal);
        }
        uint256 nz = r3 + seedAmount;
        return (
            true,
            recipient == AMM_RESERVE_ACTOR ? nz
                : (recipient == GAS_POOL_ACTOR ? ny : nx),
            ny,
            nz
        );
    }

    /* ---------------------------------------------------------- */
    /* Registry, local-policy and bridge cells                    */
    /* ---------------------------------------------------------- */

    /// @dev These are the cheap ones, and the reason is structural:
    ///      their post-values come from the ACTION's own fields, so a
    ///      verifier reads them off the calldata and needs no proven
    ///      cell.  That also makes them the cells an L1 ignoring its
    ///      declared writes is most obviously wrong about.

    /// @notice `declareLocalPolicy`'s local-policy write: the action
    ///         fields, VERBATIM.
    ///
    /// @dev    `actionFieldsForL1 (.declareLocalPolicy policy)` and the
    ///         cell value are both
    ///         `Encodable.encode (T := LocalPolicy) policy`, so an L1
    ///         holding the calldata already holds the cell value.  That
    ///         removes the single largest encoder the step VM would
    ///         otherwise carry — a policy is an ARRAY of clauses, not a
    ///         fixed-width record.
    ///
    ///         Pinned in Lean by
    ///         `deriveDeclaredPolicyCellValue_eq_actionFields`, so a
    ///         future change to either the field layout or the cell
    ///         encoding fails to compile rather than silently breaking
    ///         this shortcut.
    function deriveDeclaredPolicyCellValue(bytes calldata actionFields)
        internal
        pure
        returns (bytes memory)
    {
        return actionFields;
    }

    /// @notice `replaceKey`'s registry write, from the action fields.
    ///
    /// @dev    The key is the fields' TAIL, after the 8-byte actor id
    ///         (`registry_key_is_action_fields_tail`), so this is
    ///         `CBEEncode.bytesValue` over a calldata slice — no key
    ///         encoder either.  The byte-string head keeps the empty
    ///         key, which signs nothing, distinct from an absent one.
    function deriveRegistryFromFields(bytes calldata actionFields)
        internal
        pure
        returns (bytes memory)
    {
        return CBEEncode.bytesValue(actionFields[8:]);
    }

    /// @notice `revokeLocalPolicy`'s local-policy write: the canonical
    ///         ABSENT value.
    /// @dev    `revoke` ERASES the map entry rather than storing an
    ///         empty policy, and the cell value keys off the map — so
    ///         "declared a policy with no clauses" and "declared
    ///         nothing" are different cell values.  Emitting an encoded
    ///         empty policy here would move the root to a state the
    ///         advance never reaches.
    function deriveRevokedPolicyCellValue()
        internal
        pure
        returns (bytes memory)
    {
        return "";
    }

    /// @notice `deposit` / `depositWithFee`'s consumed-deposit write:
    ///         the resource and the whole amount the deposit locked.
    /// @dev    Mirrors `Encoding.Bridge.DepositRecord.encode`.
    function deriveConsumedCellValue(uint256 resource, uint256 amount)
        internal
        pure
        returns (bytes memory)
    {
        return bytes.concat(
            CBEEncode.uintValue(resource), CBEEncode.amountValue(amount));
    }

    /// @notice `withdraw`'s pending-withdrawal write.
    /// @dev    Mirrors `Encoding.Bridge.PendingWithdrawal.encode`:
    ///         `uint resource || bytes recipient || amount amount ||
    ///         amount maxFee || uint position || uint wdId`.  The recipient rides the
    ///         byte-string encoder, not a raw 20-byte splat.
    ///
    ///         The record ends with its own id, so that whoever shows one
    ///         to `KnomosisBridge.withdrawWithProof` shows which cell it is.
    ///
    /// @param  wdId the withdrawal id, which is also the cell key the
    ///         verifier derived this write for.
    function derivePendingCellValue(
        uint256 resource,
        bytes memory recipientL1,
        uint256 amount,
        uint256 maxFee,
        uint256 position,
        uint256 wdId
    ) internal pure returns (bytes memory) {
        return bytes.concat(
            CBEEncode.uintValue(resource),
            CBEEncode.bytesValue(recipientL1),
            CBEEncode.amountValue(amount),
            CBEEncode.amountValue(maxFee),
            CBEEncode.uintValue(position),
            CBEEncode.uintValue(wdId)
        );
    }

    /* ---------------------------------------------------------- */
    /* The write SET                                              */
    /* ---------------------------------------------------------- */

    /// @notice One declared cell write.
    struct Cell {
        uint8 kind;
        uint256 keyA;
        uint256 keyB;
    }

    /// @notice A cell the step's frontier requires is not opened.
    /// @param  index its position in the write set followed by the read
    ///         set.
    error FrontierMissingCell(uint256 index);

    /// @notice The position of a cell in the opened set, or
    ///         `type(uint256).max`.
    function findOpened(
        OpenedCell[] calldata opened,
        uint8 kind,
        uint256 keyA,
        uint256 keyB
    ) internal pure returns (uint256) {
        for (uint256 i = 0; i < opened.length; i++) {
            if (opened[i].cellKind == kind && opened[i].keyA == keyA
                && opened[i].keyB == keyB) {
                return i;
            }
        }
        return type(uint256).max;
    }

    /// @notice A cell's proven PRE-value, looked up by identity.
    /// @dev    Reverts rather than defaulting: the step verifier has
    ///         already established that the cell is opened
    ///         (`_requireFrontier`), so a miss here is a bug and not a
    ///         submission a responder can make.
    function openedValue(
        OpenedCell[] calldata opened,
        uint8 kind,
        uint256 keyA,
        uint256 keyB
    ) internal pure returns (bytes calldata) {
        uint256 i = findOpened(opened, kind, keyA, keyB);
        if (i == type(uint256).max) revert FrontierMissingCell(i);
        return opened[i].preValue;
    }

    /// @notice The proven number of the next withdrawal, or zero when the
    ///         step does not open that cell.
    function openedNextWdId(OpenedCell[] calldata opened) internal pure returns (uint256) {
        for (uint256 i = 0; i < opened.length; i++) {
            if (opened[i].cellKind == CELL_BRIDGE_NEXT_WD_ID) {
                return decodeCounter(opened[i].preValue);
            }
        }
        return 0;
    }

    /// @notice No action has this kind.
    error UnknownActionKind(uint8 actionKind);

    /// @notice No cell has this kind.
    error UnknownCellKind(uint8 cellKind);

    /// @notice The highest frozen `Action` dispatcher index.
    uint8 internal constant MAX_ACTION_KIND = 47;

    /// @dev    One bit per retired kind: 1 to 3, 5 to 12, 17, 18 and 21 to
    ///         25, permanent holes the ledger's decoder refuses.
    uint256 private constant RETIRED_KINDS = 0x3E61FEE;

    /// @notice Whether an action of this kind exists.
    /// @param  actionKind the kind.
    /// @return whether it does.
    function isAction(uint8 actionKind) internal pure returns (bool) {
        return actionKind <= MAX_ACTION_KIND && (RETIRED_KINDS >> actionKind) & 1 == 0;
    }

    /// @notice The action fields are shorter than the variant's layout.
    error ActionFieldsTooShort(uint8 actionKind, uint256 length);

    /// @dev Read a big-endian `uint64` from the action fields.
    ///      Big-endian here, LITTLE-endian in the CBE heads — both
    ///      orders live in this library, so the two readers are named
    ///      apart rather than sharing one.
    function _fieldUint64(bytes calldata fields, uint256 offset)
        private
        pure
        returns (uint64)
    {
        return uint64(bytes8(fields[offset:offset + 8]));
    }

    /// @dev The nonce + budget pair every action writes, appended
    ///      after the variant's own cells.  `CellKind.Nonce = 1`,
    ///      `CellKind.Budget = 13`.
    ///
    ///      `slot` is the index of the FIRST of the two; the pair
    ///      occupies `slot` and `slot + 1`.  Named `slot` rather than
    ///      `at` because solc reserves `at` as a future keyword and
    ///      warns on it as an identifier.
    function _appendUniform(Cell[] memory out, uint256 slot, uint64 signer)
        private
        pure
    {
        out[slot] = Cell({kind: 1, keyA: signer, keyB: 0});
        out[slot + 1] = Cell({kind: 13, keyA: signer, keyB: 0});
    }

    /// @notice **The cells an action writes**, mirroring
    ///         `Authority.Action.writeCellsAt`.
    ///
    /// @dev    A verifier re-derives this list and rejects a bundle
    ///         naming different cells.  Without it a responder could
    ///         omit a write and fold to a root where that cell never
    ///         moved — which the corpus's `writeSetGoldens` column pins
    ///         per variant, with the ACTUAL field bytes, so a
    ///         field-offset slip fails there rather than being reasoned
    ///         about.  Offsets are where a mirror goes silently wrong:
    ///         the layouts are big-endian with mixed widths
    ///         (`uint64BE` identifiers, `uint256BE` amounts), so a
    ///         one-field slip still decodes to a plausible actor id.
    ///
    /// @param  poster  whoever posted the action.  Its budget leads the set,
    ///         and the balances follow it.
    /// @param  nextWdIdPre the proven `.bridgeNextWdId` pre-value; the
    ///         ONLY variant that uses it is `withdraw`, whose pending
    ///         cell it keys — the one place a verifier reads a cell to
    ///         learn WHICH cell to write.
    function deriveWriteSet(
        uint8 actionKind,
        bytes calldata fields,
        uint64 signer,
        uint64 poster,
        uint256 nextWdIdPre
    ) internal pure returns (Cell[] memory out) {
        // Balance cells are kind 0; registry 2; localPolicy 3;
        // bridgeConsumed 4; bridgePending 5; bridgeNextWdId 6.
        if (actionKind == 0) {                          // transfer
            _need(actionKind, fields, 56);
            out = new Cell[](5);
            uint64 r = _fieldUint64(fields, 0);
            out[1] = Cell({kind: 0, keyA: r, keyB: _fieldUint64(fields, 8)});
            out[2] = Cell({kind: 0, keyA: r, keyB: _fieldUint64(fields, 16)});
            _appendUniform(out, 3, signer);
        } else if (actionKind == 4) {
            // replaceKey: `actor || key-bytes`.
            _need(actionKind, fields, 8);
            out = new Cell[](4);
            out[1] = Cell({kind: 2, keyA: _fieldUint64(fields, 0), keyB: 0});
            _appendUniform(out, 2, signer);
        } else if (actionKind == 15 || actionKind == 16) {
            // declareLocalPolicy / revokeLocalPolicy: the SIGNER's cell.
            out = new Cell[](4);
            out[1] = Cell({kind: 3, keyA: signer, keyB: 0});
            _appendUniform(out, 2, signer);
        } else if (actionKind == 13) {                  // deposit
            _need(actionKind, fields, 56);
            out = new Cell[](5);
            out[1] = Cell({
                kind: 0, keyA: _fieldUint64(fields, 0), keyB: _fieldUint64(fields, 8)});
            _appendUniform(out, 2, signer);
            // depositId sits AFTER the 32-byte amount, at 48.
            out[4] = Cell({kind: 4, keyA: _fieldUint64(fields, 48), keyB: 0});
        } else if (actionKind == 14) {                  // withdraw
            _need(actionKind, fields, 100);
            out = new Cell[](6);
            out[1] = Cell({
                kind: 0, keyA: _fieldUint64(fields, 0), keyB: _fieldUint64(fields, 8)});
            _appendUniform(out, 2, signer);
            out[4] = Cell({kind: 6, keyA: 0, keyB: 0});
            // The state-keyed cell: `Action.writeCells` cannot name it,
            // which is why `Action.stateWriteCells` exists.
            out[5] = Cell({kind: 5, keyA: nextWdIdPre, keyB: 0});
        } else if (actionKind == 19) {                  // depositWithFee
            // recipient @0, userAmount @8, poolAmount @40, depositId
            // @72, seedAmount @80.  The balance cells LEAD the set, so
            // the plan's slots 0..2 are the three chained credits.
            _need(actionKind, fields, 112);
            out = new Cell[](8);
            uint64 recipient = _fieldUint64(fields, 0);
            out[1] = Cell({kind: 0, keyA: 0, keyB: recipient});
            out[2] = Cell({kind: 0, keyA: 0, keyB: GAS_POOL_ACTOR});
            out[3] = Cell({kind: 0, keyA: 0, keyB: AMM_RESERVE_ACTOR});
            out[4] = Cell({kind: 4, keyA: _fieldUint64(fields, 72), keyB: 0});
            _appendUniform(out, 5, signer);
            out[7] = Cell({kind: 13, keyA: recipient, keyB: 0});
        } else if (actionKind == 20) {                  // topUpActionBudget
            // recipient @0, units @8.  The signer pays the gas pool.
            _need(actionKind, fields, 16);
            out = new Cell[](6);
            out[1] = Cell({kind: 0, keyA: 0, keyB: signer});
            out[2] = Cell({kind: 0, keyA: 0, keyB: GAS_POOL_ACTOR});
            _appendUniform(out, 3, signer);
            out[5] = Cell({kind: 13, keyA: _fieldUint64(fields, 0), keyB: 0});
        } else if (actionKind == 32) {                  // sellBudget
            // units @0.  The gas pool pays the signer.
            _need(actionKind, fields, 8);
            out = new Cell[](5);
            out[1] = Cell({kind: 0, keyA: 0, keyB: GAS_POOL_ACTOR});
            out[2] = Cell({kind: 0, keyA: 0, keyB: signer});
            _appendUniform(out, 3, signer);
        } else if (isSwapAction(actionKind)) {
            // SwapOrder: round @0, resource paid in @8, amounts.
            // SwapSettle: round @0, resource paid in @8, account @16, amount.
            bool isOrder = actionKind == 33;
            _need(actionKind, fields, isOrder ? 80 : 56);
            out = new Cell[](8);
            uint64 from = _fieldUint64(fields, 8);
            uint64 account = isOrder ? signer : _fieldUint64(fields, 16);
            (out[1], out[2]) = isOrder
                ? _payment(from, account, AMM_RESERVE_ACTOR)
                : _payment(_paidIn(from), AMM_RESERVE_ACTOR, account);
            _swapRecords(out, _fieldUint64(fields, 0), from, account);
            _appendUniform(out, 6, signer);
        } else if (isRoomAction(actionKind)) {
            out = _roomWrites(actionKind, fields, signer);
        } else if (isDealAction(actionKind)) {
            out = _dealWrites(actionKind, fields, signer);
        } else if (isAgentAction(actionKind)) {
            out = _agentWrites(actionKind, fields, signer);
        } else {
            revert UnknownActionKind(actionKind);
        }
        out[0] = Cell({kind: CELL_BUDGET, keyA: poster, keyB: 0});
    }

    /// @notice The cells a step opens without writing them, for admission.
    ///
    /// @dev    Those are the signer's key and policy, the policy of an
    ///         actor whose budget somebody else tops up, and what the rules of
    ///         rooms and swap rounds look at.  Mirrors Lean's
    ///         `Action.readCells`.  An entry may repeat a write or
    ///         another read (a key rotation's own registry cell, a top-up
    ///         for oneself); the frontier is their union.
    function deriveReadSet(uint8 actionKind, bytes calldata fields, uint64 signer)
        internal
        pure
        returns (Cell[] memory out)
    {
        // The enactment of a deal: its terms name a pool.
        bool isDeal = actionKind == 31 && RoomFields.isDeal(fields);
        out = new Cell[](
            actionKind == 28 ? 4
                : actionKind == 20 || actionKind == 29 || actionKind == 30 || actionKind == 33
                    || actionKind == 37 || actionKind == 40 || isDeal
                    || (actionKind >= 43 && actionKind <= 46) ? 3 : 2
        );
        out[0] = Cell({kind: 2, keyA: signer, keyB: 0});
        out[1] = Cell({kind: 3, keyA: signer, keyB: 0});
        if (actionKind == 20) {
            _need(actionKind, fields, 16);
            out[2] = Cell({kind: 3, keyA: _fieldUint64(fields, 0), keyB: 0});
        } else if (actionKind == 33) {
            // An order that starts a round looks at both of the reserve's
            // balances.
            _need(actionKind, fields, 80);
            out[2] = Cell({
                kind: 0, keyA: _paidIn(_fieldUint64(fields, 8)), keyB: AMM_RESERVE_ACTOR});
        } else if (actionKind >= 28 && actionKind <= 30) {
            // propose reads the room and the signer's role; a vote the
            // role; a cancellation the room.
            (uint64 room,) = CBEDecode.readUint(fields, 0);
            if (actionKind != 30) out[2] = Cell({kind: 16, keyA: room, keyB: signer});
            if (actionKind != 29) out[out.length - 1] = Cell({kind: 15, keyA: room, keyB: 0});
        } else if (actionKind == 40) {
            // A ballot looks at its juror's place.
            uint256 pool = _cbeUint(fields, 18);
            out[2] = Cell({kind: CELL_DEAL + 1, keyA: pool << 64 | _cbeUint(fields, 45), keyB: 0});
        } else if (actionKind == 37 || isDeal) {
            // A new deal looks at the pool that its terms name.
            uint64 pool = DealSteps.poolOf(fields[isDeal ? RoomFields.TERMS_AT : 9:]);
            out[2] = Cell({kind: CELL_DEAL, keyA: pool, keyB: 0});
        } else if (actionKind == 44) {
            // A trade is an order.
            out[2] = Cell({kind: 0, keyA: _paidIn(_cbeUint(fields, 18)), keyB: AMM_RESERVE_ACTOR});
        } else if (out.length == 3) {
            // A payment looks at its agent, a pause at the room's steward,
            // and a share at the member's role.
            out[2] = Cell({
                kind: actionKind == 43 ? CELL_LAW : actionKind == 45 ? CELL_ROOM : CELL_ROOM + 1,
                keyA: _cbeUint(fields, 0),
                keyB: actionKind == 46 ? _cbeUint(fields, 9) : 0
            });
        }
    }

    /// @dev The records that an order writes, and a settlement: the pool, the
    ///      round and the order.  They follow the two balances.
    function _swapRecords(Cell[] memory out, uint256 number, uint64 from, uint64 account)
        private
        pure
    {
        out[3] = Cell({kind: CELL_SWAP, keyA: 0, keyB: 0});
        out[4] = Cell({kind: CELL_SWAP + 1, keyA: number, keyB: 0});
        out[5] = Cell({kind: CELL_SWAP + 2, keyA: number << 64 | from, keyB: account});
    }

    /// @dev What an action of a room's agent writes, or a payment to its
    ///      members.  Mirrors `FaultProof.AgentAction.writeCells`: the
    ///      balances of its payment, a trade's order, and then the records
    ///      of its law.  Its fields are the ledger's own encoding.  The first
    ///      place is the caller's.
    function _agentWrites(uint8 actionKind, bytes calldata fields, uint64 signer)
        private
        pure
        returns (Cell[] memory out)
    {
        uint256 room = _cbeUint(fields, 0);
        out = new Cell[](actionKind == 44 ? 9 : actionKind == 45 ? 4 : actionKind == 46 ? 7 : 6);
        uint256 law = 3;
        if (actionKind == 45) {
            law = 1;
        } else {
            (uint64 resource, uint64 payer, uint64 payee) = parties(actionKind, fields);
            (out[1], out[2]) = _payment(resource, payer, payee);
            if (actionKind == 44) {
                _swapRecords(out, _cbeUint(fields, 9), resource, payer);
                law = 6;
            }
        }
        out[law] = actionKind == 43
            ? Cell({kind: CELL_LAW + 1, keyA: room << 64 | _cbeUint(fields, 9), keyB: 0})
            : Cell({kind: actionKind < 46 ? CELL_LAW : CELL_LAW + 2, keyA: room, keyB: 0});
        if (actionKind == 46) {
            out[4] = Cell({kind: CELL_LAW + 3, keyA: room, keyB: _cbeUint(fields, 9)});
        }
        _appendUniform(out, out.length - 2, signer);
    }

    /// @dev The resource an order that pays in `from` is paid in.  Mirrors
    ///      `Swaps.paidIn`.
    function _paidIn(uint64 from) private pure returns (uint64) {
        return from == 0 ? 1 : 0;
    }

    /// @dev What a room action writes.  Mirrors
    ///      `FaultProof.RoomAction.writeCells`: rooms are kind 15, roles
    ///      16, proposals 17 and votes 18.  Its fields are the ledger's own
    ///      encoding, not packed.  The first place is the caller's.
    function _roomWrites(uint8 actionKind, bytes calldata fields, uint64 signer)
        private
        pure
        returns (Cell[] memory out)
    {
        (uint64 room, uint256 offset) = CBEDecode.readUint(fields, 0);
        Cell memory roomCell = Cell({kind: 15, keyA: room, keyB: 0});
        if (actionKind == 26) {                         // openRoom
            out = new Cell[](4);
            out[1] = roomCell;
            _appendUniform(out, 2, signer);
            return out;
        }
        // The account, or the proposal's number.
        (uint64 second,) = CBEDecode.readUint(fields, offset);
        if (actionKind == 27) {                         // setRole
            out = new Cell[](5);
            out[1] = roomCell;
            out[2] = Cell({kind: 16, keyA: room, keyB: second});
            _appendUniform(out, 3, signer);
            return out;
        }
        uint256 number = uint256(room) << 64 | second;
        Cell memory proposal = Cell({kind: 17, keyA: number, keyB: 0});
        if (actionKind == 28 || actionKind == 30) {     // propose, cancelProposal
            out = new Cell[](4);
            out[1] = proposal;
            _appendUniform(out, 2, signer);
        } else if (actionKind == 29) {                  // castVote
            out = new Cell[](5);
            out[1] = proposal;
            out[2] = Cell({kind: 18, keyA: number, keyB: signer});
            _appendUniform(out, 3, signer);
        } else if (isPayment(actionKind, fields)) {
            // enact: a payment, a deal, or what is set aside for the members
            uint64 effect = _cbeUint(fields, RoomFields.EFFECT_AT);
            out = new Cell[](effect == RoomFields.PAYOUT ? 6 : 7);
            (uint64 resource, uint64 payer, uint64 payee) = parties(actionKind, fields);
            (out[1], out[2]) = _payment(resource, payer, payee);
            out[3] = proposal;
            if (effect == RoomFields.DEAL) {
                out[4] = Cell({kind: CELL_DEAL + 3, keyA: uint256(payer) << 64 | second, keyB: 0});
            } else if (effect == RoomFields.SHARES) {
                out[4] = Cell({kind: CELL_LAW + 2, keyA: room, keyB: 0});
            }
            _appendUniform(out, out.length - 2, signer);
        } else {                                        // enact: the room itself, its agent or a budget
            uint64 effect = _cbeUint(fields, RoomFields.EFFECT_AT);
            out = new Cell[](5);
            (out[1], out[2]) = effect == RoomFields.AGENT
                ? (proposal, Cell({kind: CELL_LAW, keyA: room, keyB: 0}))
                : effect == RoomFields.ALLOWANCE
                    ? (
                        proposal,
                        Cell({
                            kind: CELL_LAW + 1,
                            keyA: uint256(room) << 64 | _cbeUint(fields, RoomFields.TERMS_AT),
                            keyB: 0
                        })
                    )
                    : (roomCell, proposal);
            _appendUniform(out, 3, signer);
        }
    }

    /// @dev What a deal action writes.  Mirrors
    ///      `FaultProof.DealAction.writeCells`: the balances of its payment,
    ///      whoever pays first, and then its deal cells.  Its fields are the
    ///      ledger's own encoding.  The first place is the caller's.
    function _dealWrites(uint8 actionKind, bytes calldata fields, uint64 signer)
        private
        pure
        returns (Cell[] memory out)
    {
        uint256 first = _cbeUint(fields, 0);
        if (actionKind <= 36) {                         // openPool, setPlace
            out = new Cell[](actionKind == 35 ? 4 : 5);
            out[1] = Cell({kind: CELL_DEAL, keyA: first, keyB: 0});
            if (actionKind == 36) {
                out[2] = Cell({
                    kind: CELL_DEAL + 1, keyA: first << 64 | _cbeUint(fields, 9), keyB: 0});
            }
            _appendUniform(out, out.length - 2, signer);
            return out;
        }
        uint256 pays;
        if (actionKind == 37) {                         // openDeal
            // The signer's count, and the deal of the payer the terms name.
            out = new Cell[](7);
            (out[1], out[2]) = _payment(_cbeUint(fields, 50), signer, COURT_ACTOR);
            out[3] = Cell({kind: CELL_DEAL + 2, keyA: signer, keyB: 0});
            out[4] = Cell({
                kind: CELL_DEAL + 3, keyA: uint256(_cbeUint(fields, 59)) << 64 | first, keyB: 0});
            _appendUniform(out, 5, signer);
            return out;
        }
        uint256 deal = first << 64 | _cbeUint(fields, 9);
        if (actionKind == 38) {                         // accept
            out = new Cell[](4);
        } else if (actionKind == 42) {                  // close
            out = new Cell[](8);
            uint64 r = _cbeUint(fields, 18);
            // The first field is eight bytes.
            // forge-lint: disable-next-line(unsafe-typecast)
            (out[1], out[2]) = _payment(r, COURT_ACTOR, uint64(first));
            out[3] = Cell({kind: 0, keyA: r, keyB: _cbeUint(fields, 27)});
            out[4] = Cell({kind: 0, keyA: r, keyB: _cbeUint(fields, 36)});
            pays = 4;
        } else {                                        // offer, ballot, appeal
            bool isBallot = actionKind == 40;
            out = new Cell[](isBallot ? 7 : 6);
            uint64 r = _cbeUint(fields, isBallot ? 81 : actionKind == 39 ? 92 : 18);
            (out[1], out[2]) = isBallot
                ? _payment(r, COURT_ACTOR, signer) : _payment(r, signer, COURT_ACTOR);
            pays = 2;
        }
        out[pays + 1] = Cell({kind: CELL_DEAL + 3, keyA: deal, keyB: 0});
        if (actionKind == 40) {
            out[pays + 2] = Cell({kind: CELL_DEAL + 4, keyA: deal, keyB: signer});
        }
        _appendUniform(out, out.length - 2, signer);
    }

    /// @notice The draw a ballot names: its period, and what was drawn.
    /// @param  fields the ballot's fields, which `SlotReader` wrote.
    /// @return period the period.
    /// @return random what it says L1 drew, less all but the lowest 8 bytes.
    function namedDraw(bytes memory fields) internal pure returns (uint64 period, uint64 random) {
        // Each is eight bytes after a tag.
        // forge-lint: disable-next-line(unsafe-typecast)
        period = uint64(_readLittleEndian(fields, 55));
        // forge-lint: disable-next-line(unsafe-typecast)
        random = uint64(_readLittleEndian(fields, 64));
    }

    /// @dev The balances of who pays and who is paid.
    function _payment(uint64 resource, uint64 payer, uint64 payee)
        private
        pure
        returns (Cell memory, Cell memory)
    {
        return (Cell({kind: 0, keyA: resource, keyB: payer}),
            Cell({kind: 0, keyA: resource, keyB: payee}));
    }

    /// @dev The number at `offset` in fields that are the ledger's encoding.
    function _cbeUint(bytes calldata fields, uint256 offset) private pure returns (uint64 value) {
        (value,) = CBEDecode.readUint(fields, offset);
    }

    /// @notice Whether an action makes a payment that a room voted for: the
    ///         enactment of a payout, a deal or shares, or an action of its
    ///         agent or to its members that moves money.
    /// @param  actionKind the action's kind.
    /// @param  fields its fields.
    /// @return whether it does.
    function isPayment(uint8 actionKind, bytes calldata fields) internal pure returns (bool) {
        if (actionKind != 31) return isAgentAction(actionKind) && actionKind != 45;
        uint64 effect = _cbeUint(fields, RoomFields.EFFECT_AT);
        return effect == RoomFields.PAYOUT || effect == RoomFields.DEAL
            || effect == RoomFields.SHARES;
    }

    /// @notice Who pays and who is paid by an action `isPayment` accepts.
    /// @param  actionKind the action's kind.
    /// @param  fields its fields.
    /// @return resource what is paid.
    /// @return payer    the account that pays, which is the room's.
    /// @return payee    the account paid.
    function parties(uint8 actionKind, bytes calldata fields)
        internal
        pure
        returns (uint64 resource, uint64 payer, uint64 payee)
    {
        uint64 room = _cbeUint(fields, 0);
        // What is set aside for the members pays them, and returns.
        payer = actionKind >= 46 ? RoomFields.setAsideOf(room) : RoomFields.treasuryOf(room);
        if (actionKind != 31) {
            resource = _cbeUint(fields, actionKind == 47 ? 9 : 18);
            payee = actionKind == 43 ? _cbeUint(fields, 27)
                : actionKind == 44 ? AMM_RESERVE_ACTOR
                : actionKind == 46 ? _cbeUint(fields, 9) : RoomFields.treasuryOf(room);
        } else if (RoomFields.isDeal(fields)) {
            (resource,) = DealSteps.opening(fields[RoomFields.TERMS_AT:]);
            payee = COURT_ACTOR;
        } else {
            resource = _cbeUint(fields, 27);
            payee = _cbeUint(fields, RoomFields.EFFECT_AT) == RoomFields.SHARES
                ? RoomFields.setAsideOf(room) : _cbeUint(fields, 36);
        }
    }

    /// @notice How much an action `isPayment` accepts pays.
    /// @param  actionKind the action's kind.
    /// @param  fields its fields.
    /// @return amount how much; 0, which no payment moves, where shares come
    ///         to more than an amount.
    function paidAmount(uint8 actionKind, bytes calldata fields)
        internal
        pure
        returns (uint256 amount)
    {
        if (actionKind == 31) {
            uint64 effect = _cbeUint(fields, RoomFields.EFFECT_AT);
            if (effect == RoomFields.DEAL) {
                (, amount) = DealSteps.opening(fields[RoomFields.TERMS_AT:]);
                return amount;
            }
            if (effect == RoomFields.SHARES) {
                (amount,) = CBEDecode.readAmount(fields, 36);
                return product(amount, _cbeUint(fields, 69));
            }
            (amount,) = CBEDecode.readAmount(fields, 45);
            return amount;
        }
        (amount,) = CBEDecode.readAmount(
            fields, actionKind == 43 ? 36 : actionKind == 47 ? 18 : 27);
    }

    /// @notice `each * count`, or 0 where a word does not hold it.
    function product(uint256 each, uint256 count) internal pure returns (uint256 total) {
        unchecked {
            total = each * count;
            if (count != 0 && total / count != each) total = 0;
        }
    }

    /// @dev Length guard, extracted so each arm reads as one line.
    function _need(uint8 actionKind, bytes calldata fields, uint256 n)
        private
        pure
    {
        if (fields.length < n) revert ActionFieldsTooShort(actionKind, fields.length);
    }

    /* ---------------------------------------------------------- */
    /* Canonical absence                                          */
    /* ---------------------------------------------------------- */

    /// @notice The value a cell reads as when the state holds no entry
    ///         for it.  Mirrors `FaultProof.canonicalAbsentValue`.
    ///
    /// @dev    The last primitive the fold needs, and it is not
    ///         cosmetic: `stateCellEntries` DROPS canonically-absent
    ///         cells, so "value is canonically absent" and "key is
    ///         absent from the tree" are the same condition.  A cell at
    ///         this value has an EMPTY sub-tree beneath its key, so its
    ///         leaf is the canonical empty one rather than a hash of
    ///         the preimage — which is what makes an absent cell
    ///         openable at all, and a step crediting a fresh actor
    ///         opens one on its first line.
    ///
    ///         Without the check, `setBalance s r a 0` and "no entry
    ///         for `a`" would be indistinguishable to the verifier
    ///         while producing different leaves, and the fold would
    ///         reach a root the sequencer never published.
    ///
    /// @param  cellKind the cell-kind discriminator (0..30, less the holes 7 to 12 and 14).
    /// @return the canonical absent bytes for that kind.
    function canonicalAbsentValue(uint8 cellKind)
        internal
        pure
        returns (bytes memory)
    {
        // Balances ride the amount head; nonces, the withdrawal counter
        // and budgets the uint head.
        if (cellKind == 0) return CBEEncode.amountValue(0);
        if (cellKind == 1 || cellKind == 6 || cellKind == 13) return CBEEncode.uintValue(0);
        // Registry, local policy, the two bridge records and the
        // records of rooms, swaps, deals and agents read as genuinely EMPTY when absent — which is why their present
        // values go through the byte-string encoder, whose 9-byte head
        // is there even for a zero-length payload.  Without that a
        // registration with the empty key would be indistinguishable
        // from an absent one, and registration is an admissibility
        // gate.
        if ((cellKind >= 2 && cellKind <= 5) || (cellKind >= 15 && cellKind <= 30)) {
            return "";
        }
        revert UnknownCellKind(cellKind);
    }

    /// @notice Whether a cell value is the canonical absent one.
    /// @dev    The predicate the leaf branch turns on.
    function isCanonicallyAbsent(uint8 cellKind, bytes memory value)
        internal
        pure
        returns (bool)
    {
        return keccak256(value) == keccak256(canonicalAbsentValue(cellKind));
    }

    /// @notice A cell's key in the state tree: Lean's `smtCellKey`.
    ///
    /// @dev    **Callers derive the key, never accept one.**  An opening
    ///         speaks about the leaf its key names, so a supplied key
    ///         would let the opening of one cell pass for another's.
    ///
    ///         The pre-image is Lean's `cellKeyPreimageOf`: 65 bytes,
    ///         `kind (1) ‖ keyA (32, BE) ‖ keyB (32, BE)`.  It is hashed
    ///         rather than packed because Lean's deposit and withdrawal
    ///         ids are unbounded naturals.
    ///
    /// @param  cellKind the cell-kind discriminator (0..30, less the holes 7 to 12 and 14).
    /// @param  keyA     resource / actor / deposit id / withdrawal id;
    ///                  0 for the singletons.
    /// @param  keyB     the actor of a balance cell; 0 otherwise.
    function cellKey(uint8 cellKind, uint256 keyA, uint256 keyB)
        internal
        pure
        returns (bytes32)
    {
        return keccak256(abi.encodePacked(cellKind, keyA, keyB));
    }

    /// @notice A cell's hash in the state tree: the empty hash where the
    ///         value is the canonical absent one, else its leaf.
    ///         Mirrors Lean's `openedHash` of `openedAt`.
    function cellLeaf(uint8 cellKind, bytes32 key, bytes memory value)
        internal
        pure
        returns (bytes32)
    {
        if (isCanonicallyAbsent(cellKind, value)) return bytes32(0);
        return SmtMultiVerifier.leafHash(key, keccak256(value));
    }
}
