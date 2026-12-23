// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {AmmMath} from "./AmmMath.sol";
import {CBEDecode} from "./CBEDecode.sol";
import {CBEEncode} from "./CBEEncode.sol";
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
    /// @notice Whether the swap pool is off.
    uint8 internal constant CELL_AMM_DISABLED = 12;
    /// @notice An account's budget.
    uint8 internal constant CELL_BUDGET = 13;
    /// @notice What an action costs.  Every step reads it and none moves it.
    uint8 internal constant CELL_ACTION_COST = 14;
    /// @notice The first of the four room cell kinds, a room; then a
    ///         role, a proposal and a vote.
    uint8 internal constant CELL_ROOM = 15;

    /// @notice The first room action kind.
    uint8 internal constant FIRST_ROOM_ACTION = 26;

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

    /// @notice A cell value did not decode as the shape its kind
    ///         requires.
    /// @dev    Fail-closed, and deliberately not a default: a nonce
    ///         defaulting to zero is a replay, and an action cost
    ///         defaulting to zero is free actions.
    error MalformedCellValue();

    /// @notice The bridge actor, exempt from the action cost.
    ///         Mirrors `LegalKernel.Bridge.bridgeActor`.
    uint64 internal constant BRIDGE_ACTOR = 0;

    /// @notice The gas pool actor, which every budget purchase pays.
    ///         Mirrors `LegalKernel.Bridge.gasPoolActor`.
    uint64 internal constant GAS_POOL_ACTOR = 1;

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
    ///         a budget or the action cost.
    /// @dev    The residual must be EMPTY: a cell holds exactly one
    ///         encoded value, so trailing bytes mean the responder
    ///         appended something, and accepting them would let two
    ///         distinct bundles derive the same write.
    function decodeCounter(bytes memory value) internal pure returns (uint256) {
        if (value.length != CBE_UINT_LEN) revert MalformedCellValue();
        if (uint8(value[0]) != CBEEncode.CBE_TAG_UINT) revert MalformedCellValue();
        return uint64(_readLittleEndian(value, 1));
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

    /// @notice What a step charges its signer, and whether the signer has it.
    /// @dev    Mirrors `Authority.nextBudgets`: the bridge pays nothing, nor
    ///         does a queued action, and the credit counts before the charge.
    /// @param  costValue       the action cost's cell value.
    /// @param  signerValue     the signer's budget cell value.
    /// @param  signer          the action's signer.
    /// @param  queued          whether it came through the L1 inbox.
    /// @param  creditRecipient the actor the action buys budget for.
    /// @param  creditUnits     the units it buys.
    /// @return pays whether the signer can pay.
    /// @return cost what the step costs.
    function charge(
        bytes memory costValue,
        bytes memory signerValue,
        uint64 signer,
        bool queued,
        uint64 creditRecipient,
        uint256 creditUnits
    ) internal pure returns (bool pays, uint256 cost) {
        cost = decodeCounter(costValue);
        if (queued || signer == BRIDGE_ACTOR) cost = 0;
        pays = decodeCounter(signerValue)
            + (creditRecipient == signer ? creditUnits : 0) >= cost;
    }

    /// @notice An actor's budget after a step: what the action credits
    ///         it, less what the action charges it.
    ///
    /// @dev    Mirrors `VerifierWrites.deriveBudgetCellValue`.  Three
    ///         cells, each load-bearing: the action cost, the signer's
    ///         budget and the target's own.  A signer who cannot pay
    ///         leaves EVERY budget as it was, so a derivation reading
    ///         the target's cell alone would credit a recipient on a
    ///         step nobody paid for.  The credit counts first, so a
    ///         purchase can pay for itself.
    ///
    ///         The caller has checked that the credit fits the cell
    ///         (`Authority.budgetCreditFits`), so nothing here wraps.
    ///
    /// @param  queued          whether the action came through the L1 inbox.
    /// @param  creditRecipient the actor the action buys budget for;
    ///         ignored when `creditUnits` is zero.
    /// @param  creditUnits     the units it buys.
    function deriveBudgetCellValue(
        bytes memory costValue,
        bytes memory signerValue,
        bytes memory targetValue,
        uint64 signer,
        bool queued,
        uint64 target,
        uint64 creditRecipient,
        uint256 creditUnits
    ) internal pure returns (bytes memory) {
        (bool pays, uint256 cost) =
            charge(costValue, signerValue, signer, queued, creditRecipient, creditUnits);
        uint256 post = decodeCounter(targetValue);
        if (pays) {
            if (target == creditRecipient) post += creditUnits;
            if (target == signer) post -= cost;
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

    /// @notice `mint` / `reward`: credit under a positivity check.
    /// @dev    One function for both because the two laws have the
    ///         same cell effect; they differ in conservation
    ///         classification, which is not an L1 concern.
    function deriveCreditBalance(uint256 bal, uint256 amount)
        internal
        pure
        returns (bool applies, uint256 newBal)
    {
        applies = amount > 0 && creditFits(bal, amount);
        newBal = applies ? bal + amount : bal;
    }

    /// @notice `burn` / `withdraw`: debit under a sufficiency check.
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
    ///         bridge gate (the consumed-deposit cell, the attested
    ///         receipt), not by the kernel transition, so
    ///         `Laws.deposit.pre` carries no `amount > 0` — it was
    ///         literally `True` until the C-3 ceiling landed.  Separate
    ///         from `deriveCreditBalance` for exactly that reason:
    ///         reusing the positivity-guarded one would silently no-op
    ///         a legitimate zero deposit.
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

    /// @notice `reclaimAmmReserves`: the post-disable exact sweep.
    /// @dev    The precondition is an EQUALITY (`balance == amount`),
    ///         not a sufficiency, so a partial reclaim is a no-op.
    function deriveReclaimBalances(
        uint256 reserveBal,
        uint256 poolBal,
        uint64 reserveActor,
        uint64 poolActor,
        uint256 amount
    ) internal pure returns (bool applies, uint256 newReserve, uint256 newPool) {
        // `reserveActor != poolActor` is a precondition conjunct, so
        // the credit reads the pool's own pre-value.
        if (reserveBal == amount && reserveActor != poolActor && amount > 0
                && creditFits(poolBal, amount)) {
            return (true, 0, poolBal + amount);
        }
        return (false, reserveBal, poolBal);
    }

    /// @notice `reserveSwap` (Workstream SB): the user-facing L2
    ///         constant-product swap — the four-cell variant.  The
    ///         quote is RE-DERIVED from the two proven reserve
    ///         pre-values at the fixed `AmmMath.SWAP_FEE_BPS`, exactly
    ///         the computation Lean's `Laws.reserveQuote` performs
    ///         over the pre-state.
    ///
    /// @dev    Mirrors `FaultProof.deriveReserveSwapBalances`.  Every
    ///         conjunct of the law's precondition is EVALUATED, never
    ///         asserted — a failing one leaves all four cells at their
    ///         pre-values, because a revert is not a verdict.  That
    ///         includes the quote's own uint256 DOMAIN: Lean computes
    ///         in `Nat`, so its law carries the
    ///         `reserveQuoteDomainBounded` conjunct bounding the
    ///         constant-product numerator and denominator below
    ///         `2^256`; this mirror evaluates those bounds wrap-free
    ///         BEFORE touching
    ///         checked arithmetic, so an out-of-domain swap is the
    ///         same no-op on both stacks.
    ///
    /// @param  preUserFrom the user's pre-value at `fromResource`.
    /// @param  preResFrom  the reserve's pre-value at `fromResource`.
    /// @param  preResTo    the reserve's pre-value at `toResource`.
    /// @param  preUserTo   the user's pre-value at `toResource`.
    function deriveReserveSwapBalances(
        uint256 preUserFrom,
        uint256 preResFrom,
        uint256 preResTo,
        uint256 preUserTo,
        uint64 fromResource,
        uint64 toResource,
        uint64 user,
        uint64 reserveActor,
        uint256 amountIn,
        uint256 minAmountOut
    )
        internal
        pure
        returns (
            bool applies,
            uint256 newUserFrom,
            uint256 newResFrom,
            uint256 newResTo,
            uint256 newUserTo
        )
    {
        // The q-free conjuncts, including the two domain bounds —
        // checked first so the quote below cannot revert.
        applies = amountIn > 0 && fromResource != toResource
            && user != reserveActor && preUserFrom >= amountIn
            // The minimum-liquidity floor's two ENTRY legs.  The
            // post-swap leg needs the quote and so is checked below.
            && preResFrom >= AmmMath.MINIMUM_LIQUIDITY
            && preResTo >= AmmMath.MINIMUM_LIQUIDITY
            && creditFits(preResFrom, amountIn)
            && _reserveSwapDomainOk(amountIn, preResFrom, preResTo);
        if (!applies) return (false, preUserFrom, preResFrom, preResTo, preUserTo);
        // In-domain: every intermediate below fits uint256, so checked
        // arithmetic cannot revert (and `getAmountOut`'s own guards —
        // positive input, live reserves, fee < 100% — are established).
        uint256 q = AmmMath.getAmountOut(
            amountIn, preResFrom, preResTo, AmmMath.SWAP_FEE_BPS);
        // The slippage floor (`max 1 minAmountOut <= q` — never a
        // zero output) and the user-credit ceiling.
        if ((minAmountOut > 1 ? minAmountOut : 1) > q
                || !creditFits(preUserTo, q)
                // The floor's POST-swap leg: the output reserve must
                // still clear it once the quote is deducted.  `q <
                // preResTo` strictly, so the subtraction is safe here.
                || preResTo - q < AmmMath.MINIMUM_LIQUIDITY) {
            return (false, preUserFrom, preResFrom, preResTo, preUserTo);
        }
        // The four writes, in the law's order.  `q < preResTo`
        // strictly (the no-drain guarantee of `getAmountOut`), so the
        // reserve debit cannot underflow.
        return (
            true,
            preUserFrom - amountIn,
            preResFrom + amountIn,
            preResTo - q,
            preUserTo + q
        );
    }

    /// @dev The `reserveQuoteDomainBounded` mirror: the constant-
    ///      product numerator `amountIn × (10⁴ − fee) × reserveOut`
    ///      and denominator `reserveIn × 10⁴ + amountIn × (10⁴ − fee)`
    ///      both fit a uint256, evaluated wrap-free.
    ///
    ///      Exactly equivalent to the Lean conjunct WITHIN the law's
    ///      conjunction: the divide-back checks are blind to a zero
    ///      operand, but `amountIn > 0`, `reserveIn > 0` and
    ///      `reserveOut > 0` are conjuncts of the same precondition,
    ///      so the two evaluations cannot disagree on any input the
    ///      rest of the conjunction admits.
    function _reserveSwapDomainOk(
        uint256 amountIn,
        uint256 reserveIn,
        uint256 reserveOut
    ) private pure returns (bool ok) {
        unchecked {
            uint256 w = AmmMath.BPS_DENOMINATOR - AmmMath.SWAP_FEE_BPS;
            uint256 aiw = amountIn * w;
            bool aiwFits = amountIn == 0 || aiw / amountIn == w;
            uint256 num = aiw * reserveOut;
            bool numFits = aiwFits && (aiw == 0 || num / aiw == reserveOut);
            uint256 ri = reserveIn * AmmMath.BPS_DENOMINATOR;
            bool riFits =
                reserveIn == 0 || ri / reserveIn == AmmMath.BPS_DENOMINATOR;
            uint256 den = ri + aiw;
            ok = numFits && riFits && den >= ri;
        }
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

    /// @notice `replaceKey` / `registerIdentity`'s registry write, from
    ///         the action fields.
    ///
    /// @dev    The key is the fields' TAIL, after the 8-byte actor id
    ///         (`registry_key_is_action_fields_tail`), so this is
    ///         `CBEEncode.bytesValue` over a calldata slice — no key
    ///         encoder either.  The byte-string head keeps a
    ///         registration with the empty key distinct from an absent
    ///         one.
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
    ///         uint l2LogIndex || uint wdId`.  The recipient rides the
    ///         byte-string encoder, not a raw 20-byte splat.
    ///
    ///         `wdId` is the leaf's own claim about which key it
    ///         occupies, and `KnomosisBridge.withdrawWithProof` binds a
    ///         submitted proof's index to it.  It is APPENDED rather
    ///         than prepended so every preceding field keeps its
    ///         offset — the decoders read sequentially, so position
    ///         costs nothing, and a layout change that moved existing
    ///         fields would be a second consensus change riding along
    ///         with this one.
    ///
    /// @param  wdId the withdrawal id, which is also the cell key the
    ///         verifier derived this write for.
    function derivePendingCellValue(
        uint256 resource,
        bytes memory recipientL1,
        uint256 amount,
        uint256 l2LogIndex,
        uint256 wdId
    ) internal pure returns (bytes memory) {
        return bytes.concat(
            CBEEncode.uintValue(resource),
            CBEEncode.bytesValue(recipientL1),
            CBEEncode.amountValue(amount),
            CBEEncode.uintValue(l2LogIndex),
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

    /// @notice The action's write set is not derivable from the
    ///         pre-root.
    /// @dev    True only for the two bulk variants, whose set is the
    ///         actor set at a resource; `smtCellKey` hashes the cell
    ///         identity, so balance cells at one resource share no key
    ///         prefix and no subtree argument enumerates them.  A
    ///         deployment leaning on the fault proof must not authorise
    ///         them — mirrors `FaultProof.FaultProofAdjudicable`.
    error ActionNotAdjudicable(uint8 actionKind);

    /// @notice The highest frozen `Action` dispatcher index.
    uint8 internal constant MAX_ACTION_KIND = 31;

    /// @dev    One bit per kind up to `MAX_ACTION_KIND` that has no
    ///         derivable write set: the bulk pair 6 and 7, and the retired kinds
    ///         8 to 11, 17, 18 and 21 to 23.
    uint256 private constant RETIRED_OR_BULK_KINDS = 0xE60FC0;

    /// @notice Whether the fault proof can adjudicate a step of this
    ///         kind.  Mirrors `FaultProof.FaultProofAdjudicable`.
    ///
    /// @dev    A DECIDABLE predicate rather than a property implicit in
    ///         `deriveWriteSet`'s arms, so a caller can refuse before
    ///         doing any work and a deployment can express the
    ///         restriction in its `AuthorityPolicy`.
    ///
    ///         False on exactly the two bulk variants — whose write set
    ///         is the actor set at a resource, which an L1 holding only
    ///         the pre-root cannot enumerate — on the retired kinds (8
    ///         to 11, 17, 18 and 21 to 23, permanent holes the L2
    ///         decoder refuses), and on unknown kinds.
    function isAdjudicable(uint8 actionKind) internal pure returns (bool) {
        return actionKind <= MAX_ACTION_KIND && (RETIRED_OR_BULK_KINDS >> actionKind) & 1 == 0;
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
    /// @param  nextWdIdPre the proven `.bridgeNextWdId` pre-value; the
    ///         ONLY variant that uses it is `withdraw`, whose pending
    ///         cell it keys — the one place a verifier reads a cell to
    ///         learn WHICH cell to write.
    function deriveWriteSet(
        uint8 actionKind,
        bytes calldata fields,
        uint64 signer,
        uint256 nextWdIdPre
    ) internal pure returns (Cell[] memory out) {
        // Balance cells are kind 0; registry 2; localPolicy 3;
        // bridgeConsumed 4; bridgePending 5; bridgeNextWdId 6.
        if (actionKind == 0) {                          // transfer
            _need(actionKind, fields, 56);
            out = new Cell[](4);
            uint64 r = _fieldUint64(fields, 0);
            out[0] = Cell({kind: 0, keyA: r, keyB: _fieldUint64(fields, 8)});
            out[1] = Cell({kind: 0, keyA: r, keyB: _fieldUint64(fields, 16)});
            _appendUniform(out, 2, signer);
        } else if (actionKind == 1 || actionKind == 2 || actionKind == 5) {
            // mint / burn / reward: `r || actor || amount`.
            _need(actionKind, fields, 48);
            out = new Cell[](3);
            out[0] = Cell({
                kind: 0, keyA: _fieldUint64(fields, 0), keyB: _fieldUint64(fields, 8)});
            _appendUniform(out, 1, signer);
        } else if (actionKind == 4 || actionKind == 12) {
            // replaceKey / registerIdentity: `actor || key-bytes`.
            _need(actionKind, fields, 8);
            out = new Cell[](3);
            out[0] = Cell({kind: 2, keyA: _fieldUint64(fields, 0), keyB: 0});
            _appendUniform(out, 1, signer);
        } else if (actionKind == 15 || actionKind == 16) {
            // declareLocalPolicy / revokeLocalPolicy: the SIGNER's cell.
            out = new Cell[](3);
            out[0] = Cell({kind: 3, keyA: signer, keyB: 0});
            _appendUniform(out, 1, signer);
        } else if (actionKind == 13) {                  // deposit
            _need(actionKind, fields, 56);
            out = new Cell[](4);
            out[0] = Cell({
                kind: 0, keyA: _fieldUint64(fields, 0), keyB: _fieldUint64(fields, 8)});
            _appendUniform(out, 1, signer);
            // depositId sits AFTER the 32-byte amount, at 48.
            out[3] = Cell({kind: 4, keyA: _fieldUint64(fields, 48), keyB: 0});
        } else if (actionKind == 14) {                  // withdraw
            _need(actionKind, fields, 68);
            out = new Cell[](5);
            out[0] = Cell({
                kind: 0, keyA: _fieldUint64(fields, 0), keyB: _fieldUint64(fields, 8)});
            _appendUniform(out, 1, signer);
            out[3] = Cell({kind: 6, keyA: 0, keyB: 0});
            // The state-keyed cell: `Action.writeCells` cannot name it,
            // which is why `Action.stateWriteCells` exists.
            out[4] = Cell({kind: 5, keyA: nextWdIdPre, keyB: 0});
        } else if (actionKind == 19) {                  // depositWithFee
            // recipient @0, userAmount @8, poolAmount @40, depositId
            // @72, seedAmount @80.  The balance cells LEAD the set, so
            // the plan's slots 0..2 are the three chained credits.
            _need(actionKind, fields, 112);
            out = new Cell[](7);
            uint64 recipient = _fieldUint64(fields, 0);
            out[0] = Cell({kind: 0, keyA: 0, keyB: recipient});
            out[1] = Cell({kind: 0, keyA: 0, keyB: GAS_POOL_ACTOR});
            out[2] = Cell({kind: 0, keyA: 0, keyB: AMM_RESERVE_ACTOR});
            out[3] = Cell({kind: 4, keyA: _fieldUint64(fields, 72), keyB: 0});
            _appendUniform(out, 4, signer);
            out[6] = Cell({kind: 13, keyA: recipient, keyB: 0});
        } else if (actionKind == 20) {                  // topUpActionBudget
            // recipient @0, units @8.  The signer pays the gas pool.
            _need(actionKind, fields, 16);
            out = new Cell[](5);
            out[0] = Cell({kind: 0, keyA: 0, keyB: signer});
            out[1] = Cell({kind: 0, keyA: 0, keyB: GAS_POOL_ACTOR});
            _appendUniform(out, 2, signer);
            out[4] = Cell({kind: 13, keyA: _fieldUint64(fields, 0), keyB: 0});
        } else if (actionKind == 24) {                  // reclaimAmmReserves
            // Both actors follow the 32-byte amount at offset 8.
            _need(actionKind, fields, 56);
            out = new Cell[](4);
            uint64 r = _fieldUint64(fields, 0);
            out[0] = Cell({kind: 0, keyA: r, keyB: _fieldUint64(fields, 40)});
            out[1] = Cell({kind: 0, keyA: r, keyB: _fieldUint64(fields, 48)});
            _appendUniform(out, 2, signer);
        } else if (actionKind == 25) {                  // reserveSwap
            // fromResource @0, toResource @8, user @16, then the two
            // 32-byte amounts; the reserve actor follows BOTH at @88.
            // FOUR balance cells, in the law's write order (user debit
            // at from, reserve credit at from, reserve debit at to,
            // user credit at to) — the first variant whose plan is a
            // quad rather than a pair.
            _need(actionKind, fields, 96);
            out = new Cell[](6);
            uint64 fromResource = _fieldUint64(fields, 0);
            uint64 toResource = _fieldUint64(fields, 8);
            uint64 user = _fieldUint64(fields, 16);
            uint64 reserveActor = _fieldUint64(fields, 88);
            out[0] = Cell({kind: 0, keyA: fromResource, keyB: user});
            out[1] = Cell({kind: 0, keyA: fromResource, keyB: reserveActor});
            out[2] = Cell({kind: 0, keyA: toResource, keyB: reserveActor});
            out[3] = Cell({kind: 0, keyA: toResource, keyB: user});
            _appendUniform(out, 4, signer);
        } else if (actionKind >= 26 && actionKind <= 31) {
            out = _roomWrites(actionKind, fields, signer);
        } else {
            // freezeResource writes nothing but the uniform pair.  The
            // bulk pair, the retired kinds and unknown kinds are
            // refused: no write set can be VERIFIED for them.
            if (!isAdjudicable(actionKind)) revert ActionNotAdjudicable(actionKind);
            out = new Cell[](2);
            _appendUniform(out, 0, signer);
        }
    }

    /// @notice The cells a step opens without writing them: the action
    ///         cost every step reads, and the cells admission reads.
    ///
    /// @dev    Those are the signer's key and policy, the policy of an
    ///         actor whose budget somebody else tops up, and the AMM kill
    ///         switch for the two actions it governs.  Mirrors Lean's
    ///         `Action.readCells`.  An entry may repeat a write or
    ///         another read (a key rotation's own registry cell, a top-up
    ///         for oneself); the frontier is their union.
    function deriveReadSet(uint8 actionKind, bytes calldata fields, uint64 signer)
        internal
        pure
        returns (Cell[] memory out)
    {
        bool swapPool = actionKind == 24 || actionKind == 25;
        out = new Cell[](
            actionKind == 28 ? 5
                : swapPool || actionKind == 20 || actionKind == 29 || actionKind == 30 ? 4 : 3
        );
        out[0] = Cell({kind: 14, keyA: 0, keyB: 0});
        out[1] = Cell({kind: 2, keyA: signer, keyB: 0});
        out[2] = Cell({kind: 3, keyA: signer, keyB: 0});
        if (swapPool) {
            out[3] = Cell({kind: 12, keyA: 0, keyB: 0});
        } else if (actionKind == 20) {
            _need(actionKind, fields, 16);
            out[3] = Cell({kind: 3, keyA: _fieldUint64(fields, 0), keyB: 0});
        } else if (actionKind >= 28 && actionKind <= 30) {
            // propose reads the room and the signer's role; a vote the
            // role; a cancellation the room.
            (uint64 room,) = CBEDecode.readUint(fields, 0);
            if (actionKind != 30) out[3] = Cell({kind: 16, keyA: room, keyB: signer});
            if (actionKind != 29) out[out.length - 1] = Cell({kind: 15, keyA: room, keyB: 0});
        }
    }

    /// @dev What a room action writes.  Mirrors
    ///      `FaultProof.RoomAction.writeCells`: rooms are kind 15, roles
    ///      16, proposals 17 and votes 18.  Its fields are the ledger's own
    ///      encoding, not packed.
    function _roomWrites(uint8 actionKind, bytes calldata fields, uint64 signer)
        private
        pure
        returns (Cell[] memory out)
    {
        (uint64 room, uint256 offset) = CBEDecode.readUint(fields, 0);
        Cell memory roomCell = Cell({kind: 15, keyA: room, keyB: 0});
        if (actionKind == 26) {                         // openRoom
            out = new Cell[](3);
            out[0] = roomCell;
            _appendUniform(out, 1, signer);
            return out;
        }
        // The account, or the proposal's number.
        (uint64 second,) = CBEDecode.readUint(fields, offset);
        if (actionKind == 27) {                         // setRole
            out = new Cell[](4);
            out[0] = roomCell;
            out[1] = Cell({kind: 16, keyA: room, keyB: second});
            _appendUniform(out, 2, signer);
            return out;
        }
        uint256 number = uint256(room) << 64 | second;
        Cell memory proposal = Cell({kind: 17, keyA: number, keyB: 0});
        if (actionKind == 28 || actionKind == 30) {     // propose, cancelProposal
            out = new Cell[](3);
            out[0] = proposal;
            _appendUniform(out, 1, signer);
        } else if (actionKind == 29) {                  // castVote
            out = new Cell[](4);
            out[0] = proposal;
            out[1] = Cell({kind: 18, keyA: number, keyB: signer});
            _appendUniform(out, 2, signer);
        } else if (isPayout(actionKind, fields)) {      // enact: a payment
            (uint64 r, uint64 recipient,) = payout(fields);
            out = new Cell[](5);
            out[0] = Cell({kind: 0, keyA: r, keyB: RoomFields.treasuryOf(room)});
            out[1] = Cell({kind: 0, keyA: r, keyB: recipient});
            out[2] = proposal;
            _appendUniform(out, 3, signer);
        } else {                                        // enact: the room itself
            out = new Cell[](4);
            out[0] = roomCell;
            out[1] = proposal;
            _appendUniform(out, 2, signer);
        }
    }

    /// @notice Whether an action enacts a payment from a treasury.
    /// @param  actionKind the action's kind.
    /// @param  fields its fields.
    /// @return whether it does.
    function isPayout(uint8 actionKind, bytes calldata fields) internal pure returns (bool) {
        if (actionKind != 31) return false;
        (uint64 effect,) = CBEDecode.readUint(fields, RoomFields.EFFECT_AT);
        return effect == RoomFields.PAYOUT;
    }

    /// @notice The payment an action enacts.
    /// @param  fields the fields of an action `isPayout` accepts.
    /// @return resource the resource paid.
    /// @return recipient the account paid.
    /// @return amount how much.
    function payout(bytes calldata fields)
        internal
        pure
        returns (uint64 resource, uint64 recipient, uint256 amount)
    {
        uint256 offset = RoomFields.EFFECT_AT + CBE_UINT_LEN;
        (resource, offset) = CBEDecode.readUint(fields, offset);
        (recipient, offset) = CBEDecode.readUint(fields, offset);
        (amount,) = CBEDecode.readAmount(fields, offset);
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
    /// @param  cellKind the cell-kind discriminator (0..18, less the holes 7 and 8).
    /// @return the canonical absent bytes for that kind.
    function canonicalAbsentValue(uint8 cellKind)
        internal
        pure
        returns (bytes memory)
    {
        // Balances and the two bridge amount scalars ride the amount
        // head; nonces, the withdrawal counter, the 0/1 flags, budgets
        // and the action cost ride the uint head.
        if (cellKind == 0 || cellKind == 10 || cellKind == 11) {
            return CBEEncode.amountValue(0);
        }
        if (cellKind == 1 || cellKind == 6 || cellKind == 9
            || (cellKind >= 12 && cellKind <= 14)) {
            return CBEEncode.uintValue(0);
        }
        // Registry, local policy, the two bridge records and the four
        // governance records read as genuinely EMPTY when absent — which is why their present
        // values go through the byte-string encoder, whose 9-byte head
        // is there even for a zero-length payload.  Without that a
        // registration with the empty key would be indistinguishable
        // from an absent one, and registration is an admissibility
        // gate.
        if ((cellKind >= 2 && cellKind <= 5) || (cellKind >= 15 && cellKind <= 18)) {
            return "";
        }
        revert ActionNotAdjudicable(cellKind);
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
    /// @param  cellKind the cell-kind discriminator (0..18, less the holes 7 and 8).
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
