// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

/// @title KnomosisRoleMultisig
/// @notice An M-of-N multisig that holds ONE privileged role on ONE
///         target contract and can call only an immutable list of that
///         target's functions.  It generalises the
///         `KnomosisAmmDisasterRecoveryMultisig` pattern (fixed signer
///         set, constructor-enforced floor, confirmations that expire as
///         a group) to the reversible emergency roles that were single
///         keys: the bridge's `boldCircuitBreaker` (`openBoldCircuit` /
///         `closeBoldCircuit`) and `boldAdmin` (`setBoldTvlCap`), and the
///         state-root submission's `submissionBreaker`
///         (`haltSubmissions` / `resumeSubmissions`).  The privileged-role
///         inventory is `docs/TRUST_MODEL.md` "Operators and keys".
///
///         **Narrow by construction.**  A call is identified by its exact
///         calldata.  `confirm(data)` accepts `data` only when its 4-byte
///         selector is in the immutable allow-list; the `threshold`-th
///         live confirmation of the SAME calldata executes it on the
///         immutable `target` in the same transaction.  There is no value
///         transfer, no other target, no signer rotation and no
///         upgradability.  A compromised quorum can do exactly what the
///         single key it replaces could do, and nothing else.
///
///         **Proposals are independent.**  Each distinct calldata has its
///         own confirmation round, so signers gathering for
///         `setBoldTvlCap(1e24)` never combine with signers gathering for
///         `setBoldTvlCap(2e24)`.  Executing a proposal resets it, so the
///         same call (say `closeBoldCircuit()`) can be confirmed again for
///         a later incident.
///
///         **Stale-confirmation defence.**  As in the AMM multisig, a
///         round is `CONFIRMATION_WINDOW` long from its first
///         confirmation; a confirmation after the window discards the
///         stale approvals and opens a fresh round.
///
/// @dev    Deployment wiring: the target pins this multisig's address as
///         its role at construction, so `DeploySepolia` deploys the target
///         against this contract's predicted CREATE address and then this
///         contract against the deployed target (whose code it requires),
///         and checks `target()` and the target's role getter agree before
///         accepting traffic.
contract KnomosisRoleMultisig {
    // ------------------------------------------------------------------
    // Constants
    // ------------------------------------------------------------------

    /// @notice The floor on the confirmation threshold.  One signer is the
    ///         single key this contract exists to replace.
    uint256 public constant MIN_THRESHOLD = 2;

    /// @notice Upper bound on the signer-set size (a role quorum is a
    ///         small, named group).
    uint256 public constant MAX_SIGNERS = 32;

    /// @notice Upper bound on the allow-listed selectors.  Every role this
    ///         contract holds has one or two functions.
    uint256 public constant MAX_SELECTORS = 8;

    /// @notice How long a confirmation round stays live, from its first
    ///         confirmation.
    uint256 public constant CONFIRMATION_WINDOW = 7 days;

    // ------------------------------------------------------------------
    // Immutable configuration
    // ------------------------------------------------------------------

    /// @notice The one contract this multisig calls.
    address public immutable target;

    /// @notice Distinct live confirmations of one calldata needed to
    ///         execute it.  `MIN_THRESHOLD <= threshold <= signerCount()`.
    uint256 public immutable threshold;

    /// @notice The fixed signer set.
    address[] private _signers;

    /// @notice The fixed selector allow-list.
    bytes4[] private _selectors;

    /// @notice Whether an address is in the signer set.
    mapping(address => bool) public isSigner;

    /// @notice Whether a selector is in the allow-list.
    mapping(bytes4 => bool) public isAllowedSelector;

    // ------------------------------------------------------------------
    // Mutable per-proposal state
    // ------------------------------------------------------------------

    /// @notice The live confirmation round of one proposal.
    struct Round {
        /// @notice Round id; bumped on expiry and on execution, which
        ///         discards every confirmation of the old round in O(1).
        uint256 id;
        /// @notice Timestamp of the round's first confirmation.
        uint256 startedAt;
        /// @notice Distinct confirmations in the round.
        uint256 count;
    }

    /// @notice Proposal id (`keccak256(calldata)`) to its live round.
    mapping(bytes32 => Round) private _rounds;

    /// @notice Proposal id, round id and signer to "confirmed".
    mapping(bytes32 => mapping(uint256 => mapping(address => bool))) private _confirmed;

    // ------------------------------------------------------------------
    // Errors
    // ------------------------------------------------------------------

    /// @notice Constructor guard: the target is the zero address.
    error ZeroTarget();
    /// @notice Constructor guard: the target has no deployed code, so a
    ///         call to it would succeed while doing nothing.
    error TargetHasNoCode();
    /// @notice Constructor guard: the threshold is below `MIN_THRESHOLD`.
    error ThresholdBelowMinimum(uint256 threshold);
    /// @notice Constructor guard: the threshold exceeds the signer count.
    error ThresholdExceedsSignerCount(uint256 threshold, uint256 signerCount);
    /// @notice Constructor guard: the signer set exceeds `MAX_SIGNERS`.
    error TooManySigners(uint256 signerCount);
    /// @notice Constructor guard: a signer is the zero address.
    error ZeroSigner();
    /// @notice Constructor guard: a signer appears twice, which would
    ///         lower the effective quorum.
    error DuplicateSigner(address signer);
    /// @notice Constructor guard: a signer is the target or this contract,
    ///         neither of which can call `confirm`.
    error SignerCannotConfirm(address signer);
    /// @notice Constructor guard: the selector list is empty or exceeds
    ///         `MAX_SELECTORS`.
    error BadSelectorCount(uint256 count);
    /// @notice Constructor guard: a selector appears twice.
    error DuplicateSelector(bytes4 selector);
    /// @notice The caller is not in the signer set.
    error NotSigner();
    /// @notice The calldata is shorter than a selector, or its selector is
    ///         not allow-listed.
    error SelectorNotAllowed(bytes4 selector);
    /// @notice The caller already confirmed this calldata in its live round.
    error AlreadyConfirmed();
    /// @notice The caller has no live confirmation of this calldata.
    error NothingToRevoke();
    /// @notice The target reverted; its revert data is attached.
    error CallFailed(bytes returnData);

    // ------------------------------------------------------------------
    // Events
    // ------------------------------------------------------------------

    /// @notice `signer` confirmed proposal `id` in round `round`, bringing
    ///         it to `confirmations`.
    event Confirmed(
        bytes32 indexed id, address indexed signer, uint256 round, uint256 confirmations
    );
    /// @notice `signer` revoked their confirmation of proposal `id`.
    event Revoked(bytes32 indexed id, address indexed signer, uint256 round, uint256 confirmations);
    /// @notice Proposal `id`'s round `staleRound` expired before reaching
    ///         the threshold; its confirmations were discarded.
    event RoundExpired(bytes32 indexed id, uint256 staleRound);
    /// @notice Proposal `id` reached the threshold and `data` was called on
    ///         the target.
    event Executed(bytes32 indexed id, uint256 round, bytes data);

    // ------------------------------------------------------------------
    // Construction
    // ------------------------------------------------------------------

    /// @param target_    The contract whose role this multisig holds; must
    ///                   already be deployed.
    /// @param selectors_ The target functions this multisig may call;
    ///                   1 to `MAX_SELECTORS`, pairwise distinct.
    /// @param signers_   The fixed signer set; non-zero, pairwise distinct,
    ///                   neither the target nor this contract.
    /// @param threshold_ `MIN_THRESHOLD <= threshold_ <= signers_.length`.
    constructor(
        address target_,
        bytes4[] memory selectors_,
        address[] memory signers_,
        uint256 threshold_
    ) {
        if (target_ == address(0)) revert ZeroTarget();
        if (target_.code.length == 0) revert TargetHasNoCode();
        if (threshold_ < MIN_THRESHOLD) revert ThresholdBelowMinimum(threshold_);
        if (threshold_ > signers_.length) {
            revert ThresholdExceedsSignerCount(threshold_, signers_.length);
        }
        if (signers_.length > MAX_SIGNERS) revert TooManySigners(signers_.length);
        if (selectors_.length == 0 || selectors_.length > MAX_SELECTORS) {
            revert BadSelectorCount(selectors_.length);
        }
        for (uint256 i = 0; i < signers_.length; ++i) {
            address signer = signers_[i];
            if (signer == address(0)) revert ZeroSigner();
            if (signer == target_ || signer == address(this)) revert SignerCannotConfirm(signer);
            if (isSigner[signer]) revert DuplicateSigner(signer);
            isSigner[signer] = true;
        }
        for (uint256 i = 0; i < selectors_.length; ++i) {
            bytes4 sel = selectors_[i];
            if (isAllowedSelector[sel]) revert DuplicateSelector(sel);
            isAllowedSelector[sel] = true;
        }
        _signers = signers_;
        _selectors = selectors_;
        target = target_;
        threshold = threshold_;
    }

    // ------------------------------------------------------------------
    // Confirmation flow
    // ------------------------------------------------------------------

    /// @notice Restricts a call to the fixed signer set.
    modifier onlySigner() {
        if (!isSigner[msg.sender]) revert NotSigner();
        _;
    }

    /// @notice Confirm `data` (a call on `target`).  The `threshold`-th
    ///         live confirmation executes it in the same transaction.
    /// @dev    If the target reverts, the whole transaction (this
    ///         confirmation included) rolls back, so it is retryable.  The
    ///         round is reset before the external call
    ///         (checks-effects-interactions), and the target is fixed, so a
    ///         re-entrant `confirm` meets a fresh round.
    /// @param  data The exact calldata to execute on `target`.
    function confirm(bytes calldata data) external onlySigner {
        _requireAllowed(data);
        bytes32 id = keccak256(data);
        Round storage r = _rounds[id];
        // Group expiry; second-scale timestamp drift is immaterial against
        // a 7-day window and can only reset a round early (fail-safe).
        // forge-lint: disable-next-line(block-timestamp)
        if (r.count > 0 && block.timestamp > r.startedAt + CONFIRMATION_WINDOW) {
            emit RoundExpired(id, r.id);
            r.id += 1;
            r.count = 0;
        }
        uint256 round = r.id;
        if (_confirmed[id][round][msg.sender]) revert AlreadyConfirmed();
        if (r.count == 0) r.startedAt = block.timestamp;
        _confirmed[id][round][msg.sender] = true;
        uint256 live = r.count + 1;
        r.count = live;
        emit Confirmed(id, msg.sender, round, live);

        if (live >= threshold) {
            r.id = round + 1;
            r.count = 0;
            emit Executed(id, round, data);
            (bool ok, bytes memory ret) = target.call(data);
            if (!ok) revert CallFailed(ret);
        }
    }

    /// @notice Withdraw a live confirmation of `data`.
    /// @param  data The calldata whose confirmation to withdraw.
    function revoke(bytes calldata data) external onlySigner {
        bytes32 id = keccak256(data);
        Round storage r = _rounds[id];
        uint256 round = r.id;
        if (!_confirmed[id][round][msg.sender]) revert NothingToRevoke();
        _confirmed[id][round][msg.sender] = false;
        uint256 live = r.count - 1;
        r.count = live;
        emit Revoked(id, msg.sender, round, live);
    }

    // ------------------------------------------------------------------
    // Views
    // ------------------------------------------------------------------

    /// @notice The fixed signer set.
    function signers() external view returns (address[] memory) {
        return _signers;
    }

    /// @notice Number of signers (the N in M-of-N).
    function signerCount() external view returns (uint256) {
        return _signers.length;
    }

    /// @notice The fixed selector allow-list.
    function selectors() external view returns (bytes4[] memory) {
        return _selectors;
    }

    /// @notice Live confirmations of `data` (stale ones read until the next
    ///         confirmation rolls the round; pair with `roundExpired`).
    function confirmations(bytes calldata data) external view returns (uint256) {
        return _rounds[keccak256(data)].count;
    }

    /// @notice Whether `signer` has confirmed `data` in its live round.
    function hasConfirmed(bytes calldata data, address signer) external view returns (bool) {
        bytes32 id = keccak256(data);
        return _confirmed[id][_rounds[id].id][signer];
    }

    /// @notice Whether `data`'s live round has lapsed (its confirmations
    ///         will be discarded by the next confirmation).
    function roundExpired(bytes calldata data) external view returns (bool) {
        Round storage r = _rounds[keccak256(data)];
        // forge-lint: disable-next-line(block-timestamp)
        return r.count > 0 && block.timestamp > r.startedAt + CONFIRMATION_WINDOW;
    }

    /// @notice Revert unless `data` carries an allow-listed selector.
    function _requireAllowed(bytes calldata data) private view {
        if (data.length < 4) revert SelectorNotAllowed(bytes4(0));
        bytes4 sel = bytes4(data[:4]);
        if (!isAllowedSelector[sel]) revert SelectorNotAllowed(sel);
    }
}
