// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

/// @title IKnomosisAmmDisasterRecovery
/// @notice The slice of `KnomosisBridge.sol` consumed by the holder of the
///         `ammDisasterRecovery` role (WU GP.11.10) — the one-way kill
///         switch for the L2 AMM (the `Laws.reserveSwap` pool over the
///         reserve actor's balances) and its observable flag.  Mirrors the
///         single-purpose interface pattern of `IKnomosisMigration` so the
///         reference multisig (`KnomosisAmmDisasterRecoveryMultisig`)
///         depends on exactly the two members it needs, not the full
///         bridge ABI.
interface IKnomosisAmmDisasterRecovery {
    /// @notice End the funding of the L2 pool.  Callable only by
    ///         the bridge's immutable `ammDisasterRecovery` role; one-way
    ///         (`ammDisabled` can never be reset within a deployment).
    function emergencyDisableAmm() external;

    /// @notice Whether the switch has fired.  Once `true`, no deposit
    ///         seeds the L2 pool.
    function ammDisabled() external view returns (bool);
}
