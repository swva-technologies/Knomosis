// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

/// @title L1Header
/// @notice Reads the randomness of an L1 block from the block's header.  L1
///         keeps the hashes of its last 8,191 blocks in a contract (EIP-2935),
///         and the header is the one with that hash.
library L1Header {
    /// @dev Where L1 keeps the hashes.  Asked with a block number of 32 bytes,
    ///      it answers with the hash, or reverts if it does not have it.
    address internal constant HISTORY = 0x0000F90827F1C53a10cb7A02335B175320002935;

    /// @dev Where a header has its difficulty: behind the three bytes that say
    ///      how long the list is, five hashes of 33 bytes each, an address of
    ///      21, and the bloom filter, of 259.
    uint256 private constant DIFFICULTY = 3 + 5 * 33 + 21 + 259;

    /// @dev From there to the randomness: difficulty, number, gas limit, gas
    ///      used, time and extra data.  Each is shorter than 56 bytes.
    uint256 private constant SHORT_ITEMS = 6;

    /// @notice That is not the header of the block, or L1 has forgotten it,
    ///         or there is no such block yet.
    error WrongHeader();

    /// @notice The hash of one of L1's last 8,191 blocks, or 0.
    function blockHash(uint256 number) internal view returns (bytes32) {
        // forge-lint: disable-next-line(low-level-calls)
        (bool ok, bytes memory found) = HISTORY.staticcall(abi.encode(number));
        // Its length is 32.
        // forge-lint: disable-next-line(unsafe-typecast)
        return !ok || found.length != 32 ? bytes32(0) : bytes32(found);
    }

    /// @notice The randomness of the block with that number.
    /// @param  header the block's header, as its hash is taken: in RLP.
    function prevRandao(uint256 number, bytes calldata header) internal view returns (uint256) {
        // Nothing hashes to 0.
        if (blockHash(number) != keccak256(header)) revert WrongHeader();

        // From here on the header is one that L1 made.
        uint256 place = DIFFICULTY;
        for (uint256 i = 0; i < SHORT_ITEMS; ++i) {
            // A byte below 0x80 is its own item; else it says how long one is.
            uint256 head = uint8(header[place]);
            place += head < 0x80 ? 1 : head - 0x7f;
        }
        return uint256(bytes32(header[place + 1:place + 33]));
    }
}
