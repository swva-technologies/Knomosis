// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title CellOpening
/// @notice Proves what neighbouring cells of an EIP-4844 blob hold, against
///         the versioned hash L1 recorded for the blob.
///
/// @dev    A blob is a polynomial p of degree below 4,096, given by its
///         values at the 4,096th roots of unity in bit-reversed order.  Cell
///         k is 64 of them, the coset h_k·⟨w⟩ of the 64th roots of unity.
///         Let I_k be the polynomial of degree below 64 with the cell's
///         values.  Then p - I_k is divisible by X^64 - h_k^64, and the
///         proof π_k commits to the quotient, so
///
///             e(C - [I_k] + h_k^64·π_k, G2) = e(π_k, [τ^64]G2).
///
///         For several cells the equations are added with factors r_k, which
///         takes one pairing check and two multi-scalar multiplications.
///         r_0 is 1 and the others are 128 bits of a hash of the whole
///         input, so an input with a wrong cell passes with probability
///         about 2^-128.
///
///         An opening is, one after the other, the commitment, a proof for
///         each cell, and the 64 elements of each cell.  Points are in the
///         128 bytes of EIP-2537, whose precompiles check that each is on
///         the curve and in the subgroup.
library CellOpening {
    /// @dev Cells of a blob that hold data.  The rest are the extension that
    ///      consensus nodes sample.
    uint256 private constant DATA_CELLS = 64;

    uint256 private constant POINT = 128;
    uint256 private constant CELL_BYTES = 2048;

    /// @dev The order of the scalar field, and the 4,096th root of unity
    ///      that EIP-4844 uses.
    uint256 private constant R = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;
    uint256 private constant ROOT =
        0x564c0a11a0f704f4fc3e8acfe0f8245f0ad1347b378fbf96e206da11a5d36306;

    /// @dev EIP-2537: G1 multi-scalar multiplication, and pairing check.
    address private constant G1_MSM = address(0x0c);
    address private constant PAIRING = address(0x0f);
    uint256 private constant MSM_PAIR = 160;

    /// @dev Where the elements of an opening of `cells` cells start.
    function elementsOffset(uint256 cells) internal pure returns (uint256) {
        return POINT * (cells + 1);
    }

    /// @notice Whether `opening` shows `cells` cells from `firstCell` on of
    ///         the blob behind `versionedHash`.
    /// @param  setup the `KzgSetup` contract.
    function verify(
        address setup,
        bytes32 versionedHash,
        uint256 firstCell,
        uint256 cells,
        bytes calldata opening
    ) internal view returns (bool) {
        if (cells == 0 || firstCell >= DATA_CELLS || cells > DATA_CELLS - firstCell) {
            return false;
        }
        if (opening.length != elementsOffset(cells) + CELL_BYTES * cells) return false;
        if (_versionedHash(opening[:POINT]) != versionedHash) return false;

        bytes32 seed = keccak256(abi.encodePacked(firstCell, opening));
        // The coefficients of -Σ r_k·I_k.
        uint256[64] memory interpolated;
        bytes memory left = new bytes(MSM_PAIR * (64 + 1 + cells));
        bytes memory right = new bytes(MSM_PAIR * cells);
        uint256[32] memory twiddles = _twiddles();
        uint256 sum = 0;
        for (uint256 k = 0; k < cells; ++k) {
            uint256 r = k == 0 ? 1 : uint256(keccak256(abi.encodePacked(seed, k))) >> 128;
            sum = addmod(sum, r, R);
            // The exponent is the index of the cell's first element with its
            // 12 bits reversed.
            uint256 h = _pow(ROOT, _reverse6(firstCell + k));
            if (!_interpolate(
                    interpolated, opening[elementsOffset(cells) + CELL_BYTES * k:], twiddles, h, r
                )) return false;
            bytes calldata proof = opening[POINT * (k + 1):POINT * (k + 2)];
            _setTerm(left, 65 + k, proof, mulmod(_pow(h, 64), r, R));
            _setTerm(right, k, proof, r);
        }
        _setSetupTerms(left, setup, interpolated);
        _setTerm(left, 64, opening[:POINT], sum);
        return _pairingHolds(left, right);
    }

    /// @dev The hash EIP-4844 records: SHA-256 of the compressed commitment
    ///      with its first byte set to 1.
    function _versionedHash(bytes calldata point) private pure returns (bytes32) {
        uint256 yHigh = uint256(bytes32(point[64:96]));
        uint256 yLow = uint256(bytes32(point[96:128]));
        bytes memory compressed = point[16:64];
        if ((yHigh | yLow) == 0 && keccak256(compressed) == keccak256(new bytes(48))) {
            // Infinity, which an all-zero blob commits to.
            compressed[0] = 0xc0;
        } else {
            // The third bit says which of the two roots y is: the larger one
            // is above (p - 1) / 2.
            uint256 halfHigh = 0x0d0088f51cbff34d258dd3db21a5d66b;
            uint256 halfLow = 0xb23ba5c279c2895fb39869507b587b120f55ffff58a9ffffdcff7fffffffd555;
            bool larger = yHigh > halfHigh || (yHigh == halfHigh && yLow > halfLow);
            compressed[0] |= larger ? bytes1(0xa0) : bytes1(0x80);
        }
        return bytes32((uint256(sha256(compressed)) & (type(uint256).max >> 8)) | (1 << 248));
    }

    /// @dev Subtract r·I from `acc`, where I has the 64 values of `cell` on
    ///      the coset of `h`.  False if one of them is not a scalar.
    function _interpolate(
        uint256[64] memory acc,
        bytes calldata cell,
        uint256[32] memory twiddles,
        uint256 h,
        uint256 r
    ) private pure returns (bool ok) {
        // Coefficient i of I is a[i]·h^-i / 64, a being the inverse
        // transform.  The inverse of 64 is R - (R - 1) / 64, and minus that
        // is (R - 1) / 64.  h has order 4,096 at most.
        uint256 factor = mulmod(r, (R - 1) / 64, R);
        uint256 hInverse = _pow(h, 4095);
        uint256[64] memory a;
        assembly ("memory-safe") {
            let q := R
            ok := 1
            for { let i := 0 } lt(i, 2048) { i := add(i, 32) } {
                let y := calldataload(add(cell.offset, i))
                ok := and(ok, lt(y, q))
                mstore(add(a, i), y)
            }
            // Decimation in time.  The input is in bit-reversed order
            // already, so the output is in order.  `len` is in bytes.
            for { let len := 32 } lt(len, 2048) { len := shl(1, len) } {
                let stride := div(1024, len)
                for { let s := a } lt(s, add(a, 2048)) { s := add(s, shl(1, len)) } {
                    for { let j := 0 } lt(j, len) { j := add(j, 32) } {
                        let lower := add(s, j)
                        let upper := add(lower, len)
                        let u := mload(lower)
                        let v := mulmod(mload(upper), mload(add(twiddles, mul(j, stride))), q)
                        mstore(lower, addmod(u, v, q))
                        mstore(upper, addmod(u, sub(q, v), q))
                    }
                }
            }
            for { let i := 0 } lt(i, 2048) { i := add(i, 32) } {
                let slot := add(acc, i)
                mstore(slot, addmod(mload(slot), mulmod(mload(add(a, i)), factor, q), q))
                factor := mulmod(factor, hInverse, q)
            }
        }
    }

    /// @dev The first 32 powers of the inverse of the 64th root of unity.
    function _twiddles() private pure returns (uint256[32] memory powers) {
        uint256 inverse = _pow(ROOT, 4096 - 64);
        powers[0] = 1;
        for (uint256 i = 1; i < 32; ++i) {
            powers[i] = mulmod(powers[i - 1], inverse, R);
        }
    }

    /// @dev Term `index` of a multi-scalar multiplication.
    function _setTerm(bytes memory msm, uint256 index, bytes calldata point, uint256 scalar)
        private
        pure
    {
        assembly ("memory-safe") {
            let term := add(add(msm, 32), mul(MSM_PAIR, index))
            calldatacopy(term, point.offset, POINT)
            mstore(add(term, POINT), scalar)
        }
    }

    /// @dev Terms 0 to 63: the powers of τ, which are the code of `setup`
    ///      after its first byte.
    function _setSetupTerms(bytes memory msm, address setup, uint256[64] memory scalars)
        private
        view
    {
        assembly ("memory-safe") {
            for { let i := 0 } lt(i, 64) { i := add(i, 1) } {
                let term := add(add(msm, 32), mul(MSM_PAIR, i))
                extcodecopy(setup, term, add(1, mul(POINT, i)), POINT)
                mstore(add(term, POINT), mload(add(scalars, shl(5, i))))
            }
        }
    }

    /// @dev e(left, -G2)·e(right, [τ^64]G2) = 1.  False too if a precompile
    ///      refuses a point.
    function _pairingHolds(bytes memory left, bytes memory right) private view returns (bool) {
        (bool okLeft, bytes memory leftPoint) = G1_MSM.staticcall(left);
        (bool okRight, bytes memory rightPoint) = G1_MSM.staticcall(right);
        if (!okLeft || !okRight || leftPoint.length != POINT || rightPoint.length != POINT) {
            return false;
        }
        (bool ok, bytes memory out) =
            PAIRING.staticcall(bytes.concat(leftPoint, NEG_G2, rightPoint, TAU64_G2));
        return ok && out.length == 32 && abi.decode(out, (uint256)) == 1;
    }

    /// @dev The 6 bits of `i` in reverse.  An element's index is 64·i for a
    ///      cell's first, so 12 bits reversed are these 6.
    function _reverse6(uint256 i) private pure returns (uint256 out) {
        for (uint256 bit = 0; bit < 6; ++bit) {
            out = (out << 1) | ((i >> bit) & 1);
        }
    }

    function _pow(uint256 base, uint256 exponent) private pure returns (uint256 out) {
        out = 1;
        for (; exponent != 0; exponent >>= 1) {
            if (exponent & 1 == 1) out = mulmod(out, base, R);
            base = mulmod(base, base, R);
        }
    }

    /// @dev Minus the generator of G2.
    bytes private constant NEG_G2 = hex"00000000000000000000000000000000024aa2b2f08f0a91260805272dc51051"
        hex"c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8"
        hex"0000000000000000000000000000000013e02b6052719f607dacd3a088274f65"
        hex"596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e"
        hex"000000000000000000000000000000000d1b3cc2c7027888be51d9ef691d77bc"
        hex"b679afda66c73f17f9ee3837a55024f78c71363275a75d75d86bab79f74782aa"
        hex"0000000000000000000000000000000013fa4d4a0ad8b1ce186ed5061789213d"
        hex"993923066dddaf1040bc3ff59f825c78df74f2d75467e25e0f55f8a00fa030ed";

    /// @dev [τ^64]G2 of Ethereum's trusted setup.
    bytes private constant TAU64_G2 = hex"0000000000000000000000000000000012838a761053437883c3e01ba616670c"
        hex"ea843754548ef84bcc397de2369adcca2ab54cd73c55dc68d87aec3fc2fe4f10"
        hex"0000000000000000000000000000000012dcc5a1c8c3e1b28b1524e3dd6dbecd"
        hex"63017c9201da9dbe077f1b82adc08c50169f56fc7b5a3b28ec6b89254de3e2fd"
        hex"0000000000000000000000000000000001ae6000d8e795efa3e96b939df6861d"
        hex"b9f6bcff35b4694605ad5fdaf950fec9ae3e9c7e28da965024ed859c18db9c73"
        hex"00000000000000000000000000000000056e7a04ea62222711a986e4f4f38ba4"
        hex"909ea2f4cb8abe56fec9fe9bcfadbcea5fb660bc4b1032ed359261d74d2ba725";
}
