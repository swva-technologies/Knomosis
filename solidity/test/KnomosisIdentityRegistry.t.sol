// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {Test, Vm} from "forge-std/Test.sol";
import {KnomosisIdentityRegistry} from "src/contracts/KnomosisIdentityRegistry.sol";
import {IKnomosisIdentityRegistry} from "src/interfaces/IKnomosisIdentityRegistry.sol";

contract KnomosisIdentityRegistryTest is Test {
    KnomosisIdentityRegistry private reg;

    // Local copies of the interface events so `vm.expectEmit` can
    // bind them inside this test contract.  Solidity 0.8.20 does
    // not let you `emit Interface.Event(...)`; re-declaring them
    // here is the canonical workaround.
    event RegisteredECDSA(address indexed actor, bytes pubkey);
    event Revoked(address indexed actor);

    bytes32 private constant KNOMOSIS_VERSION = keccak256("knomosis/v1");

    /// @notice A precomputed valid (privkey, pubkey, address) triple.
    ///         The pubkey is the 64-byte uncompressed form (sans the
    ///         0x04 prefix) of secp256k1 generator base * 1.
    uint256 private constant ALICE_PRIVKEY = 1;
    address private alice;
    bytes private alicePubkey;

    function setUp() public {
        reg = new KnomosisIdentityRegistry(KNOMOSIS_VERSION);

        // Derive Alice's pubkey + address using forge-std's vm.
        alice = vm.addr(ALICE_PRIVKEY);
        // forge-std doesn't expose the pubkey directly; reconstruct
        // it from the address-derivation invariant: address ==
        // keccak256(pubkey)[12:].  We materialise the pubkey by
        // calling cheatcode `vm.sign` against a known message and
        // recovering — but forge-std v1.9 supports `vm.publicKey`
        // via the new cheatcode `vm.computeCreateAddress` patterns.
        //
        // Cleanest reproducible path: hard-code the well-known
        // pubkey for privkey = 1.  This is the secp256k1 generator
        // (G) coordinates, big-endian, concatenated.
        alicePubkey =
            hex"79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
            hex"483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8";
    }

    // ------------------------------------------------------------------
    // Constructor / immutability
    // ------------------------------------------------------------------

    function test_constructor_sets_deploymentId() public view {
        bytes32 expected =
            keccak256(abi.encode(block.chainid, address(reg), KNOMOSIS_VERSION));
        assertEq(reg.deploymentId(), expected);
    }

    function test_no_admin_role() public {
        // The contract has no admin functions whatsoever.  This
        // test is a documentation-as-code assertion: any admin
        // function call should fail at the ABI level.  We can't
        // call non-existent functions in Solidity, so we instead
        // check that the contract bytecode doesn't expose any of
        // the standard admin-shaped selectors.
        bytes4[] memory forbiddenSelectors = new bytes4[](7);
        forbiddenSelectors[0] = bytes4(keccak256("pause()"));
        forbiddenSelectors[1] = bytes4(keccak256("unpause()"));
        forbiddenSelectors[2] = bytes4(keccak256("transferOwnership(address)"));
        forbiddenSelectors[3] = bytes4(keccak256("renounceOwnership()"));
        forbiddenSelectors[4] =
            bytes4(keccak256("grantRole(bytes32,address)"));
        forbiddenSelectors[5] =
            bytes4(keccak256("revokeRole(bytes32,address)"));
        forbiddenSelectors[6] = bytes4(keccak256("upgradeTo(address)"));

        for (uint256 i = 0; i < forbiddenSelectors.length; ++i) {
            (bool ok,) = address(reg).call(abi.encodePacked(forbiddenSelectors[i]));
            // Calling a non-existent selector either reverts (ok=false)
            // OR succeeds without returndata (the contract has a fallback).
            // Since this contract has NO fallback, the call must revert.
            assertFalse(ok, "admin function unexpectedly callable");
        }
    }

    // ------------------------------------------------------------------
    // ECDSA registration
    // ------------------------------------------------------------------

    function test_registerECDSA_happy_path() public {
        // Verify the precomputed pubkey indeed derives Alice's address.
        bytes32 pkHash = keccak256(alicePubkey);
        address derived = address(uint160(uint256(pkHash)));
        assertEq(derived, alice, "test fixture: pubkey doesn't match address");

        vm.prank(alice);
        vm.expectEmit(true, false, false, true);
        emit RegisteredECDSA(alice, alicePubkey);
        reg.registerECDSA(alicePubkey);

        assertTrue(reg.isRegistered(alice));
        IKnomosisIdentityRegistry.IdentityRecord memory rec = reg.lookup(alice);
        assertEq(rec.pubkey, alicePubkey);
        assertEq(rec.registeredAt, uint64(block.number));
    }

    function test_registerECDSA_revert_on_pubkey_address_mismatch() public {
        // Eve tries to register Alice's pubkey for her own address.
        address eve = makeAddr("eve");
        vm.prank(eve);
        vm.expectRevert(
            abi.encodeWithSelector(
                KnomosisIdentityRegistry.PubkeyAddressMismatch.selector,
                eve,
                alice
            )
        );
        reg.registerECDSA(alicePubkey);
    }

    function test_registerECDSA_revert_on_wrong_pubkey_length() public {
        bytes memory short_ = hex"deadbeef";
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisIdentityRegistry.WrongPubkeyLength.selector, 4)
        );
        reg.registerECDSA(short_);
    }

    function test_registerECDSA_revert_on_re_registration() public {
        vm.startPrank(alice);
        reg.registerECDSA(alicePubkey);

        // Second call must revert.
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisIdentityRegistry.AlreadyRegistered.selector, alice)
        );
        reg.registerECDSA(alicePubkey);
        vm.stopPrank();
    }

    // ------------------------------------------------------------------
    // Revocation
    // ------------------------------------------------------------------

    function test_revoke_clears_record() public {
        vm.startPrank(alice);
        reg.registerECDSA(alicePubkey);
        assertTrue(reg.isRegistered(alice));

        vm.expectEmit(true, false, false, false);
        emit Revoked(alice);
        reg.revoke();

        assertFalse(reg.isRegistered(alice));
        IKnomosisIdentityRegistry.IdentityRecord memory rec = reg.lookup(alice);
        assertEq(rec.pubkey.length, 0);
        assertEq(rec.registeredAt, 0);
        vm.stopPrank();
    }

    function test_revoke_reverts_when_not_registered() public {
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisIdentityRegistry.NotRegistered.selector, alice)
        );
        vm.prank(alice);
        reg.revoke();
    }

    function test_revoke_then_re_register_ECDSA_passes() public {
        vm.startPrank(alice);
        reg.registerECDSA(alicePubkey);
        reg.revoke();
        reg.registerECDSA(alicePubkey);
        assertTrue(reg.isRegistered(alice));
        vm.stopPrank();
    }

    // ------------------------------------------------------------------
    // Cross-actor isolation
    // ------------------------------------------------------------------

    function test_revoke_does_not_touch_other_actors() public {
        Vm.Wallet memory bobWallet = vm.createWallet("bob");
        address bob = bobWallet.addr;

        vm.prank(bob);
        reg.registerECDSA(
            abi.encodePacked(bobWallet.publicKeyX, bobWallet.publicKeyY)
        );

        // Alice registers + revokes.
        vm.startPrank(alice);
        reg.registerECDSA(alicePubkey);
        reg.revoke();
        vm.stopPrank();

        // Bob's record is intact.
        assertTrue(reg.isRegistered(bob));
    }
}
