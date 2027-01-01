// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEDecode} from "./CBEDecode.sol";
import {Limits} from "./LedgerAction.sol";
import {RoomFields} from "./RoomFields.sol";
import {StepWrites} from "./StepWrites.sol";

/// @title SignInput
/// @notice The digest a wallet signs to act on the ledger, rebuilt on L1
///         from the packed `(kind, fields)` pair a batch commits
///         (Genesis Plan §8.8.5, §15D.7; `docs/abi.md` §7).
///
/// @dev    Lean's `Authority.signingInput`
///         (`LegalKernel/Authority/TypedAction.lean`) is the byte
///         authority.  Every kind has its own EIP-712 type, whose members
///         are the action's fields, the signer, the nonce and the limits.  The packed
///         fields are those same members big-endian and narrow, so each
///         one is widened to a word, and a byte string is hashed.  A room
///         action's and a deal action's fields are the ledger's own encoding (`RoomFields`).
///
///         `signing_input.json` pins this library to Lean, and to
///         Foundry's own EIP-712, on every kind.
library SignInput {
    /// @notice No action has this kind.
    /// @param  kind the offending kind byte.
    error UnknownActionKind(uint8 kind);

    /// @notice The packed fields are not as long as the kind's layout.
    /// @param  kind the action kind.
    /// @param  got the supplied length.
    /// @param  expected the layout's length, without a trailing byte
    ///         string.
    error FieldsWrongLength(uint8 kind, uint256 got, uint256 expected);

    /// @dev A layout entry for the rest of the fields, as one byte string.
    uint8 private constant REST = 0;

    bytes32 private constant DOMAIN_TYPE_HASH =
        keccak256("EIP712Domain(string name,string version,bytes32 salt)");
    bytes32 private constant NAME_HASH = keccak256("Knomosis");
    bytes32 private constant VERSION_HASH = keccak256("1");

    /// @notice The EIP-712 domain separator of a deployment.  Its salt is
    ///         the hash of the deployment id, which itself commits to the
    ///         chain and the bridge.
    /// @param  deploymentId the deployment's id.
    /// @return the separator.
    function domainSeparator(bytes memory deploymentId) internal pure returns (bytes32) {
        return keccak256(
            abi.encode(DOMAIN_TYPE_HASH, NAME_HASH, VERSION_HASH, keccak256(deploymentId))
        );
    }

    /// @dev A kind's EIP-712 type hash, and the byte width of each packed
    ///      field in order (`REST` for a trailing byte string).
    function _layout(uint8 kind) private pure returns (bytes32, bytes memory) {
        if (kind == 0) {
            return (
                keccak256(
                    "Transfer(uint64 resource,uint64 sender,uint64 recipient,uint256 amount,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                ),
                hex"08080820"
            );
        }
        if (kind == 4) {
            return (
                keccak256("ReplaceKey(uint64 actor,bytes newKey,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"),
                hex"0800"
            );
        }
        if (kind == 13) {
            return (
                keccak256(
                    "Deposit(uint64 resource,uint64 recipient,uint256 amount,uint64 depositId,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                ),
                hex"08082008"
            );
        }
        if (kind == 14) {
            return (
                keccak256(
                    "Withdraw(uint64 resource,uint64 sender,uint256 amount,address recipientL1,uint256 maxFee,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                ),
                hex"0808201420"
            );
        }
        if (kind == 15) {
            return (
                keccak256("DeclareLocalPolicy(bytes policy,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"), hex"00"
            );
        }
        if (kind == 16) {
            return (keccak256("RevokeLocalPolicy(uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"), "");
        }
        if (kind == 19) {
            return (
                keccak256(
                    "DepositWithFee(uint64 recipient,uint256 userAmount,uint256 poolAmount,uint64 depositId,uint256 seedAmount,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                ),
                hex"0820200820"
            );
        }
        if (kind == 20) {
            return (
                keccak256(
                    "TopUpActionBudget(uint64 recipient,uint64 units,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                ),
                hex"0808"
            );
        }
        if (kind == 32) {
            return (
                keccak256("SellBudget(uint64 units,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"),
                hex"08"
            );
        }
        if (kind == 33) {
            return (
                keccak256(
                    "SwapOrder(uint64 round,uint64 fromResource,uint256 amount,uint256 minAmountOut,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                ),
                hex"08082020"
            );
        }
        if (kind == 34) {
            return (
                keccak256(
                    "SwapSettle(uint64 round,uint64 fromResource,uint64 account,uint256 amountOut,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                ),
                hex"08080820"
            );
        }
        revert UnknownActionKind(kind);
    }

    /// @dev A room action's EIP-712 type hash.  A proposal, and its
    ///      enactment, has one type for each effect, so a wallet names what
    ///      is being proposed.
    function _roomTypeHash(uint8 kind, bytes calldata fields) private pure returns (bytes32) {
        if (kind == 26) {
            return keccak256(
                "OpenRoom(uint64 room,uint64 registrar,uint64 steward,bytes charterHash,address exitAddress,uint64 charterQuorumBps,uint64 charterThresholdBps,uint64 charterMinApprovals,uint64 charterWindow,uint64 charterDelay,uint64 charterGrace,uint64 payoutQuorumBps,uint64 payoutThresholdBps,uint64 payoutMinApprovals,uint64 payoutWindow,uint64 payoutDelay,uint64 payoutGrace,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 27) {
            return keccak256(
                "SetRole(uint64 room,uint64 actor,bool member,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 29) {
            return keccak256(
                "CastVote(uint64 room,uint64 proposal,string choice,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 30) {
            return keccak256(
                "CancelProposal(uint64 room,uint64 proposal,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        (uint64 effect,) = CBEDecode.readUint(fields, RoomFields.EFFECT_AT);
        if (kind == 28) {
            if (effect == RoomFields.CHARTER) {
                return keccak256(
                    "ProposeCharter(uint64 room,uint64 proposal,bytes charterHash,address exitAddress,uint64 charterQuorumBps,uint64 charterThresholdBps,uint64 charterMinApprovals,uint64 charterWindow,uint64 charterDelay,uint64 charterGrace,uint64 payoutQuorumBps,uint64 payoutThresholdBps,uint64 payoutMinApprovals,uint64 payoutWindow,uint64 payoutDelay,uint64 payoutGrace,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                );
            }
            if (effect == RoomFields.OFFICERS) {
                return keccak256(
                    "ProposeOfficers(uint64 room,uint64 proposal,uint64 registrar,uint64 steward,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                );
            }
            if (effect == RoomFields.DEAL) {
                return keccak256(
                    "ProposeDeal(uint64 room,uint64 proposal,bytes agreement,uint64 resource,uint64 payer,uint64 agent,uint64 payee,uint64 pool,uint256 amount,uint256 fallbackShare,uint64 contestBefore,uint256 minJurorPay,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                );
            }
            if (effect == RoomFields.AGENT) {
                return keccak256(
                    "ProposeAgent(uint64 room,uint64 proposal,uint64 account,uint256 mostEth,uint256 mostBold,uint256 keepEth,uint256 keepBold,uint64 interval,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                );
            }
            if (effect == RoomFields.ALLOWANCE) {
                return keccak256(
                    "ProposeAllowance(uint64 room,uint64 proposal,uint64 number,uint64 resource,uint64 recipient,uint256 perPayment,uint256 perPeriod,uint64 period,uint64 last,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                );
            }
            if (effect == RoomFields.SHARES) {
                return keccak256(
                    "ProposeShares(uint64 room,uint64 proposal,uint64 resource,uint256 each,uint64 count,uint64 window,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
                );
            }
            return keccak256(
                "ProposePayout(uint64 room,uint64 proposal,uint64 resource,uint64 recipient,uint256 amount,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (effect == RoomFields.CHARTER) {
            return keccak256(
                "EnactCharter(uint64 room,uint64 proposal,bytes charterHash,address exitAddress,uint64 charterQuorumBps,uint64 charterThresholdBps,uint64 charterMinApprovals,uint64 charterWindow,uint64 charterDelay,uint64 charterGrace,uint64 payoutQuorumBps,uint64 payoutThresholdBps,uint64 payoutMinApprovals,uint64 payoutWindow,uint64 payoutDelay,uint64 payoutGrace,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (effect == RoomFields.OFFICERS) {
            return keccak256(
                "EnactOfficers(uint64 room,uint64 proposal,uint64 registrar,uint64 steward,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (effect == RoomFields.DEAL) {
            return keccak256(
                "EnactDeal(uint64 room,uint64 proposal,bytes agreement,uint64 resource,uint64 payer,uint64 agent,uint64 payee,uint64 pool,uint256 amount,uint256 fallbackShare,uint64 contestBefore,uint256 minJurorPay,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (effect == RoomFields.AGENT) {
            return keccak256(
                "EnactAgent(uint64 room,uint64 proposal,uint64 account,uint256 mostEth,uint256 mostBold,uint256 keepEth,uint256 keepBold,uint64 interval,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (effect == RoomFields.ALLOWANCE) {
            return keccak256(
                "EnactAllowance(uint64 room,uint64 proposal,uint64 number,uint64 resource,uint64 recipient,uint256 perPayment,uint256 perPeriod,uint64 period,uint64 last,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (effect == RoomFields.SHARES) {
            return keccak256(
                "EnactShares(uint64 room,uint64 proposal,uint64 resource,uint256 each,uint64 count,uint64 window,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        return keccak256(
            "EnactPayout(uint64 room,uint64 proposal,uint64 resource,uint64 recipient,uint256 amount,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
        );
    }

    /// @dev A deal action's EIP-712 type hash.
    function _dealTypeHash(uint8 kind) private pure returns (bytes32) {
        if (kind == 35) {
            return keccak256(
                "OpenPool(uint64 pool,uint64 resource,uint256 largestDeal,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 36) {
            return keccak256(
                "SetPlace(uint64 pool,uint64 place,uint64 juror,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 37) {
            return keccak256(
                "OpenDeal(uint64 deal,bytes agreement,uint64 resource,uint64 payer,uint64 agent,uint64 payee,uint64 pool,uint256 amount,uint256 fallbackShare,uint64 contestBefore,uint256 minJurorPay,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 38) {
            return keccak256(
                "AcceptDeal(uint64 payer,uint64 deal,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 39) {
            return keccak256(
                "OfferSplit(uint64 payer,uint64 deal,uint256 payeeShare,bytes file,uint64 resource,uint256 deposit,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 40) {
            return keccak256(
                "CastBallot(uint64 payer,uint64 deal,uint64 pool,bool onAppeal,uint64 seat,uint64 place,uint64 period,uint64 random,string choice,uint64 resource,uint256 pay,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 41) {
            return keccak256(
                "AppealRuling(uint64 payer,uint64 deal,uint64 resource,uint256 bond,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        return keccak256(
            "CloseDeal(uint64 payer,uint64 deal,uint64 resource,uint64 payee,uint64 appellant,uint256 toPayer,uint256 toPayee,uint256 toAppellant,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
        );
    }

    /// @dev The EIP-712 type hash of an action of a room's agent, or of a
    ///      payment to its members.
    function _agentTypeHash(uint8 kind) private pure returns (bytes32) {
        if (kind == 43) {
            return keccak256(
                "Spend(uint64 room,uint64 allowance,uint64 resource,uint64 recipient,uint256 amount,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 44) {
            return keccak256(
                "Trade(uint64 room,uint64 round,uint64 fromResource,uint256 amount,uint256 minAmountOut,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 45) {
            return keccak256(
                "PauseAgent(uint64 room,bool paused,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        if (kind == 46) {
            return keccak256(
                "PayShare(uint64 room,uint64 member,uint64 resource,uint256 amount,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
            );
        }
        return keccak256(
            "ReturnShares(uint64 room,uint64 resource,uint256 amount,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)"
        );
    }

    /// @dev A packed action's type hash, and one word per field.
    function _packedWords(uint8 kind, bytes calldata fields)
        private
        pure
        returns (bytes32 typeHash, bytes32[] memory words)
    {
        bytes memory widths;
        (typeHash, widths) = _layout(kind);
        words = new bytes32[](widths.length);
        uint256 offset = 0;
        bool rest = false;
        for (uint256 i = 0; i < words.length; i++) {
            uint256 width = uint8(widths[i]);
            if (width == REST) {
                rest = true;
                if (fields.length >= offset) words[i] = keccak256(fields[offset:]);
            } else {
                if (fields.length >= offset + width) {
                    words[i] = bytes32(fields[offset:offset + width]) >> (256 - 8 * width);
                }
                offset += width;
            }
        }
        if (rest ? fields.length < offset : fields.length != offset) {
            revert FieldsWrongLength(kind, fields.length, offset);
        }
    }

    /// @notice The digest a signature is over.
    /// @param  kind the action kind.
    /// @param  fields the packed `actionFieldsForL1` bytes.
    /// @param  signer the signer's actor id.
    /// @param  nonce the nonce the signature attests: the one the
    ///         pre-state expects, the only admissible value.
    /// @param  limits what the signer holds the action to.
    /// @param  deploymentId the deployment's id.
    /// @return what `ecrecover` takes.
    function signingDigest(
        uint8 kind,
        bytes calldata fields,
        uint64 signer,
        uint64 nonce,
        Limits memory limits,
        bytes memory deploymentId
    ) internal pure returns (bytes32) {
        bytes32 typeHash;
        bytes32[] memory words;
        bool isRoom = StepWrites.isRoomAction(kind);
        bool isDeal = StepWrites.isDealAction(kind);
        if (isRoom || isDeal || StepWrites.isAgentAction(kind)) {
            words = RoomFields.actionWords(kind, fields);
            typeHash = isRoom
                ? _roomTypeHash(kind, fields)
                : isDeal ? _dealTypeHash(kind) : _agentTypeHash(kind);
        } else {
            (typeHash, words) = _packedWords(kind, fields);
        }
        bytes32 structHash = keccak256(
            // Only words, so a string has one reading.
            // forge-lint: disable-next-line(encode-packed-collision)
            abi.encodePacked(typeHash, words, uint256(signer), uint256(nonce), abi.encode(limits)));
        return keccak256(
            abi.encodePacked(hex"1901", domainSeparator(deploymentId), structHash));
    }
}
