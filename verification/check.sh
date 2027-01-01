#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
#
#  Knomosis  - A Societal Kernel
#  Copyright (C) 2026  Adam Hall
#  This program comes with ABSOLUTELY NO WARRANTY.
#  This is free software, and you are welcome to redistribute it
#  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
#
# Check every proof of this package against the contracts as they are now:
# lift the bytes that `solidity/` compiles to, let Lean check the certificate
# and the proofs, and compare the bytes the proofs name with the compiled
# ones, which is the one step `lift.py` would otherwise be believed for.
#
# Needs forge and elan.  CI runs it (`.github/workflows/ci-bytecode.yml`).

set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

# Fetch the packages, among them the lifter.
lake env true
./lift.sh
# The part of Mathlib that the proofs import, compiled.
lake exe cache get Knomosis.lean
lake build
for contract in KnomosisStepVMRoot KnomosisStepLaws KnomosisLawGate; do
    lake env lean --run PrintBytes.lean "$contract" > .lake/lift/proved.hex
    cmp .lake/lift/proved.hex ".lake/lift/$contract.hex"
    # The deployment script refuses any other bytes.
    hash=$(cast keccak "0x$(cat .lake/lift/proved.hex)")
    if ! grep -q "$hash" ../solidity/script/DeploySepolia.s.sol; then
        echo "check: DeploySepolia.s.sol does not name $contract's hash, $hash" >&2
        exit 1
    fi
done
make -C ../solidity deploy-sepolia-dryrun
echo "check: the proofs hold for the compiled bytes"
