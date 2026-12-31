#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
#
#  Knomosis  - A Societal Kernel
#  Copyright (C) 2026  Adam Hall
#  This program comes with ABSOLUTELY NO WARRANTY.
#  This is free software, and you are welcome to redistribute it
#  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
#
# Turn the runtime bytes of the contracts that the proofs are about, as a
# deployment compiles them, into programs.
#
# `lift_contract.py` proposes each program and a certificate for it, and Lean's kernel
# checks the certificate against the bytes when `lake build` runs: neither
# this script nor the lifter is trusted to get it right.  What it writes, under
# `Knomosis/Lift/`, is not committed.
#
# Needs forge, and the `blanc` package that `lake update` or `lake build`
# fetches.

set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

work=.lake/lift
mkdir -p "$work"

# What a deployment compiles, and deploys.
make -C ../solidity step-verifier
for contract in KnomosisStepVMRoot KnomosisStepLaws BlobActionSource KnomosisAdmission KnomosisRefuter; do
    python3 -B lift_contract.py "../solidity/cache/deploy/out/$contract.sol/$contract.json" "$contract" "$work"
done
