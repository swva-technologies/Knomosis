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
# `lift.py` proposes each program and a certificate for it, and Lean's kernel
# checks the certificate against the bytes when `lake build` runs: neither
# this script nor `lift.py` is trusted to get it right.  What it writes, under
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
for contract in KnomosisStepVMRoot KnomosisStepLaws KnomosisLawGate; do
    out=Knomosis/Lift/$contract
    mkdir -p "$out"
    digest=$(python3 -I - "../solidity/cache/deploy/out/$contract.sol/$contract.json" "$work/$contract.hex" <<'PY'
import hashlib
import json
import sys

artifact, target = sys.argv[1:]
with open(artifact, encoding="utf-8") as file:
    runtime = json.load(file)["deployedBytecode"]
# A value that the constructor fills in would not be in these bytes.
if runtime.get("immutableReferences") or runtime.get("linkReferences"):
    sys.exit(f"{artifact}: the deployed bytes differ from the compiled ones")
code = bytes.fromhex(runtime["object"].removeprefix("0x"))
with open(target, "w", encoding="utf-8") as file:
    file.write(code.hex())
print(hashlib.sha256(code).hexdigest())
PY
    )
    python3 -B .lake/packages/blanc/scripts/lift/lift.py \
        --hex "$work/$contract.hex" --sha256 "$digest" \
        --namespace "Knomosis.Lift.$contract" \
        --cert-out "$out/Cert.lean" --check-out "$out/Check.lean" --report-dir "$work"
    echo "lift: $contract, $(($(stat -c %s "$work/$contract.hex") / 2)) bytes, sha256 $digest"
done
