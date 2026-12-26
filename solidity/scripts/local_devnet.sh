#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Knomosis  - A Societal Kernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See:
#   https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
#
# Deploys every contract to a local L1 of its own (`make deploy-local`) and
# checks that each one is there and that the bridge answers.  Needs foundry
# and jq, and nothing else on 127.0.0.1:8545.

set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="/usr/local/foundry/bin:${PATH}"

die() { echo "local_devnet: $*" >&2; exit 1; }
for tool in anvil forge cast jq; do
    command -v "${tool}" >/dev/null || die "${tool} is missing"
done

RPC="http://127.0.0.1:8545"
if cast block-number --rpc-url "${RPC}" >/dev/null 2>&1; then
    die "something already answers at ${RPC}"
fi
MANIFEST="deployments/.devnet.$$.json"
anvil --silent --hardfork amsterdam --gas-limit 60000000 --host 127.0.0.1 --port 8545 &
ANVIL_PID=$!
trap 'kill "${ANVIL_PID}" 2>/dev/null || true; rm -f "${MANIFEST}"' EXIT
for _ in $(seq 1 30); do
    cast block-number --rpc-url "${RPC}" >/dev/null 2>&1 && break
    sleep 0.5
done

KNOMOSIS_MANIFEST_OUT="${MANIFEST}" make deploy-local

while read -r name address; do
    [ "$(cast code "${address}" --rpc-url "${RPC}")" != "0x" ] || die "no ${name} at ${address}"
    echo "local_devnet: ${name} at ${address}"
done < <(jq -r '.contracts | to_entries[] | "\(.key) \(.value)"' "${MANIFEST}")

bridge="$(jq -r .contracts.KnomosisBridge "${MANIFEST}")"
[ "$(cast call "${bridge}" 'deploymentId()(bytes32)' --rpc-url "${RPC}")" \
    = "$(jq -r .deploymentId "${MANIFEST}")" ] || die "the bridge has another deployment id"
echo "local_devnet: every contract is deployed"
