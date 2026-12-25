#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Knomosis  - A Societal Kernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

# Sequencers' seats on real contracts: deploy the suite to a local L1 node and
# run a test of `runtime/knomosis-l1/tests` against it.  Without arguments that
# is `live_l1`, where two sequencers do what they should, then
# `live_sequencers`, where three do not, `live_claims`, where some people claim
# false roots, and `live_chaos`, where L1 is hard to reach besides and takes
# blocks back.  Each has its own L1.
#
# KNOMOSIS_PRODUCTION_BINARY is a `knomosis` with both production adaptors;
# scripts/verify_secp256k1_link.sh builds one and runs this script.
# Needs foundry and cargo, and port 8545.

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="/usr/local/foundry/bin:${PATH}"
export KNOMOSIS_L1_MANIFEST="${ROOT}/solidity/deployments/anvil.json"
: "${KNOMOSIS_PRODUCTION_BINARY:?a knomosis binary with both production adaptors}"
export KNOMOSIS_PRODUCTION_BINARY
# The contracts judge claims by the ledger's own policy, from its own start.
KNOMOSIS_POLICY_TABLE="$("${KNOMOSIS_PRODUCTION_BINARY}" policy-table | sed -n 's/^encoding //p')"
export KNOMOSIS_POLICY_TABLE
KNOMOSIS_GENESIS_STATE_COMMIT="$("${KNOMOSIS_PRODUCTION_BINARY}" genesis-root)"
export KNOMOSIS_GENESIS_STATE_COMMIT
# Nothing is looked up on public servers.
export FOUNDRY_OFFLINE=true

NODE=
trap '[ -z "${NODE}" ] || kill "${NODE}" 2>/dev/null || true' EXIT

[ $# -gt 0 ] || set -- live_l1 live_sequencers live_claims live_chaos
for test in "$@"; do
    # The node keeps 2 GB of old states on disk otherwise, and leaves them
    # there.  The tests take back fewer blocks than it keeps in memory.
    anvil --silent --hardfork osaka --prune-history 100 --port 8545 &
    NODE=$!
    for _ in $(seq 60); do
        cast block-number --rpc-url http://127.0.0.1:8545 >/dev/null 2>&1 && break
        sleep 0.5
    done
    # Whatever answers there has to be the node that this script started.
    kill -0 "${NODE}"

    rm -f "${KNOMOSIS_L1_MANIFEST}"
    make -C "${ROOT}/solidity" deploy-local
    ( cd "${ROOT}/runtime" && cargo test -p knomosis-l1 --test "${test}" -- --nocapture )
    kill "${NODE}"
    wait "${NODE}" || true
    NODE=
done
echo "verify_posting: PASSED"
