#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Knomosis  - A Societal Kernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

# The whole system on one machine: a local L1 node with the suite deployed as on
# Sepolia, the ledger's `knomosis` binary with both production adaptors, and
# the daemons around it.  Each test of `runtime/knomosis-l1/tests` gets an L1 of
# its own.  Without arguments:
#
#   live_stack        the programs as an operator runs them, by
#                     scripts/knomosis_l2_sepolia_stack.sh: a user deposits,
#                     acts through the gateway and is paid on L1
#   production_kernel a user who arrives through L1 alone, against the binary
#   live_l1           two sequencers do what they should
#   live_sequencers   three do not
#   live_postings     orders of one swap round at two sequencers, and slots that
#                     nobody should have posted
#   live_claims       some people claim false roots
#   live_chaos        L1 is hard to reach besides, and takes blocks back
#
# `scripts/e2e.sh -- COMMAND...` gives such an L1 to a command instead, for the
# clients of the gateway: it finds the deployment in KNOMOSIS_L1_MANIFEST.
#
# KNOMOSIS_PRODUCTION_BINARY is such a `knomosis`; without it
# scripts/verify_release_crypto.sh builds one.  Needs foundry, cargo and jq, and
# port 8545.  Some ten minutes, half of them for the binary.

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="/usr/local/foundry/bin:${PATH}"
export KNOMOSIS_L1_MANIFEST="${ROOT}/solidity/deployments/anvil.json"
if [ -z "${KNOMOSIS_PRODUCTION_BINARY:-}" ]; then
    "${ROOT}/scripts/verify_release_crypto.sh"
    KNOMOSIS_PRODUCTION_BINARY="${ROOT}/runtime/target/knomosis-production"
fi
export KNOMOSIS_PRODUCTION_BINARY
# A test that finds no binary fails, and does not skip.
export KNOMOSIS_REQUIRE_PRODUCTION_BINARY=1
# The contracts judge claims by the ledger's own policy, from its own start.
KNOMOSIS_POLICY_TABLE="$("${KNOMOSIS_PRODUCTION_BINARY}" policy-table | sed -n 's/^encoding //p')"
export KNOMOSIS_POLICY_TABLE
KNOMOSIS_GENESIS_STATE_COMMIT="$("${KNOMOSIS_PRODUCTION_BINARY}" genesis-root)"
export KNOMOSIS_GENESIS_STATE_COMMIT
# Nothing is looked up on public servers.
export FOUNDRY_OFFLINE=true

NODE=
trap '[ -z "${NODE}" ] || kill "${NODE}" 2>/dev/null || true' EXIT

RUN=()
if [ "${1:-}" = -- ]; then
    RUN=("${@:2}")
    set -- "$2"
fi
[ $# -gt 0 ] || set -- live_stack production_kernel live_l1 live_sequencers live_postings live_claims live_chaos
# The programs that live_stack starts.
( cd "${ROOT}/runtime" && cargo build -p knomosis-host -p knomosis-l1 -p knomosis-indexer -p knomosis-gateway )
for test in "$@"; do
    # The node keeps 2 GB of old states on disk otherwise, and leaves them
    # there.  The tests take back fewer blocks than it keeps in memory.
    anvil --silent --hardfork amsterdam --gas-limit 60000000 \
        --prune-history 100 --port 8545 &
    NODE=$!
    for _ in $(seq 60); do
        cast block-number --rpc-url http://127.0.0.1:8545 >/dev/null 2>&1 && break
        sleep 0.5
    done
    # Whatever answers there has to be the node that this script started.
    kill -0 "${NODE}"

    rm -f "${KNOMOSIS_L1_MANIFEST}"
    make -C "${ROOT}/solidity" deploy-local
    if [ ${#RUN[@]} -gt 0 ]; then
        "${RUN[@]}"
    else
        ( cd "${ROOT}/runtime" && cargo test -p knomosis-l1 --test "${test}" -- --nocapture )
    fi
    kill "${NODE}"
    wait "${NODE}" || true
    NODE=
done
echo "e2e: PASSED"
