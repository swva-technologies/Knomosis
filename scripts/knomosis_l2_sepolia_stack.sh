#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Knomosis  - A Societal Kernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.  This is free software,
# and you are welcome to redistribute it under certain conditions.  See:
#   https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
#
# knomosis_l2_sepolia_stack.sh — bring up the Knomosis L2 daemon stack against
# a deployed L1 manifest (Sepolia by default) and expose the gateway HTTP/JSON
# + SSE surface for the Licio BFF.  See docs/sepolia_deployment_runbook.md.
#
# It reads a DeploySepolia manifest (deployments/<network>.json) for the
# deploymentId + L1 contract addresses, then launches — in dependency order —
# the CORE read/submit/event stack:
#
#   knomosis-host          (runs the ledger; serves submissions and its events)
#   knomosis-l1            (follows the inbox contract; the ledger takes its
#                           keys, deposits and queued actions from it, and
#                           opens each turn with them; reads back what was
#                           posted; posts the turns of your sequencer's seat,
#                           and gets those of others from their nodes)
#   knomosis-l1 --watch    (compares every claim about the ledger's roots with
#                           what this node has; with a key it has L1 delete the
#                           false ones, and claims too if you ask for it)
#   knomosis-indexer       (stores what is final in a SQLite read model)
#   knomosis-gateway       (fronts host+indexer for Licio; auth on)
#
# The gateway is served PLAINTEXT for a server-to-server Licio Hono BFF by
# default (the bearer token stays server-side).  For a browser-direct client,
# set GW_CORS_ORIGIN and terminate TLS (see the runbook §7).
#
# A part that stops is started again, and every five minutes the script looks
# for what needs a person (`knomosis-l1 --check`).  ALERT_CMD is told of both.
# Run the script itself under systemd, so that it survives a reboot
# (docs/sepolia_deployment_runbook.md §6.2).
#
# Exit codes: 0 clean shutdown · 1 a launch/health step failed · 2 a
# prerequisite (binary/tool/manifest) is missing.
set -euo pipefail

# ---------------------------------------------------------------------------
# Configuration (override via environment)
# ---------------------------------------------------------------------------
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

MANIFEST="${MANIFEST:-${ROOT}/solidity/deployments/sepolia.json}"
RUNDIR="${RUNDIR:-${ROOT}/.knomosis-l2-run}"

# Binaries.  The host runs the Lean `knomosis` binary; the Rust daemons come from the runtime workspace release build.
KNOMOSIS_BIN="${KNOMOSIS_BIN:-${ROOT}/runtime/target/knomosis-production}"
RUST_BIN_DIR="${RUST_BIN_DIR:-${ROOT}/runtime/target/release}"

# Listen addresses (loopback by default — front the gateway with a reverse
# proxy / the Licio BFF, do not expose the host's sockets publicly).
HOST_ADDR="${HOST_ADDR:-127.0.0.1:9101}"
EVENTS_ADDR="${EVENTS_ADDR:-127.0.0.1:9102}"
GW_LISTEN="${GW_LISTEN:-127.0.0.1:8080}"

# Gateway bearer token for the Licio BFF.  If unset it is the one of the last
# run, or a new one the first time; written to a chmod-600 file (the gateway
# refuses a world-readable token file).
GW_TOKEN="${GW_TOKEN:-}"
GW_CORS_ORIGIN="${GW_CORS_ORIGIN:-}"   # e.g. http://localhost:5173 for browser-direct

# Fallback crypto.  knomosis-host refuses a KNOMOSIS_BIN whose `hash-check` or
# `verify-check` fails (a plain `lake build` binary: FNV hash, reject-all
# verifier).  scripts/verify_release_crypto.sh builds the release binary that is
# the default above; set ALLOW_FALLBACK_CRYPTO=1 to run another one locally
# (never for a deployment).
ALLOW_FALLBACK_CRYPTO="${ALLOW_FALLBACK_CRYPTO:-0}"
# Keys registered at genesis, as space-separated ACTOR:PUBKEYHEX entries
# (33-byte SEC1-compressed secp256k1 keys).  Everyone else registers a key
# through the L1 inbox.
GENESIS_KEYS="${GENESIS_KEYS:-}"

# The node knomosis-l1 follows the inbox through, http://host[:port][/path].
# The ledger believes it, so run your own.
L1_RPC_URL="${L1_RPC_URL:-}"

# A beacon node's API, in the same form, for the blobs of posted turns.  They
# are checked against L1's record, so it can be anybody's.  A beacon node drops
# them after some 18 days: a node that comes later adds the archive of another
# one (BLOBS_ADDR there), separated by a space.
L1_BEACON_URL="${L1_BEACON_URL:-}"

# Where the stack keeps the blobs, for good, and where it gives them to others,
# such as 0.0.0.0:7657.
BLOBS_DIR="${BLOBS_DIR:-${RUNDIR}/blobs}"
BLOBS_ADDR="${BLOBS_ADDR:-}"

# The L1 key, in hex, that holds a sequencer's seat; only its owner may read
# the file.  Without one the stack follows L1, and sends signed actions to the
# node whose turn it is.
SEQUENCER_KEY_FILE="${SEQUENCER_KEY_FILE:-}"

# Where the other sequencers' nodes reach the host, such as 0.0.0.0:7656.  Only
# a node with a seat needs it, and the seat's owner announces the public
# address on L1 (see the runbook).
PEER_ADDR="${PEER_ADDR:-}"

# Anything here makes the node relay as well: with the key above it brings
# signed actions to L1 that no sequencer has run within a turn.
RELAY="${RELAY:-}"

# The L1 key, in hex, that pays for refutations; only its owner may read the
# file, and no other program may use it.  Without one a false claim is only
# logged.  With anything in CLAIM it claims every period too, under the bond of
# its address (docs/fault_proof_runbook.md §5).
WATCHER_KEY_FILE="${WATCHER_KEY_FILE:-}"
CLAIM="${CLAIM:-}"

# A command that is run with one argument, a line of text, when a part has
# stopped or something needs a person.  The same text comes at most once an
# hour.  Without one it is only in this script's output.
ALERT_CMD="${ALERT_CMD:-}"

# Addresses that pay for transactions and the least each should have, as
# space-separated ADDRESS:WEI entries.  One that has less is reported, and so
# is what a sequencer among them promised and did not post.
PURSES="${PURSES:-}"

# ---------------------------------------------------------------------------
log()  { echo "[l2-stack] $*"; }
die()  { echo "[l2-stack] ERROR: $*" >&2; exit "${2:-1}"; }
need() { command -v "$1" >/dev/null 2>&1 || die "missing required tool: $1" 2; }

usage() {
    sed -n '9,40p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'
    exit 0
}
if [ "${1:-}" = "--help" ] || [ "${1:-}" = "-h" ]; then usage; fi

# ---------------------------------------------------------------------------
# Prerequisites
# ---------------------------------------------------------------------------
need jq
[ -n "${L1_RPC_URL}" ] || die "set L1_RPC_URL to an L1 node: the ledger opens no turn without it" 2
[ -n "${L1_BEACON_URL}" ] || die "set L1_BEACON_URL to a beacon node: posted turns are read from it" 2
[ -f "${MANIFEST}" ] || die "manifest not found: ${MANIFEST} (run 'make deploy-sepolia' first)" 2
[ -x "${KNOMOSIS_BIN}" ] || die "knomosis binary not found/executable: ${KNOMOSIS_BIN} (run 'scripts/verify_release_crypto.sh')" 2
for b in knomosis-host knomosis-l1 knomosis-indexer knomosis-gateway; do
    [ -x "${RUST_BIN_DIR}/${b}" ] || die "daemon not found: ${RUST_BIN_DIR}/${b} (run 'cd runtime && cargo build --release')" 2
done

# ---------------------------------------------------------------------------
# Parse the manifest
# ---------------------------------------------------------------------------
mf() { jq -er "$1" "${MANIFEST}"; }
DEPLOYMENT_ID="$(mf '.deploymentId')" || die "manifest missing .deploymentId"
CHAIN_ID="$(mf '.chainId')"           || die "manifest missing .chainId"
BRIDGE_ADDR="$(mf '.contracts.KnomosisBridge')"
INBOX_ADDR="$(mf '.contracts.KnomosisInbox')" || die "manifest missing .contracts.KnomosisInbox"

log "manifest:      ${MANIFEST}"
log "network:       $(mf '.network') (chainId ${CHAIN_ID})"
log "deploymentId:  ${DEPLOYMENT_ID}"
log "bridge:        ${BRIDGE_ADDR}"

# PT.2: the host must admit against the policy table the deployment committed
# to: a manifest naming another table than `knomosis policy-table` prints
# means this stack would admit a different policy than the one deployed.
# The hash is keccak-256, so a fallback-crypto smoke run cannot check it.
if [ "${ALLOW_FALLBACK_CRYPTO}" = "1" ]; then
    log "WARNING: ALLOW_FALLBACK_CRYPTO=1, the policy table is not checked against the manifest"
else
    MANIFEST_POLICY_HASH="$(mf '.policyTableHash')" \
        || die "manifest missing .policyTableHash: redeploy with KNOMOSIS_POLICY_TABLE set (make deploy-sepolia)"
    HOST_POLICY_HASH="$("${KNOMOSIS_BIN}" policy-table | sed -n 's/^hash //p')"
    [ -n "${HOST_POLICY_HASH}" ] || die "could not compute the policy-table hash with ${KNOMOSIS_BIN} (a keccak-linked release binary is required)"
    [ "${HOST_POLICY_HASH}" = "${MANIFEST_POLICY_HASH}" ] \
        || die "policy table mismatch: the manifest commits to ${MANIFEST_POLICY_HASH}, this host would admit against ${HOST_POLICY_HASH}"
    log "policy table:  ${HOST_POLICY_HASH} (matches the manifest)"
fi

# ---------------------------------------------------------------------------
# Run directory + gateway token
# ---------------------------------------------------------------------------
mkdir -p "${RUNDIR}"
EVENT_LOG="${RUNDIR}/knomosis-l2.log"
INDEXER_DB="${RUNDIR}/indexer.sqlite"
TOKEN_FILE="${RUNDIR}/gateway-token"
L1_SOCKET="${RUNDIR}/l1.sock"

if [ -z "${GW_TOKEN}" ] && [ -s "${TOKEN_FILE}" ]; then
    GW_TOKEN="$(cat "${TOKEN_FILE}")"
elif [ -z "${GW_TOKEN}" ]; then
    GW_TOKEN="$(head -c 24 /dev/urandom | od -An -tx1 | tr -d ' \n')"
fi
umask 077
printf '%s\n' "${GW_TOKEN}" > "${TOKEN_FILE}"
chmod 600 "${TOKEN_FILE}"

# ---------------------------------------------------------------------------
# Process management
# ---------------------------------------------------------------------------
declare -a PIDS=()
declare -a NAMES=()
declare -a COMMANDS=()
cleanup() {
    log "shutting down (${#PIDS[@]} daemons) ..."
    # Reverse order: gateway first, host last.
    for ((i=${#PIDS[@]}-1; i>=0; i--)); do
        kill "${PIDS[i]}" 2>/dev/null || true
    done
    wait "${PIDS[@]}" 2>/dev/null || true
    log "stopped."
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

launch() {  # index: start the program, and note its process id
    local name="${NAMES[$1]}"
    eval "${COMMANDS[$1]}" >>"${RUNDIR}/${name}.out" 2>&1 &
    PIDS[$1]="$!"
    echo "$!" > "${RUNDIR}/${name}.pid"
}

spawn() {
    local name="$1" i="${#NAMES[@]}"; shift
    log "starting ${name}: $*"
    NAMES+=("${name}"); COMMANDS+=("exec $(printf '%q ' "$@")")
    : > "${RUNDIR}/${name}.out"
    launch "${i}"
    # Fail fast if it dies immediately.
    sleep 1
    if ! kill -0 "${PIDS[i]}" 2>/dev/null; then
        echo "----- ${name} output -----" >&2; tail -20 "${RUNDIR}/${name}.out" >&2 || true
        die "${name} failed to start"
    fi
}

# A signal is handled at once during a wait, and only after any other command.
run_and_wait() { "$@" & wait "$!"; }

declare -A ALERTED=()
alert() {
    log "ALERT: $1"
    [ -n "${ALERT_CMD}" ] || return 0
    [ $((SECONDS - ${ALERTED[$1]:--3600})) -ge 3600 ] || return 0
    ALERTED[$1]="${SECONDS}"
    run_and_wait timeout 30 "${ALERT_CMD}" "$1" || log "ALERT_CMD failed"
}

wait_tcp() {  # host:port, timeout_s
    local hp="$1" t="${2:-20}" h="${1%%:*}" p="${1##*:}"
    for ((i=0; i<t*2; i++)); do
        (exec 3<>"/dev/tcp/${h}/${p}") 2>/dev/null && { exec 3>&- 3<&-; return 0; }
        sleep 0.5
    done
    return 1
}

wait_file() {  # path, timeout_s — wait for a file to exist (e.g. the indexer DB)
    local f="$1" t="${2:-20}"
    for ((i=0; i<t*2; i++)); do
        [ -e "${f}" ] && return 0
        sleep 0.5
    done
    return 1
}

# ---------------------------------------------------------------------------
# Launch the core L2 stack (dependency order)
# ---------------------------------------------------------------------------
HOST_ARGS=(
    --listen "${HOST_ADDR}"
    --events-listen "${EVENTS_ADDR}"
    --knomosis-log "${EVENT_LOG}"
    --knomosis-binary "${KNOMOSIS_BIN}"
    --deployment-id "${DEPLOYMENT_ID}"
    --l1-socket "${L1_SOCKET}"
    --persistent-connections
)
[ -z "${PEER_ADDR}" ] || HOST_ARGS+=(--peer-listen "${PEER_ADDR}")
if [ "${ALLOW_FALLBACK_CRYPTO}" = "1" ]; then
    log "WARNING: ALLOW_FALLBACK_CRYPTO=1, the host will drive a fallback-crypto kernel"
    HOST_ARGS+=(--insecure-allow-fallback-crypto)
fi
GENESIS_KEY_ARGS=()
for k in ${GENESIS_KEYS}; do GENESIS_KEY_ARGS+=(--genesis-key "${k}"); done
HOST_ARGS+=("${GENESIS_KEY_ARGS[@]}")
spawn host "${RUST_BIN_DIR}/knomosis-host" "${HOST_ARGS[@]}"
wait_tcp "${HOST_ADDR}" || die "host did not open ${HOST_ADDR}"

# What both processes of knomosis-l1 read.
L1_COMMON=(--l1-rpc "${L1_RPC_URL}" --inbox "${INBOX_ADDR}" --host-socket "${L1_SOCKET}" --blobs "${BLOBS_DIR}")
for url in ${L1_BEACON_URL}; do L1_COMMON+=(--l1-beacon "${url}"); done
L1_ARGS=("${L1_COMMON[@]}" --promises "${RUNDIR}/promises")
[ -z "${BLOBS_ADDR}" ] || L1_ARGS+=(--blobs-listen "${BLOBS_ADDR}")
if [ -n "${SEQUENCER_KEY_FILE}" ]; then
    L1_ARGS+=(--key-file "${SEQUENCER_KEY_FILE}")
    if [ -n "${RELAY}" ]; then
        L1_ARGS+=(--relay)
    fi
else
    log "no SEQUENCER_KEY_FILE: signed actions go to the nodes of other seats"
fi
spawn l1 "${RUST_BIN_DIR}/knomosis-l1" "${L1_ARGS[@]}"

WATCH_ARGS=(--watch "${L1_COMMON[@]}")
if [ -n "${WATCHER_KEY_FILE}" ]; then
    WATCH_ARGS+=(--key-file "${WATCHER_KEY_FILE}")
    if [ -n "${CLAIM}" ]; then
        WATCH_ARGS+=(--claim)
    fi
else
    log "no WATCHER_KEY_FILE: a false claim is only logged"
fi
spawn watcher "${RUST_BIN_DIR}/knomosis-l1" "${WATCH_ARGS[@]}"

INDEXER_ARGS=(--subscribe "${EVENTS_ADDR}" --storage "${INDEXER_DB}" "${GENESIS_KEY_ARGS[@]}")
spawn indexer "${RUST_BIN_DIR}/knomosis-indexer" "${INDEXER_ARGS[@]}"
# The gateway opens the indexer SQLite in READ-ONLY mode, which fails if the
# file does not exist yet — wait for the indexer to create it before starting
# the gateway (the indexer has no listening port to wait_tcp on).
wait_file "${INDEXER_DB}" || die "indexer did not create ${INDEXER_DB}"

GW_ARGS=(
    --listen "${GW_LISTEN}"
    --host-addr "${HOST_ADDR}"
    --events-addr "${EVENTS_ADDR}"
    --indexer-db "${INDEXER_DB}"
    --l1-rpc "${L1_RPC_URL}"
    --inbox "${INBOX_ADDR}"
    --auth-token-file "${TOKEN_FILE}"
    --deployment-id "${DEPLOYMENT_ID}"
)
[ -n "${GW_CORS_ORIGIN}" ] && GW_ARGS+=(--cors-origin "${GW_CORS_ORIGIN}")
spawn gateway "${RUST_BIN_DIR}/knomosis-gateway" "${GW_ARGS[@]}"
wait_tcp "${GW_LISTEN}" || die "gateway did not open ${GW_LISTEN}"

CHECK=(
    "${RUST_BIN_DIR}/knomosis-l1" --check
    --l1-rpc "${L1_RPC_URL}"
    --inbox "${INBOX_ADDR}"
    --host-socket "${L1_SOCKET}"
    --promises "${RUNDIR}/promises"
)
for purse in ${PURSES}; do CHECK+=(--purse "${purse}"); done

# ---------------------------------------------------------------------------
# Ready — print the Licio connection info
# ---------------------------------------------------------------------------
echo
log "================= L2 stack up ================="
log "Gateway (for the Licio BFF):  http://${GW_LISTEN}"
log "  Bearer token file (0600):   ${TOKEN_FILE}"
log "                              (read it with:  cat ${TOKEN_FILE})"
[ -n "${GW_CORS_ORIGIN}" ] && log "  Browser CORS origin:        ${GW_CORS_ORIGIN}"
log "  OpenAPI contract:           docs/api/gateway.openapi.yaml"
log "  Health:  curl http://${GW_LISTEN}/readyz"
log "  Info:    curl -H \"Authorization: Bearer \$(cat ${TOKEN_FILE})\" http://${GW_LISTEN}/v1/info"
log "Run dir (logs/sqlite/log):    ${RUNDIR}"
log "What needs a person:          ${CHECK[*]}"
log "Ctrl-C to tear the stack down."
echo

# ---------------------------------------------------------------------------
# Keep it up
# ---------------------------------------------------------------------------
CHECK_SECONDS=300
checked="${SECONDS}"
while true; do
    run_and_wait sleep 5
    for i in "${!PIDS[@]}"; do
        if ! kill -0 "${PIDS[i]}" 2>/dev/null; then
            launch "${i}"
            alert "${NAMES[i]} stopped and was started again; see ${RUNDIR}/${NAMES[i]}.out"
        fi
    done
    if [ $((SECONDS - checked)) -ge "${CHECK_SECONDS}" ]; then
        checked="${SECONDS}"
        # Status 2 and a line for each thing, or another status and an error.
        if ! run_and_wait timeout 120 "${CHECK[@]}" >"${RUNDIR}/check.out" 2>&1; then
            [ -s "${RUNDIR}/check.out" ] || echo "the check did not end" > "${RUNDIR}/check.out"
            while IFS= read -r line; do alert "${line}"; done < "${RUNDIR}/check.out"
        fi
    fi
done
