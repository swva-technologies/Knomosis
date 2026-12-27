#!/usr/bin/env bash
# Knomosis  - A Societal Kernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
#
# ============================================================================
#  deploy_sepolia_launch.sh — one-command VALUE-BEARING Sepolia launch
# ============================================================================
#
#  Chains the whole launch execution into a single, fail-fast, confirm-before-
#  broadcast command:
#
#    1. Load + validate the deploy env (every required value present, no
#       leftover `SET-THIS…` placeholder).
#    2. F-1 / F-2 trust-binding gate (scripts/verify_release_crypto.sh) — a
#       fallback hash / signature verifier must NEVER reach a value-bearing
#       deploy.  REQUIRED; skippable only with --skip-crypto-gate.
#    3. Dry-run against a Sepolia FORK (forge script --fork-url) — catches every
#       config error (cap ordering, a BOLD token with no code) WITHOUT
#       spending gas. A fork (not a bare in-memory chain) so the real on-chain
#       BOLD token the bridge constructor checks is present.
#    4. Confirm (interactive, unless --yes), then the REAL Sepolia broadcast +
#       Etherscan source-verification (make deploy-sepolia).
#    5. Print the emitted addresses manifest.
#    6. Optionally bring up the L2 daemon stack against it (--with-l2-stack).
#
#  USAGE
#    ./scripts/deploy_sepolia_launch.sh [ENV_FILE] [flags]
#
#    ENV_FILE            Path to the filled deploy env (default:
#                        solidity/deploy.sepolia.env).  Start from
#                        solidity/deploy.sepolia.env.example.
#
#    --dry-run           Stop after the dry-run; never broadcast.
#    --yes               Skip the interactive pre-broadcast confirmation.
#    --with-l2-stack     After a successful deploy, run
#                        scripts/knomosis_l2_sepolia_stack.sh against the
#                        emitted manifest.
#    --skip-crypto-gate  Skip the F-1/F-2 gate (NOT recommended; for a rerun
#                        where you already proved it green this session).
#    -h | --help         This help.
#
#  See docs/launch_execution_checklist.md for the full pre/post-flight
#  checklist and docs/sepolia_deployment_runbook.md for the reference
#  procedure this wraps.
# ============================================================================

set -euo pipefail

# --- locate the repo root (this script lives in <root>/scripts/) -----------
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

ENV_FILE="${ROOT}/solidity/deploy.sepolia.env"
DRY_RUN_ONLY=0
ASSUME_YES=0
WITH_L2_STACK=0
SKIP_CRYPTO_GATE=0

log()  { printf '\033[1;34m[launch]\033[0m %s\n' "$*"; }
warn() { printf '\033[1;33m[launch:warn]\033[0m %s\n' "$*" >&2; }
die()  { printf '\033[1;31m[launch:error]\033[0m %s\n' "$*" >&2; exit 1; }

# --- args ------------------------------------------------------------------
for arg in "$@"; do
  case "${arg}" in
    --dry-run)          DRY_RUN_ONLY=1 ;;
    --yes|-y)           ASSUME_YES=1 ;;
    --with-l2-stack)    WITH_L2_STACK=1 ;;
    --skip-crypto-gate) SKIP_CRYPTO_GATE=1 ;;
    -h|--help)
      sed -n '9,52p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'
      exit 0 ;;
    -*) die "unknown flag: ${arg} (try --help)" ;;
    *)  ENV_FILE="${arg}" ;;
  esac
done

# --- load + validate the env ----------------------------------------------
[ -f "${ENV_FILE}" ] || die "env file not found: ${ENV_FILE}
  Copy the template first:  cp solidity/deploy.sepolia.env.example ${ENV_FILE}"

log "loading deploy env: ${ENV_FILE}"
# shellcheck disable=SC1090
set -a; source "${ENV_FILE}"; set +a

# Each must be set AND must not still carry a `SET-THIS…` placeholder, those with
# a default in DeploySepolia too where the default is a choice that cannot be
# taken back: a bridge that takes ETH alone, and a pool that no deposit feeds.
REQUIRED_VARS=(
  SEPOLIA_RPC_URL ETHERSCAN_API_KEY
  KNOMOSIS_BOLD_TOKEN KNOMOSIS_AMM_SEED_RATIO_BPS
  KNOMOSIS_GENESIS_STATE_COMMIT KNOMOSIS_POLICY_TABLE
)

missing=()
for v in "${REQUIRED_VARS[@]}"; do
  val="${!v:-}"
  if [ -z "${val}" ] || printf '%s' "${val}" | grep -q 'SET-THIS'; then
    missing+=("${v}")
  fi
done

# Normalise the signer.  A leftover `SET-THIS…` placeholder in
# KNOMOSIS_DEPLOYER_ACCOUNT must NOT shadow a real PRIVATE_KEY: `solidity/
# Makefile`'s deploy-sepolia prefers ANY non-empty account, so it would run
# `--account SET-THIS-…` and the documented raw-key fallback would fail after
# the dry-run.  Unset the placeholder so PRIVATE_KEY is reachable.
if [ -n "${KNOMOSIS_DEPLOYER_ACCOUNT:-}" ] && printf '%s' "${KNOMOSIS_DEPLOYER_ACCOUNT}" | grep -q 'SET-THIS'; then
  unset KNOMOSIS_DEPLOYER_ACCOUNT
fi
# Exactly one signer path must be provided (keystore preferred).
if [ -z "${KNOMOSIS_DEPLOYER_ACCOUNT:-}" ]; then
  if [ -z "${PRIVATE_KEY:-}" ] || printf '%s' "${PRIVATE_KEY:-}" | grep -q 'SET-THIS'; then
    missing+=("KNOMOSIS_DEPLOYER_ACCOUNT (keystore) or PRIVATE_KEY (raw)")
  fi
fi

if [ "${#missing[@]}" -gt 0 ]; then
  die "these required values are unset or still placeholders in ${ENV_FILE}:
    - ${missing[*]}
  Fill them in (see the comments in deploy.sepolia.env.example), then re-run."
fi

command -v forge >/dev/null 2>&1 || die "forge (Foundry) not found on PATH; install per docs/sepolia_deployment_runbook.md §1"
foundry="$(sed -n 's/^FOUNDRY_VERSION="v\(.*\)"$/\1/p' "${ROOT}/scripts/setup.sh")"
forge --version | grep -qF "${foundry}" \
  || die "forge is not Foundry ${foundry}, whose gas prices are Sepolia's; run ./scripts/setup.sh --solidity-only"

log "env validated"
log "  deployer:   ${KNOMOSIS_DEPLOYER_ACCOUNT:-<raw PRIVATE_KEY>}"
log "  bold token: ${KNOMOSIS_BOLD_TOKEN} (zero: the bridge takes ETH alone)"
log "  amm seed:   ${KNOMOSIS_AMM_SEED_RATIO_BPS} bps of each fee (0: no deposit feeds the swap pool)"

# --- step 1: F-1 / F-2 trust-binding gate ----------------------------------
if [ "${SKIP_CRYPTO_GATE}" -eq 0 ]; then
  log "F-1/F-2 gate: proving a single knomosis binary links BOTH production adaptors…"
  "${ROOT}/scripts/verify_release_crypto.sh" \
    || die "F-1/F-2 crypto gate FAILED — a fallback hash/verifier must never reach a value-bearing deploy. Aborting."
  log "F-1/F-2 gate: PASSED (production keccak256 + secp256k1 linked)."
else
  warn "skipping the F-1/F-2 crypto gate (--skip-crypto-gate)"
fi

# --- step 2: dry-run against a Sepolia FORK --------------------------------
# On an empty in-memory chain the BOLD token has no code, and the bridge would
# refuse it.
log "dry-run: simulating the full deploy against a Sepolia fork (no broadcast)…"
# The simulation writes its manifest too.  It goes to a file of its own under
# `deployments/`, so that the real one never names addresses nobody deployed.
dryrun_manifest_rel="deployments/.sepolia-dryrun.$$.json"
trap 'rm -f "${ROOT}/solidity/${dryrun_manifest_rel}"' EXIT

( cd "${ROOT}/solidity" \
    && make step-verifier \
    && KNOMOSIS_MANIFEST_OUT="${dryrun_manifest_rel}" \
       FOUNDRY_PROFILE=deploy forge script script/DeploySepolia.s.sol --fork-url "${SEPOLIA_RPC_URL}" ) \
  || die "dry-run FAILED — fix the reported config error before broadcasting."
rm -f "${ROOT}/solidity/${dryrun_manifest_rel}"
log "dry-run: PASSED — the config produces a consistent deployment on a Sepolia fork."

if [ "${DRY_RUN_ONLY}" -eq 1 ]; then
  log "--dry-run set: stopping before the real broadcast."
  exit 0
fi

# --- step 3: confirm, then broadcast ---------------------------------------
if [ "${ASSUME_YES}" -eq 0 ]; then
  printf '\033[1;33m[launch]\033[0m About to BROADCAST a value-bearing deploy to Sepolia and spend real test-ETH.\n'
  # Redact the RPC credential before printing.  A credential can live in three
  # places in the URL: the PATH (`/v3/<key>`, `/v2/<key>` — Infura/Alchemy), the
  # userinfo (`user:pass@host`), or a query/fragment stuck straight to the
  # authority (`host?token=…`).  Print scheme+host[:port] ONLY: take the
  # authority, drop a trailing query/fragment, then drop userinfo up to the last
  # `@`.  Everything after the authority is masked.
  _rpc_rest="${SEPOLIA_RPC_URL#*://}"
  _rpc_auth="${_rpc_rest%%/*}"    # authority (+ ?query/#frag when there is no path)
  _rpc_auth="${_rpc_auth%%[?#]*}" # drop a query/fragment attached to the authority
  _rpc_auth="${_rpc_auth##*@}"    # drop userinfo up to and including the last '@'
  if [ "${_rpc_rest}" != "${SEPOLIA_RPC_URL}" ]; then
    _rpc_display="${SEPOLIA_RPC_URL%%://*}://${_rpc_auth}/<redacted>"
  else
    _rpc_display="${_rpc_auth}/<redacted>"
  fi
  printf '        RPC: %s\n' "${_rpc_display}"
  read -r -p "        Type 'deploy' to proceed: " confirm
  [ "${confirm}" = "deploy" ] || die "aborted (no 'deploy' confirmation)."
fi

log "broadcasting to Sepolia + verifying sources on Etherscan…"
( cd "${ROOT}/solidity" && make deploy-sepolia ) \
  || die "deploy FAILED during broadcast/verify — inspect the forge output above.
  Do not start again if a transaction was sent: go on with --resume (docs/sepolia_deployment_runbook.md §4.2)."

_manifest_out="${KNOMOSIS_MANIFEST_OUT:-deployments/sepolia.json}"
MANIFEST="${ROOT}/solidity/${_manifest_out}"
log "deploy COMPLETE."
if [ -f "${MANIFEST}" ]; then
  log "addresses manifest: ${MANIFEST}"
else
  warn "expected manifest not found at ${MANIFEST}; check the forge output for the real path."
fi

# --- step 4: optional L2 stack bring-up ------------------------------------
if [ "${WITH_L2_STACK}" -eq 1 ]; then
  log "bringing up the L2 daemon stack against the manifest…"
  MANIFEST="${MANIFEST}" "${ROOT}/scripts/knomosis_l2_sepolia_stack.sh" \
    || die "L2 stack bring-up FAILED — see the output above."
  log "L2 stack up."
else
  log "next: bring up the L2 stack when ready →  MANIFEST=${MANIFEST} ./scripts/knomosis_l2_sepolia_stack.sh"
fi

log "done.  Post-deploy steps: docs/launch_execution_checklist.md."
