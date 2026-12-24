#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# Knomosis  - A Societal Kernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See:
#   https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
"""
Knomosis economic / incentive simulation (Workstream P2).

Turns the *qualitative* incentive condition IC-7 of
`docs/economic_incentive_analysis.md` into a *quantitative* harness:
it models the claims about state roots numerically, sweeps the gas price,
the tip and the number of bonds, and prints the incentive-compatible
envelope as markdown tables.

This is the calibration tool that E-1 and E-5 of the analysis name.

It is ALSO a check: `--assert` (the default) verifies that the
condition holds across the swept grid and exits non-zero if
it does not --- so a green run is a quantitative confirmation that
the analysis's claims are internally consistent.  No numbers here are
"the" deployment parameters (those are immutable per deployment); the
output is the *envelope* a deployment must sit inside.

Pure stdlib; deterministic; no external dependencies.

Usage:
  scripts/economic_simulation.py            # print report + assert invariants
  scripts/economic_simulation.py --no-assert  # report only (never fails)

Exit codes:
  0  report printed and (unless --no-assert) IC-7 held
  1  IC-7 was violated in the swept grid
"""

from __future__ import annotations

import math
import sys
from dataclasses import dataclass

GWEI = 1e-9                    # 1 gwei in ETH


def gas_cost_eth(gas: int, gas_price_gwei: float) -> float:
    """Convert a gas amount at a gas price (gwei) to ETH."""
    return gas * gas_price_gwei * GWEI


# --------------------------------------------------------------------------
# Claims and one-transaction refutations (remediation plan RF.4).  One bond
# covers all claims of a claimant; one refutation burns it.  The refund is the
# gas used at the block's base fee plus a fixed tip, and at most the bond.
# --------------------------------------------------------------------------

TX_GAS = 2**24                 # the most one L1 transaction may use (EIP-7825)
BLOCK_GAS = 60_000_000         # L1's block gas limit (60M since November 2025)
CLAIM_BOND_ETH = 17.0
DESIGN_PRICE_GWEI = 1_000.0    # the highest base fee the design allows for
FIXED_TIP_GWEI = 2.0           # refunded on top of the base fee
BLOCKS_PER_DAY = 7_200
STAND_BLOCKS = 7 * BLOCKS_PER_DAY    # how long a claim stands
NOTICE_BLOCKS = BLOCKS_PER_DAY       # a watcher's time to notice and prepare
CUTOFF_BLOCKS = BLOCKS_PER_DAY       # no rival counts later than this
EXIT_BLOCKS = 31 * BLOCKS_PER_DAY    # an unsettled period closes the chain
ETH_SUPPLY = 121_000_000.0     # roughly; what no attacker has

# Refutations a block takes without going over its gas target (half its
# limit), so that they never raise the base fee by themselves.
REFUTATIONS_PER_BLOCK = (BLOCK_GAS // 2) // TX_GAS


@dataclass
class AttackOutcome:
    bonds: int                 # false bonds, each needing its own refutation
    attacker_loss_eth: float   # the bonds; posting the claims comes on top
    watcher_loss_eth: float    # gas the refunds do not cover
    blocks: int                # that the refutations need


def simulate_false_claims(bonds: int, base_fee_gwei: float, tip_gwei: float) -> AttackOutcome:
    """`bonds` false claims refuted by the dearest transactions there are."""
    paid = gas_cost_eth(TX_GAS, base_fee_gwei + tip_gwei)
    refund = min(CLAIM_BOND_ETH, gas_cost_eth(TX_GAS, base_fee_gwei + FIXED_TIP_GWEI), paid)
    return AttackOutcome(
        bonds=bonds,
        attacker_loss_eth=bonds * CLAIM_BOND_ETH,
        watcher_loss_eth=bonds * (paid - refund),
        blocks=math.ceil(bonds / REFUTATIONS_PER_BLOCK),
    )


def blocks_until_broke(base_fee_gwei: float, budget_eth: float) -> int:
    """How many full blocks in a row `budget_eth` buys, when each raises the
    base fee by an eighth (EIP-1559)."""
    blocks, spent = 0, 0.0
    while spent <= budget_eth:
        spent += gas_cost_eth(BLOCK_GAS, base_fee_gwei)
        base_fee_gwei *= 1.125
        blocks += 1
    return blocks


# --------------------------------------------------------------------------
# Report
# --------------------------------------------------------------------------

def fmt_eth(x: float) -> str:
    return f"{x:.4f}"


def section_claims() -> bool:
    ok = True
    print("## Claims and one-transaction refutations (IC-7)\n")
    print(f"Bond {CLAIM_BOND_ETH:g} ETH; a refutation of {TX_GAS:,} gas, the most a transaction "
          f"may use; {REFUTATIONS_PER_BLOCK} per block, which keeps blocks at their gas target.\n")

    covered = CLAIM_BOND_ETH / gas_cost_eth(TX_GAS, 1.0)
    print(f"**The refund is whole up to {covered:,.0f} gwei**, base fee and fixed tip together.\n")
    if covered < DESIGN_PRICE_GWEI + FIXED_TIP_GWEI:
        print(f"  !! BOND TOO SMALL for {DESIGN_PRICE_GWEI:g} gwei")
        ok = False

    print("**What one false bond costs each side**, by the price the watcher pays:\n")
    print("| base fee | tip | attacker | watcher |")
    print("|---|---|---|---|")
    for fee, tip in [(10.0, FIXED_TIP_GWEI), (10.0, 20.0), (10.0, 100.0),
                     (DESIGN_PRICE_GWEI, FIXED_TIP_GWEI), (DESIGN_PRICE_GWEI, 100.0)]:
        out = simulate_false_claims(1, fee, tip)
        print(f"| {fee:g} gwei | {tip:g} gwei | {out.attacker_loss_eth:g} ETH | "
              f"{fmt_eth(out.watcher_loss_eth)} ETH |")
        if out.watcher_loss_eth * 10 > out.attacker_loss_eth:
            print(f"  !! CHEAP GRIEFING at {fee:g} + {tip:g} gwei")
            ok = False
    print()

    window = STAND_BLOCKS - NOTICE_BLOCKS
    print(f"**Many false bonds at once.**  The refutations have {window:,} blocks: seven days "
          "less one to notice.\n")
    print("| false bonds | attacker loses | blocks needed | share of the time |")
    print("|---|---|---|---|")
    for bonds in [1, 100, 1_000, 10_000]:
        out = simulate_false_claims(bonds, DESIGN_PRICE_GWEI, FIXED_TIP_GWEI)
        print(f"| {bonds:,} | {out.attacker_loss_eth:,.0f} ETH | {out.blocks:,} | "
              f"{out.blocks / window:.1%} |")
        if out.blocks > window:
            print(f"  !! TOO SLOW: {bonds:,} refutations do not fit")
            ok = False
    overflow = window * REFUTATIONS_PER_BLOCK
    late = CUTOFF_BLOCKS * REFUTATIONS_PER_BLOCK
    stall = late + (EXIT_BLOCKS - STAND_BLOCKS) * REFUTATIONS_PER_BLOCK
    print(f"\n- To leave one false claim standing takes more than {overflow:,} bonds, "
          f"{overflow * CLAIM_BOND_ETH:,.0f} ETH.")
    print(f"- Rivals shown just before the cut-off delay a true claim only beyond the first "
          f"{late:,}, and then by one block for each {CLAIM_BOND_ETH / REFUTATIONS_PER_BLOCK:g} ETH.")
    print(f"- To hold a period up until the chain closes takes about {stall:,} bonds, "
          f"{stall * CLAIM_BOND_ETH:,.0f} ETH.")
    broke = blocks_until_broke(1.0, ETH_SUPPLY)
    print(f"- To keep refutations out by filling every block takes all the ETH there is within "
          f"{broke} blocks, {broke / 5:.0f} minutes, from a base fee of 1 gwei.\n")
    if broke >= NOTICE_BLOCKS:
        print("  !! CENSORSHIP BY PRICE lasts longer than the watcher's reserve")
        ok = False
    print(f"_IC-7: {'HELD' if ok else 'VIOLATED'}._\n")
    return ok


def main() -> int:
    do_assert = "--no-assert" not in sys.argv[1:]
    print("# Knomosis — Quantitative Economic Simulation\n")
    print("> Generated by `scripts/economic_simulation.py`.  Companion to "
          "`docs/economic_incentive_analysis.md` (turns its IC conditions into "
          "numbers + a swept envelope).  Figures are order-of-magnitude "
          "ENVELOPES, not a deployment's exact immutable parameters.\n")
    all_ok = section_claims()

    if do_assert and not all_ok:
        print("ECONOMIC SIMULATION: IC-7 was VIOLATED.",
              file=sys.stderr)
        return 1
    print("Economic simulation complete"
          + ("; IC-7 held." if all_ok else " (--no-assert)."))
    return 0


if __name__ == "__main__":
    sys.exit(main())
