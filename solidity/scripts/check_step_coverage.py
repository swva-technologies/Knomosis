#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# Knomosis  - A Societal Kernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
"""Coverage gate for the generated step corpus (remediation plan MX.3).

    check_step_coverage.py lcov.info

Reads the lcov report of a `forge coverage` run of
`test_generated_corpus_matches_lean` alone and fails on any line or
branch of the step verifier, or of the admission rules, that the corpus
does not reach.  A line the corpus cannot reach is listed in `UNREACHED`
with the reason; an entry that the corpus does reach, or that names no
line, fails as stale.

Two things the instrumentation reports as unreached are not holes, and
are skipped: the lines of an `assembly` block, which it does not
instrument, and the `else` side of an `else if` chain, whose next arm
has a record of its own.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

STEP = "src/contracts/KnomosisStepVMRoot.sol"
WALK = "src/lib/SmtMultiVerifier.sol"
PLAN = "src/lib/StepPlan.sol"
WRITES = "src/lib/StepWrites.sol"
ROOM_FIELDS = "src/lib/RoomFields.sol"
ROOMS = "src/lib/RoomSteps.sol"
SWAPS = "src/lib/SwapSteps.sol"
DEALS = "src/lib/DealSteps.sol"
LAWS = "src/contracts/KnomosisStepLaws.sol"
ADMISSION = "src/lib/Admission.sol"

DEPLOY = "deploy-time check, not part of a step"
FRONTIER = "`_requireFrontier` has checked that the cell is opened"
EXIT = "the bridge's exit asks for it, which `ExitClaim.t.sol` holds to Lean"
SILENT = "compiles to no instruction of its own; the lines around it are reached"

# (file, a line's text, or a function whose whole body it stands for): reason
UNREACHED = {
    (STEP, "function assertConsistent"): DEPLOY,
    (STEP, "function widestFrontier"): DEPLOY,
    (WRITES, "return type(uint256).max;"): SILENT,
    (WRITES, "if (i == type(uint256).max) revert FrontierMissingCell(i);"): FRONTIER,
    (STEP, "revert WriteSetMismatch(i);"): FRONTIER,
    (WALK, "if (opened.length == 0) revert MultiProofEmpty();"):
        "a step opens the poster's budget at least",
    (WALK, "function rootOf"):
        "one-cell openings of the action tree and the registry, not part of a step",
    (WRITES, "revert ActionNotAdjudicable(cellKind);"): FRONTIER,
    (ROOMS, "applies = true;"): SILENT,
    (SWAPS, "return true;"): SILENT,
    (SWAPS, "return offset;"): SILENT,
    (SWAPS, "function orderPays"): EXIT,
    (DEALS, "return true;"): SILENT,
    (DEALS, "return from;"): SILENT,
    (DEALS, "function dueAt"): EXIT,
    (DEALS, "if (party == Party.Payer) return d.payer;"): EXIT,
    (WRITES, "function namedDraw"):
        "the refuter's question about a ballot, which the generated segments ask",
}


def block_end(lines: list[str], start: int) -> int:
    """The line (from 0) that closes the first brace opened at or after `start`."""
    depth, opened = 0, False
    for i in range(start, len(lines)):
        code = lines[i].split("//")[0]
        for ch in code:
            if ch == "{":
                depth, opened = depth + 1, True
            elif ch == "}":
                depth -= 1
                if opened and depth == 0:
                    return i
    raise SystemExit(f"check_step_coverage: unbalanced braces after line {start + 1}")


def assembly_lines(lines: list[str]) -> set[int]:
    """Every line inside an `assembly` block, from 1."""
    inside: set[int] = set()
    for i, line in enumerate(lines):
        if re.match(r"\s*assembly\b", line):
            inside.update(range(i + 1, block_end(lines, i) + 2))
    return inside


def chained_else(lines: list[str], number: int) -> bool:
    """Whether the `if` at `number` (from 1) goes on with `else if`."""
    return re.match(r"\s*\} else if\b", lines[block_end(lines, number - 1)]) is not None


def holes(name: str, records: list[str], lines: list[str]) -> set[int]:
    """The unreached lines of a file, from 1: its own or a branch's."""
    skipped = assembly_lines(lines)
    found: set[int] = set()
    for record in records:
        kind, _, rest = record.partition(":")
        fields = rest.split(",")
        if kind == "DA" and fields[1] == "0":
            found.add(int(fields[0]))
        elif kind == "BRDA" and fields[3] in ("0", "-"):
            number = int(fields[0])
            if not (fields[2] == "1" and chained_else(lines, number)):
                found.add(number)
    return found - skipped


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    reports: dict[str, list[str]] = {}
    current: list[str] = []
    for record in Path(sys.argv[1]).read_text().splitlines():
        if record.startswith("SF:"):
            current = reports.setdefault(record[3:], [])
        else:
            current.append(record)

    failures: list[str] = []
    for name in (STEP, WALK, PLAN, WRITES, ROOM_FIELDS, ROOMS, SWAPS, DEALS, LAWS, ADMISSION):
        records = reports.get(name, [])
        if not any(re.fullmatch(r"DA:\d+,0*[1-9]\d*", r) for r in records):
            failures.append(f"{name}: the report has no reached line")
            continue
        lines = (ROOT / name).read_text().splitlines()
        found = holes(name, records, lines)
        for (file, text), reason in UNREACHED.items():
            if file != name:
                continue
            excused: set[int] = set()
            for i, line in enumerate(lines):
                if line.strip().startswith(text):
                    last = block_end(lines, i) if text.startswith("function ") else i
                    excused.update(range(i + 1, last + 2))
            if not excused & found:
                failures.append(f"{name}: stale entry {text!r}: the corpus reaches it")
            found -= excused
        for number in sorted(found):
            failures.append(f"{name}:{number}: not reached: {lines[number - 1].strip()}")

    for failure in failures:
        print(f"check_step_coverage: {failure}", file=sys.stderr)
    if failures:
        return 1
    print("check_step_coverage: PASS: the corpus reaches every line and branch of a step")
    return 0


if __name__ == "__main__":
    sys.exit(main())
