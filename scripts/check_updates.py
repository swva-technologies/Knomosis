#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# Knomosis  - A Societal Kernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
"""Which pinned tools and libraries have a newer stable version.

Dependabot (`.github/dependabot.yml`) opens pull requests for the Rust crates,
the Rust toolchain and the GitHub Actions.  It cannot read the pins in
`PINS`, so this script reads them, asks each project's repository for its
version tags, and prints a line for each pin that is behind.  It ends with
status 1 if there is one, and with 2 if a pin is no longer where `PINS` says.

`.github/workflows/updates.yml` runs it every week and keeps an issue with what
it prints.  `docs/DEVELOPMENT.md` §4 says how to move each pin.
"""

from __future__ import annotations

import datetime
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

Version = tuple[int, int, int]

VERSION = r"v?(\d+\.\d+\.\d+)"

# What, the file with its pin, the text before the version there, and whose
# tags name its versions.
PINS = [
    ("Lean", "lean-toolchain", "leanprover/lean4:", "leanprover/lean4"),
    ("Lean of the bytecode proofs", "verification/lean-toolchain", "leanprover/lean4:", "leanprover/lean4"),
    ("Foundry", "scripts/setup.sh", 'FOUNDRY_VERSION="', "foundry-rs/foundry"),
    ("solc", "scripts/setup.sh", 'SOLC_VERSION="', "ethereum/solidity"),
    ("OpenZeppelin", "solidity/scripts/vendor-deps.sh", 'OZ_TAG="', "OpenZeppelin/openzeppelin-contracts"),
    ("forge-std", "solidity/scripts/vendor-deps.sh", 'FS_TAG="', "foundry-rs/forge-std"),
    ("cargo-deny", ".github/workflows/ci-cargo-deny.yml", '--version "=', "EmbarkStudios/cargo-deny"),
    ("cargo-fuzz", ".github/workflows/ci-fuzz.yml", "CARGO_FUZZ_VERSION: '", "rust-fuzz/cargo-fuzz"),
]

# Pins that stay behind on purpose: the newest version that was looked at, and
# why it was not taken.  A version after that is reported again.
HELD = {
    "solc": (
        "0.9.0",
        "the proofs in verification/ are about the bytes that 0.8.36 makes, and the bugs"
        " fixed since do not touch our contracts; it moves with GL.9, which redoes those"
        " proofs",
    ),
}

# The nightly Rust of the fuzz lane is a date, and this old it is reported.
NIGHTLY = (".github/workflows/ci-fuzz.yml", r"RUST_NIGHTLY: 'nightly-(\d{4}-\d\d-\d\d)'")
NIGHTLY_DAYS = 180


def version(text: str) -> Version:
    major, minor, patch = map(int, text.split("."))
    return major, minor, patch


def pinned(file: str, pattern: str) -> str:
    """What `pattern` captures in a file, the same everywhere in it."""
    found = set(re.findall(pattern, (ROOT / file).read_text(encoding="utf-8")))
    if len(found) != 1:
        print(f"{file}: {len(found)} versions match {pattern!r}, not one", file=sys.stderr)
        sys.exit(2)
    return found.pop()


def newest(repository: str) -> str:
    """The highest version that a repository has a tag for, no pre-release."""
    url = f"https://github.com/{repository}"
    refs = subprocess.run(
        ["git", "ls-remote", "--tags", "--refs", url],
        check=True, capture_output=True, text=True, timeout=60,
    ).stdout
    tags = re.findall(rf"refs/tags/{VERSION}$", refs, re.MULTILINE)
    return max(tags, key=version)


def main() -> int:
    behind = []
    for name, file, before, repository in PINS:
        have = pinned(file, re.escape(before) + VERSION)
        latest = newest(repository)
        seen, why = HELD.get(name, (have, ""))
        if version(latest) > version(seen):
            behind.append(f"{name}: {have} is pinned in {file}, {latest} is out")
        elif why:
            print(f"(held) {name} {have}: {why}", file=sys.stderr)
    file, pattern = NIGHTLY
    date = pinned(file, pattern)
    if (datetime.date.today() - datetime.date.fromisoformat(date)).days > NIGHTLY_DAYS:
        behind.append(f"nightly Rust: {file} pins that of {date}")
    for line in behind:
        print(f"- {line}")
    return 1 if behind else 0


if __name__ == "__main__":
    sys.exit(main())
