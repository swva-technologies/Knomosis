#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# Knomosis  - A Societal Kernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See:
#   https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
"""Fail if an L1 contract treats some caller as special.

No contract has a privileged role (plan unit BF.6a), so the only questions
that code may ask about its caller are those in `ALLOWED`: whether it is the
one other contract that a contract works with, and whether what it asks for is
its own.  This reads solc's syntax tree of everything under `src/`, and wants
every use of `msg.sender` or `tx.origin`

  * in a comparison,
  * as the key of a mapping to `bool`,
  * as the value of a local variable or an argument of one of our own
    functions, where a comparison could hide,

to be in `ALLOWED`, and everything there to be in the code.

solc comes from `foundry.toml`, or from the first argument.
"""

from __future__ import annotations

import json
import subprocess
import sys
import tomllib
from pathlib import Path
from typing import Any, Iterator

ROOT = Path(__file__).resolve().parents[1]

# (contract, function, what it does with the caller): why that is no role.
ALLOWED = {
    ("KnomosisInbox", "post", "compared"): "the seat drawn for the turn is its owner's",
    ("KnomosisInbox", "enqueue", "_accountFor()"): "looks up the caller's own account",
    ("KnomosisInbox", "deposit", "compared"): "only the bridge has taken a deposit's money",
    ("KnomosisInbox", "payFromPot", "compared"): "only the claim chain knows who has claimed",
    ("KnomosisSequencerBond", "giveUp", "compared"): "a seat is its owner's",
    ("KnomosisClaimChain", "release", "compared"): "a bond is its owner's",
    ("KnomosisClaimChain", "collect", "compared"): "a bond is its owner's",
    ("KnomosisClaimChain", "collect", "payFromPot()"): "whom the inbox pays",
    ("KnomosisClaimChain", "_claimable", "compared"): "a bond is its owner's",
}


def is_caller(node: dict[str, Any]) -> bool:
    """`msg.sender` or `tx.origin`, in whatever cast."""
    if node.get("nodeType") == "MemberAccess":
        base = node["expression"]
        return base.get("nodeType") == "Identifier" and (base["name"], node["memberName"]) in (
            ("msg", "sender"),
            ("tx", "origin"),
        )
    if node.get("nodeType") == "FunctionCall" and node["kind"] == "typeConversion":
        return any(map(is_caller, node["arguments"]))
    if node.get("nodeType") == "TupleExpression":
        return any(is_caller(part) for part in node["components"] if part)
    return False


def nodes(tree: Any) -> Iterator[dict[str, Any]]:
    if isinstance(tree, list):
        for part in tree:
            yield from nodes(part)
    elif isinstance(tree, dict):
        if "nodeType" in tree:
            yield tree
        for part in tree.values():
            if isinstance(part, (dict, list)):
                yield from nodes(part)


def uses(function: dict[str, Any], ours: set[int]) -> Iterator[str]:
    """What `function` does with its caller that could make it special.  `ours`
    are the functions whose code this reads."""
    for node in nodes(function):
        kind = node["nodeType"]
        if kind == "BinaryOperation":
            sides = (node["leftExpression"], node["rightExpression"])
            if any(map(is_caller, sides)):
                yield "compared"
        elif kind == "IndexAccess":
            if (
                is_caller(node.get("indexExpression") or {})
                and node["typeDescriptions"]["typeString"] == "bool"
            ):
                yield "looked up"
        elif kind == "VariableDeclarationStatement":
            if is_caller(node.get("initialValue") or {}):
                yield "kept"
        elif kind == "FunctionCall" and node["kind"] == "functionCall":
            called = node["expression"]
            if called.get("referencedDeclaration") in ours and any(map(is_caller, node["arguments"])):
                yield f"{called.get('name') or called.get('memberName')}()"


def syntax_trees(solc: str) -> dict[str, dict[str, Any]]:
    paths = sorted(str(p.relative_to(ROOT)) for p in (ROOT / "src").rglob("*.sol"))
    ask = {
        "language": "Solidity",
        "sources": {path: {"urls": [path]} for path in paths},
        "settings": {
            "remappings": ["@openzeppelin/contracts/=lib/openzeppelin-contracts/contracts/"],
            "outputSelection": {"*": {"": ["ast"]}},
        },
    }
    run = subprocess.run(
        [solc, "--standard-json", "--base-path", "."],
        input=json.dumps(ask),
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    answer = json.loads(run.stdout)
    errors = [e["formattedMessage"] for e in answer.get("errors", []) if e["severity"] == "error"]
    if errors:
        sys.exit("".join(errors))
    return {path: answer["sources"][path]["ast"] for path in paths}


def found(trees: dict[str, dict[str, Any]]) -> set[tuple[str, str, str]]:
    ours = {n["id"] for n in nodes(list(trees.values())) if n["nodeType"] == "FunctionDefinition"}
    return {
        (contract["name"], part.get("name") or part.get("kind", ""), use)
        for tree in trees.values()
        for contract in tree["nodes"]
        if contract["nodeType"] == "ContractDefinition"
        for part in contract["nodes"]
        if part["nodeType"] in ("FunctionDefinition", "ModifierDefinition")
        for use in uses(part, ours)
    }


def main() -> int:
    config = tomllib.loads((ROOT / "foundry.toml").read_text())
    got = found(syntax_trees((sys.argv[1:] or [config["profile"]["default"]["solc"]])[0]))
    for use in sorted(got - set(ALLOWED)):
        print("check_no_roles: the caller is special in {}.{}: {}".format(*use))
    for use in sorted(set(ALLOWED) - got):
        print("check_no_roles: no longer in the code, drop it: {}.{}: {}".format(*use))
    if got != set(ALLOWED):
        return 1
    print(f"check_no_roles: PASS, {len(ALLOWED)} questions about a caller, none of them a role")
    return 0


if __name__ == "__main__":
    sys.exit(main())
