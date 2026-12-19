#!/usr/bin/env python3
# Knomosis  - A Societal Kernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
"""Audit-register gate (remediation plan TR.3a).

Checks `docs/audits/register.yaml`, the single register of audit
findings.  The file is written in a deliberately small subset of YAML
that this script parses itself, so the gate has no third-party
dependency:

    # comment lines start with '#'
    - id: A19-M-1
      source: docs/audits/19-findings-and-followups.md#m-1
      title: "free text, double-quoted when it contains ': ' or '#'"
      severity: major
      status: closed
      owner: AR.2
      evidence:
        - decl: processSignedActionWith
        - file: Replay.lean

Every entry must carry `id`, `source`, `title`, `severity`, `status`
and a non-empty `evidence` list.  The gate fails when:

  * an entry lacks a status or evidence (the TR.3a exit condition);
  * a status or severity is outside the fixed vocabulary;
  * an `open` entry has no `owner` unit;
  * a `closed` entry cites no checkable evidence (a `note` alone does
    not close anything);
  * an evidence item does not resolve against the tree: a `decl` must
    be declared in some `.lean` file, a `suite` must be registered in
    `Tests.lean`, a `test` (`path::name`) must name an existing file
    containing `name`, a `file` must exist, and a `commit` must be a
    hex object id;
  * an id repeats, or the `source` file does not exist;
  * an `open` entry's owner is neither a unit row of
    `docs/planning/remediation_plan.md` nor an item of
    `docs/planning/deferred_work_index.md` (an owner nobody can find
    owns nothing);
  * the "AR" row of the roadmap table in `CLAUDE.md` / `AGENTS.md`
    differs from the row this script generates from the register
    (remediation plan TR.3b: the row is generated, never hand-edited).

`--summary` prints the per-status count; `--write-roadmap` rewrites
the AR row in both files; `--self-test` runs the gate's own negative
controls.
"""

from __future__ import annotations

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
REGISTER = ROOT / "docs" / "audits" / "register.yaml"
PLAN = ROOT / "docs" / "planning" / "remediation_plan.md"
DEFERRED = ROOT / "docs" / "planning" / "deferred_work_index.md"
ROADMAP_FILES = ("CLAUDE.md", "AGENTS.md")
ROADMAP_PREFIX = "| AR | Audit remediation |"

STATUSES = {"open", "closed", "accepted", "superseded"}
SEVERITIES = {"critical", "high", "major", "medium", "low", "minor", "informational"}
REQUIRED = ("id", "source", "title", "severity", "status")
EVIDENCE_KINDS = {"decl", "suite", "test", "file", "commit", "note"}
CHECKABLE = EVIDENCE_KINDS - {"note"}

DECL_KEYWORDS = (
    "theorem|lemma|def|abbrev|structure|inductive|opaque|instance|class|axiom"
)


class RegisterError(Exception):
    """A malformed register file (a parse error, not a gate finding)."""


def _scalar(raw: str, lineno: int) -> str:
    raw = raw.strip()
    if raw.startswith('"'):
        if len(raw) < 2 or not raw.endswith('"'):
            raise RegisterError(f"line {lineno}: unterminated quoted string")
        body = raw[1:-1]
        if re.search(r'(?<!\\)"', body):
            raise RegisterError(f"line {lineno}: unescaped quote inside string")
        return body.replace('\\"', '"')
    if raw == "":
        raise RegisterError(f"line {lineno}: empty value")
    if ": " in raw or " #" in raw:
        raise RegisterError(f"line {lineno}: quote values containing ': ' or ' #'")
    return raw


def parse(text: str) -> list[dict]:
    """Parse the register subset described in the module docstring."""
    entries: list[dict] = []
    current: dict | None = None
    in_evidence = False
    for lineno, line in enumerate(text.splitlines(), start=1):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        if "\t" in line:
            raise RegisterError(f"line {lineno}: tab character")
        if line.startswith("- "):
            current = {"evidence": [], "_line": lineno}
            entries.append(current)
            in_evidence = False
            line = "  " + line[2:]
        if current is None:
            raise RegisterError(f"line {lineno}: content before the first entry")
        m = re.fullmatch(r"  ([a-z_]+):(.*)", line)
        if m:
            key, rest = m.group(1), m.group(2)
            if key in current and key != "evidence":
                raise RegisterError(f"line {lineno}: duplicate key '{key}'")
            if key == "evidence":
                if rest.strip():
                    raise RegisterError(f"line {lineno}: evidence must be a list")
                in_evidence = True
                continue
            in_evidence = False
            current[key] = _scalar(rest, lineno)
            continue
        m = re.fullmatch(r"    - ([a-z]+):(.*)", line)
        if m and in_evidence:
            current["evidence"].append((m.group(1), _scalar(m.group(2), lineno)))
            continue
        raise RegisterError(f"line {lineno}: unrecognised line: {line!r}")
    return entries


def _lean_sources() -> str:
    files = subprocess.run(
        ["git", "ls-files", "*.lean"], cwd=ROOT, check=True,
        capture_output=True, text=True,
    ).stdout.split()
    return "\n".join((ROOT / f).read_text(encoding="utf-8") for f in files)


def known_owners(root: pathlib.Path = ROOT) -> set[str]:
    """Unit ids an open entry may name: the plan's unit rows, and the
    items of the deferred-work index (`| LX.30 — ...`)."""
    owners: set[str] = set()
    plan = root / "docs" / "planning" / "remediation_plan.md"
    if plan.exists():
        owners |= set(re.findall(r"^\| ([A-Z]{2}\.\d+[a-z]?) \|",
                                 plan.read_text(encoding="utf-8"), re.MULTILINE))
    deferred = root / "docs" / "planning" / "deferred_work_index.md"
    if deferred.exists():
        owners |= set(re.findall(r"^\| ([A-Z]+[A-Z0-9-]*\.\d+[a-z]?) —",
                                 deferred.read_text(encoding="utf-8"), re.MULTILINE))
    return owners


def check(entries: list[dict], root: pathlib.Path = ROOT,
          lean_text: str | None = None) -> list[str]:
    """Return the list of gate failures (empty when the register passes)."""
    errors: list[str] = []
    if lean_text is None:
        lean_text = _lean_sources()
    owners = known_owners(root)
    tests_lean = (root / "Tests.lean").read_text(encoding="utf-8") \
        if (root / "Tests.lean").exists() else ""
    seen: set[str] = set()
    for e in entries:
        where = f"entry at line {e['_line']} ({e.get('id', '<no id>')})"
        for key in REQUIRED:
            if key not in e:
                errors.append(f"{where}: missing '{key}'")
        if e.get("id") in seen:
            errors.append(f"{where}: duplicate id")
        seen.add(e.get("id", ""))
        status = e.get("status")
        if status is not None and status not in STATUSES:
            errors.append(f"{where}: status '{status}' not in {sorted(STATUSES)}")
        sev = e.get("severity")
        if sev is not None and sev not in SEVERITIES:
            errors.append(f"{where}: severity '{sev}' not in {sorted(SEVERITIES)}")
        src = e.get("source", "").split("#", 1)[0]
        if src and not (root / src).exists():
            errors.append(f"{where}: source file '{src}' does not exist")
        ev = e["evidence"]
        if not ev:
            errors.append(f"{where}: no evidence")
        if status == "open" and "owner" not in e:
            errors.append(f"{where}: open entry has no owner unit")
        elif status == "open" and e["owner"] not in owners:
            errors.append(f"{where}: owner '{e['owner']}' is not a unit of the "
                          "remediation plan or an item of the deferred-work index")
        if status == "closed" and not any(k in CHECKABLE for k, _ in ev):
            errors.append(f"{where}: closed entry cites no checkable evidence")
        for kind, value in ev:
            if kind not in EVIDENCE_KINDS:
                errors.append(f"{where}: evidence kind '{kind}' unknown")
            elif kind == "decl":
                short = re.escape(value.split(".")[-1])
                full = re.escape(value)
                pat = rf"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(?:{DECL_KEYWORDS})\s+(?:[\w.]*\.)?(?:{full}|{short})\b"
                if not re.search(pat, lean_text, re.MULTILINE):
                    errors.append(f"{where}: decl '{value}' is not declared in any .lean file")
            elif kind == "suite":
                if f'"{value}"' not in tests_lean:
                    errors.append(f"{where}: suite '{value}' is not registered in Tests.lean")
            elif kind == "test":
                path, _, name = value.partition("::")
                p = root / path
                if not name or not p.exists() or name not in p.read_text(encoding="utf-8"):
                    errors.append(f"{where}: test '{value}' not found")
            elif kind == "file":
                if not (root / value).exists():
                    errors.append(f"{where}: file '{value}' does not exist")
            elif kind == "commit":
                if not re.fullmatch(r"[0-9a-f]{7,40}", value):
                    errors.append(f"{where}: commit '{value}' is not a hex object id")
    return errors


def summary(entries: list[dict]) -> dict[str, dict[str, int]]:
    """Per-source-audit count of entries by status."""
    out: dict[str, dict[str, int]] = {}
    for e in entries:
        audit = e["source"].split("#", 1)[0]
        bucket = out.setdefault(audit, {s: 0 for s in sorted(STATUSES)})
        bucket[e["status"]] += 1
    return out


def roadmap_row(entries: list[dict]) -> str:
    """The roadmap's AR row, generated from the audit entries.

    Only entries whose source is an audit report (`docs/audits/`) count;
    the project-claim debt and the owed witnesses have their own rows.
    The row says Complete only when no audit entry is open."""
    audits = [e for e in entries if e["source"].startswith("docs/audits/")]
    n = {s: sum(1 for e in audits if e["status"] == s) for s in STATUSES}
    blocking = sum(1 for e in audits if e["status"] == "open"
                   and e["severity"] in ("critical", "high", "major"))
    reports = sorted({re.match(r"docs/audits/(\d+)", e["source"]).group(1)
                      for e in audits if re.match(r"docs/audits/(\d+)", e["source"])})
    span = f"audits {reports[0]} to {reports[-1]}" if reports else "no audits"
    tally = (f"{len(audits)} findings ({span}): {n['closed']} closed, "
             f"{n['superseded']} superseded, {n['accepted']} accepted, "
             f"{n['open']} open ({blocking} critical, high or major), each "
             "open one owned by a plan unit")
    status = "Complete" if n["open"] == 0 else "In progress"
    return (f"{ROADMAP_PREFIX} {status}: {tally}; generated from "
            "`docs/audits/register.yaml` |")


def check_roadmap(entries: list[dict], root: pathlib.Path = ROOT,
                  write: bool = False) -> list[str]:
    """Compare (or, with `write`, replace) the AR row in each roadmap file."""
    errors: list[str] = []
    want = roadmap_row(entries)
    for name in ROADMAP_FILES:
        path = root / name
        if not path.exists():
            continue
        lines = path.read_text(encoding="utf-8").split("\n")
        rows = [i for i, l in enumerate(lines) if l.startswith(ROADMAP_PREFIX)]
        if len(rows) != 1:
            errors.append(f"{name}: expected exactly one '{ROADMAP_PREFIX}' row, found {len(rows)}")
            continue
        if lines[rows[0]] != want:
            if write:
                lines[rows[0]] = want
                path.write_text("\n".join(lines), encoding="utf-8")
            else:
                errors.append(f"{name}: AR roadmap row is stale; run "
                              "python3 scripts/check_audit_register.py --write-roadmap")
    return errors


def self_test() -> int:
    """Negative controls: each malformed register must fail the gate."""
    good = (
        "- id: X-1\n  source: Tests.lean\n  title: t\n  severity: low\n"
        "  status: closed\n  evidence:\n    - file: Tests.lean\n"
    )
    cases = {
        "missing status": good.replace("  status: closed\n", ""),
        "no evidence": good.replace("  evidence:\n    - file: Tests.lean\n", "  evidence:\n"),
        "open without owner": good.replace("closed", "open"),
        "closed on a note alone": good.replace("- file: Tests.lean", "- note: trust me"),
        "dangling decl": good.replace("- file: Tests.lean", "- decl: no_such_theorem_anywhere"),
        "dangling file": good.replace("- file: Tests.lean", "- file: no/such/file"),
        "bad status": good.replace("closed", "done"),
        "open with an unknown owner": good.replace(
            "  status: closed\n", "  status: open\n  owner: ZZ.99\n"),
    }
    failures = 0
    if check(parse(good)):
        print("self-test FAIL: the well-formed control entry was rejected")
        failures += 1
    for name, text in cases.items():
        try:
            errs = check(parse(text))
        except RegisterError:
            errs = ["parse error"]
        if not errs:
            print(f"self-test FAIL: '{name}' passed the gate")
            failures += 1
    print(f"check_audit_register self-test: {len(cases) + 1 - failures}/{len(cases) + 1} ok")
    return 1 if failures else 0


def main(argv: list[str]) -> int:
    if "--self-test" in argv:
        return self_test()
    try:
        entries = parse(REGISTER.read_text(encoding="utf-8"))
    except (OSError, RegisterError) as exc:
        print(f"check_audit_register: {exc}", file=sys.stderr)
        return 2
    errors = check(entries) + check_roadmap(entries, write="--write-roadmap" in argv)
    if "--summary" in argv:
        for audit, counts in summary(entries).items():
            print(audit, " ".join(f"{k}={v}" for k, v in counts.items()))
    if errors:
        for err in errors:
            print(f"check_audit_register: {err}", file=sys.stderr)
        print(f"check_audit_register: {len(errors)} failure(s)", file=sys.stderr)
        return 1
    print(f"check_audit_register: {len(entries)} entries OK")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
