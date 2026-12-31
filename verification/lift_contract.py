#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
#
#  Knomosis  - A Societal Kernel
#  Copyright (C) 2026  Adam Hall
#  This program comes with ABSOLUTELY NO WARRANTY.
#  This is free software, and you are welcome to redistribute it
#  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
"""Lift one compiled contract with `blanc`'s `lift.py` (`lift.sh` runs this).

    lift_contract.py <artifact.json> <contract> <work dir>

Where the constructor writes an immutable the compiled bytes have 32 zeros.
Those become words that stand for the immutables, which `lift.py` is made to
take for unknown, and in what it writes they become a parameter `im`; Lean then
checks the certificate for every value of it (`Knomosis/Evm/Holes.lean`).  As
with `lift.py` itself, nothing here has to be believed.
"""

import hashlib
import json
import re
import sys
from pathlib import Path

LIFT = Path(".lake/packages/blanc/scripts/lift/lift.py")


def standin(number: int) -> bytes:
    """The word that stands for an immutable."""
    return hashlib.sha256(f"immutable {number}".encode()).digest()


def replace(text: str, old: str, new: str, count: int = 1) -> str:
    """Replace `old`, which has to be there `count` times."""
    if text.count(old) != count:
        sys.exit(f"lift: expected {count} of {old!r}, found {text.count(old)}")
    return text.replace(old, new)


def run_lifter(code: bytes, contract: str, work: Path, out: Path, words: list[int]) -> None:
    """Run `lift.py` on the bytes; pushes of `words` are unknown to it."""
    target = work / f"{contract}.lift.hex"
    target.write_text(code.hex(), encoding="utf-8")
    source = LIFT.read_text(encoding="utf-8")
    source = replace(source, "        val = int.from_bytes(data, 'big')\n        st.insert(0, ('const', val))\n",
                     "        val = int.from_bytes(data, 'big')\n"
                     f"        st.insert(0, ('unk',) if val in {words} else ('const', val))\n")
    source = replace(source, "        return [('const', int.from_bytes(data, 'big'))] + list(a)\n",
                     "        val = int.from_bytes(data, 'big')\n"
                     f"        return [('unk',) if val in {words} else ('const', val)] + list(a)\n")
    # Functions with other numbers of results can share a tail, where they do not join.
    source = replace(source, "                pre_func_rets[pc] = f_rets\n",
                     "                shared_tails.update({pc} if pre_func_rets.get(pc, f_rets) != f_rets else ())\n"
                     "                pre_func_rets[pc] = f_rets\n")
    source = replace(source, "pre_func_rets: Dict[int, int] = {}", "shared_tails: Set[int] = set()\npre_func_rets: Dict[int, int] = {}")
    source = replace(source, "        elif not args.no_join_entries:\n", "        elif jd not in shared_tails:\n")
    sys.argv = [str(LIFT), "--hex", str(target), "--sha256", hashlib.sha256(code).hexdigest(),
                "--namespace", f"Knomosis.Lift.{contract}", "--cert-out", str(out / "Cert.lean"),
                "--check-out", str(out / "Check.lean"), "--report-dir", str(work)]
    sys.path[0] = str(LIFT.parent)
    exec(compile(source, str(LIFT), "exec"), {"__name__": "__main__", "__file__": str(LIFT)})


def hexes(word: bytes) -> str:
    """The word as `lift.py` writes it."""
    return ", ".join(f"0x{b:02x}" for b in word)


def parametrise_cert(text: str, holes: list[tuple[int, int]], count: int) -> tuple[str, set[str]]:
    """Make `im` a parameter of what has an immutable in it."""
    text = replace(text, "import Blanc.Lift.Check\n", "import Knomosis.Evm.Holes\n")
    for number in range(count):
        text = text.replace(f".push [{hexes(standin(number))}] (by decide)",
                            f".push (im {number}).toBytes (Nat.le_of_eq (U256.length_toBytes _))")
    defs = dict(re.findall(r"^def (t_\w+) : SFunc := (.*)$", text, re.M))
    marked: set[str] = set()
    while True:
        more = {name for name, body in defs.items() if name not in marked
                and ("(im " in body or marked & set(re.findall(r"\bt_\w+", body)))}
        if not more:
            break
        marked |= more

    def refer(match: re.Match[str]) -> str:
        return f"({match[0]} im)" if match[0] in marked else match[0]

    lines = []
    for line in text.split("\n"):
        head = re.match(r"def (t_\w+|cert\w*) : (SFunc|Cert) :=", line)
        if head:
            has = head[1] in marked or head[2] == "Cert"
            rest = re.sub(r"\bt_\w+", refer, line[head.end():])
            line = f"def {head[1]}{' (im : Nat → U256)' if has else ''} : {head[2]} :={rest}"
        else:
            line = re.sub(r"\bt_\w+", refer, line)
            line = re.sub(r"\bcertChunk\d+", r"\g<0> im", line)
        lines.append(line)
    text = "\n".join(lines)
    values = "".join(f"\n  | {n} => Nat.toU256 0x{standin(n).hex()}" for n in range(count))
    entries = ",\n  ".join(re.findall(r"^  \((⟨.*⟩), .*\)[,]?$", text, re.M))
    end = "\nend Knomosis.Lift."
    return replace(text, end, f"""
/-- Where the immutables are. -/
def holes : List Knomosis.Evm.Hole := [{", ".join(f"({at}, {n})" for at, n in holes)}]

/-- The immutables. -/
def keys : List Nat := {list(range(count))}

/-- What stands for them in `code`. -/
def standins : Nat → U256{values}
  | _ => 0

/-- The program's functions: the frame each starts with, and what it returns. -/
def entries : List Entry := [
  {entries}
]

/-- The bytes of a deployment. -/
def deployed (im : Nat → U256) : ByteArray := Knomosis.Evm.fill code holes im
{end}"""), marked


def parametrise_check(text: str, marked: set[str]) -> str:
    """The kernel's decisions, for every value of the immutables."""
    def entry(match: re.Match[str]) -> str:
        number, args, tree = match.groups()
        lifted = tree in marked
        program = f"({tree} im)" if lifted else tree
        found = f"({tree} standins)" if lifted else tree
        same = "rfl" if lifted else "(plug_eq (keys := keys) (im₀ := standins) (by decide +kernel))"
        return (f"theorem entry_{number} (im : Nat → U256) :\n"
                f"    checkNode (deployed im) entries {args} {program} = true :=\n"
                f"  checkNode_fill_fast (keys := keys) (im₀ := standins) (by decide) codeTrie (f := {found})"
                f" (by decide +kernel)\n    {same}\n")

    text = re.sub(r"theorem entry_(\d+) :\n    checkNode code \(Cert\.entries cert\) (.*) (t_\w+) = true :=\n"
                  r"  checkNode_of_fast codeTrie \(by decide \+kernel\)\n", entry, text)
    text = re.sub(r"theorem tail_(\d+) : Cert\.EntriesOk code \(Cert\.entries cert\) \(cert\.drop \d+\) :=",
                  rf"theorem tail_\1 (im : Nat → U256) : Cert.EntriesOk (deployed im) entries ((cert im).drop \1) :=", text)
    text = re.sub(r"Cert\.EntriesOk\.cons entry_(\d+) tail_(\d+)",
                  r"Cert.EntriesOk.cons (entry_\1 im) (tail_\2 im)", text)
    text = replace(text, "theorem cert_check : Cert.check code cert = true :=\n"
                   "  Cert.check_of_entriesOk (by decide +kernel) tail_0",
                   "theorem cert_check (im : Nat → U256) : Cert.check (deployed im) (cert im) = true := by\n"
                   "  have same : Cert.entries (cert im) = entries := rfl\n"
                   "  exact Cert.check_of_entriesOk rfl (same ▸ tail_0 im)")
    return replace(text, "open Jaune Blanc.Lift\n", "open Jaune Blanc.Lift Knomosis.Evm\n\nset_option maxRecDepth 100000\n")


def main() -> None:
    """Lift the contract, and write its compiled bytes to `<work>/<contract>.hex`."""
    artifact, contract, work = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
    runtime = json.loads(artifact.read_text(encoding="utf-8"))["deployedBytecode"]
    if runtime.get("linkReferences"):
        sys.exit(f"{artifact}: a library is not linked")
    code = bytearray.fromhex(runtime["object"].removeprefix("0x"))
    (work / f"{contract}.hex").write_text(code.hex(), encoding="utf-8")
    # Numbered in the order of their declarations.
    places = sorted((runtime.get("immutableReferences") or {}).items(), key=lambda item: int(item[0]))
    holes = sorted((ref["start"], number) for number, (_, refs) in enumerate(places) for ref in refs)
    for start, number in holes:
        if code[start - 1] != 0x7F or any(code[start:start + 32]):
            sys.exit(f"{artifact}: byte {start} is not the operand of an empty PUSH32")
        code[start:start + 32] = standin(number)
    out = Path("Knomosis/Lift") / contract
    out.mkdir(parents=True, exist_ok=True)
    run_lifter(bytes(code), contract, work, out, [int.from_bytes(standin(n), "big") for n in range(len(places))])
    if places:
        cert, marked = parametrise_cert((out / "Cert.lean").read_text(encoding="utf-8"), holes, len(places))
        (out / "Cert.lean").write_text(cert, encoding="utf-8")
        check = out / "Check.lean"
        check.write_text(parametrise_check(check.read_text(encoding="utf-8"), marked), encoding="utf-8")
    print(f"lift: {contract}, {len(code)} bytes, {len(holes)} places for {len(places)} immutables")


main()
