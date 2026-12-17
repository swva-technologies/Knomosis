-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
DeclRegistry — entrypoint for the `decl_registry` executable
(remediation plan QG.0).  The walker lives in `Tools/DeclRegistry.lean`.

  lake exe decl_registry --list        every theorem: module, name, tags
  lake exe decl_registry --headlines   every @[headline] with its tier

Exit codes: 0 on success, 2 on a usage or load error.
-/

import Tools.DeclRegistry

open LegalKernel.Tools.DeclRegistry

/-- CLI entrypoint. -/
def main (args : List String) : IO UInt32 := do
  let env ← loadEnvironment (← discoverModules)
  match args with
  | ["--list"] =>
    let ts := theorems env
    for d in ts do IO.println (renderDecl d)
    IO.eprintln s!"decl_registry: {ts.size} theorem(s)"
    pure 0
  | ["--headlines"] =>
    let hs := headlines env
    for h in hs do
      IO.println s!"{h.tier}\t{h.property}\t{h.name}"
    IO.eprintln s!"decl_registry: {hs.size} headline(s)"
    pure 0
  | _ =>
    IO.eprintln "usage: decl_registry (--list | --headlines)"
    pure 2
