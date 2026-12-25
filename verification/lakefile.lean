-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Lake
open Lake DSL

/--
Proofs about the bytes of the L1 contracts (remediation plan §11.3).

A package of its own, so that the kernel keeps its rule of no external
dependencies: these proofs need an EVM (`jaune`), a checker that turns bytes
into a program (`blanc`) and Mathlib, on another toolchain.  `README.md` says
how to build it.
-/
package «knomosis-verification» where
  -- Mathlib is built for the module system, and these files have no
  -- `module` header.
  allowNonModules := true
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.missingDocs, true⟩
  ]

/-- The specification the bytes are held to. -/
require knomosis from ".." with NameMap.empty.insert `buildDir "verification/.lake/kernel"

/-- The certificate checker, and through it the EVM.  Both change daily, so a
commit is pinned; every theorem used from them is checked here. -/
require blanc from git
  "https://github.com/skbaek/blanc.git" @ "7ae11a1737af61d484b3483ae9dade7fa89e31bc"

/-- What `lift.sh` makes of a contract's bytes: the program, its certificate,
and the kernel's check of it. -/
lean_lib Lift where
  roots := #[]
  globs := #[.submodules `Knomosis.Lift]
  leanOptions := #[⟨`linter.missingDocs, false⟩]

/-- The proofs. -/
@[default_target]
lean_lib Proofs where
  roots := #[`Knomosis]
