-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Lean
import LegalKernel.Meta.Attributes

/-!
# Declaration registry and environment walker

Remediation plan §7.2, unit QG.0.  Loads the compiled project
environment (`LegalKernel`, `Lex`, `Deployments`) from its `.olean`
files and answers the questions every Phase-0 gate asks of it: which
theorems exist, which module declares each, and which carry
`@[headline]`, `@[witness_for]` or `@[api]`
(`LegalKernel/Meta/Attributes.lean`).

The gates built on it (axiom sweep, vacuity, consumer report,
statement check) read the *elaborated* environment, so a declaration
is judged by what Lean accepted, not by how its source happens to be
spelled.
-/

namespace LegalKernel.Tools.DeclRegistry

open Lean LegalKernel.Meta

/-- The module roots whose declarations the registry reports. -/
def projectRoots : List Name := [`LegalKernel, `Lex, `Deployments, `Tools]

/-- Is `m` a module of this project (under one of `projectRoots`)? -/
def isProjectModule (m : Name) : Bool :=
  projectRoots.any (·.isPrefixOf m)

/-- Is `m` a test module (a `Test` component anywhere in its path)? -/
def isTestModule (m : Name) : Bool :=
  m.components.contains `Test

/-- The source directories whose modules the gates load. -/
def sourceDirs : List String := ["LegalKernel", "Lex", "Deployments"]

/-- Module name of a source path relative to the repository root
    (`LegalKernel/Kernel.lean` ↦ `LegalKernel.Kernel`). -/
def moduleOfPath (rel : System.FilePath) : Name :=
  let parts := (rel.withExtension "").components
  parts.foldl (fun acc p => Name.str acc p) .anonymous

/-- Every non-test module under `sourceDirs`, found by walking the
    tree rather than by following the umbrella imports, so a module no
    umbrella imports is still judged.  Modules that define a top-level
    `main` are executable roots (`Lex/Tools/Lint.lean`, …): importing
    two of them together is a name clash, and they carry no theorems,
    so they are left out. -/
def discoverModules (root : System.FilePath := ".") : IO (Array Name) := do
  let mut out : Array Name := #[]
  for dir in sourceDirs do
    let files ← (root / dir).walkDir
    for f in files do
      if f.extension != some "lean" then continue
      let some rel := (f.toString.dropPrefix? (root.toString ++ "/")).map (·.toString)
        | continue
      let m := moduleOfPath rel
      if isTestModule m then continue
      let text ← IO.FS.readFile f
      if (text.splitOn "\ndef main").length > 1 || text.startsWith "def main" then continue
      out := out.push m
  -- The umbrellas themselves (`LegalKernel.lean`, …) sit beside the
  -- directories.
  pure (out ++ sourceDirs.toArray.map Name.mkSimple |>.qsort (·.toString < ·.toString))

/-- Every test module under `sourceDirs` (a `Test` path component),
    with the same `def main` exclusion as `discoverModules`.  The
    consumer report loads them to tell a test-only consumer from a
    production one. -/
def discoverTestModules (root : System.FilePath := ".") : IO (Array Name) := do
  let mut out : Array Name := #[]
  for dir in sourceDirs do
    let files ← (root / dir).walkDir
    for f in files do
      if f.extension != some "lean" then continue
      let some rel := (f.toString.dropPrefix? (root.toString ++ "/")).map (·.toString)
        | continue
      let m := moduleOfPath rel
      if !isTestModule m then continue
      let text ← IO.FS.readFile f
      if (text.splitOn "\ndef main").length > 1 || text.startsWith "def main" then continue
      out := out.push m
  pure (out.qsort (·.toString < ·.toString))

/-- Load the environment of `mods` from the build's `.olean` files.
    The search path comes from `LEAN_PATH`, which `lake exe` and
    `lake test` set to the workspace's build directory. -/
def loadEnvironment (mods : Array Name) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules (mods.map fun m => { module := m }) {} (loadExts := false)

/-- One declaration as the registry reports it. -/
structure DeclInfo where
  /-- Fully qualified name. -/
  name : Name
  /-- Declaring module. -/
  module : Name
  /-- The attributes of `LegalKernel/Meta/Attributes.lean` it carries. -/
  tags : Array DeclTag
  deriving Inhabited

/-- The module that declares `decl`, if it is imported. -/
def moduleOf? (env : Environment) (decl : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? decl
  env.header.moduleNames[idx.toNat]?

/-- Was `decl` written in a source file (does it carry a declaration
    range)?  Generated declarations do not. -/
def hasSourceRange (env : Environment) (decl : Name) : Bool :=
  (declRangeExt.find? (level := .exported) env decl).isSome ||
    (declRangeExt.find? (level := .server) env decl).isSome

/-- Every theorem declared in a project module, sorted by module then
    name.  Compiler-generated auxiliary declarations are skipped. -/
def theorems (env : Environment) : Array DeclInfo := Id.run do
  let tagged := allTags env
  let mut out : Array DeclInfo := #[]
  for (name, info) in env.constants.map₁.toList do
    if let .thmInfo _ := info then
      if name.isInternalDetail then continue
      -- Keep only declarations written in source: equation lemmas,
      -- `injEq`, `sizeOf_spec` and other generated theorems carry no
      -- declaration range.
      if !hasSourceRange env name then continue
      let some m := moduleOf? env name | continue
      if !isProjectModule m then continue
      let tags := tagged.filterMap fun e => if e.decl == name then some e.tag else none
      out := out.push { name, module := m, tags }
  out.qsort fun a b =>
    a.module.toString < b.module.toString ||
      (a.module == b.module && a.name.toString < b.name.toString)

/-- A headline with its arguments. -/
structure Headline where
  /-- The headline theorem. -/
  name : Name
  /-- Its tier (`TCB`, `"Phase 2"`, …). -/
  tier : String
  /-- The property it states. -/
  property : String
  /-- The optional `minIndex` argument. -/
  minIndex : Option MinIndex
  deriving Inhabited

/-- Every `@[headline]` in `env`, in tag order. -/
def headlines (env : Environment) : Array Headline :=
  (allTags env).filterMap fun e => match e.tag with
    | .headline tier property mi => some { name := e.decl, tier, property, minIndex := mi }
    | _ => none

/-- The declarations tagged `@[witness_for target]`. -/
def witnessesFor (env : Environment) (target : Name) : Array Name :=
  (allTags env).filterMap fun e => match e.tag with
    | .witnessFor t => if t == target then some e.decl else none
    | _ => none

/-- Does `decl` carry `@[api]`? -/
def isApi (env : Environment) (decl : Name) : Bool :=
  (tagsOf env decl).contains .api

/-- Render one tag for the `--list` output. -/
def renderTag : DeclTag → String
  | .headline tier property none => s!"headline[{tier}|{property}]"
  | .headline tier property (some mi) =>
      s!"headline[{tier}|{property}|minIndex {mi.binder} {mi.bound}]"
  | .witnessFor t => s!"witness_for[{t}]"
  | .api => "api"
  | .owed tier property unit => s!"headline_owed[{tier}|{property}|{unit}]"

/-- One `--list` line: module, name and tags, tab-separated. -/
def renderDecl (d : DeclInfo) : String :=
  let tags := ",".intercalate (d.tags.toList.map renderTag)
  s!"{d.module}\t{d.name}\t{tags}"

end LegalKernel.Tools.DeclRegistry
