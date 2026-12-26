-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Tools.DeclRegistry

/-!
# Consumer report

Remediation plan §7.2, unit QG.3.  A theorem nobody uses is either a
guarantee that should be published (`@[headline]`), a surface kept
stable on purpose (`@[api]`), or dead weight that every reader still
has to read.  This report lists the third kind: theorems in non-test
modules that are neither `@[headline]` nor `@[api]` and that nothing
outside their own file relies on — directly, or through a chain of
lemmas that ends in a consumer (`consumedSet` states the rule).

A reference is a constant occurrence in another declaration's type or
value, so `simp` lemmas, instance fields and proof terms all count.
References from test modules are counted separately and do not make a
theorem consumed: an API pin proves the name exists, not that anything
relies on it.  The report runs in report mode until TR.5 has worked
through the list; then `--fail` makes a non-empty list a CI failure.
-/

namespace LegalKernel.Tools.ConsumerReport

open Lean LegalKernel.Tools.DeclRegistry

/-- A declaration that mentions another one. -/
structure User where
  /-- The using declaration (an auxiliary such as `foo.proof_1` or
      `foo.match_1` is reported as `foo`). -/
  name : Name
  /-- Its module. -/
  module : Name
  /-- Is it a theorem?  A definition, instance or structure that
      mentions a theorem wires the theorem's guarantee into code. -/
  isTheorem : Bool
  deriving Inhabited, BEq

/-- How one theorem is consumed. -/
structure Usage where
  /-- The theorem. -/
  decl : DeclInfo
  /-- The declarations that mention it, its own auxiliaries excluded. -/
  users : Array User
  deriving Inhabited

/-- The source-level declaration an auxiliary belongs to:
    `foo.proof_1` ↦ `foo`, `foo._private…` ↦ `foo`. -/
partial def ownerOf (n : Name) : Name :=
  match n with
  | .str p s =>
    if n.isInternalDetail || s.startsWith "proof_" || s.startsWith "match_" ||
        s.startsWith "eq_" || s == "_unfold" || s.startsWith "_" then ownerOf p
    else n
  | .num p _ => ownerOf p
  | .anonymous => n

/-- Map each project constant to the declarations that mention it.
    Only constants declared in project modules are scanned as users;
    Lean core cannot mention project theorems. -/
def usersOf (env : Environment) : Std.HashMap Name (Array User) := Id.run do
  let mut acc : Std.HashMap Name (Array User) := {}
  for i in [0:env.header.moduleNames.size] do
    let some m := env.header.moduleNames[i]? | continue
    if !isProjectModule m then continue
    let some data := env.header.moduleData[i]? | continue
    for c in data.constants do
      let owner := ownerOf c.name
      let isThm := match env.find? owner with
        | some (.thmInfo _) => true
        | _ => false
      let user : User := { name := owner, module := m, isTheorem := isThm }
      let used := c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for u in used do
        if ownerOf u == owner then continue
        let prev := acc.getD u #[]
        if !prev.contains user then acc := acc.insert u (prev.push user)
  acc

/-- The usage of every non-test theorem. -/
def usages (env : Environment) : Array Usage := Id.run do
  let users := usersOf env
  let mut out := #[]
  for d in theorems env do
    if isTestModule d.module then continue
    out := out.push { decl := d, users := users.getD d.name #[] }
  out

/-- Is the theorem exempt from the report: published as a headline,
    kept stable as API, or a vacuity witness? -/
def isTagged (u : Usage) : Bool :=
  u.decl.tags.any fun
    | .headline .. => true
    | .api => true
    | .witnessFor _ => true
    | .owed .. => true

/-- Test modules that mention the theorem. -/
def testUsers (u : Usage) : Array User :=
  u.users.filter (isTestModule ·.module)

/-- The consumed set, as a fixed point.  A theorem is consumed when it
    is tagged, when a non-test declaration in another module mentions
    it, when a non-test definition, instance or structure mentions it,
    or when a consumed theorem mentions it.  The last clause is what
    keeps a helper lemma off the list when the result it serves is
    consumed: the unit of dead weight is a lemma chain that ends
    nowhere, not a lemma whose only user shares its file. -/
def consumedSet (us : Array Usage) : Std.HashSet Name := Id.run do
  let direct (u : Usage) : Bool :=
    isTagged u || u.users.any fun w =>
      !isTestModule w.module && (w.module != u.decl.module || !w.isTheorem)
  let mut done : Std.HashSet Name := {}
  for u in us do
    if direct u then done := done.insert u.decl.name
  let mut changed := true
  while changed do
    changed := false
    for u in us do
      if done.contains u.decl.name then continue
      if u.users.any (fun w => !isTestModule w.module && done.contains w.name) then
        done := done.insert u.decl.name
        changed := true
  done

/-- The theorems the report lists: not in the consumed set. -/
def unconsumed (us : Array Usage) : Array Usage :=
  let done := consumedSet us
  us.filter (!done.contains ·.decl.name)

/-- One report line: module, name, and how many test declarations pin
    it. -/
def renderUsage (u : Usage) : String :=
  s!"{u.decl.module}\t{u.decl.name}\ttests={(testUsers u).size}"

/-- Path of the ratchet baseline: the unconsumed theorems that predate
    failing mode, one fully qualified name per line. -/
def baselinePath : System.FilePath := "tools/consumer_report_baseline.txt"

/-- Parse a baseline file: one name per line; blank lines and `#`
    comments ignored. -/
def parseBaseline (text : String) : Array Name :=
  (text.splitOn "\n").toArray.filterMap fun l =>
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then none else some l.toName

/-- The ratchet.  `fresh`: unconsumed theorems the baseline does not
    list (new debt, refused).  `stale`: baseline entries that are no
    longer unconsumed (consumed, tagged or deleted) and must leave the
    file, so the baseline only shrinks. -/
def ratchet (baseline bad : Array Name) : Array Name × Array Name :=
  (bad.filter (!baseline.contains ·), baseline.filter (!bad.contains ·))

/-- Render a baseline file for `bad`, sorted. -/
def renderBaseline (bad : Array Name) : String :=
  let header := "# Unconsumed theorems that predate consumer_report's failing mode\n\
    # (remediation plan TR.5).  Ratchet: `lake exe consumer_report --check`\n\
    # fails on an unconsumed theorem missing here and on an entry here that\n\
    # is no longer unconsumed, so this list only shrinks.  Never add a line;\n\
    # consume, tag (@[api] / @[headline]) or delete the theorem instead.\n"
  let names := (bad.map toString).qsort (· < ·)
  header ++ String.join (names.toList.map (· ++ "\n"))

end LegalKernel.Tools.ConsumerReport
