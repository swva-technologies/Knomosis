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
# Statement check

Remediation plan unit QG.10.  A proof can be merged against a weaker
statement than the one a reviewer approved: drop a conjunct, add a
hypothesis, and the theorem still builds.  This check closes that
mechanically.  Every `@[headline]` and `@[headline_owed]` theorem has
an entry in `docs/planning/statements/headlines.md` holding the text
of its statement; the check pretty-prints each theorem's ELABORATED
type and compares.  Any difference fails, so a statement can change
only by editing that file, which shows in the pull request's diff and
is routed to the statement reviewers by CODEOWNERS.

**Normalisation.**  Whitespace is collapsed and every bound variable
is renamed by position (`x₀`, `x₁`, …) before printing, so renaming a
binder or reflowing a line is not a change; anything else is.

**Status.**  Each entry carries `status: approved` (a human reviewer
signed the text off), `status: baseline` (the statement as it stood
when the check was introduced, before review) or `status: proposed`.
`--write` regenerates the file from the theorems; an entry whose text
changes drops back to `proposed`, so an approval never silently
carries over to a different statement.

**File format.**  One block per theorem:

    ## LegalKernel.impl_refines_spec
    status: approved
    ```lean
    <statement>
    ```
-/

namespace LegalKernel.Tools.StatementCheck

open Lean Meta LegalKernel.Meta LegalKernel.Tools.DeclRegistry

/-- Where the approved statements live. -/
def statementsPath : System.FilePath := "docs/planning/statements/headlines.md"

/-- One statement entry. -/
structure Entry where
  /-- The theorem. -/
  name : Name
  /-- `approved`, `baseline` or `proposed`. -/
  status : String
  /-- The statement text. -/
  text : String
  deriving Inhabited, BEq, Repr

/-- Rename every bound variable by its binding depth, so the printed
    statement does not depend on the names the author chose. -/
partial def canonicalBinders (e : Expr) (depth : Nat := 0) : Expr :=
  let nm := Name.mkSimple s!"x{depth}"
  match e with
  | .forallE _ d b bi => .forallE nm (canonicalBinders d depth) (canonicalBinders b (depth + 1)) bi
  | .lam _ d b bi => .lam nm (canonicalBinders d depth) (canonicalBinders b (depth + 1)) bi
  | .letE _ t v b nd =>
      .letE nm (canonicalBinders t depth) (canonicalBinders v depth) (canonicalBinders b (depth + 1)) nd
  | .app f a => .app (canonicalBinders f depth) (canonicalBinders a depth)
  | .mdata m b => .mdata m (canonicalBinders b depth)
  | .proj s i b => .proj s i (canonicalBinders b depth)
  | e => e

/-- Collapse every run of whitespace to one space and trim. -/
def squash (s : String) : String :=
  " ".intercalate ((s.splitToList Char.isWhitespace).filter (!·.isEmpty))

/-- A type as the check prints it. -/
def renderType (ty : Expr) : MetaM String := do
  let ty := canonicalBinders ty
  let fmt ← withOptions (fun o => o |>.setBool `pp.fullNames true
      |>.setBool `pp.universes false |>.setBool `pp.proofs true) (ppExpr ty)
  pure (fmt.pretty 100)

/-- The statement of `decl` as the check prints it. -/
def render (decl : Name) : MetaM String := do
  renderType (← getConstInfo decl).type

/-- Parse `headlines.md`. -/
def parse (text : String) : Array Entry := Id.run do
  let mut out : Array Entry := #[]
  for block in (text.splitOn "\n## ").drop 1 do
    let lines := block.splitOn "\n"
    let name := (lines.headD "").trimAscii.toString.toName
    let status := (lines.find? (·.startsWith "status: ")).map (fun l => (l.drop 8).toString.trimAscii.toString)
    let body := (block.splitOn "```lean\n")[1]?.bind fun r => (r.splitOn "\n```")[0]?
    out := out.push { name, status := status.getD "", text := body.getD "" }
  out

/-- Render the file for `es`. -/
def renderFile (es : Array Entry) : String :=
  let header := "# Headline statements\n\n\
    Generated and checked by `lake exe statement_check` (remediation plan\n\
    QG.10).  Each block is the elaborated statement of one `@[headline]` or\n\
    `@[headline_owed]` theorem, binders renamed by position.  CI fails when a\n\
    theorem's statement and its block differ, so a statement changes only by\n\
    a reviewed edit here.  `status:` is `approved` (signed off by a statement\n\
    reviewer), `baseline` (as it stood when the check began, not yet\n\
    reviewed) or `proposed`; `--write` resets a changed entry to `proposed`.\n"
  header ++ String.join (es.toList.map fun e =>
    s!"\n## {e.name}\nstatus: {e.status}\n```lean\n{e.text}\n```\n")

/-- One check finding. -/
inductive Finding where
  /-- A tagged theorem with no entry. -/
  | missing (name : Name)
  /-- An entry naming no tagged theorem. -/
  | stale (name : Name)
  /-- The statement differs from its entry. -/
  | changed (name : Name) (approved actual : String)
  /-- An entry whose status is outside the vocabulary. -/
  | badStatus (name : Name) (status : String)
  deriving Inhabited, BEq, Repr

/-- Compare the file's entries with the rendered statements. -/
def compare (file : Array Entry) (actual : Array (Name × String)) : Array Finding := Id.run do
  let mut out : Array Finding := #[]
  for (n, t) in actual do
    match file.find? (·.name == n) with
    | none => out := out.push (.missing n)
    | some e =>
      unless ["approved", "baseline", "proposed"].contains e.status do
        out := out.push (.badStatus n e.status)
      unless squash e.text == squash t do
        out := out.push (.changed n e.text t)
  for e in file do
    unless actual.any (·.1 == e.name) do out := out.push (.stale e.name)
  out

/-- The file regenerated from `actual`, keeping each unchanged entry's
    status and marking new or changed ones `proposed`. -/
def regenerate (file : Array Entry) (actual : Array (Name × String)) : Array Entry :=
  actual.map fun (n, t) =>
    match file.find? (·.name == n) with
    | some e => if squash e.text == squash t then { e with text := t } else { name := n, status := "proposed", text := t }
    | none => { name := n, status := "proposed", text := t }

/-- Render a finding. -/
def renderFinding : Finding → String
  | .missing n => s!"{n}: tagged headline with no entry in {statementsPath}"
  | .stale n => s!"{n}: entry in {statementsPath} names no tagged headline"
  | .changed n a t => s!"{n}: statement differs from its entry\n  entry:\n    {squash a}\n  theorem:\n    {squash t}"
  | .badStatus n s => s!"{n}: status `{s}` is not approved / baseline / proposed"

/-- Every tagged headline (`@[headline]` or `@[headline_owed]`), in tag order. -/
def taggedHeadlines (env : Environment) : Array Name :=
  (allTags env).filterMap fun e => match e.tag with
    | .headline .. | .owed .. => some e.decl
    | _ => none

/-- Run `x` in `MetaM` against `env`. -/
def runMeta {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<statement_check>", fileMap := default,
                              maxHeartbeats := 0 }
  let (a, _) ← (x.run' {}).toIO ctx { env }
  pure a

end LegalKernel.Tools.StatementCheck
