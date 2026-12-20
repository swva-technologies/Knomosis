-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Lean

/-!
# Declaration tags: `@[headline]`, `@[witness_for]`, `@[api]`

Remediation plan §7.2, unit QG.0.  Three persistent attributes that
the gate tools (`Tools/DeclRegistry.lean` and the gates built on it)
read back from the compiled environment:

* `@[headline tier "property"]` marks a theorem as a headline
  guarantee.  `tier` is an identifier or a string (`TCB`, `"Phase 2"`).
  An optional `minIndex k n` records that the hypothesis binder `k`
  indexes an inductive family (a trace length, a step count) and that
  the theorem's witness must inhabit it at `k ≥ n`; QG.2 uses it so a
  zero-length trace cannot pass as a witness.
* `@[witness_for thm]` marks a declaration as the non-vacuity witness
  for the headline `thm`.
* `@[api]` marks a theorem as public surface with no in-tree consumer
  by design (QG.3 does not report it).
* `@[headline_owed tier "property" "UNIT"]` marks a theorem the project
  intends to publish as a headline but whose non-vacuity witness is
  owed by remediation unit `UNIT` (a witness that needs, say, a hash
  injective on a concrete set, which HP.4b's generic `H` supplies).  It
  is NOT a headline: the vacuity gate does not count it, and the
  generated table (TR.4) lists it apart, under its owner, so the claim
  is not made before the witness exists.

Unlike Lean's `TagAttribute` / `ParametricAttribute`, these may be
attached to a declaration from an imported module.  That is the only
way to tag the theorems of `Kernel.lean` and `RBMapLemmas.lean`
without editing them (`LegalKernel/Meta/Headlines.lean` does so with
`attribute [headline TCB "Refinement"] impl_refines_spec`).  Neither
trusted file imports this module, so the TCB is unchanged.
-/

namespace LegalKernel.Meta

open Lean Elab

/-- The `minIndex k n` argument of `@[headline]`: the binder named
    `binder` must be at least `bound` in the theorem's witness. -/
structure MinIndex where
  /-- Name of the `Nat`-typed binder that indexes the inductive family. -/
  binder : Name
  /-- The least admissible value of that binder in a witness. -/
  bound : Nat
  deriving Inhabited, BEq, Repr

/-- What an attribute records about one declaration. -/
inductive DeclTag where
  /-- `@[headline tier "property"]`, with an optional `minIndex`. -/
  | headline (tier : String) (property : String) (minIndex : Option MinIndex)
  /-- `@[witness_for target]`. -/
  | witnessFor (target : Name)
  /-- `@[api]`. -/
  | api
  /-- `@[headline_owed tier "property" "UNIT"]`. -/
  | owed (tier : String) (property : String) (unit : String)
  deriving Inhabited, BEq, Repr

/-- One tag attached to one declaration. -/
structure TagEntry where
  /-- The tagged declaration. -/
  decl : Name
  /-- What was attached. -/
  tag : DeclTag
  deriving Inhabited, BEq, Repr

/-- The persistent store of every tag in the environment, imported
    modules included. -/
initialize declTagExt :
    SimplePersistentEnvExtension TagEntry (Array TagEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
  }

/-- Every tag recorded in `env`: the entries of each imported module,
    then the current module's own.  Read from the per-module entry
    arrays rather than the extension state so the gate tools, which
    import the environment without running extension initialisers,
    see exactly what the attributes recorded. -/
def allTags (env : Environment) : Array TagEntry := Id.run do
  let mut out : Array TagEntry := #[]
  for i in [0:env.header.moduleNames.size] do
    out := out ++ PersistentEnvExtension.getModuleEntries declTagExt env i
  out ++ (declTagExt.getEntries env).reverse.toArray

/-- Tags attached to `decl` in `env`. -/
def tagsOf (env : Environment) (decl : Name) : Array DeclTag :=
  (allTags env).filterMap fun e => if e.decl == decl then some e.tag else none

/-- `@[headline tier "property" (minIndex k n)?]`. -/
syntax (name := headline)
  &"headline " (ident <|> str) ppSpace str (&" minIndex " ident num)? : attr

/-- `@[witness_for thm]`. -/
syntax (name := witness_for) &"witness_for " ident : attr

/-- `@[api]`. -/
syntax (name := api) &"api" : attr

/-- `@[headline_owed tier "property" "UNIT"]`. -/
syntax (name := headline_owed)
  &"headline_owed " (ident <|> str) ppSpace str ppSpace str : attr

private def requireTheorem (decl : Name) (attr : String) : AttrM Unit := do
  match (← getEnv).find? decl with
  | some (.thmInfo _) => pure ()
  | some _ => throwError "@[{attr}] applies to theorems only; '{decl}' is not a theorem"
  | none => throwError "@[{attr}]: unknown declaration '{decl}'"

private def addEntry (decl : Name) (tag : DeclTag) : AttrM Unit := do
  if (tagsOf (← getEnv) decl).contains tag then
    throwError "'{decl}' already carries this tag"
  modifyEnv fun env => declTagExt.addEntry env { decl, tag }

/-- Parse the arguments of `@[headline …]`. -/
private def parseHeadline (stx : Syntax) : AttrM DeclTag := do
  let tierStx := stx[1]
  let tier ← match tierStx.isStrLit? with
    | some s => pure s
    | none =>
      if tierStx.isIdent then pure tierStx.getId.toString
      else throwError "@[headline]: tier must be an identifier or a string"
  let some property := stx[2].isStrLit?
    | throwError "@[headline]: the property must be a string literal"
  if property.isEmpty then throwError "@[headline]: the property must not be empty"
  let indexBound ← if stx[3].isNone then pure none else do
    -- `(&" minIndex " ident num)?` is a null node holding the three
    -- children directly.
    let opt := stx[3]
    let some bound := opt[2].isNatLit?
      | throwError "@[headline]: minIndex bound must be a numeral"
    pure (some { binder := opt[1].getId, bound })
  pure (.headline tier property indexBound)

initialize registerBuiltinAttribute {
  name := `headline
  descr := "headline guarantee (remediation plan QG.0)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "@[headline] must be global"
    requireTheorem decl "headline"
    if (tagsOf (← getEnv) decl).any (fun | .headline .. => true | _ => false) then
      throwError "'{decl}' is already a headline"
    addEntry decl (← parseHeadline stx)
}

initialize registerBuiltinAttribute {
  name := `witness_for
  descr := "non-vacuity witness for a headline theorem (remediation plan QG.0)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "@[witness_for] must be global"
    let target ← realizeGlobalConstNoOverloadWithInfo stx[1]
    if target == decl then throwError "a declaration cannot witness itself"
    addEntry decl (.witnessFor target)
}

initialize registerBuiltinAttribute {
  name := `api
  descr := "public theorem with no in-tree consumer by design (remediation plan QG.0)"
  applicationTime := .afterTypeChecking
  add := fun decl _ kind => do
    unless kind == .global do throwError "@[api] must be global"
    requireTheorem decl "api"
    addEntry decl .api
}

initialize registerBuiltinAttribute {
  name := `headline_owed
  descr := "headline whose witness a named remediation unit owes (TR.4)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "@[headline_owed] must be global"
    requireTheorem decl "headline_owed"
    let tier ← match stx[1].isStrLit? with
      | some s => pure s
      | none =>
        if stx[1].isIdent then pure stx[1].getId.toString
        else throwError "@[headline_owed]: tier must be an identifier or a string"
    let some property := stx[2].isStrLit?
      | throwError "@[headline_owed]: the property must be a string literal"
    let some unit := stx[3].isStrLit?
      | throwError "@[headline_owed]: the owner unit must be a string literal"
    if property.isEmpty || unit.isEmpty then
      throwError "@[headline_owed]: property and owner unit must not be empty"
    if (tagsOf (← getEnv) decl).any
        (fun | .headline .. => true | .owed .. => true | _ => false) then
      throwError "'{decl}' is already a headline or an owed headline"
    addEntry decl (.owed tier property unit)
}

end LegalKernel.Meta
