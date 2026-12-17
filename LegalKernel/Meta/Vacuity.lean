-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.Attributes

/-!
# The witness proposition of a headline

Remediation plan §7.2, unit QG.2.  `expectedWitnessType` derives, from a
headline's type, the proposition its non-vacuity witness must prove:
every binder existentially quantified, the conclusion replaced by
`True`, and the `minIndex` bound inserted right after its binder.  The
vacuity gate (`Tools/VacuityGate.lean`) checks each `@[witness_for]`
declaration against it by definitional equality.

`witness_type% thm` elaborates to the same proposition, with the
headline's universe parameters at `0`, so a witness can be written

```
@[witness_for thm] theorem thm_witness : witness_type% thm := ⟨…⟩
```

and still say nothing for free: the content of a witness is its proof
term, the concrete instance that inhabits every hypothesis at once.
-/

namespace LegalKernel.Meta

open Lean Meta Elab Term

/-- Does the theorem type have a hypothesis in `Prop`? -/
def hasPropHypothesis (type : Expr) : MetaM Bool :=
  forallTelescope type fun xs _ => xs.anyM fun x => do isProp (← inferType x)

/-- The proposition a witness for a headline of type `type` must have:
    every binder existentially quantified, the conclusion replaced by
    `True`, and the `minIndex` bound inserted after its binder. -/
def expectedWitnessType (type : Expr) (mi : Option MinIndex) : MetaM Expr :=
  forallTelescope type fun xs _ => do
    if let some m := mi then
      let found ← xs.anyM fun x => do
        let d ← x.fvarId!.getDecl
        pure (d.userName == m.binder)
      unless found do throwError "minIndex binder '{m.binder}' is not a binder of the theorem"
    let mut body : Expr := mkConst ``True
    for x in xs.reverse do
      let d ← x.fvarId!.getDecl
      if let some m := mi then
        if d.userName == m.binder then
          unless ← isDefEq d.type (mkConst ``Nat) do
            throwError "minIndex binder '{m.binder}' must have type Nat"
          -- `Nat.le` directly rather than `LE.le` through instance
          -- search: the gate loads the environment without extension
          -- state, so type-class resolution is not available there.
          -- `n ≤ k` written in a witness unfolds to it.
          let bound := mkApp2 (mkConst ``Nat.le) (mkNatLit m.bound) x
          body ← withLocalDeclD `h_minIndex bound fun h => do
            mkAppM ``Exists #[← mkLambdaFVars #[h] body]
      body ← mkAppM ``Exists #[← mkLambdaFVars #[x] body]
    pure body

/-- The `minIndex` argument of `decl`'s `@[headline]` tag, if any. -/
def headlineMinIndex (env : Environment) (decl : Name) : Option MinIndex :=
  (tagsOf env decl).findSome? fun
    | .headline _ _ mi => mi
    | _ => none

/-- `witness_type% thm`: the witness proposition of headline `thm`. -/
syntax (name := witnessType) "witness_type% " ident : term

/-- Elaborator for `witness_type%`. -/
@[term_elab witnessType] def elabWitnessType : TermElab := fun stx _ => do
  let decl ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let ci ← getConstInfo decl
  let type := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)
  expectedWitnessType type (headlineMinIndex (← getEnv) decl)

end LegalKernel.Meta
