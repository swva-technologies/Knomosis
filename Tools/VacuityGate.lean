-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Tools.DeclRegistry
import LegalKernel.Meta.Vacuity

/-!
# Vacuity gate

Remediation plan §7.2, unit QG.2.  A headline whose hypotheses cannot
all hold at once proves nothing.  For every `@[headline]` theorem

  `∀ (x₁ : A₁) … (xₙ : Aₙ), C`

with at least one hypothesis in `Prop`, the gate requires a declaration
tagged `@[witness_for thm]` whose type is *definitionally equal* to the
mechanically derived proposition

  `∃ (x₁ : A₁) … (xₙ : Aₙ), True`

(a `Prop` binder `h : H` becomes `∃ (h : H)`), so the witness inhabits
exactly the headline's hypotheses, jointly.  A witness for a weaker set
of hypotheses has a different type and is rejected.

**Trace length.**  An existential over a `Nat` index is inhabited by
the empty trace at `k = 0`, which is exactly how the `ResponseTrace`
headlines looked witnessed while having no inhabitant of length 2.  A
headline tagged `minIndex k n` gets `∃ (_ : n ≤ k)` inserted right
after the binder `k`, so a witness below `n` does not have the right
type.

**Universes.**  When the witness has as many universe parameters as the
headline they are matched by position; when the witness has none, the
headline's are instantiated at `0` (satisfiability at one universe is
what a witness can exhibit).
-/

namespace LegalKernel.Tools.VacuityGate

open Lean Meta LegalKernel.Meta LegalKernel.Tools.DeclRegistry

/-- Why a headline fails the gate. -/
inductive Finding where
  /-- Prop hypotheses and no `@[witness_for]`. -/
  | noWitness
  /-- A witness whose type is not the derived proposition. -/
  | wrongType (witness : Name) (expected actual : Format)
  /-- The derivation or the check itself failed. -/
  | error (msg : String)

/-- One headline's verdict. -/
structure Verdict where
  /-- The headline. -/
  headline : Name
  /-- `none` when it passes. -/
  finding : Option Finding

/-- Instantiate `c`'s type at the universe levels `lvls`. -/
private def typeAt (c : ConstantInfo) (lvls : List Level) : Expr :=
  c.type.instantiateLevelParams c.levelParams lvls

/-- Check one headline in `MetaM`. -/
def checkHeadline (h : Headline) : MetaM (Option Finding) := do
  let env ← getEnv
  let some ci := env.find? h.name | return some (.error s!"unknown declaration {h.name}")
  let witnesses := witnessesFor env h.name
  -- A headline with no Prop hypothesis needs no witness.
  if !(← hasPropHypothesis ci.type) && h.minIndex.isNone then return none
  if witnesses.isEmpty then return some .noWitness
  let mut last : Option Finding := none
  for w in witnesses do
    let some wi := env.find? w | return some (.error s!"unknown witness {w}")
    let lvls ← if wi.levelParams.length == ci.levelParams.length then
        pure (wi.levelParams.map Level.param)
      else if wi.levelParams.isEmpty then
        pure (ci.levelParams.map fun _ => Level.zero)
      else
        return some (.error s!"witness {w} has {wi.levelParams.length} universe parameter(s); the headline has {ci.levelParams.length}")
    let expected ← expectedWitnessType (typeAt ci lvls) h.minIndex
    if ← isDefEq wi.type expected then return none
    last := some (.wrongType w (← ppExpr expected) (← ppExpr wi.type))
  pure last

/-- Run `x` in `MetaM` against `env`. -/
def runMeta {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<vacuity_gate>", fileMap := default,
                              maxHeartbeats := 0 }
  let (a, _) ← (x.run' {}).toIO ctx { env }
  pure a

/-- Every headline's verdict. -/
def checkAll (env : Environment) : IO (Array Verdict) :=
  (headlines env).mapM fun h => do
    let f ← runMeta env do
      try checkHeadline h
      catch e => pure (some (Finding.error (← e.toMessageData.toString)))
    pure { headline := h.name, finding := f }

/-- Render a failing verdict. -/
def renderFinding (name : Name) : Finding → String
  | .noWitness => s!"{name}: has Prop hypotheses and no @[witness_for {name}]"
  | .wrongType w e a =>
    s!"{name}: witness {w} has type\n    {a}\n  expected (definitionally)\n    {e}"
  | .error msg => s!"{name}: {msg}"

end LegalKernel.Tools.VacuityGate
