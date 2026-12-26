-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Test.Framework
import Tools.DeclRegistry
import Tools.AxiomSweep
import Tools.VacuityGate
import Tools.ConsumerReport
import Tools.HeadlineTable
import Tools.StatementCheck

/-!
# Declaration-registry, axiom-sweep, vacuity-gate, consumer-report and headline-table self-tests (QG.0–QG.3, TR.4)

Loads `LegalKernel.Test.Meta.RegistryFixture` from its `.olean` and
checks the walker finds each tag with the right arguments, plus the
trusted-core headlines attached from outside their files by
`LegalKernel.Meta.Headlines`.
-/

namespace LegalKernel.Test.Meta.RegistryTests

open Lean LegalKernel.Test LegalKernel.Meta LegalKernel.Tools.DeclRegistry
open LegalKernel.Tools.AxiomSweep LegalKernel.Tools.VacuityGate
open LegalKernel.Tools.ConsumerReport LegalKernel.Tools.HeadlineTable

private def fixtureNs : Name := `LegalKernel.Test.Meta.RegistryFixture

/-- The fixture environment, loaded once per test run.  An imported
    environment is about a gigabyte and is not reclaimed when a test
    drops it, so a suite that loads it per test grows by that much per
    test; loading it once keeps the suite's footprint flat. -/
initialize fixtureCache : IO.Ref (Option Environment) ← IO.mkRef none

private def loadFixture : IO Environment := do
  if let some env ← fixtureCache.get then return env
  let env ← loadEnvironment
    #[`LegalKernel.Test.Meta.RegistryFixture, `LegalKernel.Meta.Headlines]
  fixtureCache.set (some env)
  pure env

/-- The synthetic axiom of the sweep's negative control.  It exists only
    in an in-memory environment the test builds, never in a source file:
    the project's no-custom-axioms rule has no test exception. -/
private def probeAxiom : Name := `RegistryProbe.probeAxiom

/-- The theorem whose footprint rests on `probeAxiom`. -/
private def probeThm : Name := `RegistryProbe.probeThm

/-- `env` extended, in memory, with `probeAxiom : 0 = 0` and a theorem
    proved by it, both kernel-checked. -/
private def withAxiomConsumer (env : Environment) : IO Environment := do
  let ty : Expr := mkApp3 (.const ``Eq [1]) (.const ``Nat []) (mkNatLit 0) (mkNatLit 0)
  let addOrThrow (e : Environment) (d : Declaration) : IO Environment :=
    match e.addDeclCore 0 1000 d none with
    | .ok e' => pure e'
    | .error _ => throw (IO.userError s!"could not add {d.getNames}")
  let env ← addOrThrow env <| .axiomDecl
    { name := probeAxiom, levelParams := [], type := ty, isUnsafe := false }
  addOrThrow env <| .thmDecl
    { name := probeThm, levelParams := [], type := ty, value := .const probeAxiom [] }

/-- The registry self-test suite. -/
def tests : List TestCase := [
  { name := "walker finds the fixture headline with its tier and property"
    body := do
      let env ← loadFixture
      let hs := (headlines env).filter (·.name == fixtureNs ++ `fixture_headline)
      unless hs.size == 1 do throw (IO.userError s!"expected 1 headline, found {hs.size}")
      let h := hs[0]!
      unless h.tier == "Fixture" && h.property == "registry fixture" && h.minIndex.isNone do
        throw (IO.userError s!"wrong arguments: {h.tier} / {h.property}") },
  { name := "walker finds the witness and the api tag"
    body := do
      let env ← loadFixture
      unless witnessesFor env (fixtureNs ++ `fixture_headline)
          == #[fixtureNs ++ `fixture_headline_witness] do
        throw (IO.userError "witness_for not found")
      unless isApi env (fixtureNs ++ `fixture_api) do throw (IO.userError "@[api] not found")
      if isApi env (fixtureNs ++ `fixture_untagged) then
        throw (IO.userError "untagged theorem reported as @[api]") },
  { name := "theorem listing reports the declaring module and skips generated lemmas"
    body := do
      let env ← loadFixture
      let ts := (theorems env).filter (fixtureNs.isPrefixOf ·.name)
      unless ts.size == 4 do throw (IO.userError s!"expected 4 fixture theorems, found {ts.size}")
      unless ts.all (·.module == `LegalKernel.Test.Meta.RegistryFixture) do
        throw (IO.userError "wrong module") },
  { name := "axiom sweep flags a theorem resting on a non-canonical axiom (QG.1)"
    body := do
      let env ← withAxiomConsumer (← loadFixture)
      let ts := (theorems env).filter (fixtureNs.isPrefixOf ·.name)
      let probe : DeclInfo := { name := probeThm, module := fixtureNs, tags := #[] }
      let bad := sweep env (ts.push probe)
      unless bad.size == 1 && bad[0]!.decl == probeThm && bad[0]!.extra == #[probeAxiom] do
        throw (IO.userError s!"expected exactly {probeThm}, got {bad.map (·.decl)}") },
  { name := "axiom sweep reports a declared axiom, and none in the fixture (QG.1)"
    body := do
      let env ← loadFixture
      unless (declaredAxioms env).isEmpty do
        throw (IO.userError s!"fixture declares {(declaredAxioms env).map (·.1)}")
      let declared := (declaredAxioms (← withAxiomConsumer env)).map (·.1)
      unless declared == #[probeAxiom] do
        throw (IO.userError s!"expected exactly {probeAxiom}, got {declared}") },
  { name := "axiom sweep accepts the canonical footprint of impl_refines_spec"
    body := do
      let env ← loadFixture
      let extra := (axiomsOf env `LegalKernel.impl_refines_spec).filter
        (!canonicalAxioms.contains ·)
      unless extra.isEmpty do throw (IO.userError s!"unexpected axioms {extra}") },
  { name := "vacuity gate: verdicts on the fixture headlines (QG.2)"
    body := do
      let env ← loadEnvironment #[`LegalKernel.Test.Meta.VacuityFixture]
      let vs ← checkAll env
      let ns : Name := `LegalKernel.Test.Meta.VacuityFixture
      let verdict (n : Name) : IO (Option Finding) := do
        let some v := vs.find? (·.headline == ns ++ n)
          | throw (IO.userError s!"no verdict for {n}")
        pure v.finding
      -- The ResponseTrace shape: an empty-trace witness must not pass.
      match ← verdict `short_trace_headline with
      | some (.wrongType ..) => pure ()
      | _ => throw (IO.userError "the k = 0 witness of a minIndex 2 headline passed")
      -- A witness for a weaker hypothesis set must not pass.
      match ← verdict `two_hypotheses with
      | some (.wrongType ..) => pure ()
      | _ => throw (IO.userError "a witness dropping a hypothesis passed")
      match ← verdict `unwitnessed with
      | some .noWitness => pure ()
      | _ => throw (IO.userError "a headline with no witness passed")
      if (← verdict `witnessed).isSome then
        throw (IO.userError "a correctly witnessed headline failed")
      if (← verdict `long_trace_headline).isSome then
        throw (IO.userError "a length-2 witness of a minIndex 2 headline failed") },
  { name := "vacuity gate: every trusted-core headline is witnessed"
    body := do
      let env ← loadFixture
      let vs ← checkAll env
      let bad := vs.filter fun v =>
        v.finding.isSome && (`LegalKernel.Test).isPrefixOf v.headline == false
      unless bad.isEmpty do
        throw (IO.userError s!"unwitnessed: {bad.map (·.headline)}") },
  { name := "Kernel.lean headlines are tagged from outside the trusted file"
    body := do
      let env ← loadFixture
      let h := (headlines env).filter (·.name == `LegalKernel.impl_refines_spec)
      unless h.size == 1 && h[0]!.tier == "TCB" do
        throw (IO.userError "impl_refines_spec is not a TCB headline")
      unless moduleOf? env `LegalKernel.impl_refines_spec == some `LegalKernel.Kernel do
        throw (IO.userError "impl_refines_spec should be declared in LegalKernel.Kernel") },
  { name := "consumer report: chains, definitions and tags consume; tests and dead chains do not (QG.3)"
    body := do
      -- Synthetic usages in two production modules `A` and `B` and a
      -- test module `A.Test.T`.
      let thm (n : Name) (m : Name) (tags : Array DeclTag) (users : Array User) :
          Usage := { decl := { name := n, module := m, tags }, users }
      let user (n m : Name) (isTheorem := true) : User := { name := n, module := m, isTheorem }
      let us : Array Usage := #[
        -- used from another module: consumed
        thm `crossUsed `A #[] #[user `b `B],
        -- used only by a same-file lemma that is itself consumed: consumed
        thm `helper `A #[] #[user `crossUsed `A],
        -- used by a same-file definition: consumed (wired into code)
        thm `wired `A #[] #[user `someDef `A (isTheorem := false)],
        -- tagged @[api]: consumed
        thm `pinned `A #[.api] #[],
        -- pinned only by a test: NOT consumed
        thm `testOnly `A #[] #[user `tests `A.Test.T (isTheorem := false)],
        -- a same-file chain ending nowhere: neither link consumed
        thm `deadTop `A #[] #[],
        thm `deadHelper `A #[] #[user `deadTop `A]]
      let bad := (unconsumed us).map (·.decl.name)
      unless bad == #[`testOnly, `deadTop, `deadHelper] do
        throw (IO.userError s!"wrong unconsumed set: {bad}") },
  { name := "consumer report ratchet: new debt and stale entries both fail (TR.5)"
    body := do
      let base := parseBaseline "# header\n\nA.old\nA.gone\n"
      unless base == #[`A.old, `A.gone] do throw (IO.userError s!"parse: {base}")
      let (fresh, stale) := ratchet base #[`A.old, `A.added]
      unless fresh == #[`A.added] do throw (IO.userError s!"fresh: {fresh}")
      unless stale == #[`A.gone] do throw (IO.userError s!"stale: {stale}")
      let (f2, s2) := ratchet base #[`A.old, `A.gone]
      unless f2.isEmpty && s2.isEmpty do throw (IO.userError "exact baseline must pass")
      unless parseBaseline (renderBaseline #[`B.y, `A.x]) == #[`A.x, `B.y] do
        throw (IO.userError "render/parse round trip failed") },
  { name := "statement check: binder names and layout are free, a weakened statement fails (QG.10)"
    body := do
      -- Pretty-printing needs a live environment, which the driver does
      -- not load here; the printed text is exercised by `lake exe
      -- statement_check` over the real file.  This case checks the
      -- normalisation and the comparison on fixed text.
      let thm : Name := `Fixture.thm
      let approved := "∀ (x0 : Nat), 0 < x0 → x0 ≠ 0"
      let file := LegalKernel.Tools.StatementCheck.parse
        (LegalKernel.Tools.StatementCheck.renderFile
          #[{ name := thm, status := "approved", text := approved }])
      unless (LegalKernel.Tools.StatementCheck.compare file #[(thm, approved)]).isEmpty do
        throw (IO.userError "an approved statement did not match itself")
      let reflowed := approved.replace " " "\n  "
      unless (LegalKernel.Tools.StatementCheck.compare
          #[{ name := thm, status := "approved", text := reflowed }] #[(thm, approved)]).isEmpty do
        throw (IO.userError "whitespace changes must not count")
      -- binder names do not matter: `∀ a, a = a` and `∀ b, b = b` normalise alike
      let nat := Lean.mkConst ``Nat
      let mk (n : Name) : Lean.Expr :=
        .forallE n nat (Lean.mkApp3 (Lean.mkConst ``Eq [1]) nat (.bvar 0) (.bvar 0)) .default
      unless LegalKernel.Tools.StatementCheck.canonicalBinders (mk `a) ==
          LegalKernel.Tools.StatementCheck.canonicalBinders (mk `b) do
        throw (IO.userError "binder names leaked through normalisation")
      -- a weakened copy (the hypothesis dropped) fails
      match LegalKernel.Tools.StatementCheck.compare
          #[{ name := thm, status := "approved", text := approved }]
          #[(thm, "∀ (x0 : Nat), x0 ≠ 0")] with
      | #[.changed ..] => pure ()
      | other => throw (IO.userError s!"a weakened statement was not caught: {repr other}")
      -- an unknown status and a stale entry are findings too
      let fs := LegalKernel.Tools.StatementCheck.compare
        #[{ name := thm, status := "ok", text := approved },
          { name := `Gone.thm, status := "approved", text := "True" }] #[(thm, approved)]
      unless fs.size == 2 do throw (IO.userError s!"expected badStatus + stale: {repr fs}")
      -- regenerating keeps an unchanged entry's status and resets a changed one
      let regen := LegalKernel.Tools.StatementCheck.regenerate
        #[{ name := thm, status := "approved", text := approved }] #[(thm, "∀ (x0 : Nat), x0 ≠ 0")]
      unless regen.map (·.status) == #["proposed"] do
        throw (IO.userError "a changed statement kept its approval") },
  { name := "headline table: grouping, TCB first, owed split, splice and register check (TR.4)"
    body := do
      let e (tier prop name : String) (owed : Option String := none) : Entry :=
        { tier, property := prop, name, file := "F.lean", owedTo := owed }
      let es := #[e "M" "P" "a", e "TCB" "Q" "k", e "M" "P" "b", e "M" "P" "c" (some "VS.10")]
      let region := render es
      let lines := region.splitOn "\n"
      -- the TCB row precedes the M row, and `a`, `b` share one row
      let rows := lines.filter (·.startsWith "| ")
      unless rows[1]? == some "| TCB | Q | `k` | `F.lean` |" do
        throw (IO.userError s!"TCB row not first: {rows}")
      unless rows[2]? == some "| M | P | `a`, `b` | `F.lean` |" do
        throw (IO.userError s!"grouped row wrong: {rows}")
      unless rows.contains "| M | P | `c` | `F.lean` | VS.10 |" do
        throw (IO.userError s!"owed row missing: {rows}")
      -- splice replaces only the marked region, and refuses a doc without markers
      let doc := s!"head\n{beginMarker}\nstale\n{endMarker}\ntail"
      unless splice doc region == some s!"head\n{region}\ntail" do
        throw (IO.userError "splice did not replace exactly the region")
      unless (splice "no markers" region).isNone do
        throw (IO.userError "splice accepted a doc without markers")
      -- the owed headline must be carried by its unit's debt entry
      let reg := "\n- id: DEBT-witness-VS.10\n  evidence:\n    - decl: c\n"
      unless (missingDebt reg es).isEmpty do
        throw (IO.userError "a carried owed headline was reported missing")
      unless missingDebt "\n- id: DEBT-witness-GM.3\n    - decl: c\n" es == #[("VS.10", "c")] do
        throw (IO.userError "an uncarried owed headline was not reported") }
]

end LegalKernel.Test.Meta.RegistryTests
