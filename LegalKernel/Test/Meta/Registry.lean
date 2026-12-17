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

/-!
# Declaration-registry and axiom-sweep self-tests (QG.0, QG.1)

Loads `LegalKernel.Test.Meta.RegistryFixture` from its `.olean` and
checks the walker finds each tag with the right arguments, plus the
trusted-core headlines attached from outside their files by
`LegalKernel.Meta.Headlines`.
-/

namespace LegalKernel.Test.Meta.RegistryTests

open Lean LegalKernel.Test LegalKernel.Meta LegalKernel.Tools.DeclRegistry
open LegalKernel.Tools.AxiomSweep

private def fixtureNs : Name := `LegalKernel.Test.Meta.RegistryFixture

private def loadFixture : IO Environment :=
  loadEnvironment #[`LegalKernel.Test.Meta.RegistryFixture, `LegalKernel.Meta.Headlines]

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
      unless ts.size == 5 do throw (IO.userError s!"expected 5 fixture theorems, found {ts.size}")
      unless ts.all (·.module == `LegalKernel.Test.Meta.RegistryFixture) do
        throw (IO.userError "wrong module") },
  { name := "axiom sweep flags a theorem resting on a non-canonical axiom (QG.1)"
    body := do
      let env ← loadFixture
      let ts := (theorems env).filter (fixtureNs.isPrefixOf ·.name)
      let bad := sweep env ts
      unless bad.size == 1 && bad[0]!.decl == fixtureNs ++ `fixture_uses_axiom
          && bad[0]!.extra == #[fixtureNs ++ `fixtureAxiom] do
        throw (IO.userError s!"expected exactly fixture_uses_axiom, got {bad.map (·.decl)}") },
  { name := "axiom sweep accepts the canonical footprint of impl_refines_spec"
    body := do
      let env ← loadFixture
      let extra := (axiomsOf env `LegalKernel.impl_refines_spec).filter
        (!canonicalAxioms.contains ·)
      unless extra.isEmpty do throw (IO.userError s!"unexpected axioms {extra}") },
  { name := "Kernel.lean headlines are tagged from outside the trusted file"
    body := do
      let env ← loadFixture
      let h := (headlines env).filter (·.name == `LegalKernel.impl_refines_spec)
      unless h.size == 1 && h[0]!.tier == "TCB" do
        throw (IO.userError "impl_refines_spec is not a TCB headline")
      unless moduleOf? env `LegalKernel.impl_refines_spec == some `LegalKernel.Kernel do
        throw (IO.userError "impl_refines_spec should be declared in LegalKernel.Kernel") }
]

end LegalKernel.Test.Meta.RegistryTests
