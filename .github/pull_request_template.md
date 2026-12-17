<!--
  Knomosis pull request.  See docs/planning/remediation_plan.md §4.4.
  Do not paste agent-session URLs anywhere in this body.
-->

## Unit

<!-- Remediation-plan unit(s), e.g. `VS.3`, and the exit line this PR satisfies. -->

## What changed and why

## Statements introduced or changed

<!--
  One block per theorem whose statement this PR adds or changes
  (remediation plan §3.2, QG.8).  Write "None." if there are none.
  The signature must be the full elaborated Lean signature; QG.10's
  statement_check diffs it against docs/planning/statements/.
-->

### `theorem_name`

- **Signature.**

  ```lean
  theorem theorem_name … : …
  ```

- **Witness.**  The `@[witness_for theorem_name]` declaration that
  inhabits the hypotheses at a non-trivial instance (for an inductive
  trace, length ≥ 3), or "no Prop hypotheses".
- **Consumer.**  The declaration that uses it, or its `@[headline]` /
  `@[api]` tag and why.
- **Approved statement.**  The `docs/planning/statements/` packet and
  entry it implements, or "new — needs review".

## Checks run

- [ ] `lake build` of the touched modules, no `warning:` lines
- [ ] `lake test`
- [ ] Audit binaries (`count_sorries`, `tcb_audit`, `stub_audit`, `naming_audit`, `deferral_audit`, `mock_import_audit`, `api_stability_audit`, `lex_lint`, `lex_codegen --check`, `lex_codegen --canonical --check`)
- [ ] `python3 scripts/check_audit_register.py`
- [ ] Rust / Solidity gates, if those stacks were touched
- [ ] Patch version bumped in lockstep (`lakefile.lean`, `LegalKernel.lean`, `runtime/Cargo.toml`, README)
