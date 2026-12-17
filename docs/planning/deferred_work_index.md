<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Deferred Work — Open Index

This index lists **open** work only.  Completed workstreams (EI, RH,
SC, SVC, WG, CA, CL, SB, AX, FQ / GP.8 Tracks A–C, GP.0–GP.9.1,
GP.11.x) are recorded in git history and in the plans under
`docs/dev_history/`; they are not repeated here.

**Landing order.**  The active plan is
[`remediation_plan.md`](remediation_plan.md).  It owns the landing
order, the dependency graph, the milestones (M0 to M5) and the entry
and exit condition of every unit.  This index does not carry a
second landing order.

## Scope freeze (remediation plan §3.3)

> **Frozen until M4 (Sepolia testnet) is reached.**  No unit below
> starts, and no PR advances it, before `remediation_plan.md` §13.1
> records M4 as reached.  The unfreeze condition is that milestone
> and nothing else.  A frozen item that turns out to be needed
> earlier needs an entry in the remediation plan with a dependency,
> an entry condition and an exit condition first (§3.3).

| Item | Plan (in `docs/dev_history/`) | Effort | Unfreeze condition |
|------|-------------------------------|--------|--------------------|
| P7 — Phase 7 advanced capabilities (P7.A–P7.G) | `phase_7_plan.md` | 25+ wks, open-ended | M4 reached |
| LX2 / LX3 — Lex v2 and v3 | `lex_v2_v3_roadmap_plan.md` | ~22 wks | M4 reached |
| PA — parameterised laws | `parameterized_laws_plan.md`, `parameterized_laws_landing_plan.md` | ~5 wks | M4 reached |
| G2.1c — gateway submit pipelining | `gateway_integration_plan.md` | ~days | M4 reached |
| New laws of any kind, **except** the GL governance laws (remediation plan §9.6, lifted by the owner's LI.0 decision of 2026-12-14) | — | — | M4 reached |
| GP.10 ratification beyond what the §13.6 two-reviewer pass needs | `unified_gas_pool_plan.md` §GP.10 | — | M4 reached |

## Open work not frozen

Items that are open and that the remediation plan either owns or does
not yet name.  Anything here without a remediation-plan unit needs one
before it starts (§3.3).

| Item | Owner | Status |
|------|-------|--------|
| GP.10 — two-reviewer ratification of the gas-pool laws | remediation plan §16 (waits on the external reader, QG.7) | Open |
| GP.8.5 v2 receipt gating wired into admission; `ConsumedReceipts` given a cell | remediation plan AD.7 | Open |
| AmmReserveSidecar — persist the `--amm-reserve` genesis flag as `<LOG>.ammreservecfg`, loaded by `knomosis replay` and `knomosis-replay` per `docs/abi.md` §8 | not yet a remediation-plan unit | Open; runtime-only, no kernel touch.  A log produced under `--amm-reserve` replays only if the flag is re-supplied, and the flagless auditor cannot reconstruct it |
| LX.30 — `lex_codegen --canonical` full-body regeneration of `Authority/Action.lean`, `Encoding/Action.lean`, `Events/Extract.lean`, `Authority/SignedAction.lean` (`docs/dev_history/lex_implementation_plan.md` LX.30).  Planned for Lex M2 and never delivered: `--canonical` emits only `Lex/Inputs/canonical_manifest.txt` | not yet a remediation-plan unit | Open; Lex v1 work, so not covered by the Lex v2/v3 freeze |
| Open design questions | [`open_questions.md`](open_questions.md) | Living registry |

## Status-tracking rule

When a unit of the remediation plan lands, the plan's own status is
updated in the same PR.  When an item in this index lands or is
absorbed into a remediation-plan unit, its row is removed here in the
same PR, so this file keeps listing open work only.
