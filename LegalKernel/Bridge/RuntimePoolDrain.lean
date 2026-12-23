-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.PoolDrainBound
import LegalKernel.Bridge.PolicyTables
import LegalKernel.Runtime.Reachable
import LegalKernel.Meta.Attributes

/-!
# LegalKernel.Bridge.RuntimePoolDrain — the gas-pool drain bound along a runtime trace

Genesis Plan §6.10 (GP.7.3); remediation plan CB.5, statement approved
in `docs/planning/statements/sp2.md` (question 5) and restated in
`sp4.md` when RX.10 deleted refunds.

Across any runtime trace, `gasPoolActor`'s balance on a leg falls by at
most `legCap` per logged step: the pool's own transfers are capped by
the gas-pool authority, and nothing else may debit the pool.  The
per-step facts the earlier trace forms assumed are here one property of
the deployment's policy, `PoolGuardedPolicy`: no signer but the pool is
authorised an action that debits the pool.  The policy matters because
the laws do not bind their principal to the signer: under an
unrestricted policy a stranger's `transfer` or `burn` naming the pool as
sender drains it.

`binaryTable_poolGuarded` and `binaryTable_pool_authorized` discharge
both hypotheses for the table the `knomosis` binary runs.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority
open LegalKernel.Runtime

/-- No signer but `gasPoolActor` is authorised an action that debits the
    pool on leg `rLeg`. -/
def PoolGuardedPolicy (P : AuthorityPolicy) (rLeg : ResourceId) : Prop :=
  ∀ signer act, signer ≠ gasPoolActor → P.authorized signer act →
    Action.doesNotDebitPoolAt rLeg signer act

/-- A runtime trace never moves the log index backwards.  Strategy:
    induction on the trace; each step adds one. -/
@[api] theorem runtimeReachable_idx_le {cfg : RuntimeConfig} {p q : ReplayPoint}
    (h : RuntimeReachable cfg p q) : p.idx ≤ q.idx := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ _ _ ih => exact Nat.le_trans (Nat.le_succ _) ih

/-- The induction step of the trace bound, over `Nat`. -/
private theorem runtime_drain_arith (a b c C K : Nat)
    (h1 : a ≤ b + C) (h2 : b ≤ c + K) : a ≤ c + (K + C) := by omega

/-- **The gas-pool drain bound along a runtime trace** (GP.7.3).  From
    replay point `p` to `q`, `gasPoolActor`'s leg-`rLeg` balance falls
    by at most `legCap` per logged step, under a policy that
    caps the pool's own actions (`hpool`) and lets no one else debit it
    (`hguard`).  Strategy: induction on the trace; each step is a
    budgeted bridge step, signed by the pool and capped, or not signed
    by it and never a debit. -/
@[headline "GP.7.3" "Pool drain bounded along a runtime trace"]
theorem pool_drain_bounded_on_runtime_trace (cfg : RuntimeConfig)
    (mEth mBold : Amount) (rLeg : ResourceId)
    (hpool : ∀ act, cfg.policy.authorized gasPoolActor act →
      gasPoolActorAuthorized mEth mBold gasPoolActor act)
    (hguard : PoolGuardedPolicy cfg.policy rLeg)
    (p q : ReplayPoint) (h : RuntimeReachable cfg p q) :
    getBalance p.state.base rLeg gasPoolActor ≤
      getBalance q.state.base rLeg gasPoolActor +
        (q.idx - p.idx) * legCap mEth mBold rLeg := by
  induction h with
  | refl => simp
  | @step p q st es' hok hnext ih =>
    obtain ⟨hadm, happ⟩ := (runtimeStep_ok_iff cfg p.state es' p.idx st).1 hok
    have hauth : cfg.policy.authorized st.signer st.action := hadm.1.1
    have hstep : getBalance p.state.base rLeg gasPoolActor ≤
        getBalance es'.base rLeg gasPoolActor + legCap mEth mBold rLeg := by
      by_cases hs : st.signer = gasPoolActor
      · exact pool_signed_step_drain_le_budget _ _ _ _ st mEth mBold rLeg p.idx hadm happ hs
          (hpool st.action (hs ▸ hauth))
      · exact Nat.le_trans
          (pool_nondecreasing_of_does_not_debit_budget _ _ _ _ st rLeg p.idx hadm happ
            (hguard st.signer st.action hs hauth))
          (Nat.le_add_right _ _)
    have hle := runtimeReachable_idx_le hnext
    simp only at hle ih
    have hk : q.idx - p.idx = (q.idx - (p.idx + 1)) + 1 := by omega
    rw [hk, Nat.succ_mul]
    exact runtime_drain_arith _ _ _ _ _ hstep ih

/-! ## The binary's table -/

/-- **The binary's table lets no one but the pool debit it.**  Every
    signer but the pool is bound to its own principal
    (`binaryTable_agrees`), the reserve's swap binds the reserve, and
    burns are refused; a room pays from its treasury.  Strategy: by action, from `signerBinding`. -/
@[api] theorem binaryTable_poolGuarded (gas : Option GasPoolConfig)
    (amm : Option AmmReserveConfig) (rLeg : ResourceId) :
    PoolGuardedPolicy (binaryTable gas amm).toPolicy rLeg := by
  intro signer act hne hauth
  obtain ⟨_, hu, _, hrsv, hbind⟩ := (binaryTable_agrees gas amm signer act).1 hauth
  have hne := hne.symm
  have hres : gasPoolActor ≠ ammReserveActor := by decide
  have hroom (a : Governance.RoomAction) (x : ActorId) (v : Amount) :
      a.payment? ≠ some (rLeg, gasPoolActor, x, v) :=
    fun h => a.payment?_ne h (by decide : gasPoolActor < _) rfl
  cases act <;>
    simp_all [Action.doesNotDebitPoolAt, Action.debits, Action.principal?,
      Option.all, reserveSwapUserBinding, unbackedMoverTags, Action.tag]

/-- **The binary's pool row is the gas-pool authority.**  With a gas
    pool configured, every action the binary authorises the pool to sign
    is a capped transfer of its own funds to the sequencer. -/
@[api] theorem binaryTable_pool_authorized (cfg : GasPoolConfig)
    (amm : Option AmmReserveConfig) (act : Action)
    (h : (binaryTable (some cfg) amm).toPolicy.authorized gasPoolActor act) :
    gasPoolActorAuthorized cfg.maxDrainPerActionEth cfg.maxDrainPerActionBold gasPoolActor act := by
  have hdep := ((binaryTable_agrees (some cfg) amm gasPoolActor act).1 h).1
  rw [← deploymentTable_agrees] at hdep
  have hrow : (deploymentTable (some cfg) amm).toPolicy.authorized gasPoolActor act ↔
      (gasPoolTable cfg.maxDrainPerActionEth cfg.maxDrainPerActionBold).toPolicy.authorized
        gasPoolActor act := by
    cases amm <;> rfl
  exact (gasPoolTable_agrees _ _ gasPoolActor act).1 (hrow.1 hdep)

end Bridge
end LegalKernel
