-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.PolicyTables
import LegalKernel.Runtime.Step
import LegalKernel.Meta.Attributes

/-!
LegalKernel.Runtime.KeyOwner — an account's key is its owner's alone to
change (remediation plan AD.8, Genesis Plan §8.2).

An account gets its first key from the L1 address it belongs to, which
queues a `replaceKey` in the L1 inbox.  From then on the key itself or
that address changes it.  Nobody signs for the bridge, so no key can give
an account a key.
-/

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Bridge

/-- The policy lets an account change its own key only. -/
def KeysOwnerBound (P : AuthorityPolicy) : Prop :=
  ∀ signer actor key, P.authorized signer (.replaceKey actor key) → signer = actor

/-- The binary's table is such a policy. -/
@[api] theorem keysOwnerBound_binaryTable : KeysOwnerBound binaryTable.toPolicy := by
  intro signer actor key h
  have := ((binaryTable_authorized_iff ..).mp h).2.2.2.1
  simp only [Action.principal?, Option.all_some, beq_iff_eq] at this
  exact this.symm

/-- **An account's key changes only by its owner's will.**  If a step
    changes the key of `a`, then `a` is whom its action acts for, and either
    the L1 address of `a` queued it (`Inbox.queued_acts_only_as_caller`), or
    it is signed with the key that `a` had. -/
@[headline "AD" "Only its owner changes a key"]
theorem key_changes_only_by_owner {cfg : RuntimeConfig} (h_policy : KeysOwnerBound cfg.policy)
    {es es' : ExtendedState} {idx : Nat} {st : LedgerAction}
    (hok : runtimeStep cfg es idx st = .ok es') {a : ActorId}
    (h_changed : es'.registry[a]? ≠ es.registry[a]?) :
    st.signer = a ∧ (st.origin = .queued ∨
      ∃ nonce sig terms limits key, st.origin = .signed nonce sig terms limits ∧
        es.registry[a]? = some key ∧ key.size ≠ 0 ∧
        cfg.verify key (signingInput st.action a nonce limits cfg.deploymentId) sig = true) := by
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff ..).mp hok
  have h_reg : es'.registry = applyActionToRegistry es.registry st.action := by
    rw [apply_bridge_admissible_with_budget_eq_with_budgets happ]; rfl
  rw [h_reg] at h_changed
  obtain ⟨actor, key, h_action⟩ : ∃ actor key, st.action = .replaceKey actor key := by
    cases h_a : st.action <;> rw [h_a] at h_changed <;>
      first | exact absurd rfl h_changed | exact ⟨_, _, rfl⟩
  have h_actor : actor = a := by
    rw [h_action] at h_changed
    exact Classical.byContradiction fun h_ne =>
      h_changed (RBMap.find?_insert_other _ actor a key h_ne)
  have h_origin : st.origin ≠ .deposited := fun h_o => by
    have := h.2.1.mp h_o
    simp [LedgerAction.depositId?, h_action] at this
  have h_signer : st.signer = a := by
    have := h.1.1 h_origin
    rw [h_action] at this
    exact (h_policy _ _ _ this).trans h_actor
  refine ⟨h_signer, ?_⟩
  have h_auth := h.1.2.1
  unfold Authentic at h_auth
  split at h_auth
  · next h_o => exact .inl h_o
  · next h_o => exact absurd h_o h_origin
  · next nonce sig terms limits h_o =>
    obtain ⟨_, key', h_key, h_size, h_sig⟩ := h_auth
    rw [h_signer] at h_key h_sig
    exact .inr ⟨nonce, sig, terms, limits, key', h_o, h_key, h_size, h_sig⟩

end LegalKernel.Runtime
