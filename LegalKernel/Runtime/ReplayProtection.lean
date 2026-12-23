-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Runtime.Reachable
import LegalKernel.Meta.Attributes

/-!
# LegalKernel.Runtime.ReplayProtection — replay protection along a trace

Genesis Plan §8.5 (replay protection) and §7.0a (deposit replay);
remediation plan CB.5, statements approved in
`docs/planning/statements/sp2.md`.

Replay protection is a property of a whole trace, not of one step: no
signed action is logged twice, and no L1 deposit is credited twice,
however many submissions the runtime folds.  Both theorems are stated
over `runtimeFoldLogged`, the submissions the runtime appends to its
log, so a replay rejected at submission is outside them by
construction.

* `nonce_never_reused`: the logged `(signer, nonce)` pairs are
  distinct.  Each logged action carries its signer's expected nonce
  (admissibility condition 4), and each step raises the signer's
  expected nonce by one and lowers no actor's.
* `deposit_never_reapplied`: the logged deposit ids are distinct and
  none was consumed at the start.  Each logged deposit was unconsumed
  when admitted (bridge conjuncts 6 and 6b), its step consumes it, and
  no step unconsumes an id.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Authority

/-- The L1 deposit id a signed action consumes: that of a `deposit` or a
    `depositWithFee`, `none` otherwise. -/
def SignedAction.depositId? (st : SignedAction) : Option Bridge.DepositId :=
  match st.action with
  | .deposit _ _ _ d => some d
  | .depositWithFee _ _ _ d _ => some d
  | _ => none

end Authority

namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge

/-! ## One step -/

/-- The unbudgeted bridge step raises the signer's expected nonce by
    one and leaves every other actor's alone: the fact behind Lex's
    `nonce_advances` property. -/
@[api] theorem expectsNonce_apply_bridge
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray} {es : ExtendedState}
    {st : SignedAction} {idx : Nat}
    (h : BridgeAdmissibleWith verify P d es st) (a : ActorId) :
    expectsNonce (apply_bridge_admissible_with verify P d es st idx h) a =
      if st.signer = a then expectsNonce es a + 1 else expectsNonce es a := by
  show (advanceNonce { es with base := _ } st.signer).nonces.next[a]?.getD 0 = _
  by_cases hsig : st.signer = a
  · subst hsig
    rw [if_pos rfl]
    exact expectsNonce_strict_mono _ st.signer
  · rw [if_neg hsig]
    exact expectsNonce_advance_other _ st.signer a hsig

/-- An accepted step logs its signer's expected nonce, raises it by
    one, and lowers no actor's.  Strategy: the step agrees off the
    budgets with the unbudgeted bridge step
    (`runtimeStep_agreeOffBudget`). -/
private theorem runtimeStep_nonce (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction) (hok : runtimeStep cfg es idx st = .ok es') :
    st.nonce = expectsNonce es st.signer ∧
      expectsNonce es' st.signer = st.nonce + 1 ∧
      ∀ a, expectsNonce es a ≤ expectsNonce es' a := by
  obtain ⟨h, hagree⟩ := runtimeStep_agreeOffBudget cfg es es' idx st hok
  have hn : es'.nonces = (apply_bridge_admissible_with cfg.verify cfg.policy
      cfg.deploymentId es st idx h).nonces := by
    have h0 := congrArg ExtendedState.nonces hagree
    exact h0
  have hpost : ∀ a, expectsNonce es' a =
      if st.signer = a then expectsNonce es a + 1 else expectsNonce es a := by
    intro a
    have := expectsNonce_apply_bridge (idx := idx) h a
    unfold expectsNonce at this ⊢
    rw [hn]
    exact this
  have hpre : st.nonce = expectsNonce es st.signer := admissibleWith_nonce h.toAdmissibleWith
  refine ⟨hpre, ?_, ?_⟩
  · rw [hpost, if_pos rfl, hpre]
  · intro a
    rw [hpost]
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _

/-- An accepted step's deposit id was unconsumed, is consumed after it,
    and every id consumed before it stays consumed.  Strategy: as for
    the nonce, through the unbudgeted bridge step; a deposit marks its
    id, and no bridge update removes one. -/
private theorem runtimeStep_consumed (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction) (hok : runtimeStep cfg es idx st = .ok es') :
    (∀ d, st.depositId? = some d →
        es.bridge.consumed.contains d = false ∧ es'.bridge.consumed.contains d = true) ∧
      ∀ d, es.bridge.consumed.contains d = true → es'.bridge.consumed.contains d = true := by
  obtain ⟨h, hagree⟩ := runtimeStep_agreeOffBudget cfg es es' idx st hok
  have hb : es'.bridge = applyActionToBridgeState es.bridge st.action idx := by
    have h0 := congrArg ExtendedState.bridge hagree
    exact h0
  obtain ⟨_, h6, h6b, _⟩ := h
  rw [hb]
  obtain ⟨action, signer, nonce, sig⟩ := st
  constructor
  · intro d hd
    cases action with
    | deposit r recipient amount d' =>
      have hdd : d' = d := by simpa [SignedAction.depositId?] using hd
      rw [← hdd]
      exact ⟨h6 r recipient amount d' rfl, Std.TreeMap.contains_insert_self⟩
    | depositWithFee recipient ua pa d' sa =>
      have hdd : d' = d := by simpa [SignedAction.depositId?] using hd
      rw [← hdd]
      exact ⟨h6b recipient ua pa d' sa rfl, Std.TreeMap.contains_insert_self⟩
    | _ => simp [SignedAction.depositId?] at hd
  · intro d hd
    cases action with
    | deposit _ _ _ _ =>
      simp only [applyActionToBridgeState, BridgeState.markConsumed]
      rw [Std.TreeMap.contains_insert]; simp [hd]
    | depositWithFee _ _ _ _ _ =>
      simp only [applyActionToBridgeState, BridgeState.markConsumed]
      rw [Std.TreeMap.contains_insert]; simp [hd]
    | withdraw _ _ _ _ => exact hd
    | _ => exact hd

/-! ## Along a trace -/

/-- Every logged action's nonce is at least its signer's expected nonce
    at the start of the fold.  Strategy: induction on the submissions;
    expected nonces only grow. -/
private theorem logged_nonce_ge (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List SignedAction) :
    ∀ x ∈ runtimeFoldLogged cfg p log, expectsNonce p.state x.signer ≤ x.nonce := by
  induction log generalizing p with
  | nil => intro x hx; simp [runtimeFoldLogged] at hx
  | cons st rest ih =>
    intro x hx
    simp only [runtimeFoldLogged] at hx
    split at hx
    · next es' hok =>
      obtain ⟨hpre, _, hmono⟩ := runtimeStep_nonce cfg _ _ _ _ hok
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Nat.le_of_eq hpre.symm
      · exact Nat.le_trans (hmono x.signer) (ih _ x hrest)
    · exact ih p x hx

/-- **No signed action is logged twice.**  Along any fold of the
    runtime, the logged `(signer, nonce)` pairs are distinct.  Strategy:
    induction on the submissions; a logged step raises its signer's
    expected nonce past its own, and every later logged action of that
    signer carries at least the raised nonce (`logged_nonce_ge`). -/
@[headline "Phase 3" "No signed action is logged twice"]
theorem nonce_never_reused (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List SignedAction) :
    ((runtimeFoldLogged cfg p log).map fun st => (st.signer, st.nonce)).Nodup := by
  induction log generalizing p with
  | nil => simp [runtimeFoldLogged]
  | cons st rest ih =>
    simp only [runtimeFoldLogged]
    split
    · next es' hok =>
      obtain ⟨_, hpost, _⟩ := runtimeStep_nonce cfg _ _ _ _ hok
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih _⟩
      intro hmem
      obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp hmem
      have hge := logged_nonce_ge cfg ⟨p.idx + 1, es'⟩ rest x hx
      simp only [Prod.mk.injEq] at hxeq
      obtain ⟨hs, hn⟩ := hxeq
      simp only at hge
      rw [hs, hn, hpost] at hge
      exact absurd hge (Nat.not_succ_le_self _)
    · exact ih p

/-- **What a step uses up is logged once.**  Let each action use at most
    one key.  If an accepted step's key was unused before it and is used
    after it, and no step makes a used key unused, then the logged keys
    are distinct, unused at the start and used at the end.  Strategy:
    induction on the submissions, generalising the starting point. -/
theorem logged_once {κ : Type} (cfg : RuntimeConfig) (key : SignedAction → Option κ)
    (used : ExtendedState → κ → Prop)
    (h_step : ∀ es es' idx st, runtimeStep cfg es idx st = .ok es' →
      (∀ k, key st = some k → ¬ used es k ∧ used es' k) ∧ ∀ k, used es k → used es' k)
    (p : ReplayPoint) (log : List SignedAction) :
    ((runtimeFoldLogged cfg p log).filterMap key).Nodup ∧
      (∀ k ∈ (runtimeFoldLogged cfg p log).filterMap key,
        ¬ used p.state k ∧ used (runtimeFold cfg p log).state k) ∧
      ∀ k, used p.state k → used (runtimeFold cfg p log).state k := by
  induction log generalizing p with
  | nil => simp [runtimeFoldLogged, runtimeFold]
  | cons st rest ih =>
    simp only [runtimeFoldLogged, runtimeFold]
    split
    · next es' hok =>
      obtain ⟨hkey, hmono⟩ := h_step _ _ _ _ hok
      obtain ⟨hnodup, hmem, hkeep⟩ := ih ⟨p.idx + 1, es'⟩
      have hrest := fun k hk => (⟨fun hu => (hmem k hk).1 (hmono k hu), (hmem k hk).2⟩ :
        ¬ used p.state k ∧ _)
      rw [List.filterMap_cons]
      cases hst : key st with
      | none => exact ⟨hnodup, hrest, fun k hk => hkeep k (hmono k hk)⟩
      | some k₀ =>
        obtain ⟨hfree, hused⟩ := hkey k₀ hst
        refine ⟨List.nodup_cons.mpr ⟨fun hk => (hmem k₀ hk).1 hused, hnodup⟩, ?_,
          fun k hk => hkeep k (hmono k hk)⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨hfree, hkeep _ hused⟩
        · exact hrest k hk
    · exact ih p

/-- **No L1 deposit is credited twice.**  Along any fold of the
    runtime, the logged deposit ids are distinct, and none was consumed
    at the start.  Strategy: `logged_once`, a consumed id being used. -/
@[headline "E-C" "No L1 deposit is credited twice"]
theorem deposit_never_reapplied (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List SignedAction) :
    ((runtimeFoldLogged cfg p log).filterMap SignedAction.depositId?).Nodup ∧
      ∀ d ∈ (runtimeFoldLogged cfg p log).filterMap SignedAction.depositId?,
        p.state.bridge.consumed.contains d = false := by
  have h := logged_once cfg SignedAction.depositId?
    (fun es d => es.bridge.consumed.contains d = true)
    (fun es es' idx st hok => by
      simpa only [Bool.not_eq_true] using runtimeStep_consumed cfg es es' idx st hok) p log
  exact ⟨h.1, fun d hd => Bool.not_eq_true _ ▸ (h.2.1 d hd).1⟩

end Runtime
end LegalKernel
