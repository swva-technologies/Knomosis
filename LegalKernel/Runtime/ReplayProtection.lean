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

/-- The nonce a signature uses, with its signer. -/
def LedgerAction.usedNonce? (st : LedgerAction) : Option (ActorId × Nonce) :=
  match st.origin with
  | .signed nonce _ => some (st.signer, nonce)
  | .queued         => none

/-- The L1 deposit id an action consumes: that of a `deposit` or a
    `depositWithFee`, `none` otherwise. -/
def LedgerAction.depositId? (st : LedgerAction) : Option Bridge.DepositId :=
  match st.action with
  | .deposit _ _ _ d => some d
  | .depositWithFee _ _ _ d _ => some d
  | _ => none

end Authority

namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge

/-! ## One step -/

/-- What the unbudgeted bridge step does to the expected nonces: a signed
    action raises its signer's by one and leaves every other actor's
    alone, and a queued one leaves them all.  The fact behind Lex's
    `nonce_advances` property. -/
@[api] theorem expectsNonce_apply_bridge
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray} {es : ExtendedState}
    {st : LedgerAction} {idx : Nat}
    (h : BridgeAdmissibleWith verify P d es st) (a : ActorId) :
    expectsNonce (apply_bridge_admissible_with verify P d es st idx h) a =
      match st.origin with
      | .signed .. => if st.signer = a then expectsNonce es a + 1 else expectsNonce es a
      | .queued    => expectsNonce es a :=
  st.expectsNonce_useNonce { es with base := _ } a

/-- An accepted signature carried a nonce its signer had not used, uses
    it, and no step makes a used one unused.  Strategy: the step agrees
    off the budgets with the unbudgeted bridge step
    (`runtimeStep_agreeOffBudget`). -/
private theorem runtimeStep_nonce (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : LedgerAction) (hok : runtimeStep cfg es idx st = .ok es') :
    (∀ k, st.usedNonce? = some k →
        ¬ k.2 < expectsNonce es k.1 ∧ k.2 < expectsNonce es' k.1) ∧
      ∀ k : ActorId × Nonce, k.2 < expectsNonce es k.1 → k.2 < expectsNonce es' k.1 := by
  obtain ⟨h, hagree⟩ := runtimeStep_agreeOffBudget cfg es es' idx st hok
  have hn : es'.nonces = (apply_bridge_admissible_with cfg.verify cfg.policy
      cfg.deploymentId es st idx h).nonces := by
    have h0 := congrArg ExtendedState.nonces hagree
    exact h0
  have hpost : ∀ a, expectsNonce es' a = _ := fun a =>
    (congrArg (fun n : NonceState => n.next[a]?.getD 0) hn).trans
      (expectsNonce_apply_bridge (idx := idx) h a)
  have hauth := h.1.2.1
  simp only [hpost]
  obtain ⟨action, signer, ⟨nonce, sig⟩ | _⟩ := st
  · have hnonce : nonce = expectsNonce es signer := hauth.1
    constructor
    · intro k hk
      cases hk
      simp [hnonce]
    · intro k hk
      dsimp only
      split
      · exact Nat.lt_succ_of_lt hk
      · exact hk
  · constructor
    · intro k hk
      cases hk
    · exact fun _ hk => hk

/-- An accepted step's deposit id was unconsumed, is consumed after it,
    and every id consumed before it stays consumed.  Strategy: as for
    the nonce, through the unbudgeted bridge step; a deposit marks its
    id, and no bridge update removes one. -/
private theorem runtimeStep_consumed (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : LedgerAction) (hok : runtimeStep cfg es idx st = .ok es') :
    (∀ d, st.depositId? = some d →
        es.bridge.consumed.contains d = false ∧ es'.bridge.consumed.contains d = true) ∧
      ∀ d, es.bridge.consumed.contains d = true → es'.bridge.consumed.contains d = true := by
  obtain ⟨h, hagree⟩ := runtimeStep_agreeOffBudget cfg es es' idx st hok
  have hb : es'.bridge = applyActionToBridgeState es.bridge st.action idx := by
    have h0 := congrArg ExtendedState.bridge hagree
    exact h0
  obtain ⟨_, h6, h6b, _⟩ := h
  rw [hb]
  obtain ⟨action, signer, origin⟩ := st
  constructor
  · intro d hd
    cases action with
    | deposit r recipient amount d' =>
      have hdd : d' = d := by simpa [LedgerAction.depositId?] using hd
      rw [← hdd]
      exact ⟨h6 r recipient amount d' rfl, Std.TreeMap.contains_insert_self⟩
    | depositWithFee recipient ua pa d' sa =>
      have hdd : d' = d := by simpa [LedgerAction.depositId?] using hd
      rw [← hdd]
      exact ⟨h6b recipient ua pa d' sa rfl, Std.TreeMap.contains_insert_self⟩
    | _ => simp [LedgerAction.depositId?] at hd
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

/-- **What a step uses up is logged once.**  Let each action use at most
    one key.  If an accepted step's key was unused before it and is used
    after it, and no step makes a used key unused, then the logged keys
    are distinct, unused at the start and used at the end.  Strategy:
    induction on the submissions, generalising the starting point. -/
theorem logged_once {κ : Type} (cfg : RuntimeConfig) (key : LedgerAction → Option κ)
    (used : ExtendedState → κ → Prop)
    (h_step : ∀ es es' idx st, runtimeStep cfg es idx st = .ok es' →
      (∀ k, key st = some k → ¬ used es k ∧ used es' k) ∧ ∀ k, used es k → used es' k)
    (p : ReplayPoint) (log : List LedgerAction) :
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

/-- **No signed action is logged twice.**  Along any fold of the
    runtime, the `(signer, nonce)` pairs of the logged signatures are
    distinct.  A queued action has none: its slot runs once.  Strategy:
    `logged_once`, a nonce below its signer's next being used. -/
@[headline "Phase 3" "No signed action is logged twice"]
theorem nonce_never_reused (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List LedgerAction) :
    ((runtimeFoldLogged cfg p log).filterMap LedgerAction.usedNonce?).Nodup :=
  (logged_once cfg LedgerAction.usedNonce? (fun es k => k.2 < expectsNonce es k.1)
    (fun _ _ _ _ hok => runtimeStep_nonce _ _ _ _ _ hok) p log).1

/-- **No L1 deposit is credited twice.**  Along any fold of the
    runtime, the logged deposit ids are distinct, and none was consumed
    at the start.  Strategy: `logged_once`, a consumed id being used. -/
@[headline "E-C" "No L1 deposit is credited twice"]
theorem deposit_never_reapplied (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List LedgerAction) :
    ((runtimeFoldLogged cfg p log).filterMap LedgerAction.depositId?).Nodup ∧
      ∀ d ∈ (runtimeFoldLogged cfg p log).filterMap LedgerAction.depositId?,
        p.state.bridge.consumed.contains d = false := by
  have h := logged_once cfg LedgerAction.depositId?
    (fun es d => es.bridge.consumed.contains d = true)
    (fun es es' idx st hok => by
      simpa only [Bool.not_eq_true] using runtimeStep_consumed cfg es es' idx st hok) p log
  exact ⟨h.1, fun d hd => Bool.not_eq_true _ ▸ (h.2.1 d hd).1⟩

end Runtime
end LegalKernel
