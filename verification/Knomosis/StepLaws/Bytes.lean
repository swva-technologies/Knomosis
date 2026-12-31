-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Lift.KnomosisStepLaws.Check
import Knomosis.StepLaws.Functions

/-!
Knomosis.StepLaws.Bytes: from the lifted program of `KnomosisStepLaws` to its
deployed bytes, and to a call of them (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws

/-- **From the deployed bytes, to a call of them.**  Where code made a call that ran the bytes of
`KnomosisStepLaws` and did not halt exceptionally, the call returned or refused as the lifted program does. -/
theorem of_call {T : Frame.Run.Node} {ctx : CallContext} {target : U256} {input : Bytes} {c : Frame.Run.Call}
    {r : Frame.Result} {Q : Res → Prop} (C : Called T ctx target input c)
    (hcode : c.child.message.context.code = Lift.KnomosisStepLaws.code) (hran : c.ran.isSome)
    (hr : c.result = .ok r) (hh : ∀ e sg tr, r ≠ .halt e sg tr)
    (hq : ∀ out, ¬ Q (.returned out)) (hq' : ∀ f q ks, ¬ Q (.asks f q ks))
    (h : Enter prog (bare c.child.message.context) 0 ⟨[], .empty⟩ Q) :
    (r.failed = false ∧ Q (.finished r.output)) ∨ (r.failed = true ∧ Q (.reverted r.output)) := by
  obtain ⟨-, hv⟩ := Frame.Run.callsFrom_valid T.run _ _ _ _ _ c C.mem
  obtain ⟨⟨x, exit, t⟩, hn⟩ := Option.isSome_iff_exists.1 hran
  rw [hn] at hv
  obtain ⟨he, hs⟩ := hv
  have hx : ∃ world, x = Frame.entered c.child c.child.startState world := by
    unfold Jaune.enter enterWith at he
    dsimp only at he
    split at he
    · cases he
    · next w _ =>
      refine ⟨w, ?_⟩
      split at he
      · split at he <;> cases he
        rfl
      · cases he; rfl
  obtain ⟨world, rfl⟩ := hx
  cases exit with
  | error f => rw [hs] at hr; cases hr
  | ok ex =>
    have hs' : settle c.child ex = .ok r := by rw [← hr, hs]; rfl
    have key (hstops : Stops ex) : ∃ q : Res, q.Of (StepIn ⟨_, .ok ex, t⟩) prog (bare c.child.message.context) (.halted ex) ∧ Q q :=
      bytes_sound Lift.KnomosisStepLaws.cert_check hcode rfl hstops t rfl (fun op _ _ _ => by cases op <;> first | trivial | exact fun _ _ h => nomatch h) rfl h
    cases ex with
    | finished out s =>
      obtain ⟨q, h1, h2⟩ := key trivial
      simp only [settle, C.kind, Except.ok.injEq] at hs'
      subst hs'
      cases q with
      | finished o => cases h1; exact .inl ⟨rfl, h2⟩
      | reverted o => exact h1.elim
      | returned q => exact (hq _ h2).elim
      | asks f q ks => exact (hq' _ _ _ h2).elim
    | reverted out s =>
      obtain ⟨q, h1, h2⟩ := key trivial
      simp only [settle, Except.ok.injEq] at hs'
      subst hs'
      cases q with
      | reverted o => cases h1; exact .inr ⟨rfl, h2⟩
      | finished o => exact h1.elim
      | returned q => exact (hq _ h2).elim
      | asks f q ks => exact (hq' _ _ _ h2).elim
    | halted e s =>
      simp only [settle, Except.ok.injEq] at hs'
      exact (hh _ _ _ hs'.symm).elim

end Knomosis.StepLaws
