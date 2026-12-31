-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Opening

/-!
Knomosis.Blob.Precompile: what Ethereum's precompiled contracts answer to the
check of an opening (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm

/-- **What a precompiled contract answers**, given gas enough. -/
def precompile (t : U256) (i : Bytes) : Option Bytes :=
  match Precompile.run ⟨i, 37700 * (i.length + 1), .amsterdam⟩ t.toAddress with
  | .ok _ o => some o
  | .error .. => none

theorem point_length (p : Bls12G1) : p.toBytes.length = 128 := by
  simp only [Bls12G1.toBytes, List.length_append, Bytes.pack, List.length_takeRightD]

theorem pairing_length {xs o : Bytes} {charged cost : ℕ} (h : bls12PairingCheckInner xs charged = .ok (cost, o)) : o.length = 32 := by
  unfold bls12PairingCheckInner at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h <;> cases h <;> exact U256.length_toBytes _

/-- No discount is above one. -/
theorem discount_le {k : ℕ} : g1KDiscount.getD k g1MaxDiscount ≤ 1000 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : g1KDiscount[k]? with _ | d
  · decide
  · exact (show ∀ d ∈ g1KDiscount, d ≤ 1000 by decide +kernel) d (List.mem_of_getElem? h)

/-- **Its answer does not depend on the gas**, once there is enough. -/
theorem answer_fixed {t : U256} {input : PrecompileInput} {cost : ℕ} {o : Bytes} (u : Used t) (h : Precompile.run input t.toAddress = .ok cost o) :
    precompile t input.calldata = some o ∧ o.length < 2 ^ 40 ∧ (t = Nat.toU256 2 → o.length = 32) := by
  rcases u with rfl | rfl | rfl
  · have r (x : PrecompileInput) : Precompile.run x (Nat.toU256 2).toAddress = Precompile.sha256 x := by
      rw [show (Nat.toU256 2).toAddress = 2 by decide +kernel]; rfl
    rw [r] at h
    rw [precompile, r]
    simp only [Precompile.sha256, Precompile.chargeGas] at h ⊢
    split at h
    · cases h
      rw [ite_eq_left (by unfold ceilDiv; split <;> omega)]
      exact ⟨rfl, by rw [U256.length_toBytes]; omega, fun _ => U256.length_toBytes _⟩
    · cases h
  · have r (x : PrecompileInput) : Precompile.run x (Nat.toU256 12).toAddress = Precompile.bls12G1Msm x := by
      rw [show (Nat.toU256 12).toAddress = 12 by decide +kernel]; rfl
    rw [r] at h
    rw [precompile, r]
    simp only [Precompile.bls12G1Msm, Precompile.chargeGas] at h ⊢
    split at h
    · cases h
    next h1 =>
      rw [ite_eq_right h1]
      split at h
      · have := discount_le (k := input.calldata.length / g1MsmLengthPerPair - 1)
        have gas : input.calldata.length / g1MsmLengthPerPair * gasBlsG1Mul * g1KDiscount.getD (input.calldata.length / g1MsmLengthPerPair - 1) g1MaxDiscount / 1000
            ≤ 37700 * (input.calldata.length + 1) := by
          refine Nat.div_le_of_le_mul ((Nat.mul_le_mul_left _ this).trans ?_)
          rw [g1MsmLengthPerPair, gasBlsG1Mul]; omega
        rw [ite_eq_left gas]
        split at h
        · cases h; exact ⟨rfl, by rw [point_length]; omega, fun e => absurd e (by decide +kernel)⟩
        · cases h
      · cases h
  · have r (x : PrecompileInput) : Precompile.run x (Nat.toU256 15).toAddress = Precompile.bls12PairingCheck x := by
      rw [show (Nat.toU256 15).toAddress = 15 by decide +kernel]; rfl
    rw [r] at h
    rw [precompile, r]
    simp only [Precompile.bls12PairingCheck, Precompile.chargeGas] at h ⊢
    split at h
    · cases h
    next h1 =>
      rw [ite_eq_right h1]
      split at h
      · rw [ite_eq_left (by omega)]
        split at h
        next h2 => cases h; exact ⟨rfl, by rw [pairing_length h2]; omega, fun e => absurd e (by decide +kernel)⟩
        · cases h
      · cases h

/-- **Ethereum's precompiled contracts are in place** in this run: a call of one runs it. -/
def PrecompilesInPlace (T : Frame.Run.Node) (ctx : CallContext) : Prop :=
  ∀ t, Used t → ∀ input c, Called T ctx t input c → c.child.message.codeAddress = some t.toAddress ∧
    c.child.message.disablePrecompiles = false ∧ c.child.message.context.block.rules.isPrecompile t.toAddress

/-- What a run of the contract is told, is what they answer. -/
theorem asked_precompile {T : Frame.Run.Node} {ctx : CallContext} (I : PrecompilesInPlace T ctx) {t : U256} (u : Used t) {i o : Bytes} (h : Asked T ctx t i o) :
    precompile t i = some o ∧ o.length < 2 ^ 40 ∧ (t = Nat.toU256 2 → o.length = 32) := by
  obtain ⟨c, C, g, sg, w, sub, tr, hr⟩ := h
  obtain ⟨h1, h2, h3⟩ := I t u i c C
  have R := Frame.Run.calls_childResult C.mem
  rw [hr] at R
  have he : ∀ e, Jaune.enter c.child = e → (∃ f, e = .done (.error f)) ∨ ∃ world, e = .done (runPrecompile (Frame.entered c.child c.child.startState world) t.toAddress >>= settle c.child) := by
    intro e he
    unfold Jaune.enter enterWith at he
    dsimp only at he
    split at he
    · exact .inl ⟨_, he.symm⟩
    · next w _ =>
      rw [h1] at he
      dsimp only at he
      rw [h2] at he
      rw [ite_eq_left (by simpa using h3)] at he
      exact .inr ⟨w, he.symm⟩
  generalize hx : (Except.ok (Frame.Result.success o g sg w sub tr) : Except Fault Frame.Result) = x at R
  cases R with
  | done hd =>
    rcases he _ hd with ⟨f, hf⟩ | ⟨world, hf⟩
    · cases hx; cases hf
    · cases hx
      injection hf with hf
      unfold runPrecompile at hf
      cases hp : Precompile.run (Frame.entered c.child c.child.startState world).precompileInput t.toAddress with
      | ok cost out =>
        rw [hp] at hf
        have e : o = out := by
          simp only [Frame.Exit.ofPrecompileResult, bind, Except.bind, settle, C.kind, Frame.Result.ofSuccess, Except.ok.injEq, Frame.Result.success.injEq] at hf
          exact hf.1
        subst e
        have := answer_fixed u hp
        rwa [show (Frame.entered c.child c.child.startState world).precompileInput.calldata = i from C.calldata] at this
      | error reason cost =>
        rw [hp] at hf
        cases reason <;> simp [Frame.Exit.ofPrecompileResult, bind, Except.bind, settle] at hf
  | ran hd =>
    rcases he _ hd with ⟨f, hf⟩ | ⟨world, hf⟩ <;> cases hf

end Knomosis.Blob
