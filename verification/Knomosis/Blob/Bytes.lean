-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Lift.BlobActionSource.Check
import Knomosis.Blob.Contract
import Knomosis.Blob.Precompile
import Knomosis.Evm.Told

/-!
Knomosis.Blob.Bytes: what `BlobActionSource` answers, for every call, as a
theorem about its deployed bytes (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource

/-- What the contract may answer about the slots `first` to `first + count - 1` of the blob with versioned hash
`content`, given the opening `o`: their elements, if `o` shows them; a refusal, if it does not, or if a call failed. -/
def Answered (setup : ByteArray) (content : U256) (first count : ℕ) (o : Bytes) (answers : U256 → Bytes → Option Bytes → Prop) : Res → Prop
  | .finished out => Shown precompile setup content first count o ∧ out = written o first count
  | .reverted _ => ¬ Shown precompile setup content first count o ∨ ∃ t i, answers t i none
  | _ => False

/-- **The contract that opens blobs keeps to its specification**, by its deployed bytes, whatever address `im 0` it
was given for the contract that holds the trusted setup. -/
theorem slots_correct {im : ℕ → U256} {x : Frame.Running} {ex : Frame.Exit} {content : U256} {first count at' len : ℕ} {setup : ByteArray}
    (hcode : x.context.code = deployed im) (hpc : x.pc = 0) (hstack : x.state.machine.stack = []) (hmem : x.state.machine.memory = .empty)
    (t : Frame.Run x (.exit (.ok ex))) (hstops : Stops ex)
    (A : Asks (bare x.context) content first count at' len) (h1 : first < 2 ^ 256) (h2 : count < 2 ^ 256)
    (hsetup : ∀ s s', StepIn ⟨x, .ok ex, t⟩ x.context s (.plain .extcodecopy) s' → (Jaune.State.get s.world.state (im 0).toAddress).code = setup)
    (I : PrecompilesInPlace ⟨x, .ok ex, t⟩ x.context)
    (hK : keccakBytes (commitmentX (x.context.calldata.sliceD at' len 0)) = keccakBytes (List.replicate 48 0) →
      commitmentX (x.context.calldata.sliceD at' len 0) = List.replicate 48 0) :
    match ex with
    | .finished out _ => Answered setup content first count (x.context.calldata.sliceD at' len 0) (Told ⟨x, .ok ex, t⟩ x.context) (.finished out)
    | .reverted out _ => Answered setup content first count (x.context.calldata.sliceD at' len 0) (Told ⟨x, .ok ex, t⟩ x.context) (.reverted out)
    | .halted .. => False := by
  let ctx : Env := { x.context with codes := fun a => if a = im 0 then some setup else none }
  have hw : ∀ op s s', StepIn ⟨x, .ok ex, t⟩ ctx s (.plain op) s' → ctx.Holds s.world op := by
    intro op s s' h
    cases op with
    | sload => exact fun _ _ h => nomatch h
    | extcodecopy =>
      intro a c hc
      by_cases ha : a = im 0
      · subst ha
        rw [show ctx.codes (im 0) = some setup from ite_eq_left rfl] at hc
        rw [← Option.some.inj hc]; exact hsetup s s' h
      · rw [show ctx.codes a = none from ite_eq_right ha] at hc; cases hc
    | _ => trivial
  have P : Placed im ctx setup := by
    refine ⟨?_, ite_eq_left rfl⟩
    show x.context.code.sliceD 3713 32 0 = _
    rw [hcode, deployed, fill_sliceD (pc := 3713) (k := 32) (by decide +kernel) (Nat.le_refl _) (Nat.le_refl _)]
    decide +kernel
  let Q := Answered setup content first count (x.context.calldata.sliceD at' len 0) (Told ⟨x, .ok ex, t⟩ x.context)
  have E : Enter (prog im) ctx 0 ⟨[], .empty⟩ (Settled (prog im) ctx (Told ⟨x, .ok ex, t⟩ x.context) Q 4) :=
    slots_enter (ctx := ctx) (Q0 := Q) (pre := precompile) ⟨A.selector, A.value, A.content, A.first, A.count, A.place, A.low, A.size, A.high, A.short⟩ h1 h2 rfl P
      (fun t u i o h => asked_precompile I u h) settled_asking settled_asking settled_asking settled_asking
      (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) hK (fun h => ⟨h, rfl⟩) fun h _ => h
  obtain ⟨r, hr, hs⟩ := bytes_sound (cert_check im) hcode hpc hstops t (ctx := ctx) rfl hw rfl
    (by rwa [show St.of x.state = ⟨[], .empty⟩ from St.ext hstack hmem])
  obtain ⟨r, hr, hq⟩ := settled_sound hstops rfl hw (fun _ _ _ h => h) (fun _ _ h => h) hr hs
  cases r with
  | finished out => cases ex <;> first | exact hr.elim | (cases hr; exact hq)
  | reverted out => cases ex <;> first | exact hr.elim | (cases hr; exact hq)
  | _ => exact hq.elim

end Knomosis.Blob
