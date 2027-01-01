-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Encoding.PostedAction: the short form a signed action takes
in a blob.

A blob slot has room for 123 bytes of an action
(`docs/planning/blob_da_design.md` §4).  The short form leaves out what
the verifier already knows, the signer's nonce, and writes each number in
as few bytes as it needs: one byte saying how many, then the bytes.  A
transfer comes to about 90 bytes instead of 161.

  * `readPosted_encode`: a posted action is read back whatever follows it;
  * `posted_fits_slots`: any action the ledger could admit fits the ten
    slots an action may take;
  * `expandProjection_sound`: with the signer's nonce put back, a posted
    action is the signed action it was made from, so the signature is
    checked over the same bytes.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.Encoding.BlobSlots
import LegalKernel.Encoding.SignedAction

namespace LegalKernel
namespace Encoding

open LegalKernel.Authority

/-! ## Actions -/

/-- An action's short form: its kind, then its fields. -/
def encodeShortAction (a : Action) : Stream := actionKinds.short.encode a

/-- Read an action from the front of `s`; a kind nobody uses is nothing, and
    so is an action whose fields are out of bounds. -/
def readShortAction (s : Stream) : Option (Action × Stream) := (actionKinds.short.decode s).toOption

/-- The short form takes what the width gate lets through. -/
theorem shortFits_iff (a : Action) :
    actionKinds.short.Fits a ↔ Action.fieldsBounded a ∧ registeredKeyFits a = true := by
  rw [actionKinds.short_fits, Action.fits_iff]
  refine and_congr_right' ?_
  cases a with
  | replaceKey actor key =>
    show (∀ k ∈ [key], _) ↔ _
    simp [registeredKeyFits]
  | room a | swap a | deal a => cases a <;> exact ⟨fun _ => rfl, fun _ => nofun⟩
  | _ => exact ⟨fun _ => rfl, fun _ => nofun⟩

/-- Read back an action, whatever follows it. -/
theorem readShortAction_encode (a : Action) (rest : Stream) (hb : Action.fieldsBounded a)
    (hkey : registeredKeyFits a = true) :
    readShortAction (encodeShortAction a ++ rest) = some (a, rest) := by
  rw [readShortAction, encodeShortAction, actionKinds.short.roundtrip a rest ((shortFits_iff a).mpr ⟨hb, hkey⟩)]
  rfl

/-! ## Posted actions -/

/-- A signed action without its nonce, as a blob holds it. -/
structure PostedAction where
  /-- What is done. -/
  action : Action
  /-- Who signed it. -/
  signer : ActorId
  /-- The signature, over the other members and the signer's nonce. -/
  sig    : Signature
  /-- What the signer agrees to at most. -/
  limits : Limits
  deriving Repr, DecidableEq

/-- What a poster writes for a signed action. -/
def projectSigned (st : SignedAction) : PostedAction :=
  { action := st.action, signer := st.signer, sig := st.sig, limits := st.limits }

/-- The signed action a posted one stands for in state `es`: its nonce is
    the one the ledger expects from the signer.  An action signed for
    another nonce then fails its signature check. -/
def expandProjection (es : ExtendedState) (p : PostedAction) : SignedAction :=
  { action := p.action, signer := p.signer, nonce := expectsNonce es p.signer, sig := p.sig,
    limits := p.limits }

open scoped Codec in
/-- A signer's limits: one byte for "relay only", 1 or 0, then the highest
    charge and the last turn. -/
def Codec.postedLimits : Codec Limits :=
  .record (.choice .byte [false, true] Bool.toNat (by rintro (_ | _) <;> exact ⟨rfl, Nat.le_of_ble_eq_true rfl⟩) ⊹ shortWord ⊹ shortWord)
    (fun l => (l.relayOnly, l.maxCharge, l.lastTurn))
    (fun (relayOnly, maxCharge, lastTurn) => { maxCharge, lastTurn, relayOnly })
    (fun _ => True) (fun _ => rfl) (fun _ => rfl) fun _ => ⟨fun _ => ⟨⟨⟩, ⟨⟩, ⟨⟩⟩, fun _ => ⟨⟩⟩

/-- What a posted action needs in order to be written: every field inside
    its width and a signature of the one length.  The width gate asks the
    same of an admitted action. -/
def PostedAction.fits (p : PostedAction) : Prop :=
  Action.fieldsBounded p.action ∧ registeredKeyFits p.action = true ∧
    p.sig.size = wireSignatureSize

instance (p : PostedAction) : Decidable p.fits := by
  unfold PostedAction.fits; infer_instance

open scoped Codec in
/-- A posted action: signer, signature, limits, action. -/
def Codec.postedAction : Codec PostedAction :=
  .record (shortWord ⊹ raw wireSignatureSize ⊹ postedLimits ⊹ actionKinds.short)
    (fun p => (p.signer, p.sig, p.limits, p.action))
    (fun (signer, sig, limits, action) => { signer, sig, limits, action })
    PostedAction.fits (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨⟩, h3, ⟨⟩, (shortFits_iff _).mpr ⟨h1, h2⟩⟩,
      fun ⟨_, h3, _, h⟩ => ⟨((shortFits_iff _).mp h).1, ((shortFits_iff _).mp h).2, h3⟩⟩

/-- The bytes of a posted action. -/
def PostedAction.encode (p : PostedAction) : Stream := Codec.postedAction.encode p

/-- Read a posted action, refusing one the width gate would refuse
    whatever the state.  What follows it is left to the slot reader, which
    accepts zeros only. -/
def PostedAction.decode (s : Stream) : Option PostedAction :=
  (Codec.postedAction.decode s).toOption.map (·.1)

/-- How many slots a posted action takes. -/
def PostedAction.slots (p : PostedAction) : Nat := slotCount p.encode

/-- How many slots an action takes: a signed one as many as its posted
    bytes fill, and a queued one is one entry. -/
def _root_.LegalKernel.Authority.LedgerAction.slots (st : LedgerAction) : Nat :=
  match st.origin with
  | .signed _ sig _ limits => PostedAction.slots ⟨st.action, st.signer, sig, limits⟩
  | .queued | .deposited => 1

/-- A posted action as the ledger runs it in state `es`, at a posting's
    rates. -/
def PostedAction.toLedger (es : ExtendedState) (rates : SlotRates) (p : PostedAction) :
    LedgerAction :=
  (expandProjection es p).toLedger (rates.terms p.slots)

/-- Posted actions as slot contents. -/
def postedCodec : SlotCodec PostedAction :=
  { encode := PostedAction.encode, decode := PostedAction.decode }

/-- An action the width gate lets through, with a signature of the right
    length, can be posted. -/
@[api] theorem projectSigned_fits (st : SignedAction) (terms : Terms) (es : ExtendedState)
    (hgate : widthGate (st.toLedger terms) es = true) (hsig : st.sig.size = wireSignatureSize) :
    (projectSigned st).fits := by
  simp only [widthGate, widthGateAt, Bool.and_eq_true, decide_eq_true_eq] at hgate
  exact ⟨hgate.1.1.1, hgate.1.1.2, hsig⟩

/-- Read back a posted action, whatever follows it. -/
theorem readPosted_encode (p : PostedAction) (rest : Stream) (h : p.fits) :
    PostedAction.decode (p.encode ++ rest) = some p := by
  rw [PostedAction.decode, PostedAction.encode, Codec.postedAction.roundtrip p rest h]
  rfl

/-- What is read fits. -/
theorem fits_of_decode {s : Stream} {p : PostedAction} (h : PostedAction.decode s = some p) :
    p.fits := by
  unfold PostedAction.decode at h
  cases hd : Codec.postedAction.decode s with
  | error => rw [hd] at h; cases h
  | ok r => rw [hd] at h; cases h; exact Codec.postedAction.fits hd

/-- **What a slot does fits**: every field inside its width, a policy
    inside its limit, a key and a signature of the one length. -/
@[api] theorem headResult_fits {slots : List Stream} {p : PostedAction}
    (h : headResult postedCodec slots = some p) : p.fits := by
  unfold headResult at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · next hdec =>
      split at h
      · cases h; exact fits_of_decode hdec
      · cases h

/-- **An admissible action fits its slots.**  Whatever its kind, it is read
    back from a blob and takes at most ten of them. -/
@[api] theorem posted_fits_slots (p : PostedAction) (h : p.fits) : postedCodec.Writes p := by
  refine ⟨Codec.postedAction.ne_nil (by decide) p, ?_, fun k => readPosted_encode p _ h⟩
  exact Nat.le_trans (Codec.postedAction.length_le p h) (by decide)

/-- **What a blob holds is what was signed.**  In a state where a signed
    action is admissible, its posted form expands to that very action, so
    the verifier checks the signature over the bytes the signer saw. -/
@[api] theorem expandProjection_sound
    (verify : PublicKey → ByteArray → Signature → Bool) (P : AuthorityPolicy)
    (deploymentId : ByteArray) (es : ExtendedState) (st : SignedAction)
    (h : AdmissibleWith verify P deploymentId es st) :
    expandProjection es (projectSigned st) = st := by
  have hn : st.nonce = expectsNonce es st.signer := h.2.1.1
  cases st
  simp_all [expandProjection, projectSigned]

end Encoding
end LegalKernel
