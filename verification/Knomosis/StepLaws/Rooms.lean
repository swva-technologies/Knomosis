-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Opening
import Knomosis.StepLaws.Members
import Knomosis.StepLaws.Cancelling
import Knomosis.StepLaws.Voting
import Knomosis.StepLaws.Enacting
import Knomosis.StepLaws.Proposing

/-!
Knomosis.StepLaws.Rooms: the function that picks the law of a room action
(MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

variable {ctx : CallContext} {Q : Res → Prop} {m : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}
  {f C : Nat} {P : Nat → Nat} {signer : ActorId} {c : RoomCells}

/-- The turn of a position. -/
theorem turnOf_word {i : Nat} (hi : i < 2 ^ 64) : (turnOf i).toNat = i / 3272 := by
  rw [turnOf, UInt64.toNat_ofNat', show slotsPerTurn = 3272 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

/-- What the values of a room action's cells have to be. -/
structure RoomCells.Fits (c : RoomCells) (named : Option Effect) : Prop where
  /-- A room's charter hash is one. -/
  hash : ∀ r, c.room = some r → r.charterHash.size = 32
  /-- A proposal's effect is one that can be signed. -/
  effect : ∀ p, c.proposal = some p → Effect.fieldsBounded p.effect
  /-- The hashes of the two effects of an `enact` tell them apart. -/
  apart : ∀ p x, c.proposal = some p → named = some x → keccakBytes (Encodable.encode p.effect) = keccakBytes (Encodable.encode x) →
    Encodable.encode p.effect = Encodable.encode x

/-- The effect that an `enact` repeats. -/
def enactedEffect : RoomAction → Option Effect
  | .enact _ _ x => some x
  | _ => none

set_option maxRecDepth 4000 in
/-- **`RoomSteps.run`**: the contract's law of a room action is the specification's. -/
theorem rooms_enter {a : RoomAction} {i : Nat} (t : Table m f C P c.values) (hx : xs = Encoding.RoomAction.encodeFields a)
    (ha : RoomAction.fieldsBounded a) (hc : c.Fits (enactedEffect a)) (h : BytesIn ctx d xs) (hi : i < 2 ^ 64) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : Lawful Q s f C c (roomLaw (turnOf i) signer c a)) :
    Enter prog ctx 86 ⟨C.toU256 :: a.tag.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: i.toU256 :: ret :: s, m⟩ Q := by
  have T : (Nat.toU256 1 <<< 64 - Nat.toU256 1).and (i.toU256 / Nat.toU256 3272) = (turnOf i).toNat.toU256 := by
    rw [turnOf_word hi, word_div (by omega) (by omega) (by omega), and_mask', toNat_word (by omega), Nat.mod_eq_of_lt (by omega)]
  have back : Lawful (Then prog ctx t_0a93_c86 Q) (ret :: s) f C c (roomLaw (turnOf i) signer c a) := fun m' f' P' t' h' => by
    steps_mem []
    exact hQ m' f' P' t' h'
  cases a <;> steps_mem [code 86, RoomAction.tag, T]
  case openRoom => exact open_enter t hx ha h hf back
  case setRole => exact setRole_enter t hx hc.hash h hf back
  case propose => exact propose_enter t hx ha hc.hash h hf back
  case castVote => exact castVote_enter t hx hc.effect h hf back
  case cancelProposal => exact cancel_enter t hc.hash hc.effect hf back
  case enact => exact enact_enter t hx ha hc.hash hc.effect h (fun p hp => hc.apart p _ hp rfl) hf back

end Knomosis.StepLaws
