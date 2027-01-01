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
import Knomosis.StepLaws.RoomDeal
import Knomosis.StepLaws.DealOpen
import Knomosis.StepLaws.Proposing

/-!
Knomosis.StepLaws.Rooms: the function that picks the law of a room action
(MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}
  {f C : Nat} {P : Nat → Nat} {signer : ActorId} {c : RoomCells} {cs : Nat → Raw × Bytes} {n : Nat} {room : Prop} [Decidable room]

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

/-- Any other law leaves the deal's cell alone. -/
theorem RoomLawful.alone {now : Turn} {a : RoomAction} (h : RoomLawful Q s f C now signer c a) (ha : roomDeal now c.pool c.deal a = some c.deal) :
    Lawful Q s f C c (roomLaw now signer c a) := by
  intro m' f' P' t hf
  have := h m' f' P'
  have e := roomLaw_deal (now := now) (signer := signer) (c := c) c.deal a
  rw [roomAfter, ha] at this
  cases h1 : roomLaw now signer c a with
  | none => rw [h1] at t this; simpa using this t (by omega)
  | some c' =>
    rw [show { c with deal := c.deal } = c from rfl, h1] at e
    rw [h1] at t this
    have e : { c' with deal := c.deal } = c' := (Option.some.inj e).symm
    simp only [Option.getD_some, e, Option.isSome_some, and_true, ite_true] at this t ⊢
    exact this t (by omega)

set_option maxRecDepth 4000 in
/-- **`RoomSteps.run`**: the contract's law of a room action is the specification's. -/
theorem rooms_enter {v : Nat → List UInt8} {a : RoomAction} {i : Nat} (t : Table m f C P v) (hx : xs = Encoding.Codec.roomAction.encodeFields a)
    (ha : RoomAction.fieldsBounded a) (h : BytesIn ctx d xs) (hf : f + 2 ^ 22 < 2 ^ 64)
    (hq : Question ctx a.tag xs signer.toNat i cs n room) (hk : ∀ i < n, (cs i).1.1.toNat ≤ 26)
    (once : ∀ i < n, ∀ i' < i, (cs i').1.1.toNat = (cs i).1.1.toNat → (cs i).1.1.toNat < 22)
    (no : a.tag = 31 → ∀ i < n, ∀ c, (∀ c', ¬ DealTakes (cs i).1.1.toNat (cs i).2 c c') → ∀ z, Q (.reverted z))
    (hQ : (a.tag = 31 → ∃ c, DealDrew cs n c) → ∃ c : RoomCells, v = c.values ∧ c.Fits (enactedEffect a) ∧
      (a.tag = 31 → ∀ D, DealDrew cs n D → D.pool = c.pool) ∧ ∀ f' ≤ f + 1536, RoomLawful Q s f' C (turnOf i) signer c a) :
    Enter prog ctx 207 ⟨C.toU256 :: a.tag.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: (turnOf i).toNat.toU256 ::
      (cellsAt xs.length).toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  have back {c : RoomCells} {f' : Nat} (h : RoomLawful Q s f' C (turnOf i) signer c a) :
      RoomLawful (Then prog ctx t_087c_c207 Q) (ret :: s) f' C (turnOf i) signer c a := fun m' f'' P' t' h' => by
    steps_mem []
    exact h m' f'' P' t' h'
  by_cases h31 : a.tag = 31
  · cases a <;> simp only [RoomAction.tag, Nat.reduceEqDiff] at h31
    steps_mem [code 207, RoomAction.tag]
    refine round_enter t.free (by omega) fun M0 g0 _ => ?_
    steps_mem []
    refine readDeals_enter hq rfl hk once g0.free (by omega) (no rfl) fun M c' hd o g => ?_
    obtain ⟨c, rfl, hc, pool, hQ⟩ := hQ fun _ => ⟨c', hd⟩
    have p := pool rfl c' hd
    have hr := o.pool
    have e : M.wordAt (f + 128 + 32) = (f + 128 + 1088).toU256 := o.head 1 (by simp)
    rw [p] at hr
    have low := t.low
    steps_mem [e]
    exact enacts_enter ((t.grown g0).grown g).extend hx ha hc.hash hc.effect h (fun p hp => hc.apart p _ hp rfl) (fun q hq => hd.bounded.2 q (p ▸ hq)) hr.extend (by omega) (by omega) (by omega)
      (back (hQ _ (by omega)))
  · obtain ⟨c, rfl, hc, -, hQ⟩ := hQ fun h => absurd h h31
    have back' (ha : roomDeal (turnOf i) c.pool c.deal a = some c.deal) := (back (hQ _ (Nat.le_add_right f _))).alone ha
    cases a <;> steps_mem [code 207, RoomAction.tag]
    case openRoom => exact open_enter t hx ha h (by omega) (back' rfl)
    case setRole => exact setRole_enter t hx hc.hash h (by omega) (back' rfl)
    case propose => exact propose_enter t hx ha hc.hash h (by omega) (back' rfl)
    case castVote => exact castVote_enter t hx hc.effect h (by omega) (back' rfl)
    case cancelProposal => exact cancel_enter t hc.hash hc.effect (by omega) (back' rfl)
    case enact => exact absurd rfl h31

end Knomosis.StepLaws
