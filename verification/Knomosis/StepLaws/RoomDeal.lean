-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealNew
import Knomosis.StepLaws.Enacting

/-!
Knomosis.StepLaws.RoomDeal: enacting a proposal, with the deal that it may
open (`_enact` of `RoomSteps`), decides the ledger's two laws (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance LegalKernel.Deals
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}
  {f C : Nat} {P : Nat → Nat} {signer : ActorId} {c : RoomCells} {now : Turn}

/-- The cells after a room action: the room's own law and the deal's each decide their cells. -/
def roomAfter (now : Turn) (signer : ActorId) (c : RoomCells) (a : RoomAction) : RoomCells :=
  { (roomLaw now signer c a).getD c with deal := (roomDeal now c.deal a).getD c.deal }

/-- **What a room action's function has to leave**: whether both laws apply, and the values after them. -/
def RoomLawful (Q : Res → Prop) (s : List U256) (f C : Nat) (now : Turn) (signer : ActorId) (c : RoomCells) (a : RoomAction) : Prop :=
  ∀ m' f' P', Table m' f' C P' (roomAfter now signer c a).values → f' ≤ f + 2 ^ 16 →
    Q (.returned ⟨(if (roomLaw now signer c a).isSome = true ∧ (roomDeal now c.deal a).isSome = true then Nat.toU256 1 else Nat.toU256 0) :: s, m'⟩)

/-- The deal's cell plays no part in the room's own law. -/
theorem roomLaw_deal (o : Option Deal) (a : RoomAction) :
    roomLaw now signer { c with deal := o } a = (roomLaw now signer c a).map fun c' => { c' with deal := o } := by
  cases a with
  | setRole _ _ b => cases b <;> simp only [roomLaw, RoomAction.rule] <;> cases c.room <;> simp [guard]
  | enact _ _ x => cases x <;> simp only [roomLaw, RoomAction.rule] <;> cases c.proposal <;> cases c.room <;> simp [guard]
  | _ => simp only [roomLaw, RoomAction.rule] <;> cases c.room <;> cases c.role <;> cases c.proposal <;> simp [guard]

/-- A test and its word. -/
theorem flag_of {p : Prop} [Decidable p] : (if p then Nat.toU256 1 else Nat.toU256 0) = StepVMRoot.yes p := by
  unfold StepVMRoot.yes; split <;> rfl

/-- The values with another deal. -/
theorem values_opened (o : Option Deal) : upd c.values 10 (cellBytes o) = { c with deal := o }.values := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | i + 4 =>
    by_cases h : i = 6
    · subst h; rfl
    · simp [upd, RoomCells.values, h, show ¬ i + 4 = 10 by omega]

/-- A room's treasury, as a word. -/
theorem treasury_word (room : RoomId) : (Nat.toU256 1 <<< 63).or room.toNat.toU256 = (treasuryOf room).toNat.toU256 := by
  have := room.toNat_lt; have := (treasuryOf room).toNat_lt
  refine eq_word ?_
  rw [U256.toNat_or, toNat_word (by omega), treasuryOf, UInt64.toNat_or]
  rfl

/-- The loop over the bytes of the payer's number. -/
theorem gather329 {w n x4 x6 x7 x8 x9 x10 x11 x12 x13 x14 : U256} (k : Nat) : ∀ i, i + k = 8 →
    (Enter prog ctx 329 ⟨w :: Nat.toU256 1 :: i.toU256 :: gather w i :: x4 :: n :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: ret :: n :: s, m⟩ Q ↔
      Enter prog ctx 329 ⟨w :: Nat.toU256 1 :: Nat.toU256 8 :: gather w 8 :: x4 :: n :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: ret :: n :: s, m⟩ Q) := by
  induction k with
  | zero =>
    intro i hi
    have h8 : i = 8 := by omega
    subst h8
    exact Iff.rfl
  | succ k ih =>
    intro i hi
    rw [← ih (i + 1) (by omega), gather, code 329]
    generalize gather w i = g
    have hlt : ¬ i.toU256.ltCheck (Nat.toU256 8) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
      rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
    steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)]

set_option maxRecDepth 8000 in
/-- **`_enact`** decides both laws. -/
theorem enacts_enter {room number : UInt64} {effect : Effect} (t : Table m f C P c.values)
    (hx : xs = Encoding.Codec.roomAction.encodeFields (.enact room number effect)) (he : Effect.fieldsBounded effect)
    (hr : ∀ r, c.room = some r → r.charterHash.size = 32) (hp : ∀ p, c.proposal = some p → Effect.fieldsBounded p.effect) (h : BytesIn ctx d xs)
    (hK : ∀ p, c.proposal = some p → keccakBytes (Encodable.encode p.effect) = keccakBytes (Encodable.encode effect) →
      Encodable.encode p.effect = Encodable.encode effect)
    (hf : f + 2 ^ 21 < 2 ^ 64) (hQ : RoomLawful Q s f C now signer c (.enact room number effect)) :
    Enter prog ctx 304 ⟨C.toU256 :: d :: xs.length.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have := t.low; have := t.high; have := t.free.top
  have hxe : xs = num room.toNat ++ (num number.toNat ++ Encodable.encode effect) := hx
  have hxl : xs.length = 18 + (Encodable.encode effect).length := by
    rw [hxe]
    simp only [List.length_append, num_length]; omega
  obtain ⟨e1, e2⟩ := effect_length he
  have hh := h.high; have hs := h.short
  have hd : (d + Nat.toU256 18).toNat = d.toNat + 18 := by rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  have ln := now.toNat_lt; have lr := room.toNat_lt
  have he18 : xs.drop 18 = Encodable.encode effect := by
    rw [hxe, ← List.append_assoc]; exact List.drop_left' (by rw [List.length_append, num_length, num_length])
  have hd18 : BytesIn ctx (d + Nat.toU256 18) (Encodable.encode effect) := he18 ▸ h.from hd (by omega)
  have sub : xs.length.toU256 + ~~~Nat.toU256 17 = (Encodable.encode effect).length.toU256 := by rw [sub_lit (by omega) (by omega)]; congr 1; omega
  have T := effect_tag effect
  have lt := effectTag_lt effect
  have h2 := t.ptr 2 (by decide)
  simp only [Nat.reduceMul] at h2
  have g0 : (Nat.toU256 18).gtCheck xs.length.toU256 = 0 := (gt_zero (by omega) (by omega)).2 (by omega)
  -- The room's own law, once the deal's has decided.
  have rest {M : Memory} {f' : Nat} {P' : Nat → Nat} {j : U256} (T : Table M f' C P' { c with deal := (roomDeal now c.deal (.enact room number effect)).getD c.deal }.values)
      (hf' : f' ≤ f + 2 ^ 15) (hP : P' 2 = P 2) :
      Enter prog ctx 46 ⟨now.toNat.toU256 :: (P 2).toU256 :: (effectTag effect).toU256 :: C.toU256 :: xs.length.toU256 :: (Encodable.encode effect).length.toU256 :: d :: j ::
        (d + Nat.toU256 18) :: ret :: StepVMRoot.yes ((roomDeal now c.deal (.enact room number effect)).isSome = true) :: s, M⟩ Q := by
    have a1 : (Encodable.encode effect).length = xs.length - 18 := by omega
    have a2 : d + Nat.toU256 18 = (d.toNat + 18).toU256 := eq_word hd
    rw [a1, a2, ← hP]
    refine enact_enter (signer := signer) T hx he hr hp h hK (by omega) fun m' f'' P'' T' hf'' => ?_
    rw [roomLaw_deal] at T' ⊢
    have := hQ m' f'' P''
    unfold roomAfter at this
    cases h1 : roomLaw now signer c (.enact room number effect) with
    | none =>
      rw [h1] at T' this
      simpa using this T' (by omega)
    | some c' =>
      rw [h1] at T' this
      have := this T' (by omega)
      simp only [Option.map_some, Option.isSome_some, ite_true, true_and, flag_of] at this ⊢
      exact this
  have at46 {q : St} : Ends prog ctx t_1a51_c46 q Q ↔ Enter prog ctx 46 q Q := (code 46).symm
  steps_mem [code 304, g0, sub, readUint0_at hd18 T, h2, ↓at46, low64 (show effectTag effect < 2 ^ 64 by omega), low64' (show effectTag effect < 2 ^ 64 by omega)]
  by_cases h3 : effectTag effect = 3
  case neg =>
    have e : roomDeal now c.deal (.enact room number effect) = some c.deal := by cases effect <;> first | rfl | exact absurd rfl h3
    rw [e] at rest
    steps_mem [h3]
    exact rest (j := Nat.toU256 0) t.extend (by omega) rfl
  obtain ⟨terms, rfl⟩ : ∃ terms, effect = .deal terms := by cases effect <;> first | exact ⟨_, rfl⟩ | exact absurd h3 (by simp [effectTag])
  have hb : DealTerms.fieldsBounded terms := he
  have lt' := terms_length hb.1
  have hl : (Encodable.encode (Effect.deal terms)).length = 203 := by
    rw [show Encodable.encode (Effect.deal terms) = num 3 ++ Encodable.encode terms from rfl, List.length_append, num_length, lt']
  have h27 : xs.drop 27 = Encodable.encode terms := by
    rw [hxe, show Encodable.encode (Effect.deal terms) = num 3 ++ Encodable.encode terms from rfl, ← List.append_assoc, ← List.append_assoc]
    exact List.drop_left' (by simp only [List.length_append, num_length])
  have x0 : Tagged xs 0 0 8 room.toNat := (num_of (n := room) (has_start (hx.trans (List.append_nil _).symm))).1
  have x1 : Tagged xs 77 0 8 terms.payer.toNat := ((terms_place (o := 27) hb.1).2 (by rw [Has, h27]; exact List.take_length)).2.2.1
  obtain ⟨i1, i2, i3, i4, i5⟩ := x1.seen h (by omega)
  replace i3 : _ = Nat.toU256 0 := i3
  simp only [Nat.reduceAdd] at i2 i4 i5
  have hl' : xs.length = 221 := by omega
  have s1 : (d + Nat.toU256 27).toNat = d.toNat + 27 := by rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  have hdt : BytesIn ctx (d + Nat.toU256 27) (Encodable.encode terms) := h27 ▸ h.from s1 (by omega)
  have c1 : Nat.toU256 221 + ~~~Nat.toU256 26 = Nat.toU256 194 := by decide +kernel
  have c2 : (Nat.toU256 27).gtCheck (Nat.toU256 221) = 0 := by decide +kernel
  have c3 : ((Nat.toU256 50).ltCheck (Nat.toU256 194)).eqCheck 0 = 0 := by decide +kernel
  have c4 : (Nat.toU256 59).gtCheck (Nat.toU256 194) = 0 := by decide +kernel
  have c5 : d + Nat.toU256 27 + Nat.toU256 50 = d + Nat.toU256 77 := U256.toNat_inj _ _ (by
    rw [U256.toNat_add, U256.toNat_add d (Nat.toU256 77), s1, toNat_word (by omega), toNat_word (by omega)])
  rw [hl, hl'] at rest ⊢
  have r0 {Q : Res → Prop} {m : Memory} {s : List U256} {ret : U256} : Enter prog ctx 233 ⟨d :: Nat.toU256 221 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 9 :: room.toNat.toU256 :: s, m⟩) := by rw [← hl']; exact readUint0_at h x0
  steps_mem [h3, c1, c2, c3, c4, c5, i3]
  refine (gather329 7 1 rfl).2 ?_
  have l1 := terms.payer.toNat_lt; have l2 := (treasuryOf room).toNat_lt
  steps_mem [code 329, i4, i5, r0, treasury_word, low64 l2, low64' l1, yes_eq, yes_eq_zero]
  have e : roomDeal now c.deal (.enact room number (.deal terms)) = if terms.payer = treasuryOf room then (begunDeal now c.deal terms).map some else none := by
    rw [roomDeal, openedDeal_eq]; split <;> rfl
  by_cases a : terms.payer = treasuryOf room
  · have a' : (treasuryOf room).toNat = terms.payer.toNat := congrArg _ a.symm
    rw [ite_eq_right (not_not.2 a')]
    rw [ite_eq_left a] at e
    rw [← lt']
    refine begin_enter t.extend rfl hdt (by omega) hb (fun g M f' T l => ?_) fun g hg M f' P' T l hP => ?_
    · rw [e, g] at rest
      steps_mem [code 57, ↓at46]
      exact rest (j := Nat.toU256 0) T (by omega) rfl
    · rw [e, hg] at rest
      steps_mem [code 57, ↓at46]
      exact rest (j := Nat.toU256 0) (values_opened (some g) ▸ T) (by omega) hP
  · have a' : ¬ (treasuryOf room).toNat = terms.payer.toNat := fun h => a (UInt64.toNat_inj.1 h).symm
    rw [ite_eq_right a] at e
    rw [e] at rest
    rw [ite_eq_left a', yes_congr (q := (none : Option (Option Deal)).isSome = true) (by simp [a'])]
    exact rest (j := Nat.toU256 0) t.extend (by omega) rfl

end Knomosis.StepLaws
