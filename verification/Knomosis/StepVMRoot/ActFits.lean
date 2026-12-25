-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Acts
import Knomosis.StepVMRoot.RoomFits

/-!
Knomosis.StepVMRoot.ActFits: whether what an action writes fits its cells, for
every kind of action (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

variable {ctx : CallContext} {d o : U256} {n : Nat}

/-! ### A room action's fields -/

/-- A voting rule's. -/
def ruleFields (r : Governance.VoteRule) : List Field :=
  [.num r.quorumBps.toNat, .num r.thresholdBps.toNat, .num r.minApprovals.toNat, .num r.window.toNat,
    .num r.delay.toNat, .num r.grace.toNat]

/-- An effect's. -/
def effectFields : Governance.Effect → List Field
  | .charter h x c p => .tag 0 :: .hash h.data.toList :: .address (Bridge.EthAddress.toBytes x).data.toList ::
      (ruleFields c ++ ruleFields p)
  | .officers a b => [.tag 1, .num a.toNat, .num b.toNat]
  | .payout r x v => [.tag 2, .num r.toNat, .num x.toNat, .amount v]

/-- The action's. -/
def roomFields : Governance.RoomAction → List Field
  | .openRoom r a b h x c p => .num r.toNat :: .num a.toNat :: .num b.toNat :: .hash h.data.toList ::
      .address (Bridge.EthAddress.toBytes x).data.toList :: (ruleFields c ++ ruleFields p)
  | .setRole r x b => [.num r.toNat, .num x.toNat, .flag (if b then 1 else 0)]
  | .propose r n e | .enact r n e => .num r.toNat :: .num n.toNat :: effectFields e
  | .castVote r n c => [.num r.toNat, .num n.toNat, .third c.ctorIdx]
  | .cancelProposal r n => [.num r.toNat, .num n.toNat]

/-- Which effect it holds. -/
def effectOf : Governance.RoomAction → Nat
  | .propose _ _ e | .enact _ _ e => match e with | .charter .. => 0 | .officers .. => 1 | .payout .. => 2
  | _ => 0

/-- A hash's encoding. -/
theorem hash_bytes {h : ByteArray} (hh : h.size = 32) : Encodable.encode h = (Field.hash h.data.toList).bytes := by
  show encodeBytesList _ = _
  have : h.data.toList.length = 32 := by rw [Array.length_toList]; exact hh
  show head h.data.toList.length ++ h.data.toList = head 32 ++ h.data.toList
  rw [this]

/-- An address's encoding. -/
theorem address_bytes (x : Bridge.EthAddress) :
    Encodable.encode x = (Field.address (Bridge.EthAddress.toBytes x).data.toList).bytes := by
  show head (Bridge.EthAddress.toBytes x).data.toList.length ++ _ = head 20 ++ _
  rw [show (Bridge.EthAddress.toBytes x).data.toList.length = 20 by
    rw [Array.length_toList]; exact Bridge.EthAddress.toBytes_size x]

/-- A rule's encoding. -/
theorem rule_bytes (r : Governance.VoteRule) : Encodable.encode r = (ruleFields r).flatMap Field.bytes := by
  simp only [ruleFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

/-- An effect's encoding. -/
theorem effect_bytes {e : Governance.Effect} (h : Encoding.Effect.fieldsBounded e) :
    Encodable.encode e = (effectFields e).flatMap Field.bytes := by
  cases e with
  | charter h' x c p =>
    simp only [effectFields, List.flatMap_cons, List.flatMap_append, ← rule_bytes, ← address_bytes, ← hash_bytes h]; rfl
  | officers => simp only [effectFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  | payout => simp only [effectFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

/-- The action's encoding. -/
theorem room_bytes {a : Governance.RoomAction} (h : Encoding.RoomAction.fieldsBounded a) :
    RoomAction.encodeFields a = (roomFields a).flatMap Field.bytes := by
  cases a with
  | openRoom =>
    simp only [roomFields, List.flatMap_cons, List.flatMap_append, ← rule_bytes, ← address_bytes, ← hash_bytes h]; rfl
  | propose r n e => simp only [roomFields, List.flatMap_cons, ← effect_bytes h]; rfl
  | enact r n e => simp only [roomFields, List.flatMap_cons, ← effect_bytes h]; rfl
  | setRole => simp only [roomFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  | castVote => simp only [roomFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  | cancelProposal => simp only [roomFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

/-- Its letters are those the contract expects. -/
theorem room_letters (a : Governance.RoomAction) :
    (roomFields a).map Field.letter = roomText (kindOf (.room a)) (effectOf a) := by
  cases a with
  | propose r n e | enact r n e => cases e <;> rfl
  | _ => rfl

/-- A rule's fields have values of their types. -/
theorem rule_ok (r : Governance.VoteRule) : ∀ f ∈ ruleFields r, f.Ok := by
  intro f hf
  simp only [ruleFields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact UInt64.toNat_lt _

/-- An effect's do. -/
theorem effect_ok {e : Governance.Effect} (h : Encoding.Effect.fieldsBounded e) : ∀ f ∈ effectFields e, f.Ok := by
  cases e with
  | charter h' x c p =>
    intro f hf
    simp only [effectFields, List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | rfl | rfl | hf | hf
    · exact Nat.two_pow_pos 64
    · exact (Array.length_toList ..).trans h
    · exact (Array.length_toList ..).trans (Bridge.EthAddress.toBytes_size x)
    · exact rule_ok _ _ hf
    · exact rule_ok _ _ hf
  | officers a b =>
    intro f hf
    simp only [effectFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact Nat.one_lt_two_pow (by decide)
    · exact a.toNat_lt
    · exact b.toNat_lt
  | payout r x v =>
    intro f hf
    simp only [effectFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le (show 2 < 4 by decide) (Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ 64 by decide))
    · exact r.toNat_lt
    · exact x.toNat_lt
    · exact h

/-- So do the action's. -/
theorem fields_ok {a : Governance.RoomAction} (h : Encoding.RoomAction.fieldsBounded a) : ∀ f ∈ roomFields a, f.Ok := by
  cases a with
  | openRoom r a b h' x c p =>
    intro f hf
    simp only [roomFields, List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | hf | hf
    · exact r.toNat_lt
    · exact a.toNat_lt
    · exact b.toNat_lt
    · exact (Array.length_toList ..).trans h
    · exact (Array.length_toList ..).trans (Bridge.EthAddress.toBytes_size x)
    · exact rule_ok _ _ hf
    · exact rule_ok _ _ hf
  | propose r n e | enact r n e =>
    intro f hf
    simp only [roomFields, List.mem_cons] at hf
    rcases hf with rfl | rfl | hf
    · exact r.toNat_lt
    · exact n.toNat_lt
    · exact effect_ok h _ hf
  | setRole r x b =>
    intro f hf
    simp only [roomFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact r.toNat_lt
    · exact x.toNat_lt
    · show (if b then 1 else 0) < 2; split <;> decide
  | castVote r n c =>
    intro f hf
    simp only [roomFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact r.toNat_lt
    · exact n.toNat_lt
    · show c.ctorIdx < 3; cases c <;> decide
  | cancelProposal r n =>
    intro f hf
    simp only [roomFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact r.toNat_lt
    · exact n.toNat_lt

/-- The effect's number stands after the room and the proposal's number. -/
theorem effect_at (a : Governance.RoomAction) (h : kindOf (.room a) = 28 ∨ kindOf (.room a) = 31) :
    Has (fieldsOf (.room a)) 18 (Encodable.encode (T := Nat) (effectOf a)) := by
  cases a with
  | propose r n e | enact r n e => cases e <;> has
  | _ => exact absurd h (of_decide_eq_true rfl)

/-! ### Every kind -/

/-- **What an action writes fits its cells**: the first three conditions of the width gate. -/
def Fitting (a : Action) (id : Nat) : Prop :=
  Action.fieldsBounded a ∧ registeredKeyFits a = true ∧ withdrawalIdFits a id = true

instance (a : Action) (id : Nat) : Decidable (Fitting a id) := by unfold Fitting; infer_instance

/-- It does. -/
theorem fits_yes {k len : Nat} {W R : Prop} [Decidable W] (hW : W) (hR : ¬ R)
    (h : ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
      Enter prog ctx 232 ⟨k.toU256 :: d :: len.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 1 :: s, m⟩)) :
    FitsAs ctx k d len o n W R := fun hf _ _ _ hQ =>
  h.2 (by have := hQ hR _ _ (Grown.refl hf) (by omega); rwa [yes, ite_eq_left hW] at this)

/-- It does exactly when `P`. -/
theorem fits_when {k len : Nat} {W P R : Prop} [Decidable W] [Decidable P] (hW : P ↔ W) (hR : ¬ R)
    (h : ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
      Enter prog ctx 232 ⟨k.toU256 :: d :: len.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨yes P :: s, m⟩)) :
    FitsAs ctx k d len o n W R := fun hf _ _ _ hQ =>
  h.2 (by rw [yes_congr hW]; exact hQ hR _ _ (Grown.refl hf) (by omega))

set_option maxRecDepth 2000 in
/-- **The contract finds whether it fits.** -/
theorem fits_of {a : Action} {id : Nat} {R : Prop} (h : BytesIn ctx d (fieldsOf a)) (hl : (fieldsOf a).length < 2 ^ 32)
    (ha : FaultProofAdjudicable a = true) (hw : InWords a) (hcd : ctx.calldata.length < 2 ^ 32) (hn : n < 2 ^ 63)
    (hid : kindOf a = 14 → ∃ i < n, kindAt ctx o i = Nat.toU256 6 ∧ (∀ j < i, kindAt ctx o j ≠ Nat.toU256 6) ∧
      (decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = none → R) ∧
      ∀ v, decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = some v → v = id ∧ ¬ R)
    (hR0 : kindOf a ≠ 14 → ¬ R) :
    FitsAs ctx (kindOf a) d (fieldsOf a).length o n (Fitting a id) R := by
  cases a with
  | distributeOthers => exact nomatch ha
  | proportionalDilute => exact nomatch ha
  | replaceKey x key =>
    refine fits_when (P := (fieldsOf (.replaceKey x key)).length = 41 ∨ (fieldsOf (.replaceKey x key)).length = 8) ?_ (hR0 (of_decide_eq_true rfl)) (fits_key hl)
    have e : (fieldsOf (.replaceKey x key)).length = 8 + key.size := by
      simp only [fieldsOf, actionFieldsForL1, ByteArray.data_append, Array.toList_append, List.length_append,
        show ∀ v, (uint64BE v).data.toList.length = 8 from fun _ => rfl, Array.length_toList]; rfl
    rw [e]
    simp only [Fitting, Action.fieldsBounded, registeredKeyFits, withdrawalIdFits, decide_eq_true_eq, and_true,
      show compressedKeySize = 33 from rfl]
    have := x.toNat_lt
    constructor
    · intro h; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨-, h⟩; omega
  | declareLocalPolicy p =>
    refine fits_when (P := (fieldsOf (.declareLocalPolicy p)).length ≤ 1024) ?_ (hR0 (of_decide_eq_true rfl)) (fits_policy hl)
    simp only [Fitting, Action.fieldsBounded, LocalPolicy.fieldsBounded, registeredKeyFits, withdrawalIdFits, and_true]
    exact ⟨fun h => ⟨hw.1, hw.2, h⟩, fun h => h.2.2⟩
  | depositWithFee x u p dep q =>
    refine fits_when (P := u + p < 2 ^ 256) ?_ (hR0 (of_decide_eq_true rfl)) (fits_deposit h (by has) hw.1 (by has) hw.2.1)
    simp only [Fitting, Action.fieldsBounded, registeredKeyFits, withdrawalIdFits, and_true]
    have := x.toNat_lt; have := hw.1; have := hw.2.1; have := hw.2.2.1; have := hw.2.2.2
    exact ⟨fun h => ⟨by omega, by omega, by omega, by omega⟩, fun h => by have := h.2.1; omega⟩
  | withdraw r x v rcp fee =>
    intro Q m f ret s hf hf' hr hR hQ
    obtain ⟨i, hi, h6, hj, hnone, hsome⟩ := hid rfl
    refine fits_withdraw hn hf hcd (by omega) hr (fun h => absurd h6 (h i hi)) (fun j hj' h6' hjj hd => ?_)
      (fun j hj' h6' hjj m' p' v' hg hp hv hd => ?_)
    all_goals
      have hij : j = i := by
        rcases Nat.lt_trichotomy j i with h | h | h
        · exact absurd h6' (hj j h)
        · exact h
        · exact absurd h6 (hjj i h)
      subst hij
    · exact hR (hnone hd)
    · obtain ⟨e, hnr⟩ := hsome _ hd; subst e
      have := hQ hnr m' p' hg (by omega)
      rwa [yes_congr (show Fitting (.withdraw r x v rcp fee) v' ↔ v' < 2 ^ 64 - 1 from ?_)] at this
      simp only [Fitting, registeredKeyFits, withdrawalIdFits, decide_eq_true_eq, true_and]
      exact ⟨fun h => by have := h.2; omega, fun h => ⟨hw, by omega⟩⟩
  | room a =>
    intro Q m f ret s hf hf' hr hR hQ
    have hb : Encoding.RoomAction.fieldsBounded a := hw
    refine fits_room (e := effectOf a) (fs := roomFields a) ?_ ?_ ?_ h hf (by omega) (room_letters a) (fields_ok hb) (room_bytes hb)
      (effect_at a) fun m' p' hg hp => ?_
    · cases a <;> exact of_decide_eq_true rfl
    · cases a <;> exact of_decide_eq_true rfl
    · cases a <;> first | exact of_decide_eq_true rfl | (rename_i e; cases e <;> exact of_decide_eq_true rfl)
    · have := hQ (hR0 (by cases a <;> exact of_decide_eq_true rfl)) m' p' hg (by omega)
      rwa [yes, ite_eq_left ⟨hw, rfl, rfl⟩] at this
  | swap a =>
    cases a <;> exact fits_yes ⟨hw, rfl, rfl⟩ (hR0 (of_decide_eq_true rfl)) (fits_plain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl))
  | _ => exact fits_yes ⟨hw, rfl, rfl⟩ (hR0 (of_decide_eq_true rfl)) (fits_plain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl))

end Knomosis.StepVMRoot
