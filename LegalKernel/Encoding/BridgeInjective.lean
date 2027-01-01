-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Encoding.BridgeInjective — Encoder injectivity (EI.7)
for the `BridgeState` codec.

Workstream EI (`docs/dev_history/encoder_injectivity_plan.md` §4.7):

  * **EI.7.b** `Bridge.PendingWithdrawal.encode_injective` — inner-record
    injectivity for the 4-field `PendingWithdrawal` struct.  Routes
    through the `pendingWithdrawal_roundtrip` precursor (also shipped
    in this workstream).

  * **EI.7.c** `Bridge.PendingWithdrawal.encodeAsBytes_injective` —
    framing injectivity for the byte-wrapped withdrawal encoder.

  * **EI.7.d** `Bridge.BridgeState.encodePending_injective` — outer-map
    injectivity for the `pending : TreeMap WithdrawalId
    PendingWithdrawal compare` sub-state.

  * **EI.7.e** `Bridge.BridgeState.encode_injective`: the two maps and
    `nextWdId`, split with `encodeSortedPairs_self_delim_split`.

Per OQ-EI-2's resolution (mirroring EI.2's), the `*.encodeAsBytes`
framing helpers were promoted from `private` to non-private so the
framing-injectivity lemmas can co-locate with their headline siblings
here rather than living inside `Encoding/State.lean`.

This module is **not** part of the trusted computing base.  `#print
axioms` on every theorem must remain ⊆
`[propext, Classical.choice, Quot.sound]`.
-/

import LegalKernel.Encoding.State
import LegalKernel.Meta.Attributes

open Std

namespace LegalKernel
namespace Encoding

open LegalKernel.Authority

/-! ## EI.7.b — `Bridge.PendingWithdrawal.encode_injective`

The inner-record injectivity theorem for the 4-field
`PendingWithdrawal` struct.  Routes through `pendingWithdrawal_roundtrip`
(shipped as part of this workstream's EI.7.b precursor in
`Encoding/State.lean`). -/

/-- EI.7.b — `Bridge.PendingWithdrawal.encode_injective`.  Equal
    canonical encodings imply structural equality on the 5-field
    record.

    **Hypotheses.**  Canonical-encoding bounds on the four `Nat`
    fields (resource, amount, position, wdId).  The recipient
    (`EthAddress`) has no explicit bound: `toBytes` always produces
    a fixed 20-byte payload that satisfies the underlying
    `byteArray_roundtrip`'s size bound unconditionally. -/
@[headline "EI.2–7" "Encoder injectivity ladder"]
theorem Bridge.PendingWithdrawal.encode_injective
    (wd₁ wd₂ : Bridge.PendingWithdrawal)
    (h_res₁ : wd₁.resource.toNat < 256 ^ 8)
    (h_amt₁ : wd₁.amount < 256 ^ 32)
    (h_fee₁ : wd₁.maxFee < 256 ^ 32)
    (h_idx₁ : wd₁.position < 256 ^ 8)
    (h_wid₁ : wd₁.wdId < 256 ^ 8)
    (h_res₂ : wd₂.resource.toNat < 256 ^ 8)
    (h_amt₂ : wd₂.amount < 256 ^ 32)
    (h_fee₂ : wd₂.maxFee < 256 ^ 32)
    (h_idx₂ : wd₂.position < 256 ^ 8)
    (h_wid₂ : wd₂.wdId < 256 ^ 8)
    (h : Bridge.PendingWithdrawal.encode wd₁ = Bridge.PendingWithdrawal.encode wd₂) :
    wd₁ = wd₂ := by
  have r₁ := pendingWithdrawal_roundtrip wd₁ [] h_res₁ h_amt₁ h_fee₁ h_idx₁ h_wid₁
  have r₂ := pendingWithdrawal_roundtrip wd₂ [] h_res₂ h_amt₂ h_fee₂ h_idx₂ h_wid₂
  simp at r₁ r₂
  rw [h] at r₁
  have heq : (Except.ok (wd₁, ([] : Stream))
            : Except DecodeError (Bridge.PendingWithdrawal × Stream))
           = Except.ok (wd₂, []) := r₁.symm.trans r₂
  exact (Prod.mk.injEq _ _ _ _).mp (Except.ok.inj heq) |>.1

/-! ## EI.7.c — `Bridge.PendingWithdrawal.encodeAsBytes_injective`

Framing injectivity for the byte-wrapped withdrawal encoder.  Direct
application of the byte-level structure-injection argument with
EI.7.b as the inner injectivity. -/

/-- EI.7.c — `Bridge.PendingWithdrawal.encodeAsBytes_injective`.
    Same bound hypotheses as EI.7.b. -/
theorem Bridge.PendingWithdrawal.encodeAsBytes_injective
    (wd₁ wd₂ : Bridge.PendingWithdrawal)
    (h_res₁ : wd₁.resource.toNat < 256 ^ 8)
    (h_amt₁ : wd₁.amount < 256 ^ 32)
    (h_fee₁ : wd₁.maxFee < 256 ^ 32)
    (h_idx₁ : wd₁.position < 256 ^ 8)
    (h_wid₁ : wd₁.wdId < 256 ^ 8)
    (h_res₂ : wd₂.resource.toNat < 256 ^ 8)
    (h_amt₂ : wd₂.amount < 256 ^ 32)
    (h_fee₂ : wd₂.maxFee < 256 ^ 32)
    (h_idx₂ : wd₂.position < 256 ^ 8)
    (h_wid₂ : wd₂.wdId < 256 ^ 8)
    (h : Bridge.PendingWithdrawal.encodeAsBytes wd₁ =
         Bridge.PendingWithdrawal.encodeAsBytes wd₂) :
    wd₁ = wd₂ := by
  unfold Bridge.PendingWithdrawal.encodeAsBytes at h
  have h_arr : (Bridge.PendingWithdrawal.encode wd₁).toArray
             = (Bridge.PendingWithdrawal.encode wd₂).toArray := by
    injection h
  have h_list : (Bridge.PendingWithdrawal.encode wd₁).toArray.toList
              = (Bridge.PendingWithdrawal.encode wd₂).toArray.toList := by
    rw [h_arr]
  rw [List.toList_toArray, List.toList_toArray] at h_list
  exact Bridge.PendingWithdrawal.encode_injective wd₁ wd₂
    h_res₁ h_amt₁ h_fee₁ h_idx₁ h_wid₁ h_res₂ h_amt₂ h_fee₂ h_idx₂ h_wid₂ h_list

/-! ## EI.7.d — `Bridge.BridgeState.encodePending_injective`

Outer-map injectivity for the pending-withdrawals map. -/

/-- Internal helper: named outer-projection used by
    `Bridge.BridgeState.encodePending`. -/
private def Bridge.BridgeState.pendingProj
    (p : Bridge.WithdrawalId × Bridge.PendingWithdrawal) : Nat × ByteArray :=
  (p.1, Bridge.PendingWithdrawal.encodeAsBytes p.2)

/-- Internal helper: outer-projection rewriting of
    `Bridge.BridgeState.encodePending`. -/
private theorem bridgeState_encodePending_eq_via_pendingProj
    (bs : Bridge.BridgeState) :
    Bridge.BridgeState.encodePending bs =
    encodeSortedPairs (bs.pending.toList.map Bridge.BridgeState.pendingProj) := rfl

/-- EI.7.d — `Bridge.BridgeState.encodePending_injective`.  Equal
    canonical encodings of the withdrawals mean equivalent maps. -/
theorem Bridge.BridgeState.encodePending_injective
    (bs₁ bs₂ : Bridge.BridgeState)
    (h_len₁ : bs₁.pending.toList.length < 256 ^ 8)
    (h_len₂ : bs₂.pending.toList.length < 256 ^ 8)
    (h_id₁ : ∀ p ∈ bs₁.pending.toList, p.1 < 256 ^ 8)
    (h_id₂ : ∀ p ∈ bs₂.pending.toList, p.1 < 256 ^ 8)
    (h_size₁ : ∀ p ∈ bs₁.pending.toList,
                (Bridge.PendingWithdrawal.encodeAsBytes p.2).size < 256 ^ 8)
    (h_size₂ : ∀ p ∈ bs₂.pending.toList,
                (Bridge.PendingWithdrawal.encodeAsBytes p.2).size < 256 ^ 8)
    (h_wd₁ : ∀ p ∈ bs₁.pending.toList,
              p.2.resource.toNat < 256 ^ 8 ∧
              p.2.amount < 256 ^ 32 ∧
              p.2.maxFee < 256 ^ 32 ∧
              p.2.position < 256 ^ 8 ∧
              p.2.wdId < 256 ^ 8)
    (h_wd₂ : ∀ p ∈ bs₂.pending.toList,
              p.2.resource.toNat < 256 ^ 8 ∧
              p.2.amount < 256 ^ 32 ∧
              p.2.maxFee < 256 ^ 32 ∧
              p.2.position < 256 ^ 8 ∧
              p.2.wdId < 256 ^ 8)
    (h : Bridge.BridgeState.encodePending bs₁ =
         Bridge.BridgeState.encodePending bs₂) :
    bs₁.pending.Equiv bs₂.pending := by
  rw [bridgeState_encodePending_eq_via_pendingProj,
      bridgeState_encodePending_eq_via_pendingProj] at h
  have h_plen₁ : (bs₁.pending.toList.map Bridge.BridgeState.pendingProj).length < 256 ^ 8 := by
    rw [List.length_map]; exact h_len₁
  have h_plen₂ : (bs₂.pending.toList.map Bridge.BridgeState.pendingProj).length < 256 ^ 8 := by
    rw [List.length_map]; exact h_len₂
  have hK₁ : ∀ p ∈ bs₁.pending.toList.map Bridge.BridgeState.pendingProj,
              ∀ (rest : Stream),
                Encodable.decode (T := Nat) (Encodable.encode p.1 ++ rest) =
                  .ok (p.1, rest) := by
    intro p hp_mem rest
    obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_map.mp hp_mem
    have hp_bound : p.1 < 256 ^ 8 := by
      have h_proj : p = (q.1, Bridge.PendingWithdrawal.encodeAsBytes q.2) := by
        rw [← hq_eq]; rfl
      rw [h_proj]; exact h_id₁ q hq_mem
    exact nat_roundtrip p.1 rest hp_bound
  have hK₂ : ∀ p ∈ bs₂.pending.toList.map Bridge.BridgeState.pendingProj,
              ∀ (rest : Stream),
                Encodable.decode (T := Nat) (Encodable.encode p.1 ++ rest) =
                  .ok (p.1, rest) := by
    intro p hp_mem rest
    obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_map.mp hp_mem
    have hp_bound : p.1 < 256 ^ 8 := by
      have h_proj : p = (q.1, Bridge.PendingWithdrawal.encodeAsBytes q.2) := by
        rw [← hq_eq]; rfl
      rw [h_proj]; exact h_id₂ q hq_mem
    exact nat_roundtrip p.1 rest hp_bound
  have hV₁ : ∀ p ∈ bs₁.pending.toList.map Bridge.BridgeState.pendingProj,
              ∀ (rest : Stream),
                Encodable.decode (T := ByteArray) (Encodable.encode p.2 ++ rest) =
                  .ok (p.2, rest) := by
    intro p hp_mem rest
    obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_map.mp hp_mem
    have hp_size : p.2.size < 256 ^ 8 := by
      have h_proj : p = (q.1, Bridge.PendingWithdrawal.encodeAsBytes q.2) := by
        rw [← hq_eq]; rfl
      rw [h_proj]; exact h_size₁ q hq_mem
    exact byteArray_roundtrip p.2 rest hp_size
  have hV₂ : ∀ p ∈ bs₂.pending.toList.map Bridge.BridgeState.pendingProj,
              ∀ (rest : Stream),
                Encodable.decode (T := ByteArray) (Encodable.encode p.2 ++ rest) =
                  .ok (p.2, rest) := by
    intro p hp_mem rest
    obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_map.mp hp_mem
    have hp_size : p.2.size < 256 ^ 8 := by
      have h_proj : p = (q.1, Bridge.PendingWithdrawal.encodeAsBytes q.2) := by
        rw [← hq_eq]; rfl
      rw [h_proj]; exact h_size₂ q hq_mem
    exact byteArray_roundtrip p.2 rest hp_size
  have h_pairs : bs₁.pending.toList.map Bridge.BridgeState.pendingProj
               = bs₂.pending.toList.map Bridge.BridgeState.pendingProj :=
    encodeSortedPairs_injective_bounded
      (bs₁.pending.toList.map Bridge.BridgeState.pendingProj)
      (bs₂.pending.toList.map Bridge.BridgeState.pendingProj)
      h_plen₁ h_plen₂ hK₁ hV₁ hK₂ hV₂ h
  have h_outer_len : bs₁.pending.toList.length = bs₂.pending.toList.length := by
    have := congrArg List.length h_pairs
    rw [List.length_map, List.length_map] at this
    exact this
  have h_toList : bs₁.pending.toList = bs₂.pending.toList := by
    apply List.ext_getElem
    · exact h_outer_len
    · intro i hi₁ _
      have hi₂ : i < bs₂.pending.toList.length := h_outer_len ▸ hi₁
      have h_get_map₁ :
          (bs₁.pending.toList.map Bridge.BridgeState.pendingProj)[i]'(by
              rw [List.length_map]; exact hi₁)
          = Bridge.BridgeState.pendingProj (bs₁.pending.toList[i]'hi₁) := List.getElem_map _
      have h_get_map₂ :
          (bs₂.pending.toList.map Bridge.BridgeState.pendingProj)[i]'(by
              rw [List.length_map]; exact hi₂)
          = Bridge.BridgeState.pendingProj (bs₂.pending.toList[i]'hi₂) := List.getElem_map _
      have h_proj_idx :
          Bridge.BridgeState.pendingProj (bs₁.pending.toList[i]'hi₁)
          = Bridge.BridgeState.pendingProj (bs₂.pending.toList[i]'hi₂) := by
        rw [← h_get_map₁, ← h_get_map₂]
        simp only [h_pairs]
      unfold Bridge.BridgeState.pendingProj at h_proj_idx
      have h_components := (Prod.mk.injEq _ _ _ _).mp h_proj_idx
      have h_id : bs₁.pending.toList[i].1 = bs₂.pending.toList[i].1 := h_components.1
      have h_bytes :
          Bridge.PendingWithdrawal.encodeAsBytes bs₁.pending.toList[i].2
        = Bridge.PendingWithdrawal.encodeAsBytes bs₂.pending.toList[i].2 := h_components.2
      have hp_mem₁ : bs₁.pending.toList[i] ∈ bs₁.pending.toList := List.getElem_mem hi₁
      have hp_mem₂ : bs₂.pending.toList[i] ∈ bs₂.pending.toList := List.getElem_mem hi₂
      have h_wd_bounds₁ := h_wd₁ _ hp_mem₁
      have h_wd_bounds₂ := h_wd₂ _ hp_mem₂
      have h_wd : bs₁.pending.toList[i].2 = bs₂.pending.toList[i].2 :=
        Bridge.PendingWithdrawal.encodeAsBytes_injective
          bs₁.pending.toList[i].2 bs₂.pending.toList[i].2
          h_wd_bounds₁.1 h_wd_bounds₁.2.1 h_wd_bounds₁.2.2.1 h_wd_bounds₁.2.2.2.1
          h_wd_bounds₁.2.2.2.2 h_wd_bounds₂.1 h_wd_bounds₂.2.1 h_wd_bounds₂.2.2.1
          h_wd_bounds₂.2.2.2.1 h_wd_bounds₂.2.2.2.2
          h_bytes
      have : (bs₁.pending.toList[i].1, bs₁.pending.toList[i].2)
           = (bs₂.pending.toList[i].1, bs₂.pending.toList[i].2) := by
        rw [h_id, h_wd]
      cases h_lhs : bs₁.pending.toList[i] with
      | mk d₁ r₁ =>
        cases h_rhs : bs₂.pending.toList[i] with
        | mk d₂ r₂ =>
          rw [h_lhs, h_rhs] at this
          exact this
  exact Std.TreeMap.equiv_iff_toList_eq.mpr h_toList

/-! ## EI.7.e: the whole bridge state -/

/-- EI.7.e: equal encodings of two bridge states mean equivalent maps and
    the same counters.  The hypotheses are EI.7.d's on `pending` and the
    counters' own bounds. -/
@[headline "EI.2–7" "Encoder injectivity ladder"]
theorem Bridge.BridgeState.encode_injective
    (bs₁ bs₂ : Bridge.BridgeState)
    (h_dep₁ : bs₁.nextDeposit < 256 ^ 8)
    (h_dep₂ : bs₂.nextDeposit < 256 ^ 8)
    (h_pend_len₁ : bs₁.pending.toList.length < 256 ^ 8)
    (h_pend_len₂ : bs₂.pending.toList.length < 256 ^ 8)
    (h_pend_id₁ : ∀ p ∈ bs₁.pending.toList, p.1 < 256 ^ 8)
    (h_pend_id₂ : ∀ p ∈ bs₂.pending.toList, p.1 < 256 ^ 8)
    (h_pend_size₁ : ∀ p ∈ bs₁.pending.toList,
                  (Bridge.PendingWithdrawal.encodeAsBytes p.2).size < 256 ^ 8)
    (h_pend_size₂ : ∀ p ∈ bs₂.pending.toList,
                  (Bridge.PendingWithdrawal.encodeAsBytes p.2).size < 256 ^ 8)
    (h_pend_wd₁ : ∀ p ∈ bs₁.pending.toList,
                  p.2.resource.toNat < 256 ^ 8 ∧
                  p.2.amount < 256 ^ 32 ∧
                  p.2.maxFee < 256 ^ 32 ∧
                  p.2.position < 256 ^ 8 ∧
                  p.2.wdId < 256 ^ 8)
    (h_pend_wd₂ : ∀ p ∈ bs₂.pending.toList,
                  p.2.resource.toNat < 256 ^ 8 ∧
                  p.2.amount < 256 ^ 32 ∧
                  p.2.maxFee < 256 ^ 32 ∧
                  p.2.position < 256 ^ 8 ∧
                  p.2.wdId < 256 ^ 8)
    (h_nxt₁ : bs₁.nextWdId < 256 ^ 8)
    (h_nxt₂ : bs₂.nextWdId < 256 ^ 8)
    (h : Bridge.BridgeState.encode bs₁ = Bridge.BridgeState.encode bs₂) :
    bs₁.nextDeposit = bs₂.nextDeposit ∧
    bs₁.pending.Equiv bs₂.pending ∧
    bs₁.nextWdId = bs₂.nextWdId := by
  unfold Bridge.BridgeState.encode at h
  simp only [List.append_assoc] at h
  -- The first counter delimits itself.
  have h_first := congrArg (Encodable.decode (T := Nat)) h
  rw [nat_roundtrip _ _ h_dep₁, nat_roundtrip _ _ h_dep₂] at h_first
  obtain ⟨h_deposit, h_suffix⟩ := Prod.mk.inj (Except.ok.inj h_first)
  -- Split the withdrawals from the counter behind them.
  rw [bridgeState_encodePending_eq_via_pendingProj,
      bridgeState_encodePending_eq_via_pendingProj] at h_suffix
  have h_pend_plen₁ : (bs₁.pending.toList.map Bridge.BridgeState.pendingProj).length < 256 ^ 8 := by
    rw [List.length_map]; exact h_pend_len₁
  have h_pend_plen₂ : (bs₂.pending.toList.map Bridge.BridgeState.pendingProj).length < 256 ^ 8 := by
    rw [List.length_map]; exact h_pend_len₂
  have h_pend_hK₁ : ∀ p ∈ bs₁.pending.toList.map Bridge.BridgeState.pendingProj,
              ∀ (rest : Stream),
                Encodable.decode (T := Nat) (Encodable.encode p.1 ++ rest) =
                  .ok (p.1, rest) := by
    intro p hp_mem rest
    obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_map.mp hp_mem
    have hp_bound : p.1 < 256 ^ 8 := by
      have h_proj : p = (q.1, Bridge.PendingWithdrawal.encodeAsBytes q.2) := by
        rw [← hq_eq]; rfl
      rw [h_proj]; exact h_pend_id₁ q hq_mem
    exact nat_roundtrip p.1 rest hp_bound
  have h_pend_hK₂ : ∀ p ∈ bs₂.pending.toList.map Bridge.BridgeState.pendingProj,
              ∀ (rest : Stream),
                Encodable.decode (T := Nat) (Encodable.encode p.1 ++ rest) =
                  .ok (p.1, rest) := by
    intro p hp_mem rest
    obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_map.mp hp_mem
    have hp_bound : p.1 < 256 ^ 8 := by
      have h_proj : p = (q.1, Bridge.PendingWithdrawal.encodeAsBytes q.2) := by
        rw [← hq_eq]; rfl
      rw [h_proj]; exact h_pend_id₂ q hq_mem
    exact nat_roundtrip p.1 rest hp_bound
  have h_pend_hV₁ : ∀ p ∈ bs₁.pending.toList.map Bridge.BridgeState.pendingProj,
              ∀ (rest : Stream),
                Encodable.decode (T := ByteArray) (Encodable.encode p.2 ++ rest) =
                  .ok (p.2, rest) := by
    intro p hp_mem rest
    obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_map.mp hp_mem
    have hp_size : p.2.size < 256 ^ 8 := by
      have h_proj : p = (q.1, Bridge.PendingWithdrawal.encodeAsBytes q.2) := by
        rw [← hq_eq]; rfl
      rw [h_proj]; exact h_pend_size₁ q hq_mem
    exact byteArray_roundtrip p.2 rest hp_size
  have h_pend_hV₂ : ∀ p ∈ bs₂.pending.toList.map Bridge.BridgeState.pendingProj,
              ∀ (rest : Stream),
                Encodable.decode (T := ByteArray) (Encodable.encode p.2 ++ rest) =
                  .ok (p.2, rest) := by
    intro p hp_mem rest
    obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_map.mp hp_mem
    have hp_size : p.2.size < 256 ^ 8 := by
      have h_proj : p = (q.1, Bridge.PendingWithdrawal.encodeAsBytes q.2) := by
        rw [← hq_eq]; rfl
      rw [h_proj]; exact h_pend_size₂ q hq_mem
    exact byteArray_roundtrip p.2 rest hp_size
  have h_split_pend :=
    encodeSortedPairs_self_delim_split
      (bs₁.pending.toList.map Bridge.BridgeState.pendingProj)
      (bs₂.pending.toList.map Bridge.BridgeState.pendingProj)
      h_pend_plen₁ h_pend_plen₂
      h_pend_hK₁ h_pend_hV₁ h_pend_hK₂ h_pend_hV₂
      _ _ h_suffix
  have h_pend_bytes : Bridge.BridgeState.encodePending bs₁
                   = Bridge.BridgeState.encodePending bs₂ := by
    rw [bridgeState_encodePending_eq_via_pendingProj,
        bridgeState_encodePending_eq_via_pendingProj]
    rw [h_split_pend.1]
  have h_pending : bs₁.pending.Equiv bs₂.pending :=
    Bridge.BridgeState.encodePending_injective bs₁ bs₂
      h_pend_len₁ h_pend_len₂ h_pend_id₁ h_pend_id₂
      h_pend_size₁ h_pend_size₂ h_pend_wd₁ h_pend_wd₂ h_pend_bytes
  exact ⟨h_deposit, h_pending,
    nat_encode_injective bs₁.nextWdId bs₂.nextWdId h_nxt₁ h_nxt₂ h_split_pend.2⟩

end Encoding
end LegalKernel
