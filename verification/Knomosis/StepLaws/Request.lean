-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Entry
import Knomosis.StepLaws.Pools
import Knomosis.StepLaws.RoomDeal
import Knomosis.StepVMRoot.Before

/-!
Knomosis.StepLaws.Request: what an order, a settlement or the trade of a
room's agent asks of the pool, as `KnomosisStepLaws` writes it in memory
(MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws
open Knomosis.StepVMRoot hiding prog code
open LegalKernel LegalKernel.Encoding LegalKernel.Governance LegalKernel.FaultProof.StepVMCoherence

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f q : Nat} {xs : Bytes}

/-- **An order or a settlement**: the round, what the order pays in, whose it is, what it pays in or is paid, and the least it accepts. -/
structure Request where
  /-- The round. -/
  number : Nat
  /-- What the order pays in. -/
  source : Nat
  /-- Whose it is. -/
  account : Nat
  /-- How much. -/
  amount : Nat
  /-- The least it accepts. -/
  least : Nat

/-- **It is in memory**, at `q`. -/
structure RequestAt (m : Memory) (q : Nat) (R : Request) : Prop where
  /-- The round. -/
  number : m.wordAt q = R.number.toU256
  /-- What the order pays in. -/
  source : m.wordAt (q + 32) = R.source.toU256
  /-- Whose it is. -/
  account : m.wordAt (q + 64) = R.account.toU256
  /-- How much. -/
  amount : m.wordAt (q + 96) = R.amount.toU256
  /-- The least it accepts. -/
  least : m.wordAt (q + 128) = R.least.toU256

/-- It stays when memory does. -/
theorem RequestAt.same {R : Request} (h : RequestAt m q R) (hs : Same m m' q 160) : RequestAt m' q R :=
  ⟨(hs.wordAt (by omega) (by omega)).trans h.number, (hs.wordAt (by omega) (by omega)).trans h.source, (hs.wordAt (by omega) (by omega)).trans h.account,
    (hs.wordAt (by omega) (by omega)).trans h.amount, (hs.wordAt (by omega) (by omega)).trans h.least⟩

/-- **The fields of an order.** -/
structure OrderFields (xs : Bytes) (number source paid least : Nat) : Prop where
  /-- The round. -/
  number : Has xs 0 (uint64BE number).data.toList
  /-- What it pays in. -/
  source : Has xs 8 (uint64BE source).data.toList
  /-- How much. -/
  paid : Has xs 16 (uint256BE paid).data.toList
  /-- The least it accepts. -/
  least : Has xs 48 (uint256BE least).data.toList
  /-- There is no more. -/
  size : xs.length = 80

/-- **The fields of a settlement.** -/
structure SettleFields (xs : Bytes) (number source account out : Nat) : Prop where
  /-- The round. -/
  number : Has xs 0 (uint64BE number).data.toList
  /-- What the order paid in. -/
  source : Has xs 8 (uint64BE source).data.toList
  /-- Whose it is. -/
  account : Has xs 16 (uint64BE account).data.toList
  /-- What it is paid. -/
  out : Has xs 24 (uint256BE out).data.toList
  /-- There is no more. -/
  size : xs.length = 56

/-- **Room for a request.** -/
theorem five_enter (hp : f + 160 < 2 ^ 64) :
    Enter prog ctx 320 ⟨f.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨s, m.write 64 (f + 160).toU256.toBytes⟩) := by
  have e : f.toU256 + Nat.toU256 160 = (f + 160).toU256 := Nat.toU256_add_toU256 ..
  have hw : Nat.toU256 1 <<< 64 - Nat.toU256 1 = Nat.toU256 (2 ^ 64 - 1) := by decide +kernel
  have h1 : (f + 160).toU256.gtCheck (Nat.toU256 (2 ^ 64 - 1)) = 0 := by rw [gt_zero (by omega) (by omega)]; omega
  have h2 : (f + 160).toU256.ltCheck f.toU256 = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  have h3 : (0 : U256).or 0 = 0 := by decide +kernel
  steps_mem [code 320, e, hw, h1, h2, h3, ite_true]

/-- **What `_request` leaves**: the request `R` in new memory. -/
def Requests (ctx : Env) (k : Nat) (xs : Bytes) (signer q : Nat) (m : Memory) (f : Nat) (R : Request) : Prop :=
  ∀ (ret : U256) (s : List U256) (Q : Res → Prop), (∀ M p f', Grown m M f f' → f ≤ p → p + 160 ≤ f' → f' ≤ f + 320 → RequestAt M p R → Q (.returned ⟨p.toU256 :: s, M⟩)) →
    Enter prog ctx 208 ⟨k.toU256 :: Nat.toU256 420 :: xs.length.toU256 :: q.toU256 :: signer.toU256 :: ret :: s, m⟩ Q

set_option maxRecDepth 8000 in
/-- **An empty request**, and whether it is the trade of a room's agent. -/
theorem blank_enter {k signer : Nat} (hk : k < 256) (hf : Free m f) (hff : f + 160 < 2 ^ 64)
    (fields : k ≠ 44 → ∀ M, Grown m M f (f + 160) → RequestAt M f ⟨0, 0, 0, 0, 0⟩ → Ends prog ctx t_0b39_c208
      ⟨q.toU256 :: k.toU256 :: signer.toU256 :: xs.length.toU256 :: Nat.toU256 420 :: ret :: f.toU256 :: s, M⟩ Q)
    (words : k = 44 → ∀ M, Grown m M f (f + 160) → RequestAt M f ⟨0, 0, 0, 0, 0⟩ → Ends prog ctx t_0c5d_c208
      ⟨q.toU256 :: k.toU256 :: signer.toU256 :: xs.length.toU256 :: Nat.toU256 420 :: ret :: f.toU256 :: s, M⟩ Q) :
    Enter prog ctx 208 ⟨k.toU256 :: Nat.toU256 420 :: xs.length.toU256 :: q.toU256 :: signer.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  obtain ⟨T1, h1⟩ : ∃ T, T = t_0b39_c208 := ⟨_, rfl⟩
  obtain ⟨T2, h2⟩ : ∃ T, T = t_0c5d_c208 := ⟨_, rfl⟩
  rw [← h1] at fields
  rw [← h2] at words
  have hb : (Nat.toU256 255).and k.toU256 = k.toU256 := kind_byte hk
  have hb' : k.toU256.and (Nat.toU256 255) = k.toU256 := kind_byte' hk
  refine (code 208).2 ?_
  steps_mem [← h1, ← h2, hf.ptr, five_enter hff, hb, hb']
  have z : (Nat.toU256 (if k = 44 then 1 else 0) = 0) ↔ k ≠ 44 := by split <;> simp_all <;> decide +kernel
  simp only [z]
  split
  · next h =>
    refine fields h _ ?_ ?_
    · exact ⟨⟨by simp (disch := omega) only [wordAt_other, wordAt_same], by omega, hff, by simp (disch := omega) only [wordAt_other, wordAt_extend, hf.zero]⟩, by omega, by unwritten⟩
    · constructor <;> simp (disch := omega) only [wordAt_other, wordAt_same]
  · next h =>
    refine words (not_not.1 h) _ ?_ ?_
    · exact ⟨⟨by simp (disch := omega) only [wordAt_other, wordAt_same], by omega, hff, by simp (disch := omega) only [wordAt_other, wordAt_extend, hf.zero]⟩, by omega, by unwritten⟩
    · constructor <;> simp (disch := omega) only [wordAt_other, wordAt_same]

/-- A request that is written over an empty one. -/
theorem grown_within {M M' : Memory} {f' : Nat} (g : Grown m M f f') (hf : 128 ≤ f) (hs : Same M M' 64 (f - 64)) : Grown m M' f f' :=
  ⟨⟨(hs.wordAt (by omega) (by omega)).trans g.free.ptr, g.free.low, g.free.top, (hs.wordAt (by omega) (by omega)).trans g.free.zero⟩, g.le,
    g.same.trans (hs.part (by omega) (by omega))⟩

set_option maxRecDepth 8000 in
/-- **An order.** -/
theorem request_order {number source paid least signer : Nat} (hx : BytesIn ctx (Nat.toU256 420) xs) (F : OrderFields xs number source paid least)
    (hn : number < 2 ^ 64) (hs : source < 2 ^ 64) (hg : signer < 2 ^ 64) (hp : paid < 2 ^ 256) (hl : least < 2 ^ 256) (hf : Free m f) (hff : f + 160 < 2 ^ 64) :
    Requests ctx 33 xs signer q m f ⟨number, source, signer, paid, least⟩ := by
  intro ret s Q hQ
  refine blank_enter (by decide) hf hff (fun _ M g R => ?_) (fun h => absurd h (by decide))
  have h0 := hf.low
  have hz := F.size
  have w0 := top_field hx F.number hn
  have w8 := top_field hx F.source hs
  have w16 := word_field hx F.paid hp
  have w48 := word_field hx F.least hl
  rw [toNat_word (by omega)] at w0 w8 w16 w48
  have g1 : (Nat.toU256 8).gtCheck (Nat.toU256 80) = 0 := by decide +kernel
  have g2 : (Nat.toU256 16).gtCheck (Nat.toU256 80) = 0 := by decide +kernel
  have g3 : (Nat.toU256 48).gtCheck (Nat.toU256 80) = 0 := by decide +kernel
  have g4 : (Nat.toU256 80).gtCheck (Nat.toU256 80) = 0 := by decide +kernel
  have g5 : (Nat.toU256 48 - Nat.toU256 16).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  have g6 : (Nat.toU256 16).gtCheck (Nat.toU256 48) = 0 := by decide +kernel
  have b : (Nat.toU256 16).and (Nat.toU256 255) = Nat.toU256 16 := by decide +kernel
  have b' : (Nat.toU256 255).and (Nat.toU256 16) = Nat.toU256 16 := by decide +kernel
  have b1 : (Nat.toU256 33).and (Nat.toU256 255) = Nat.toU256 33 := by decide +kernel
  have b2 : (Nat.toU256 255).and (Nat.toU256 33) = Nat.toU256 33 := by decide +kernel
  steps_mem [hz, w0, w8, w16, w48, low64 hn, low64' hn, low64 hs, low64' hs, low64 hg, low64' hg, g1, g2, g3, g4, g5, g6, b, b', b1, b2, ↓reduceIte, code 17, code 18, code 19, code 20]
  refine hQ _ f (f + 160) (grown_within g h0 (by unwritten)) (Nat.le_refl _) (Nat.le_refl _) (by omega) ?_
  constructor <;> simp (disch := omega) only [wordAt_other, wordAt_same]

set_option maxRecDepth 8000 in
/-- **A settlement.** -/
theorem request_settle {number source account out signer : Nat} (hx : BytesIn ctx (Nat.toU256 420) xs) (F : SettleFields xs number source account out)
    (hn : number < 2 ^ 64) (hs : source < 2 ^ 64) (hg : account < 2 ^ 64) (hp : out < 2 ^ 256) (hf : Free m f) (hff : f + 160 < 2 ^ 64) :
    Requests ctx 34 xs signer q m f ⟨number, source, account, out, 0⟩ := by
  intro ret s Q hQ
  refine blank_enter (by decide) hf hff (fun _ M g R => ?_) (fun h => absurd h (by decide))
  have h0 := hf.low
  have hz := F.size
  have w0 := top_field hx F.number hn
  have w8 := top_field hx F.source hs
  have w16 := top_field hx F.account hg
  have w24 := word_field hx F.out hp
  rw [toNat_word (by omega)] at w0 w8 w16 w24
  have g1 : (Nat.toU256 8).gtCheck (Nat.toU256 56) = 0 := by decide +kernel
  have g2 : (Nat.toU256 16).gtCheck (Nat.toU256 56) = 0 := by decide +kernel
  have g3 : (Nat.toU256 24).gtCheck (Nat.toU256 56) = 0 := by decide +kernel
  have g4 : (Nat.toU256 56).gtCheck (Nat.toU256 56) = 0 := by decide +kernel
  have g5 : (Nat.toU256 56 - Nat.toU256 24).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  steps_mem [hz, w0, w8, w16, w24, low64 hn, low64' hn, low64 hs, low64' hs, low64 hg, low64' hg, g1, g2, g3, g4, g5, ↓reduceIte, code 17, code 18, code 19, code 20]
  refine hQ _ f (f + 160) (grown_within g h0 (by unwritten)) (Nat.le_refl _) (Nat.le_refl _) (by omega) ?_
  constructor <;> simp (disch := omega) only [wordAt_other, wordAt_same]
  exact R.least

/-- **The fields of a trade.** -/
def tradeFields (room number : RoomId) (source : ResourceId) (paid least : Nat) : List Field :=
  [.num room.toNat, .num number.toNat, .num source.toNat, .amount paid, .amount least]

/-- The letters name one list of fields. -/
theorem Fielded.inj {cs : List UInt8} : ∀ {off : Nat} {fs gs : List Field}, Fielded xs off cs fs → Fielded xs off cs gs → fs = gs := by
  induction cs with
  | nil => exact fun h h' => (List.map_eq_nil_iff.1 h.1).trans (List.map_eq_nil_iff.1 h'.1).symm
  | cons c cs ih =>
    intro off fs gs h h'
    obtain ⟨a, as, h1, h2, rfl⟩ := fielded_cons h
    obtain ⟨b, bs, h3, h4, rfl⟩ := fielded_cons h'
    obtain rfl := h1.inj h3
    rw [ih h2 h4]

set_option maxRecDepth 8000 in
/-- **A trade of a room's agent**, for the treasury. -/
theorem request_trade {room number : RoomId} {source : ResourceId} {paid least signer : Nat} (F : Fielded xs 0 (actionText 44) (tradeFields room number source paid least))
    (W : TradeWords 44 xs m q f) (hf : Free m f) (hff : f + 320 < 2 ^ 64) :
    Requests ctx 44 xs signer q m f ⟨number.toNat, source.toNat, (treasuryOf room).toNat, paid, least⟩ := by
  intro ret s Q hQ
  refine blank_enter (by decide) hf (by omega) (fun h => absurd rfl h) (fun _ M g R => ?_)
  obtain ⟨fs, h1, h2, h3, h4, h5⟩ := W rfl
  obtain rfl := h1.inj F
  have h0 := hf.low
  simp only [tradeFields, List.length_cons, List.length_nil] at h3 h5
  have s1 := g.same
  have w0 := h2 0 _ rfl
  have w1 := h2 1 _ rfl
  have w2 := h2 2 _ rfl
  have w3 := h2 3 _ rfl
  have w4 := h2 4 _ rfl
  rw [← s1.wordAt (by omega) (by omega)] at h3 w0 w1 w2 w3 w4
  have ptr := g.free.ptr
  have tr : room.toNat.toU256.or (Nat.toU256 1 <<< 63) = (treasuryOf room).toNat.toU256 :=
    (U256.toNat_inj _ _ (by rw [U256.toNat_or, U256.toNat_or, Nat.or_comm])).trans (treasury_word room)
  steps_mem [h3, ptr, five_enter (show f + 160 + 160 < 2 ^ 64 by omega), w0, w1, w2, w3, w4, low64 (UInt64.toNat_lt _), low64' (UInt64.toNat_lt _), tr]
  refine hQ _ (f + 160) (f + 320) (g.trans hf ⟨⟨?_, by omega, hff, ?_⟩, by omega, by unwritten⟩) (by omega) (Nat.le_refl _) (Nat.le_refl _) ?_
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · simp (disch := omega) only [wordAt_other, wordAt_extend, g.free.zero]
  · constructor <;> simp (disch := omega) only [wordAt_other, wordAt_same]

/-- The fields of a trade are its encoding, and the ledger can hold them. -/
theorem trade_readable {room number : RoomId} {source : ResourceId} {paid least : Nat} (hx : xs = Codec.agentAction.encodeFields (.trade room number source paid least))
    (hp : paid < 2 ^ 256) (hl : least < 2 ^ 256) :
    Fielded xs 0 (actionText 44) (tradeFields room number source paid least) ∧ Readable 44 xs True := by
  have F : Fielded xs 0 (actionText 44) (tradeFields room number source paid least) := fielded_iff.2 ⟨rfl, by
      simp only [tradeFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, hp, hl⟩,
    hx.trans (by simp only [tradeFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl)⟩
  exact ⟨F, by decide, ⟨0, by decide, fun h => absurd h (by decide), _, F⟩, fun h hQ => fits_else (by decide) (by decide) (by decide) h hQ fun h => absurd h (by decide)⟩

end Knomosis.StepLaws
