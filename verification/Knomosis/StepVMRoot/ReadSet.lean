-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Deals
import Knomosis.StepVMRoot.Terms

/-!
Knomosis.StepVMRoot.ReadSet: `StepWrites.deriveReadSet`, from the deployed
bytes, names the cells that the specification says the action only reads (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence LegalKernel.Encoding

variable {ctx : Env} {Q : Res → Prop} {m m' m₀ : Memory} {s : List U256}
  {f f₀ p k : Nat} {cs : List (Option Raw)} {act d : U256} {xs : List UInt8} {signer poster : Nat}

/-- **The action in the call data at `act`**: its kind, its fields and its signer. -/
structure ActionAt (ctx : CallContext) (act : U256) (k : Nat) (d : U256) (xs : List UInt8)
    (signer : Nat) : Prop where
  /-- Its kind. -/
  kind : wordOf ctx (Nat.toU256 4 + act).toNat = k.toU256
  /-- One byte. -/
  small : k < 256
  /-- Its fields are an array of bytes. -/
  inside : InData ctx (Nat.toU256 4 + act) (act + Nat.toU256 36) 0
  /-- How many. -/
  len : lenOf ctx (Nat.toU256 4 + act) (act + Nat.toU256 36) = xs.length.toU256
  /-- Where. -/
  data : dataOf ctx (Nat.toU256 4 + act) (act + Nat.toU256 36) = d
  /-- Its signer. -/
  signer : wordOf ctx (act + Nat.toU256 68).toNat = signer.toU256

/-- The kind, read again. -/
theorem ActionAt.kind_enter {ret : U256} (h : ActionAt ctx act k d xs signer) :
    Enter prog ctx 119 ⟨(Nat.toU256 4 + act) :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨k.toU256 :: s, m⟩) := by
  have h1 := h.small
  have hb : k.toU256.and (Nat.toU256 255) = k.toU256 := eq_word (by
    rw [U256.toNat_and, toNat_word (by omega), toNat_word (by omega), show 255 = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)])
  have hz : k.toU256 - k.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 119, h.kind, hb, hz, ite_true]

/-- The fields, found again. -/
theorem ActionAt.fields_enter {ret : U256} (h : ActionAt ctx act k d xs signer) :
    Enter prog ctx 120 ⟨(Nat.toU256 4 + act) :: (act + Nat.toU256 36) :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨xs.length.toU256 :: d :: s, m⟩) := by
  rw [bytes_enter, ite_eq_left h.inside, h.len, h.data]

/-- The signer, read again. -/
theorem ActionAt.signer_enter {ret : U256} (h : ActionAt ctx act k d xs signer)
    (hs : signer < 2 ^ 64) :
    Enter prog ctx 121 ⟨(act + Nat.toU256 68) :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨signer.toU256 :: s, m⟩) := by
  have hz : signer.toU256 - signer.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 121, h.signer, low64 hs, low64' hs, hz, ite_true]

/-- **The first place of the write set** is the poster's budget cell. -/
theorem first_place {a1 a2 a3 a4 b z : U256} (hf : Free m₀ f₀)
    (h : Making m₀ f₀ m f p (none :: cs))
    (ht : f + 96 < 2 ^ 64) (hA : ActionAt ctx act k d xs signer)
    (hs : signer < 2 ^ 64) (hp : poster < 2 ^ 64)
    (hQ : ∀ m', Making m₀ f₀ m' (f + 96) p (some (raw 13 poster 0) :: cs) →
      Ends prog ctx t_0299_c1 ⟨signer.toU256 :: Nat.toU256 255 :: d :: xs.length.toU256 ::
        a1 :: a2 :: a3 :: a4 :: k.toU256 :: act :: b :: p.toU256 :: z :: s, m'⟩ Q) :
    Enter prog ctx 1 ⟨poster.toU256 :: (act + Nat.toU256 68) :: Nat.toU256 665 :: a1 :: a2 :: a3 ::
      a4 :: (act + Nat.toU256 36) :: act :: b :: p.toU256 :: z :: s, m⟩ Q := by
  steps [code 1]
  have hz : f.toU256.toNat = f := toNat_word (by omega)
  cell_into h, 0, index0, (raw 13 poster 0), [low64 hp, hz] => h1
  steps [hA.kind_enter, hA.fields_enter]
  rw [hA.signer_enter hs, then_returned]
  exact hQ _ (h1.extend hf)

/-- **The read set of kind `k`**: `deriveReadSet` makes an array of the cells `rs`. -/
def ReadsOnly (ctx : Env) (m : Memory) (f : Nat) (d : U256) (len signer k : Nat)
    (rs : List Raw) : Prop :=
  ∀ {Q : Res → Prop} {a1 a2 a3 a4 act b p z : U256} {s : List U256},
    (∀ m' p' f', Making m f m' f' p' (rs.map some) → f' ≤ f + 1024 →
      Enter prog ctx 3 ⟨a1 :: a2 :: a3 :: a4 :: p'.toU256 :: act :: b :: p :: z :: s, m'⟩ Q) →
    Ends prog ctx t_0299_c1 ⟨signer.toU256 :: Nat.toU256 255 :: d :: len.toU256 ::
      a1 :: a2 :: a3 :: a4 :: k.toU256 :: act :: b :: p :: z :: s, m⟩ Q

/-- The code reads back how long the array is. -/
macro "array_len" h:term "," p:term "," n:num : tactic => `(tactic| (
  have hp : ($p : Nat).toU256.toNat = $p := toNat_word (by omega)
  rw [hp]
  generalize hw : Memory.wordAt _ _ = w
  have hw : w = Nat.toU256 $n := by rw [← hw]; read_word; exact ($h).cells.len
  subst hw
  steps_lit [code 16]))

/-- The loop that reads the pool of a deal's terms. -/
theorem at_pool {q : St} : Ends prog ctx t_0e11_c15 q Q ↔ Enter prog ctx 168 q Q :=
  (Enter.of (show prog[168]? = some t_0e11_c15 from rfl)).symm

/-- What every kind's list begins with: the signer's key and its policy. The kind is a number, and
the array has `$n` places. -/
macro "two_reads" h:term "," signer:term "," n:num "=>" h':ident : tactic => `(tactic| (
  have hf := ($h).free
  have := ($h).room
  have hlo := hf.low
  steps_lit [code 2, code 20, code 21, code 22, code 23, code 24, code 25, code 26, pick_enter]
  refine newArray (n := $n) hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  cell_into k0, 0, index0, (raw 2 $signer 0), [low64 ($h).signer] => k1
  cell_into k1, 1, index1, (raw 3 $signer 0), [low64 ($h).signer] => $h'
  steps_lit [↓at_merge, ↓at_pool, code 12, code 13, code 14]))

/-- Most kinds read those two and no more. -/
theorem plain_reads (h : ReadyToWrite ctx m f d xs signer)
    (hk : k ∈ [0, 4, 13, 14, 15, 16, 19, 26, 27, 32, 34, 35, 36,
      38, 39, 41, 42, 47]) :
    ReadsOnly ctx m f d xs.length signer k [raw 2 signer 0, raw 3 signer 0] := fun hQ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
  · two_reads h, signer, 2 => k2
    array_len k2, f, 2
    exact hQ _ _ _ ((k2.extend h.free).extend h.free) (by omega)

/-- The enactment of an effect that is no deal reads no more either. -/
theorem enact_reads {e : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 18 (Encodable.encode (T := Nat) e)) (b0 : e < 7) (hd : e ≠ 3) :
    ReadsOnly ctx m f d xs.length signer 31 [raw 2 signer 0, raw 3 signer 0] := fun hQ => by
  have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · steps_lit [readUint18 h.fields h0 (by omega)]
    two_reads h, signer, 2 => k2
    array_len k2, f, 2
    exact hQ _ _ _ ((k2.extend h.free).extend h.free) (by omega)

/-- Buying a budget for an account reads that account's policy. -/
theorem topUp_reads {acc : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (uint64BE acc).data.toList) (b0 : acc < 2 ^ 64) (hl : 16 ≤ xs.length) :
    ReadsOnly ctx m f d xs.length signer 20 [raw 2 signer 0, raw 3 signer 0, raw 3 acc 0] :=
  fun hQ => by
  two_reads h, signer, 3 => k2
  steps [h.enough hl, field8_0 h.fields h0 b0, ite_true]
  cell_into k2, 2, index2, (raw 3 acc 0), [low64 b0] => k3
  exact hQ _ _ _ (k3.extend h.free) (by omega)

/-- An order that begins a round looks at both of the reserve's balances. -/
theorem order_reads {fr : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h1 : Has xs 8 (uint64BE fr).data.toList) (b1 : fr < 2 ^ 64) (hl : 80 ≤ xs.length) :
    ReadsOnly ctx m f d xs.length signer 33
      [raw 2 signer 0, raw 3 signer 0, raw 0 (if fr = 0 then 1 else 0) 3] := fun hQ => by
  have b2 : (if fr = 0 then 1 else 0) < 2 ^ 64 := by split <;> omega
  two_reads h, signer, 3 => k2
  steps [h.enough hl, field8_8 h.fields h1 b1, paidIn_enter b1, ite_true]
  cell_into k2, 2, index2, (raw 0 (if fr = 0 then 1 else 0) 3), [low64 b2] => k3
  exact hQ _ _ _ (k3.extend h.free) (by omega)

/-- The room's cell goes into the last place, `$i`. -/
macro "room_last" h:term "," p:term "," i:num "," room:term "," b0:term "=>" h':ident : tactic => `(tactic| (
  have hb1 := ($h).cells.low
  have hb2 := ($h).cells.high
  have hb3 : _ = _ := ($h).nat (by omega) 0 (by omega)
  simp only [List.length_set, List.length_replicate] at hb2
  have hp : ($p : Nat).toU256.toNat = $p := toNat_word (by omega)
  steps [wordAt_extend, ($h).grown.free.ptr, ($h).alloc (by omega), Nat.toU256_add_toU256, hb3, hp,
    ($h).nat (by omega) 32 (by omega), ($h).nat (by omega) 64 (by omega), low64 $b0]
  generalize hw : Memory.wordAt _ _ = w
  have hw : w = Nat.toU256 ($i + 1) := by rw [← hw]; read_word; exact ($h).cells.len
  subst hw
  steps_lit [show Nat.toU256 ($i + 1) + ~~~ Nat.toU256 0 = Nat.toU256 $i by decide +kernel]
  rw [Making.item (by read_word; exact ($h).cells.len) $h (by simp)]
  steps [($h).at $i (by simp)]
  put_cell $h, $i, (raw 15 $room 0) => $h'
  rw [Making.item ($h').cells.len $h' (by simp)]))

/-- A proposal is read with its room and the signer's role in it. -/
theorem propose_reads {room : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64) :
    ReadsOnly ctx m f d xs.length signer 28
      [raw 2 signer 0, raw 3 signer 0, raw 16 room signer, raw 15 room 0] := fun hQ => by
  two_reads h, signer, 4 => k2
  steps_lit [readFirst_enter h.fields h0 b0]
  cell_into k2, 2, index2, (raw 16 room signer), [low64 b0, low64 h.signer] => k3
  steps_lit [code 13]
  room_last k3, f, 3, room, b0 => k4
  steps [code 167]
  exact hQ _ _ _ (k4.extend h.free) (by omega)

/-- A vote reads the signer's role. -/
theorem castVote_reads {room : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64) :
    ReadsOnly ctx m f d xs.length signer 29
      [raw 2 signer 0, raw 3 signer 0, raw 16 room signer] := fun hQ => by
  two_reads h, signer, 3 => k2
  steps_lit [readFirst_enter h.fields h0 b0]
  cell_into k2, 2, index2, (raw 16 room signer), [low64 b0, low64 h.signer] => k3
  steps_lit [code 13]
  exact hQ _ _ _ (k3.extend h.free) (by omega)

/-- A cancellation reads the room. -/
theorem cancel_reads {room : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64) :
    ReadsOnly ctx m f d xs.length signer 30
      [raw 2 signer 0, raw 3 signer 0, raw 15 room 0] := fun hQ => by
  two_reads h, signer, 3 => k2
  steps_lit [readFirst_enter h.fields h0 b0]
  room_last k2, f, 2, room, b0 => k3
  steps [code 167]
  exact hQ _ _ _ (k3.extend h.free) (by omega)

/-- The terms stand in the fields from here on. -/
macro "terms_at" h:term "," o:num "=>" hg:ident hz:ident hsub:ident hd:ident : tactic => `(tactic| (
  have hs := ($h).fields.short
  have hh := ($h).fields.high
  have $hg : (Nat.toU256 $o).gtCheck xs.length.toU256 = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have $hz : xs.length.toU256.gtCheck xs.length.toU256 = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (Nat.le_refl _)
  have $hsub : xs.length.toU256 - Nat.toU256 $o = (xs.drop $o).length.toU256 := eq_word (by
    rw [U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq, List.length_drop]; omega)
  have $hd : Nat.toU256 $o + d = d + Nat.toU256 $o :=
    U256.toNat_inj _ _ (by rw [U256.toNat_add, U256.toNat_add, Nat.add_comm])))

/-- A new deal reads the pool that its terms name. -/
theorem openDeal_reads {pool : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 86 (Encodable.encode (T := Nat) pool)) (b0 : pool < 2 ^ 64) :
    ReadsOnly ctx m f d xs.length signer 37
      [raw 2 signer 0, raw 3 signer 0, raw 22 pool 0] := fun hQ => by
  have hl := (gather_uint h.fields h0 b0).2.2
  terms_at h, 9 => hg hz hsub hd
  obtain ⟨g1, g2, g3⟩ :=
    gather_uint (h.fields.drop (o := 9) (by omega)) (Has.drop (o := 9) (k := 77) h0) b0
  obtain ⟨r1, r2, r3, r4, r5⟩ := (h.fields.drop (o := 9) (by omega)).fitsAt g3
  simp only [Nat.reduceAdd] at r2 r4 r5
  two_reads h, signer, 3 => k2
  steps_lit [code 15, hg, hz, hsub, hd, r1, r2, r3, r4, r5, g2, ↓at_pool]
  refine (gather168 8 0 rfl).2 ?_
  steps [code 168, last_turn, ↓reduceIte, and_comm' (Nat.toU256 1 <<< 64 - Nat.toU256 1), g1]
  cell_into k2, 2, index2, (raw 22 pool 0), [low64 b0] => k3
  exact hQ _ _ _ (k3.extend h.free) (by omega)

/-- And so does the enactment of one. -/
theorem enactDeal_reads {pool : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h1 : Has xs 18 (Encodable.encode (T := Nat) 3))
    (h0 : Has xs 104 (Encodable.encode (T := Nat) pool)) (b0 : pool < 2 ^ 64) :
    ReadsOnly ctx m f d xs.length signer 31
      [raw 2 signer 0, raw 3 signer 0, raw 22 pool 0] := fun hQ => by
  have hl := (gather_uint h.fields h0 b0).2.2
  terms_at h, 27 => hg hz hsub hd
  obtain ⟨g1, g2, g3⟩ :=
    gather_uint (h.fields.drop (o := 27) (by omega)) (Has.drop (o := 27) (k := 77) h0) b0
  obtain ⟨r1, r2, r3, r4, r5⟩ := (h.fields.drop (o := 27) (by omega)).fitsAt g3
  simp only [Nat.reduceAdd] at r2 r4 r5
  steps_lit [readUint18 h.fields h1 (by omega), low64 (show 3 < 2 ^ 64 by omega)]
  two_reads h, signer, 3 => k2
  steps_lit [code 15, hg, hz, hsub, hd, r1, r2, r3, r4, r5, g2]
  refine (gather168 8 0 rfl).2 ?_
  steps [code 168, last_turn, ↓reduceIte, and_comm' (Nat.toU256 1 <<< 64 - Nat.toU256 1), g1]
  cell_into k2, 2, index2, (raw 22 pool 0), [low64 b0] => k3
  exact hQ _ _ _ (k3.extend h.free) (by omega)

/-- A ballot reads its juror's place in the pool. -/
theorem ballot_reads {pool place : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 18 (Encodable.encode (T := Nat) pool)) (b0 : pool < 2 ^ 64)
    (h1 : Has xs 45 (Encodable.encode (T := Nat) place)) (b1 : place < 2 ^ 64) :
    ReadsOnly ctx m f d xs.length signer 40
      [raw 2 signer 0, raw 3 signer 0, raw 23 (pool <<< 64 ||| place) 0] := fun hQ => by
  obtain ⟨g1, g2, g3⟩ := gather_uint h.fields h1 b1
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.fields.fitsAt g3
  have at_place {q : St} {Q : Res → Prop} : Ends prog ctx t_0d35_c12 q Q ↔ Enter prog ctx 166 q Q :=
    (Enter.of (show prog[166]? = some t_0d35_c12 from rfl)).symm
  simp only [Nat.reduceAdd] at r2 r4 r5
  two_reads h, signer, 3 => k2
  steps_lit [readUint18 h.fields h0 b0, r1, r2, r3, r4, r5, g2, ↓at_place]
  refine (gather166 8 0 rfl).2 ?_
  steps [code 166, last_turn, ↓reduceIte, g1]
  cell_into k2, 2, index2, (raw 23 (pool <<< 64 ||| place) 0),
    [low64 b1, low8 (show 23 < 256 by decide), pair_word b0 b1] => k3
  exact hQ _ _ _ (k3.extend h.free) (by omega)

/-- An agent's payment reads the agent. -/
theorem agentPay_reads {room : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64) :
    ReadsOnly ctx m f d xs.length signer 43
      [raw 2 signer 0, raw 3 signer 0, raw 27 room 0] := fun hQ => by
  two_reads h, signer, 3 => k2
  array_len k2, f, 3
  steps_lit [code 19, code 17, code 18, readFirst_enter h.fields h0 b0]
  cell_into k2, 2, index2, (raw 27 room 0), [low64 b0, low64 (show 0 < 2 ^ 64 by decide), low8 (show 27 < 256 by decide)] => k3
  steps [code 16]
  exact hQ _ _ _ (k3.extend h.free) (by omega)

/-- An agent's trade is an order. -/
theorem agentTrade_reads {fr : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h1 : Has xs 18 (Encodable.encode (T := Nat) fr)) (b1 : fr < 2 ^ 64) :
    ReadsOnly ctx m f d xs.length signer 44
      [raw 2 signer 0, raw 3 signer 0, raw 0 (if fr = 0 then 1 else 0) 3] := fun hQ => by
  have b2 : (if fr = 0 then 1 else 0) < 2 ^ 64 := by split <;> omega
  two_reads h, signer, 3 => k2
  steps_lit [readUint18 h.fields h1 b1, paidIn_enter b1]
  cell_into k2, 2, index2, (raw 0 (if fr = 0 then 1 else 0) 3), [low64 b2] => k3
  exact hQ _ _ _ (k3.extend h.free) (by omega)

/-- Pausing an agent reads the room, which names its steward. -/
theorem agentPause_reads {room : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64) :
    ReadsOnly ctx m f d xs.length signer 45
      [raw 2 signer 0, raw 3 signer 0, raw 15 room 0] := fun hQ => by
  two_reads h, signer, 3 => k2
  array_len k2, f, 3
  steps_lit [code 19, code 17, code 18, readFirst_enter h.fields h0 b0]
  cell_into k2, 2, index2, (raw 15 room 0), [low64 b0, low64 (show 0 < 2 ^ 64 by decide), low8 (show 15 < 256 by decide)] => k3
  steps [code 16]
  exact hQ _ _ _ (k3.extend h.free) (by omega)

/-- A share reads its member's role. -/
theorem share_reads {room acc : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) acc)) (b1 : acc < 2 ^ 64) :
    ReadsOnly ctx m f d xs.length signer 46
      [raw 2 signer 0, raw 3 signer 0, raw 16 room acc] := fun hQ => by
  two_reads h, signer, 3 => k2
  array_len k2, f, 3
  steps_lit [code 19, code 17, code 18, readFirst_enter h.fields h0 b0, readUint9 h.fields h1 b1]
  cell_into k2, 2, index2, (raw 16 room acc),
    [low64 b0, low64 b1, low8 (show 16 < 256 by decide)] => k3
  steps [code 16]
  exact hQ _ _ _ (k3.extend h.free) (by omega)

end Knomosis.StepVMRoot
