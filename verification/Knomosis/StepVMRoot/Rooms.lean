-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Reads
import Knomosis.StepVMRoot.Swaps

/-!
Knomosis.StepVMRoot.Rooms: the write set of each room action (MV.1c). Their
fields are the ledger's own encoding, and the cells of the room and of the
proposal are made before the array.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.Encoding

variable {ctx : CallContext} {Q : Res → Prop} {m m' m₀ : Memory} {s : List U256}
  {f f₀ p : Nat} {cs : List (Option Raw)}

/-- **A cell made** where free memory began. -/
theorem Free.cell {k : Nat} (h : Free m f) (c : Raw) (ht : f + 96 < 2 ^ 64)
    (h64 : m'.wordAt 64 = (f + 96).toU256) (hc : Holds m' f c.1 c.2.1 c.2.2)
    (hs : Same m m' 96 (f - 96))
    (hP : ∀ m', Grown m m' f (f + 96) → Holds m' f c.1 c.2.1 c.2.2 → Enter prog ctx k ⟨s, m'⟩ Q) :
    Enter prog ctx k ⟨s, m'⟩ Q :=
  hP _ (h.grow ht (by omega) h64 hs) hc

/-- A cell in use stays. -/
theorem Holds.grown {q f' : Nat} {x y z : U256} (h : Holds m q x y z) (g : Grown m m' f f')
    (h1 : 96 ≤ q) (h2 : q + 96 ≤ f) : Holds m' q x y z :=
  h.same (g.same.part h1 (by omega))

/-- **One place written** with a cell that was there before. -/
theorem Making.place {k q : Nat} (h : Making m₀ f₀ m f p cs) (i : Nat) (c : Raw)
    (hi : i < cs.length) (hq : Holds m q c.1 c.2.1 c.2.2) (h1 : 128 ≤ q)
    (h2 : p + 32 + 32 * cs.length ≤ q ∨ q + 96 ≤ p) (h3 : q + 96 ≤ f)
    (h64 : m'.wordAt 64 = m.wordAt 64)
    (hw : m'.wordAt (p + 32 + 32 * i) = q.toU256)
    (hs : Same m m' 96 (p + 32 + 32 * i - 96))
    (hs' : Same m m' (p + 64 + 32 * i) (f - (p + 64 + 32 * i)))
    (hP : ∀ m', Making m₀ f₀ m' f p (cs.set i (some c)) → Enter prog ctx k ⟨s, m'⟩ Q) :
    Enter prog ctx k ⟨s, m'⟩ Q := by
  have b1 := h.cells.low
  have b2 := h.cells.high
  have b3 := h.base
  have hf := h.grown.free
  have hh {q : Nat} {x y z : U256} (g : Holds m q x y z) (h1 : 128 ≤ q)
      (h2 : p + 32 + 32 * cs.length ≤ q ∨ q + 96 ≤ p) (h3 : q + 96 ≤ f) : Holds m' q x y z := by
    rcases h2 with h2 | h2
    · exact g.same (hs'.part (by omega) (by omega))
    · exact g.same (hs.part (by omega) (by omega))
  refine hP _ ⟨⟨⟨h64.trans hf.ptr, hf.low, hf.top, (hs.wordAt (by omega) (by omega)).trans hf.zero⟩,
    h.grown.le, h.grown.same.trans (hs.part (Nat.le_refl _) (by omega))⟩,
    ⟨?_, b1, by rwa [List.length_set], fun j hj d hd => ?_⟩, b3⟩
  · rw [List.length_set]; exact (hs.wordAt (by omega) (by omega)).trans h.cells.len
  · rw [List.length_set] at hj ⊢
    by_cases hij : i = j
    · subst hij
      rw [List.getElem?_set_self hi] at hd
      obtain rfl : c = d := by simpa using hd
      exact ⟨q, hw, ⟨h1, h2⟩, h3, hh hq h1 h2 h3⟩
    · rw [List.getElem?_set_ne hij] at hd
      obtain ⟨q, a, b, e, g⟩ := h.cells.cells j hj d hd
      refine ⟨q, ?_, b, e, hh g b.1 b.2 e⟩
      rcases Nat.lt_or_ge j i with hlt | hge
      · exact (hs.wordAt (by omega) (by omega)).trans a
      · exact (hs'.wordAt (by omega) (by omega)).trans a

variable {d nextWd : U256} {xs : List UInt8} {signer poster : Nat}

/-- The two calls of the array's index around the write of a cell that is there. -/
macro "place_in" h:term "," i:num "," idx:ident "," c:term "," hq:term "=>" h':ident : tactic =>
  `(tactic| (
  have hb1 := ($h).cells.low
  have hb2 := ($h).cells.high
  simp only [List.length_set, List.length_replicate] at hb2
  try steps []
  rw [$idx:ident (by read_word; exact ($h).cells.len) $h (by simp)]
  steps [($h).at $i (by simp)]
  refine Making.place $h $i $c (by simp) $hq (by omega) (.inr (by omega)) (by omega) (by read_word)
    (by read_word) ?_ ?_ fun _ $h' => ?_
  · same_mem
  · same_mem
  rw [$idx:ident ($h').cells.len $h' (by simp)]
  steps []))

/-- What the code does first for every room action: it makes the cell of the room. -/
macro "room_first" h:term "," h0:term "," b0:term "," room:term "=>" g:ident hr:ident : tactic =>
  `(tactic| (
  have ha {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    alloc_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q') (show f + 96 < 2 ^ 64 by have := ($h).room; omega)
  have hroom := ($h).room
  have hlo := ($h).free.low
  steps_lit [lit_sub, code 40, code 41, code 42, code 146, code 147, code 148,
    readFirst_enter ($h).fields $h0 $b0, ($h).free.ptr, ha, Nat.toU256_add_toU256, low64 $b0,
    toNat_word (show f < 2 ^ 256 by omega), toNat_word (show f + 32 < 2 ^ 256 by omega),
    toNat_word (show f + 64 < 2 ^ 256 by omega)]
  refine Free.cell ($h).free (raw 15 $room 0) (by omega) (by read_word) (And.intro ?_ (And.intro ?_ ?_)) ?_
    fun _ $g $hr => ?_
  iterate 3
    · read_word
  · same_mem))

/-- What it does for every later action on a proposal: it reads the number and makes the cell. -/
macro "proposal_next" h:term "," h1:term "," b0:term "," b1:term "," g:term "," c:term "=>"
    g':ident hp:ident : tactic => `(tactic| (
  have hroom := ($h).room
  have hlo := ($h).free.low
  have ha {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    alloc_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
      (show f + 96 + 96 < 2 ^ 64 by omega)
  steps_lit [readUint_enter ($h).fields $h1 $b1, ($g).free.ptr, ha, Nat.toU256_add_toU256,
    low64' $b1, pair_word $b0 $b1, code 89,
    toNat_word (show f + 96 < 2 ^ 256 by omega), toNat_word (show f + 96 + 32 < 2 ^ 256 by omega),
    toNat_word (show f + 96 + 64 < 2 ^ 256 by omega)]
  refine Free.cell ($g).free $c (by omega) (by read_word) (And.intro ?_ (And.intro ?_ ?_)) ?_
    fun _ $g' $hp => ?_
  iterate 3
    · read_word
  · same_mem))

/-- `openRoom`. -/
theorem openRoom_writes {room : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 26
      [none, some (raw 15 room 0), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  room_first h, h0, b0, room => g hr
  refine array4 g.free (by omega) fun m1 g1 c1 => ?_
  have k0 : Making m f m1 (f + 96 + 32 + 128 * 4) (f + 96) _ :=
    ⟨g.trans hf g1, c1, by omega⟩
  place_in k0, 1, index1, (raw 15 room 0), (hr.grown g1 (by omega) (by omega)) => k1
  refine uniform2_enter hf (k1.extend hf) (by simp) h.signer (by omega) fun _ k2 => ?_
  steps []
  exact hQ _ _ _ k2 (by omega)

/-- `setRole`. -/
theorem setRole_writes {room acc : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) acc)) (b1 : acc < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 27
      [none, some (raw 15 room 0), some (raw 16 room acc), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  room_first h, h0, b0, room => g hr
  steps_lit [readUint_enter h.fields h1 b1]
  refine array5 g.free (by omega) fun m1 g1 c1 => ?_
  have k0 : Making m f m1 (f + 96 + 32 + 128 * 5) (f + 96) _ :=
    ⟨g.trans hf g1, c1, by omega⟩
  place_in k0, 1, index1, (raw 15 room 0), (hr.grown g1 (by omega) (by omega)) => k1
  cell_into k1, 2, index2, (raw 16 room acc), [low64 b0, low64 b1] => k2
  refine uniform3_enter hf (k2.extend hf) (by simp) h.signer (by omega) fun _ k3 => ?_
  steps []
  exact hQ _ _ _ k3 (by omega)

/-- `propose`. -/
theorem propose_writes {room num : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) num)) (b1 : num < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 28
      [none, some (raw 17 (room <<< 64 ||| num) 0), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  room_first h, h0, b0, room => g hr
  proposal_next h, h1, b0, b1, g, (raw 17 (room <<< 64 ||| num) 0) => g' hp
  refine array4 g'.free (by omega) fun m1 g1 c1 => ?_
  have k0 : Making m f m1 (f + 96 + 96 + 32 + 128 * 4) (f + 96 + 96) _ :=
    ⟨(g.trans hf g').trans hf g1, c1, by omega⟩
  place_in k0, 1, index1, (raw 17 (room <<< 64 ||| num) 0),
    (hp.grown g1 (by omega) (by omega)) => k1
  refine uniform2_enter hf (k1.extend hf) (by simp) h.signer (by omega) fun _ k2 => ?_
  steps []
  exact hQ _ _ _ k2 (by omega)

/-- `cancelProposal`. -/
theorem cancelProposal_writes {room num : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) num)) (b1 : num < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 30
      [none, some (raw 17 (room <<< 64 ||| num) 0), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  room_first h, h0, b0, room => g hr
  proposal_next h, h1, b0, b1, g, (raw 17 (room <<< 64 ||| num) 0) => g' hp
  refine array4 g'.free (by omega) fun m1 g1 c1 => ?_
  have k0 : Making m f m1 (f + 96 + 96 + 32 + 128 * 4) (f + 96 + 96) _ :=
    ⟨(g.trans hf g').trans hf g1, c1, by omega⟩
  place_in k0, 1, index1, (raw 17 (room <<< 64 ||| num) 0),
    (hp.grown g1 (by omega) (by omega)) => k1
  refine uniform2_enter hf (k1.extend hf) (by simp) h.signer (by omega) fun _ k2 => ?_
  steps []
  exact hQ _ _ _ k2 (by omega)

/-- `castVote`. -/
theorem castVote_writes {room num : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) num)) (b1 : num < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 29
      [none, some (raw 17 (room <<< 64 ||| num) 0), some (raw 18 (room <<< 64 ||| num) signer),
        some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  room_first h, h0, b0, room => g hr
  proposal_next h, h1, b0, b1, g, (raw 17 (room <<< 64 ||| num) 0) => g' hp
  refine array5 g'.free (by omega) fun m1 g1 c1 => ?_
  have k0 : Making m f m1 (f + 96 + 96 + 32 + 128 * 5) (f + 96 + 96) _ :=
    ⟨(g.trans hf g').trans hf g1, c1, by omega⟩
  place_in k0, 1, index1, (raw 17 (room <<< 64 ||| num) 0),
    (hp.grown g1 (by omega) (by omega)) => k1
  cell_into k1, 2, index2, (raw 18 (room <<< 64 ||| num) signer), [low64 h.signer] => k2
  refine uniform3_enter hf (k2.extend hf) (by simp) h.signer (by omega) fun _ k3 => ?_
  steps []
  exact hQ _ _ _ k3 (by omega)

/-- `enact` of an effect that is no payment. -/
theorem enactRoom_writes {room num e : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) num)) (b1 : num < 2 ^ 64)
    (h2 : Has xs 18 (Encodable.encode (T := Nat) e)) (b2 : e < 2) :
    Writes ctx m f d xs.length signer poster nextWd 31
      [none, some (raw 15 room 0), some (raw 17 (room <<< 64 ||| num) 0), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  room_first h, h0, b0, room => g hr
  proposal_next h, h1, b0, b1, g, (raw 17 (room <<< 64 ||| num) 0) => g' hp
  have he : (Nat.toU256 2).eqCheck e.toU256 = Nat.toU256 0 := by
    rw [lit_eqCheck (by omega) (by omega), ite_eq_right (by omega)]
  steps_lit [isPayout_enter h.fields h2 (by omega), he]
  refine array5 g'.free (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  place_in k0, 1, index1, (raw 15 room 0),
    ((hr.grown g' (by omega) (by omega)).grown g1 (by omega) (by omega)) => k1
  place_in k1, 2, index2, (raw 17 (room <<< 64 ||| num) 0),
    (hp.grown k1.grown (by omega) (by omega)) => k2
  refine uniform3_enter g'.free (k2.extend g'.free) (by simp) h.signer (by omega) fun _ k3 => ?_
  steps []
  exact hQ _ _ _ ⟨(g.trans hf g').trans hf k3.grown, k3.cells, by omega⟩ (by omega)

/-- The treasury's account: the room's number with the top bit set. -/
theorem treasury_top {room : Nat} (b0 : room < 2 ^ 64) :
    (Nat.toU256 1 <<< 63).or room.toU256 = (0x8000000000000000 ||| room).toU256 := by
  rw [show Nat.toU256 1 <<< 63 = Nat.toU256 0x8000000000000000 by decide +kernel]
  exact eq_word (by rw [U256.toNat_or, toNat_word (by omega), toNat_word (by omega)])

/-- The same, cut to eight bytes. -/
theorem treasury_word {room : Nat} (b0 : room < 2 ^ 64) :
    ((Nat.toU256 1 <<< 63).or room.toU256).and (Nat.toU256 1 <<< 64 - Nat.toU256 1) =
      (0x8000000000000000 ||| room).toU256 := by
  rw [treasury_top b0, low64 (Nat.or_lt_two_pow (by omega) b0)]

/-- `enact` of a payment from the room's treasury. -/
theorem enactPayout_writes {room num r acc amt : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) room)) (b0 : room < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) num)) (b1 : num < 2 ^ 64)
    (h2 : Has xs 18 (Encodable.encode (T := Nat) 2))
    (h3 : Has xs 27 (Encodable.encode (T := Nat) r)) (b3 : r < 2 ^ 64)
    (h4 : Has xs 36 (Encodable.encode (T := Nat) acc)) (b4 : acc < 2 ^ 64)
    (h5 : Has xs 45 (encodeAmount amt)) (b5 : amt < 2 ^ 256) :
    Writes ctx m f d xs.length signer poster nextWd 31
      [none, some (raw 0 r (0x8000000000000000 ||| room)), some (raw 0 r acc),
        some (raw 17 (room <<< 64 ||| num) 0), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  room_first h, h0, b0, room => g hr
  proposal_next h, h1, b0, b1, g, (raw 17 (room <<< 64 ||| num) 0) => g' hp
  steps_lit [isPayout_enter h.fields h2 (by omega), payout_enter h.fields h3 b3 h4 b4 h5 b5]
  refine array6 g'.free (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps []
  cell_into k0, 1, index1, (raw 0 r (0x8000000000000000 ||| room)), [low64 b3, treasury_word b0] => k1
  cell_into k1, 2, index2, (raw 0 r acc), [low64 b3, low64 b4] => k2
  place_in k2, 3, index3, (raw 17 (room <<< 64 ||| num) 0),
    (hp.grown k2.grown (by omega) (by omega)) => k3
  cell_into k3, 4, Making.item, (raw 1 signer 0), [low64 h.signer] => k4
  cell_into k4, 5, Making.item, (raw 13 signer 0), [low64 h.signer] => k5
  exact hQ _ _ _ ⟨(g.trans hf g').trans hf (k5.extend g'.free).grown, (k5.extend g'.free).cells,
    by omega⟩ (by omega)

end Knomosis.StepVMRoot
