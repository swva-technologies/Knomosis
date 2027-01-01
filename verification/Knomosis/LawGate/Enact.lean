-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.LawGate.Run

/-!
Knomosis.LawGate.Enact: what a room's vote may add to it, its agent, a budget and a payment to all members, in
`KnomosisLawGate` (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel LegalKernel.Encoding LegalKernel.Authority LegalKernel.Agents LegalKernel.Governance LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret d : U256} {f W n : Nat}
  {P R : Nat → Nat} {v : Nat → Bytes} {gs : Nat → List Field} {xs : Bytes}

gather_loop 32 102 gather_amount
gather_loop 8 103 gather_window

/-- The loop over the bytes of the effect's kind, which keeps its count last. -/
theorem gather_kind {w : U256} (k : Nat) : ∀ i, i + k = 8 →
    (Enter prog ctx 104 ⟨w :: gather w i :: i.toU256 :: s, m⟩ Q ↔ Enter prog ctx 104 ⟨w :: gather w 8 :: Nat.toU256 8 :: s, m⟩ Q) := by
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = 8 := by omega
    exact Iff.rfl
  | succ k ih =>
    intro i hi
    rw [← ih (i + 1) (by omega), gather, code 104]
    generalize gather w i = g
    have hlt : ¬ i.toU256.ltCheck (Nat.toU256 8) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
      rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
    steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)]

/-- Past the call data there are only zeros. -/
theorem past_data {o : Nat} (h : ctx.calldata.length ≤ o) (k : Nat) : ctx.calldata.sliceD o k 0 = List.replicate k 0 := by
  rw [sliceD_eq_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_replicate, List.getD_eq_default _ _ (by omega)]

/-- A number of the effect, where the compiler reads it. -/
theorem effect_number {D o k n : Nat} {t : UInt8} (h : BytesIn ctx D.toU256 xs) (hD : D < 2 ^ 256) (ht : Tagged xs o t k n) (hk : k ≤ 32) :
    wordOf ctx (D + o) >>> 248 = t.toNat.toU256 ∧ gather (wordOf ctx (D + (o + 1))) k = n.toU256 := by
  obtain ⟨-, -, h1, h2, -⟩ := ht.seen h hk
  have hs := h.short
  have hh := h.high
  have hl := ht.2.length (by simp)
  rw [List.length_cons] at hl
  rw [toNat_word hD] at hh
  rw [Nat.toU256_add_toU256, toNat_word (by omega)] at h1 h2
  exact ⟨h1, h2⟩

/-- A read of what is not written, past the write. -/
theorem read_past {a b k : Nat} {zs : Bytes} (h : a + zs.length ≤ b) : ((m.write a zs).read b k).1 = (m.read b k).1 := by
  rw [Memory.read_eq_map, Memory.read_eq_map]
  exact List.map_congr_left fun i hi => Memory.byteAt_write_of_ge (by omega)

/-- No more than what there is. -/
theorem within {a b : Nat} (h : a ≤ b) (hb : b < 2 ^ 256) : a.toU256.gtCheck b.toU256 = 0 := (gt_zero (by omega) hb).2 (by omega)

set_option maxRecDepth 8000 in
/-- **The effect's kind is read.** -/
theorem kind_enter {D e turn : Nat} (h : BytesIn ctx D.toU256 xs) (hD : D < 2 ^ 32) (he : Tagged xs 18 0 8 e)
    (hQ : Enter prog ctx 104 ⟨wordOf ctx (D + 19) :: e.toU256 :: Nat.toU256 8 :: turn.toU256 :: (xs.length - 18).toU256 :: W.toU256 :: (D + 18).toU256 ::
      Nat.toU256 128 :: D.toU256 :: xs.length.toU256 :: ret :: s, m⟩ Q) :
    Enter prog ctx 62 ⟨Nat.toU256 128 :: W.toU256 :: D.toU256 :: xs.length.toU256 :: turn.toU256 :: ret :: s, m⟩ Q := by
  have at104 {q : St} : Ends prog ctx t_0b09_c62 q Q ↔ Enter prog ctx 104 q Q := (Enter.of (show prog[104]? = some t_0b09_c62 from rfl)).symm
  have hs := h.short
  have hh := h.high
  rw [toNat_word (by omega)] at hh
  have hl := he.2.length (by simp)
  rw [List.length_cons, natToBytesLE_length] at hl
  obtain ⟨w1, g1⟩ := effect_number h (by omega) he (by omega)
  have sub {a k : Nat} (ha : k < a) (h : a < 2 ^ 256) : a.toU256 + ~~~ Nat.toU256 k = (a - (k + 1)).toU256 := sub_lit ha h
  have c2 : (xs.length - 18).toU256.eqCheck 0 = 0 := by rw [yes_zero (by omega), yes_isnt (by omega)]; decide
  have z0 : Nat.toU256 (UInt8.toNat 0) = 0 := rfl
  steps_mem [code 62, ↓at104, sub, w1, within, c2, z0]
  refine (gather_kind 8 0 rfl).2 ?_
  rw [show gather (Bytes.toU256 (List.sliceD ctx.calldata (D + 19) 32 0)) 8 = e.toU256 from g1]
  exact hQ

/-- **Nine zeros**, which is how the compiler has the number 0. -/
theorem zeros_made (F : Free m f) (hf : f + 64 < 2 ^ 64) :
    ∃ M, M = (((m.extend 64 32).write 64 (f + 64).toU256.toBytes).write f (Nat.toU256 9).toBytes).write (f + 32) (List.replicate 32 0) ∧
      Grown m M f (f + 64) ∧ Held M (f + 64) f (List.replicate 9 0) := by
  have h0 := F.low
  have hz : (List.replicate 32 (0 : UInt8)).length = 32 := rfl
  refine ⟨_, rfl, ⟨⟨?_, by omega, hf, ?_⟩, by omega, by unwritten⟩, ⟨?_, fun i hi => ?_⟩, by omega, by simp⟩
  · rw [wordAt_below (by omega), wordAt_other (by omega), wordAt_same rfl]
  · rw [wordAt_below (by omega), wordAt_other (by omega), wordAt_other (by omega), wordAt_extend]; exact F.zero
  · rw [wordAt_below (by omega), wordAt_same rfl]; rfl
  · rw [List.length_replicate] at hi
    rw [Memory.byteAt_write_in (by omega) (by omega), Nat.add_sub_cancel_left, List.getD_replicate _ hi, List.getD_replicate _ (by omega)]

/-- A string stays when a number in it is replaced. -/
theorem _root_.Knomosis.StepVMRoot.Held.number {p x k n : Nat} {w : U256} {A B : Bytes} (h : Held m f p (A ++ (num n ++ B))) (hk : k < 2 ^ 64)
    (hx : x = p + A.length + 33) (hw : m.wordAt x = w) :
    Held (m.write x ((reverse k.toU256).or ((Nat.toU256 1 <<< 192 - Nat.toU256 1).and w)).toBytes) f p (A ++ (num k ++ B)) := by
  subst hx hw
  refine ⟨str_put h.str (puts_write hk), h.low, ?_⟩
  have := h.high
  simp only [List.length_append, num_length] at this ⊢
  exact this

/-- So does what was there before the string. -/
theorem _root_.Knomosis.StepVMRoot.Grown.write {M : Memory} {f' x : Nat} {zs : Bytes} (g : Grown m M f f') (hx : f ≤ x) (hf : 128 ≤ f) : Grown m (M.write x zs) f f' :=
  ⟨⟨(wordAt_below (by omega)).trans g.free.ptr, g.free.low, g.free.top, (wordAt_below (by omega)).trans g.free.zero⟩, g.le,
    fun j h1 h2 => (Memory.byteAt_write_of_lt (by omega)).trans (g.same j h1 h2)⟩

/-- The bytes of an agent, by what sets them. -/
theorem agent_parts {room : RoomId} {account traded : UInt64} {paused : Bool} {trades : TradeLimits} :
    recordBytes (k := .law (.agent room)) (some ⟨account, paused, trades, traded⟩) =
      num account.toNat ++ (num paused.toNat ++ (((agentFields ⟨account, false, trades, 0⟩).drop 2 |>.take 5).flatMap Field.bytes ++ num traded.toNat)) := by
  rw [agent_bytes]
  simp only [agentFields, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take, List.drop, List.append_assoc]; rfl

/-- Reading leaves what was there. -/
theorem grown_reads {M : Memory} {f' a k : Nat} (g : Grown m M f f') : Grown m (M.extend a k) f f' :=
  ⟨⟨(wordAt_extend ..).trans g.free.ptr, g.free.low, g.free.top, (wordAt_extend ..).trans g.free.zero⟩, g.le, fun j h1 h2 => (Memory.byteAt_extend ..).trans (g.same j h1 h2)⟩

/-- And a string. -/
theorem held_extend {p a k : Nat} : Held (m.extend a k) f p xs ↔ Held m f p xs :=
  ⟨fun h => ⟨h.str.same fun _ _ _ => (Memory.byteAt_extend ..).symm, h.low, h.high⟩, fun h => ⟨h.str.same fun _ _ _ => Memory.byteAt_extend .., h.low, h.high⟩⟩

/-- What the compiler joins of four strings: `A`, nine zeros, `B` and nine zeros. -/
theorem agent_joined {A B : Bytes} (F : Free m f) (hf : f + 224 < 2 ^ 64) (hA : A.length = 9) (hB : B.length = 141) :
    ∃ M, M = ((((((((((((((m.extend 64 32).write (f + 32) A).write (f + 41) (Nat.toU256 0).toBytes).extend W 32).extend (W + 32) 9).write (f + 41) (List.replicate 9 0)).write
      (f + 9 + 41) (Nat.toU256 0).toBytes).write (f + 9 + 41) B).write (f + 9 + 177 + 41 - 36) (Nat.toU256 0).toBytes).extend n 32).extend (n + 32) 9).write
      (f + 9 + 177 + 41 - 36) (List.replicate 9 0)).write (f + 9 + 177 + 41 + 9 - 36) (Nat.toU256 0).toBytes).write f (Nat.toU256 168).toBytes).write 64 (f + 224).toU256.toBytes ∧
      Grown m M f (f + 224) ∧ Held M (f + 224) f (A ++ (num 0 ++ (B ++ num 0))) := by
  have h0 := F.low
  have hz : (List.replicate 9 (0 : UInt8)).length = 9 := rfl
  have h9 : num 0 = List.replicate 9 0 := rfl
  rw [h9]
  refine ⟨_, rfl, ⟨⟨wordAt_same rfl, by omega, hf, ?_⟩, by omega, by unwritten⟩, Laid.held ?_ ?_ (by omega) ?_⟩
  · refine Eq.trans ?_ F.zero
    simp (disch := omega) only [wordAt_other, wordAt_below, wordAt_extend]
  · refine Laid.append (b := f + 41) ?_ (Laid.append (b := f + 9 + 41) ?_ (Laid.append (b := f + 9 + 177 + 41 - 36) ?_ ?_ (by omega)) (by omega)) (by omega)
    · still_laid
    · still_laid
    · still_laid
    · still_laid
  · simp (disch := omega) only [wordAt_other, wordAt_same, List.length_append, hA, hB, hz]
  · simp only [List.length_append, hA, hB, hz]; omega

set_option maxRecDepth 8000 in
/-- **A new agent**: paused if the one before was, and waiting as long for its next trade. -/
theorem newAgent_enter {D turn : Nat} {room : RoomId} {account : ActorId} {trades : TradeLimits} {before : Option Agent} (T : Table m f 128 P v) (Rw : Rows m f W R gs)
    (h : BytesIn ctx D.toU256 xs) (hl : xs.length = 177) (hD : D < 2 ^ 32) (hf : f < 2 ^ 40) (he : Tagged xs 18 0 8 4)
    (hA : (xs.drop 27).take 9 = num account.toNat) (hB : (xs.drop 36).take 141 = ((agentFields ⟨account, false, trades, 0⟩).drop 2 |>.take 5).flatMap Field.bytes)
    (h12 : gs 12 = before.elim [] agentFields)
    (hQ : ∀ M P' f', f' ≤ f + 1024 → Table M f' 128 P' (upd v 12 (recordBytes (k := .law (.agent room)) (some ⟨account, before.any (·.paused), trades, before.elim 0 (·.traded)⟩))) →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 62 ⟨Nat.toU256 128 :: W.toU256 :: D.toU256 :: xs.length.toU256 :: turn.toU256 :: ret :: s, m⟩ Q := by
  refine kind_enter h hD he ?_
  have last : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have is4 : Nat.toU256 4 - Nat.toU256 4 = 0 := by decide +kernel
  have sub {a k : Nat} (ha : k < a) (h : a < 2 ^ 256) : a.toU256 + ~~~ Nat.toU256 k = (a - (k + 1)).toU256 := sub_lit ha h
  have sub' {a k : Nat} (ha : k < a) (h : a < 2 ^ 256) : ~~~ Nat.toU256 k + a.toU256 = (a - (k + 1)).toU256 := lit_sub' ha h
  have hs := h.short
  have hh := h.high
  rw [toNat_word (by omega)] at hh
  have past : List.sliceD ctx.calldata ctx.calldata.length 32 0 = List.replicate 32 0 := past_data (Nat.le_refl _) 32
  have hz : (List.replicate 32 (0 : UInt8)).length = 32 := rfl
  have hz' : (List.replicate 9 (0 : UInt8)).length = 9 := rfl
  have tz : (List.replicate 32 (0 : UInt8)).take 9 = List.replicate 9 0 := rfl
  have sA : List.sliceD ctx.calldata (D + 27) 9 0 = (xs.drop 27).take 9 := slice h (by omega) (by rw [toNat_word (by omega)])
  have sB : List.sliceD ctx.calldata (D + 36) 141 0 = (xs.drop 36).take 141 := slice h (by omega) (by rw [toNat_word (by omega)])
  have lA : ((xs.drop 27).take 9).length = 9 := by rw [List.length_take, List.length_drop]; omega
  have lB : ((xs.drop 36).take 141).length = 141 := by rw [List.length_take, List.length_drop]; omega
  rw [hl]
  generalize (xs.drop 27).take 9 = A at *
  generalize (xs.drop 36).take 141 = B at *
  have h0 := T.free.low
  have r64 {p : Nat} (hp : p < 2 ^ 41) {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := p) (by omega)
  steps_mem [code 104, last, low64, low64', is4, within, r64 (p := f) (by omega), T.free.ptr, sub, sub', past, hz, wordAt_below, Nat.reduceSub]
  obtain ⟨M1, e1, g1, z1⟩ := zeros_made T.free (by omega)
  rw [← e1]
  steps_mem [r64 (p := f + 64) (by omega), g1.free.ptr, past, hz, wordAt_below]
  obtain ⟨M2, e2, g2, z2⟩ := zeros_made g1.free (by omega)
  rw [← e2]
  have z1' := z1.grown g2
  have r1 := z1'.read
  have r2 := z2.read
  rw [hz'] at r1 r2
  have l1 : M2.wordAt f = Nat.toU256 9 := z1'.str.1
  have l2 : M2.wordAt (f + 64) = Nat.toU256 9 := z2.str.1
  have l0 : M1.wordAt f = Nat.toU256 9 := z1.str.1
  steps_mem [code 104, g2.free.ptr, sub, sub', sA, sB, l0, l1, l2, lA, lB, r1, r2, wordAt_below, StepVMRoot.read_below, StepVMRoot.read_extend, Nat.reduceSub]
  have r200 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 200) (ret := r) (s := s') (Q := Q') (p := f + 64 + 64) (by omega)
  rw [StepLaws.word_sub (by omega) (by omega), show f + 64 + 64 + 9 + 177 + 41 + 9 - 36 - (f + 64 + 64) = 200 by omega]
  have hW := Rw.low
  have hW' := Rw.high
  obtain ⟨M3, e3, g3, x3⟩ := agent_joined (W := f) (n := f + 64) g2.free (by omega) lA lB
  have gg := (g1.trans T.free g2).trans T.free g3
  have R3 := Rw.same (gg.same.part (by omega) (by omega)) (gg.same.wordAt (Nat.le_refl _) (by omega)) gg.le
  have w12 := R3.words 12 (by decide)
  have p12 := R3.ptr 12 (by decide)
  have e12 := (Rw.words 12 (by decide)).end_ (by omega)
  have g12 := g1.trans T.free g2
  have p2 := (Rw.same (g12.same.part (by omega) (by omega)) (g12.same.wordAt (Nat.le_refl _) (by omega)) g12.le).ptr 12 (by decide)
  have n1 : (Nat.toU256 (W + 384)).toNat = W + 384 := toNat_word (by omega)
  have n2 : (Nat.toU256 (R 12)).toNat = R 12 := toNat_word (by omega)
  steps_mem [r200, sub, Nat.reduceSub, n1, n2, p2, wordAt_below]
  rw [← e3]
  have b12 : 32 * (gs 12).length ≤ 256 := by rw [h12]; cases before <;> simp [agentFields]
  clear e3
  cases before with
  | none =>
    have c12 : M3.wordAt (R 12) = Nat.toU256 0 := by rw [w12.count, h12]; rfl
    steps_mem [p12, n1, n2, c12]
    refine hQ _ (fun j => if j = 12 then f + 64 + 64 else P j) (f + 64 + 64 + 224) (by omega) ?_
    rw [agent_parts, ← hA, ← hB]
    exact T.set (i := 12) (by decide) (grown_reads (grown_reads gg)) (held_extend.2 (held_extend.2 x3)) (.inl (by omega))
  | some g =>
    rw [h12] at w12 e12
    have e12 : R 12 + 32 + 32 * 8 ≤ f := e12
    have c12 : M3.wordAt (R 12) = Nat.toU256 8 := w12.count
    have q1 : M3.wordAt (64 + R 12) = _ := w12.word (k := 1) rfl rfl (by omega)
    have q7 : M3.wordAt (256 + R 12) = _ := w12.word (k := 7) rfl rfl (by omega)
    have hp : g.paused.toNat < 2 ^ 64 := by cases g.paused <;> decide
    steps_mem [p12, n1, n2, c12, code 76, code 89, code 17, q1, q7, reverse_bytes, low64 hp, low64 g.traded.toNat_lt]
    refine hQ _ (fun j => if j = 12 then f + 64 + 64 else P j) (f + 64 + 64 + 224) (by omega) ?_
    rw [agent_parts, ← hA, ← hB]
    refine T.set (i := 12) (by decide) ?_ ?_ (.inl (by omega))
    · refine Grown.write (grown_reads (grown_reads (grown_reads (Grown.write (grown_reads (grown_reads (grown_reads (grown_reads (grown_reads gg))))) ?_ ?_)))) ?_ ?_ <;> omega
    have e (k : Nat) : A ++ (num g.paused.toNat ++ (B ++ num k)) = (A ++ (num g.paused.toNat ++ B)) ++ (num k ++ []) := by simp only [List.append_assoc, List.append_nil]
    rw [show Option.any (fun x : Agent => x.paused) (some g) = g.paused from rfl, show (some g).elim 0 (fun x : Agent => x.traded) = g.traded from rfl, e]
    refine Held.number (n := 0) (held_extend.2 (held_extend.2 (held_extend.2 ?_))) g.traded.toNat_lt (by simp only [List.length_append, num_length, lA, lB]) ?_
    · rw [← e]
      exact Held.number (n := 0) (held_extend.2 (held_extend.2 (held_extend.2 (held_extend.2 (held_extend.2 x3))))) hp (by omega) (by simp only [wordAt_extend])
    · simp only [wordAt_extend]; rw [wordAt_other (by omega)]; simp only [wordAt_extend]

/-- What the compiler joins for a budget: its terms `X`, the turn, nine zeros and an amount. -/
theorem allowance_joined {a b c : Nat} {X T Z Y : Bytes} (F : Free m f) (hf : f + 192 < 2 ^ 64) (hX : X.length = 102) (hT : T.length = 9) (hZ : Z.length = 9) (hY : Y.length = 33) :
    ∃ M, M = ((((((((((((((((m.extend 64 32).write (f + 32) X).write (f + 138 - 4) (Nat.toU256 0).toBytes).extend a 32).extend (a + 32) 9).write (f + 138 - 4) T).write
      (f + 138 + 9 - 4) (Nat.toU256 0).toBytes).extend b 32).extend (b + 32) 9).write (f + 138 + 9 - 4) Z).write (f + 138 + 9 - 4 + 9) (Nat.toU256 0).toBytes).extend c 32).extend (c + 32) 33).write
      (f + 138 + 9 - 4 + 9) Y).write (f + 138 + 9 - 4 + 9 + 33) (Nat.toU256 0).toBytes).write f (Nat.toU256 153).toBytes).write 64 (f + 192).toU256.toBytes ∧
      Grown m M f (f + 192) ∧ Held M (f + 192) f (X ++ (T ++ (Z ++ Y))) := by
  have h0 := F.low
  refine ⟨_, rfl, ⟨⟨wordAt_same rfl, by omega, hf, ?_⟩, by omega, by unwritten⟩, Laid.held ?_ ?_ (by omega) ?_⟩
  · refine Eq.trans ?_ F.zero
    simp (disch := omega) only [wordAt_other, wordAt_below, wordAt_extend]
  · refine Laid.append (b := f + 138 - 4) ?_ (Laid.append (b := f + 138 + 9 - 4) ?_ (Laid.append (b := f + 138 + 9 - 4 + 9) ?_ ?_ (by omega)) (by omega)) (by omega)
    · still_laid
    · still_laid
    · still_laid
    · still_laid
  · simp (disch := omega) only [wordAt_other, wordAt_same, List.length_append, hX, hT, hZ, hY]
  · simp only [List.length_append, hX, hT, hZ, hY]; omega

/-- The bytes of a budget, by what sets them. -/
theorem allowance_parts {room : RoomId} {number : ProposalId} {terms : AllowanceTerms} {turn : UInt64} :
    recordBytes (k := .law (.allowance room number)) (some ⟨terms, turn, 0, 0⟩) =
      ((allowanceFields ⟨terms, 0, 0, 0⟩).take 6).flatMap Field.bytes ++ (num turn.toNat ++ (List.replicate 9 0 ++ encodeAmount 0)) := by
  rw [allowance_bytes]
  simp only [allowanceFields, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take, List.append_assoc]; rfl

set_option maxRecDepth 8000 in
/-- **A budget** set or ended. -/
theorem newAllowance_enter {D : Nat} {turn : UInt64} {room : RoomId} {number : ProposalId} {terms : AllowanceTerms} (T : Table m f 128 P v)
    (h : BytesIn ctx D.toU256 xs) (hl : xs.length = 138) (hD : D < 2 ^ 32) (hf : f < 2 ^ 40) (he : Tagged xs 18 0 8 5) (hp : Tagged xs 87 6 32 terms.perPeriod)
    (hX : xs.drop 36 = ((allowanceFields ⟨terms, 0, 0, 0⟩).take 6).flatMap Field.bytes)
    (hQ : ∀ M P' f', f' ≤ f + 1024 →
      Table M f' 128 P' (upd v 13 (recordBytes (k := .law (.allowance room number)) (if terms.perPeriod = 0 then none else some ⟨terms, turn, 0, 0⟩))) →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 62 ⟨Nat.toU256 128 :: W.toU256 :: D.toU256 :: xs.length.toU256 :: turn.toNat.toU256 :: ret :: s, m⟩ Q := by
  refine kind_enter h hD he ?_
  have last : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have sub {a k : Nat} (ha : k < a) (h : a < 2 ^ 256) : a.toU256 + ~~~ Nat.toU256 k = (a - (k + 1)).toU256 := sub_lit ha h
  have sub' {a k : Nat} (ha : k < a) (h : a < 2 ^ 256) : ~~~ Nat.toU256 k + a.toU256 = (a - (k + 1)).toU256 := lit_sub' ha h
  have hs := h.short
  have hh := h.high
  rw [toNat_word (by omega)] at hh
  have past : List.sliceD ctx.calldata ctx.calldata.length 32 0 = List.replicate 32 0 := past_data (Nat.le_refl _) 32
  obtain ⟨w1, a1⟩ := effect_number h (by omega) hp (by omega)
  have a0 := hp.1
  rw [hl]
  have is6 : (UInt8.toNat 6).toU256 - Nat.toU256 6 = 0 := by decide +kernel
  steps_mem [code 104, last, low64, low64', within, yes_eq, yes_gt, yes_lt, sub, sub', show 69 + (D + 18) = D + 87 by omega, w1, is6, Nat.reduceSub]
  refine (gather_amount 31 1 rfl).2 ?_
  have last' : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  rw [show gather (Bytes.toU256 (List.sliceD ctx.calldata (D + 88) 32 0)) 32 = terms.perPeriod.toU256 from a1]
  have r32 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M) (n := 32) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  have h0 := T.free.low
  by_cases hz : terms.perPeriod = 0
  · steps_mem [code 102, last', hz, r32, T.free.ptr, Nat.reduceSub]
    refine hQ _ (fun j => if j = 13 then f else P j) (f + 32) (by omega) ?_
    rw [ite_eq_left hz]
    exact T.clear (i := 13) (by decide) (by omega)
  · have nz : ¬ terms.perPeriod.toU256 = 0 := fun e => hz (by rw [← toNat_word a0, e]; rfl)
    steps_mem [code 102, last', nz, within, sub, sub', Nat.reduceSub, low64 turn.toNat_lt]
    refine made_enter T.free (by omega) turn.toNat_lt fun M1 g1 x1 => ?_
    have r64 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := f + 64) (by omega)
    have zl : (List.replicate 32 (0 : UInt8)).length = 32 := rfl
    have r65 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M) (n := 65) (ret := r) (s := s') (Q := Q') (p := f + 64 + 64) (by omega)
    have t32 : (Nat.toU256 32).toNat = 32 := rfl
    have sX : List.sliceD ctx.calldata (36 + D) 102 0 = (xs.drop 36).take 102 := slice h (by omega) (by rw [toNat_word (by omega), Nat.add_comm])
    rw [List.take_of_length_le (by rw [List.length_drop]; omega)] at sX
    have lX : (xs.drop 36).length = 102 := by rw [List.length_drop]; omega
    generalize xs.drop 36 = X at *
    steps_mem [g1.free.ptr, r64, past, zl, wordAt_below, sub, t32, Nat.reduceSub]
    obtain ⟨M2, e2, g2, x2⟩ := zeros_made g1.free (by omega)
    rw [← e2]
    steps_mem [r65, Nat.reduceSub]
    obtain ⟨M3, e3, g3, x3⟩ := amount_made (v := 0) g2.free (by omega) (by decide)
    rw [reverse_number (by decide), show natToBytesLE 0 32 = (Nat.toU256 0).toBytes by decide +kernel] at e3
    rw [← e3]
    have y1 := (x1.grown g2).grown g3
    have y2 := x2.grown g3
    have r1 := y1.read
    have r2 := y2.read
    have r3 := x3.read
    have l1 : M3.wordAt f = Nat.toU256 9 := y1.str.1.trans (by rw [num_length])
    have l2 : M3.wordAt (f + 64) = Nat.toU256 9 := y2.str.1
    have l3 : M3.wordAt (f + 64 + 64) = Nat.toU256 33 := x3.str.1.trans (by rw [amount_length])
    rw [num_length] at r1
    rw [show (List.replicate 9 (0 : UInt8)).length = 9 from rfl] at r2
    rw [amount_length] at r3
    steps_mem [g3.free.ptr, l1, l2, l3, r1, r2, r3, sX, lX, num_length, amount_length, sub, sub', wordAt_below, StepVMRoot.read_below, StepVMRoot.read_extend, Nat.reduceSub]
    have r185 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M) (n := 185) (ret := r) (s := s') (Q := Q') (p := f + 64 + 64 + 96) (by omega)
    rw [StepLaws.word_sub (by omega) (by omega), show f + 64 + 64 + 96 + 138 + 9 - 4 + 9 + 33 - (f + 64 + 64 + 96) = 185 by omega]
    steps_mem [r185, sub, Nat.reduceSub, code 18]
    obtain ⟨M4, e4, g4, x4⟩ := allowance_joined (a := f) (b := f + 64) (c := f + 64 + 64) g3.free (by omega) lX (num_length turn.toNat) (show (List.replicate 9 (0 : UInt8)).length = 9 from rfl) (amount_length 0)
    rw [← e4]
    refine hQ _ (fun j => if j = 13 then f + 64 + 64 + 96 else P j) (f + 64 + 64 + 96 + 192) (by omega) ?_
    rw [ite_eq_right hz, allowance_parts, ← hX]
    exact T.set (i := 13) (by decide) (((g1.trans T.free g2).trans T.free g3).trans T.free g4) x4 (.inl (by omega))

/-- What the compiler joins for a payment to all members: the proposal's number, what each gets, since when, the count and the last turn. -/
theorem shares_joined {a b : Nat} {A B O C L : Bytes} (F : Free m f) (hf : f + 128 < 2 ^ 64) (hA : A.length = 9) (hB : B.length = 42) (hO : O.length = 9) (hC : C.length = 9) (hL : L.length = 9) :
    ∃ M, M = (((((((((((((((m.extend 64 32).write (f + 32) A).write (f + 41) B).write (f + 83) (Nat.toU256 0).toBytes).extend a 32).extend (a + 32) 9).write (f + 83) O).write
      (f + 9 + 83) (Nat.toU256 0).toBytes).write (f + 9 + 83) C).write (f + 9 + 92) (Nat.toU256 0).toBytes).extend b 32).extend (b + 32) 9).write (f + 9 + 92) L).write
      (f + 9 + 9 + 83 + 9) (Nat.toU256 0).toBytes).write f (Nat.toU256 78).toBytes).write 64 (f + 128).toU256.toBytes ∧
      Grown m M f (f + 128) ∧ Held M (f + 128) f (A ++ (B ++ (O ++ (C ++ L)))) := by
  have h0 := F.low
  refine ⟨_, rfl, ⟨⟨wordAt_same rfl, by omega, hf, ?_⟩, by omega, by unwritten⟩, Laid.held ?_ ?_ (by omega) ?_⟩
  · refine Eq.trans ?_ F.zero
    simp (disch := omega) only [wordAt_other, wordAt_below, wordAt_extend]
  · refine Laid.append (b := f + 41) ?_ (Laid.append (b := f + 83) ?_ (Laid.append (b := f + 9 + 83) ?_ (Laid.append (b := f + 9 + 92) ?_ ?_ (by omega)) (by omega)) (by omega)) (by omega)
    · still_laid
    · still_laid
    · still_laid
    · still_laid
    · still_laid
  · simp (disch := omega) only [wordAt_other, wordAt_same, List.length_append, hA, hB, hO, hC, hL]
  · simp only [List.length_append, hA, hB, hO, hC, hL]; omega

/-- The bytes of a payment to all members. -/
theorem shares_parts {room : RoomId} {p : Shares} :
    recordBytes (k := .law (.shares room)) (some p) =
      num p.number.toNat ++ ((num p.resource.toNat ++ encodeAmount p.each) ++ (num p.opened.toNat ++ (num p.left.toNat ++ num p.last.toNat))) := by
  rw [shares_bytes]
  simp only [sharesFields, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; rfl

/-- The last six words of a proposal: since when it is open, and its votes. -/
theorem proposal_words {room : RoomId} {number : ProposalId} (p : Proposal) :
    ∃ X, recordWords (.proposal room number) p = X ++ [.num p.opened.toNat, .num p.electorate.toNat, .num p.approve.toNat, .num p.reject.toNat,
      .num p.abstain.toNat, .third p.outcome.ctorIdx] := by
  refine ⟨tagless (effectFields p.effect ++ ruleFields p.rule), ?_⟩
  simp only [recordWords, tallyFields, tagless, ← List.append_assoc, List.filter_append]
  congr 1

set_option maxRecDepth 8000 in
/-- **A payment to all members**, when a proposal says since when and there is no other. -/
theorem newShares_enter {D : Nat} {turn resource count window : UInt64} {each : Amount} {room : RoomId} {number : ProposalId} {pr : Option Proposal} {sh : Option Shares}
    (T : Table m f 128 P v) (Rw : Rows m f W R gs) (h : BytesIn ctx D.toU256 xs) (hl : xs.length = 87) (hD : D < 2 ^ 32) (hf : f < 2 ^ 40)
    (he : Tagged xs 18 0 8 6) (hw : Tagged xs 78 0 8 window.toNat)
    (hA : (xs.drop 9).take 9 = num number.toNat) (hB : (xs.drop 27).take 42 = num resource.toNat ++ encodeAmount each) (hC : (xs.drop 69).take 9 = num count.toNat)
    (h2 : gs 2 = pr.elim [] (recordWords (.proposal room number))) (h14 : gs 14 = sh.elim [] sharesFields)
    (no : (∀ p, pr = some p → ¬ (sh = none ∧ turn.toNat + window.toNat < 2 ^ 64)) → ∀ M, Table M f 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : ∀ p, pr = some p → sh = none → turn.toNat + window.toNat < 2 ^ 64 → ∀ M P' f', f' ≤ f + 1024 →
      Table M f' 128 P' (upd v 14 (recordBytes (k := .law (.shares room)) (some ⟨number, resource, each, p.opened, count, turn + window⟩))) →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 62 ⟨Nat.toU256 128 :: W.toU256 :: D.toU256 :: xs.length.toU256 :: turn.toNat.toU256 :: ret :: s, m⟩ Q := by
  refine kind_enter h hD he ?_
  have last : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have sub {a k : Nat} (ha : k < a) (h : a < 2 ^ 256) : a.toU256 + ~~~ Nat.toU256 k = (a - (k + 1)).toU256 := sub_lit ha h
  have sub' {a k : Nat} (ha : k < a) (h : a < 2 ^ 256) : ~~~ Nat.toU256 k + a.toU256 = (a - (k + 1)).toU256 := lit_sub' ha h
  have hs := h.short
  have hh := h.high
  rw [toNat_word (by omega)] at hh
  obtain ⟨w1, a1⟩ := effect_number h (by omega) hw (by omega)
  have z0 : (UInt8.toNat 0).toU256 = 0 := rfl
  rw [hl]
  steps_mem [code 104, last, low64, low64', within, yes_eq, yes_gt, yes_lt, sub, sub', show 60 + (D + 18) = D + 78 by omega, w1, z0, Nat.reduceSub]
  refine (gather_window 7 1 rfl).2 ?_
  rw [show gather (Bytes.toU256 (List.sliceD ctx.calldata (D + 79) 32 0)) 8 = window.toNat.toU256 from a1]
  have b1 := turn.toNat_lt
  have b2 := window.toNat_lt
  have hW := Rw.low
  have hW' := Rw.high
  have p2 := Rw.ptr 2 (by decide)
  have p14 := Rw.ptr 14 (by decide)
  have v2 := Rw.words 2 (by decide)
  have v14 := Rw.words 14 (by decide)
  have e2 := v2.end_ (by omega)
  have e14 := v14.end_ (by omega)
  have n2 : (Nat.toU256 (R 2)).toNat = R 2 := toNat_word (by omega)
  have n14 : (Nat.toU256 (R 14)).toNat = R 14 := toNat_word (by omega)
  have i2 : (Nat.toU256 (W + 64)).toNat = W + 64 := toNat_word (by omega)
  have i14 : (Nat.toU256 (W + 448)).toNat = W + 448 := toNat_word (by omega)
  have top : (turn.toNat + window.toNat).toU256.gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = yes (2 ^ 64 - 1 < turn.toNat + window.toNat) := by
    rw [show Nat.toU256 1 <<< 64 - Nat.toU256 1 = (2 ^ 64 - 1).toU256 by decide +kernel, yes_gt (by omega) (by omega)]
  have n0 {k : Nat} (hk : k < 2 ^ 256) : (k.toU256 = 0) ↔ k = 0 := ⟨fun e => by rw [← toNat_word hk, e]; rfl, fun e => by rw [e]; rfl⟩
  have tt : ((Nat.toU256 0).eqCheck 0).eqCheck 0 = Nat.toU256 0 := by decide +kernel
  have t1 : (Nat.toU256 0).eqCheck 0 = Nat.toU256 1 := by decide +kernel
  have some_ {k : Nat} (h0 : k ≠ 0) (hk : k < 2 ^ 256) : (k.toU256).eqCheck 0 = Nat.toU256 0 := by rw [yes_zero hk]; exact yes_isnt h0
  cases pr with
  | none =>
    have l2 : (gs 2).length = 0 := by rw [h2]; rfl
    steps_mem [code 103, last, low64 b1, low64 b2, sum_enter (show turn.toNat + window.toNat < 2 ^ 256 by omega), within, sub, sub', Nat.reduceSub, p2, n2, i2, v2.count, l2, tt, t1, code 20]
    exact no nofun _ (by simpa only [table_extend] using T)
  | some p =>
  obtain ⟨X, hX⟩ := proposal_words (room := room) (number := number) p
  have h2 : gs 2 = _ := h2.trans hX
  have l2 : (gs 2).length = X.length + 6 := by rw [h2, List.length_append]; rfl
  rw [l2] at e2
  have c2 := v2.count
  rw [l2] at c2
  have s2 := some_ (show X.length + 6 ≠ 0 by omega) (by omega)
  cases sh with
  | some sh =>
    have l14 : (gs 14).length = 6 := by rw [h14]; rfl
    have s14 := some_ (show 6 ≠ 0 by omega) (by omega)
    steps_mem [code 103, last, low64 b1, low64 b2, sum_enter (show turn.toNat + window.toNat < 2 ^ 256 by omega), within, sub, sub', Nat.reduceSub, p2, n2, i2, c2, s2, p14, n14, i14, v14.count, l14, s14, tt, t1,
      code 19, code 20]
    exact no (fun _ _ h => nomatch h.1) _ (by simpa only [table_extend] using T)
  | none =>
  have l14 : (gs 14).length = 0 := by rw [h14]; rfl
  steps_mem [code 103, last, low64 b1, low64 b2, sum_enter (show turn.toNat + window.toNat < 2 ^ 256 by omega), within, sub, sub', Nat.reduceSub, p2, n2, i2, c2, s2, p14, n14, i14, v14.count, l14, tt, t1,
    code 19, code 20, top]
  by_cases hlt : turn.toNat + window.toNat < 2 ^ 64
  on_goal 2 =>
    rw [ite_eq_right (by rw [yes_is (by omega)]; decide +kernel)]
    exact no (fun _ _ h => hlt h.2) _ (by simpa only [table_extend] using T)
  rw [ite_eq_left (by rw [yes_isnt (by omega)]; rfl)]
  have o1 : m.wordAt (R 2 + 32 + 32 * X.length) = p.opened.toNat.toU256 := v2.word (k := X.length) (fld := .num p.opened.toNat) (by rw [h2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl) rfl rfl
  have i5 : (Nat.toU256 (R 2 + 32 + 32 * X.length)).toNat = R 2 + 32 + 32 * X.length := toNat_word (by omega)
  have l5 : X.length + 6 - 6 = X.length := by omega
  rw [l5]
  refine (index_at (show X.length < X.length + 6 by omega) (show R 2 + 32 + 32 * (X.length + 6) < 2 ^ 64 by omega) (by simpa only [wordAt_extend] using c2)).2 ?_
  have T' : Table ((((((m.extend (W + 64) 32).extend (R 2) 32).extend (W + 448) 32).extend (R 14) 32).extend (R 2) 32).extend (R 2) 32) f 128 P v := by simpa only [table_extend] using T
  steps_mem [i5, o1]
  refine made_enter T'.extend.free (by omega) p.opened.toNat_lt fun M1 g1 x1 => ?_
  steps_mem [within, sub, sub']
  refine made_enter g1.free (by omega) hlt fun M2 g2 x2 => ?_
  have sA : List.sliceD ctx.calldata (D + 9) 9 0 = (xs.drop 9).take 9 := slice h (by omega) (by rw [toNat_word (by omega)])
  have sB : List.sliceD ctx.calldata (D + 27) 42 0 = (xs.drop 27).take 42 := slice h (by omega) (by rw [toNat_word (by omega)])
  have sC : List.sliceD ctx.calldata (D + 69) 9 0 = (xs.drop 69).take 9 := slice h (by omega) (by rw [toNat_word (by omega)])
  have lA : ((xs.drop 9).take 9).length = 9 := by rw [List.length_take, List.length_drop]; omega
  have lB : ((xs.drop 27).take 42).length = 42 := by rw [List.length_take, List.length_drop]; omega
  have lC : ((xs.drop 69).take 9).length = 9 := by rw [List.length_take, List.length_drop]; omega
  generalize (xs.drop 9).take 9 = A at *
  generalize (xs.drop 27).take 42 = B at *
  generalize (xs.drop 69).take 9 = C at *
  have h0 := T.free.low
  have x1' := x1.grown g2
  have r1 := x1'.read
  have r2 := x2.read
  rw [num_length] at r1 r2
  have l1 : M2.wordAt f = Nat.toU256 9 := x1'.str.1.trans (by rw [num_length])
  have l2 : M2.wordAt (f + 64) = Nat.toU256 9 := x2.str.1.trans (by rw [num_length])
  steps_mem [g2.free.ptr, sA, sB, sC, lA, lB, lC, l1, l2, r1, r2, num_length, wordAt_below, StepVMRoot.read_below, StepVMRoot.read_extend, sub, sub', Nat.reduceSub]
  have r110 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M) (n := 110) (ret := r) (s := s') (Q := Q') (p := f + 64 + 64) (by omega)
  rw [StepLaws.word_sub (by omega) (by omega), show f + 64 + 64 + 9 + 9 + 83 - (f + 64 + 64) = 101 by omega]
  steps_mem [r110, sub, Nat.reduceSub, code 18]
  obtain ⟨M3, e3, g3, x3⟩ := shares_joined (a := f) (b := f + 64) g2.free (by omega) lA lB (num_length p.opened.toNat) lC (num_length (turn.toNat + window.toNat))
  rw [← e3]
  refine yes_ p rfl rfl hlt _ (fun j => if j = 14 then f + 64 + 64 else P j) (f + 64 + 64 + 128) (by omega) ?_
  rw [shares_parts, ← hA, ← hB, ← hC]
  dsimp only
  rw [show (turn + window).toNat = turn.toNat + window.toNat from (UInt64.toNat_add ..).trans (Nat.mod_eq_of_lt hlt)]
  have g := (g1.trans T'.extend.free g2).trans T'.extend.free g3
  exact T'.extend.set (i := 14) (by decide) g x3 (.inl (by omega))

end Knomosis.LawGate
