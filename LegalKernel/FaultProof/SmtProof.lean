-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.SmtProof: the wire of one opening of the
compressed tree, its prover and its verifier (Genesis Plan §15;
remediation plan RX.8).

A proof carries three things: the witnesses (`SmtWalk`), a mask with one
bit per gap, and the siblings the mask marks.  A clear bit stands for an
empty subtree.  The gap count follows from the opened keys alone, so the
mask's length, its padding bits and the sibling count are fixed before
the wire is read, and a wire of any other shape is refused.

  * `SmtMultiProof.root_proveCells`: the honest proof walks the honest
    openings to the root (completeness).
  * `SmtMultiProof.opens_of_root`: a proof that walks to a tree's root
    opened every cell to what the tree holds (soundness).
  * `SmtMultiProof.root_of_agree`: the same proof then walks any tree
    that differs only at the opened cells to that tree's root.

A single cell is opened by the proof with one cell; there is no second
format.

This module is non-TCB.
-/

import LegalKernel.Authority.Crypto
import LegalKernel.FaultProof.SmtWalk
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Bridge

/-! ## The wire -/

/-- Read bit `g` of a bitmask, LSB-first within each byte. -/
def maskBit (m : ByteArray) (g : Nat) : Bool :=
  if h : g / 8 < m.size then
    decide (((m[g / 8]'h).toNat >>> (g % 8)) % 2 = 1)
  else
    false

/-- Set bit `g` of a mask, LSB-first within each byte.  Past the end the
    mask is unchanged. -/
def setBitmaskBit (bitmask : ByteArray) (d : Nat) : ByteArray :=
  let byteIdx := d / 8
  if h : byteIdx < bitmask.size then
    let byte := bitmask[byteIdx]'h
    let newByte := UInt8.ofNat (byte.toNat ||| (1 <<< (d % 8)))
    bitmask.set byteIdx newByte h
  else
    bitmask

/-- **One opening's proof.** -/
structure SmtMultiProof where
  /-- The neighbours opened beside empty cells: each one's key and its
      value's digest. -/
  witnesses : List (ByteArray × ByteArray)
  /-- One bit per gap, LSB-first within each byte; set exactly when the
      gap's sibling is in `siblings`. -/
  gapMask : ByteArray
  /-- The non-empty siblings, in gap order. -/
  siblings : Array ByteArray
  deriving Repr, DecidableEq

namespace SmtMultiProof

/-- Bit `g` of the gap mask. -/
def gapBit (p : SmtMultiProof) (g : Nat) : Bool := maskBit p.gapMask g

/-- How many of the first `n` gaps carry a sibling. -/
def gapPopcount (p : SmtMultiProof) (n : Nat) : Nat :=
  ((List.range n).filter (fun g => p.gapBit g)).length

/-- **The wire has the shape `n` gaps imply**: a mask of `ceil(n/8)`
    bytes with no bit set past gap `n`, one 32-byte sibling per set bit,
    and 32-byte witness keys and digests. -/
def isWellFormedFor (p : SmtMultiProof) (n : Nat) : Bool :=
  p.gapMask.size == (n + 7) / 8
    && (List.range (p.gapMask.size * 8)).all (fun g => g < n || ! p.gapBit g)
    && p.siblings.size == p.gapPopcount n
    && p.siblings.all (fun s => s.size == 32)
    && p.witnesses.all (fun w => w.1.size == 32 && w.2.size == 32)

/-- The witnesses as opened cells. -/
def witnessCells (p : SmtMultiProof) : List OpenedCell :=
  p.witnesses.map (fun w => (w.1, some w.2))

end SmtMultiProof

/-- Whether a gap's sibling is sent: every one but the empty hash. -/
def keptOf (gaps : List ByteArray) (g : Nat) : Bool := gaps[g]! != emptyHash

/-- Compress a gap list. -/
def buildMultiProof (ws : List (ByteArray × ByteArray)) (gaps : List ByteArray) :
    SmtMultiProof :=
  let kept := (List.range gaps.length).filter (keptOf gaps)
  { witnesses := ws
  , gapMask   := kept.foldl setBitmaskBit
                   (ByteArray.mk (Array.replicate ((gaps.length + 7) / 8) (0 : UInt8)))
  , siblings  := (kept.map (fun g => gaps[g]!)).toArray }

/-- Expand a wire to its `n` gaps.  A missing sibling expands to the
    empty hash; the shape check has already refused such a wire. -/
def expandMultiProof (n : Nat) (p : SmtMultiProof) : List ByteArray :=
  ((List.range n).foldl
    (fun (acc : List ByteArray × Nat) g =>
      if p.gapBit g then (acc.1 ++ [p.siblings[acc.2]?.getD emptyHash], acc.2 + 1)
      else (acc.1 ++ [emptyHash], acc.2))
    ([], 0)).1

/-! ## The codec round-trips -/

/-- `ByteArray.set` preserves the size.  Core states this for
    `Array`; `ByteArray` is a one-field wrapper and the lemma does not
    ride along. -/
theorem byteArray_size_set (a : ByteArray) (i : Nat) (h : i < a.size) (v : UInt8) :
    (a.set i v h).size = a.size := by
  cases a
  show (Array.set _ i v h).size = _
  rw [Array.size_set]
  rfl

/-- Writing one byte leaves the others. -/
theorem byteArray_getElem_set_ne (a : ByteArray) (i j : Nat) (h : i < a.size) (v : UInt8)
    (hj : j < (a.set i v h).size) (hne : j ≠ i) :
    (a.set i v h)[j] = a[j]'(by rwa [byteArray_size_set] at hj) := by
  cases a
  show (Array.set _ i v h)[j] = _
  exact Array.getElem_set_ne (v := v) h (by rwa [byteArray_size_set] at hj) (fun he => hne he.symm)

/-- Writing a byte reads it back. -/
theorem byteArray_getElem_set_self (a : ByteArray) (i : Nat) (h : i < a.size) (v : UInt8)
    (hi : i < (a.set i v h).size) :
    (a.set i v h)[i] = v := by
  cases a
  show (Array.set _ i v h)[i] = _
  exact Array.getElem_set_self (v := v) h

/-- Bit `g` of a mask is a bit of its byte. -/
theorem maskBit_eq_testBit (m : ByteArray) (g : Nat) (h : g / 8 < m.size) :
    maskBit m g = (m[g / 8]'h).toNat.testBit (g % 8) := by
  unfold maskBit
  rw [dite_eq_left h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]

/-- Setting a bit keeps the mask's size. -/
theorem setBitmaskBit_size (m : ByteArray) (d : Nat) :
    (setBitmaskBit m d).size = m.size := by
  show (if h : d / 8 < m.size then
          m.set (d / 8) (UInt8.ofNat ((m[d / 8]'h).toNat ||| 1 <<< (d % 8))) h
        else m).size = m.size
  by_cases h : d / 8 < m.size
  · rw [dite_eq_left h, byteArray_size_set]
  · rw [dite_eq_right h]

/-- The OR's bit is set exactly at the position it names. -/
theorem testBit_or_shift (x : Nat) (j k : Nat) (hj : j < 8) :
    (x ||| 1 <<< j).testBit k = ((k == j) || x.testBit k) := by
  rw [show (1 <<< j) = 2 ^ j from by rw [Nat.shiftLeft_eq]; omega,
      Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : k = j
  · subst h; simp
  · have h' : ¬ (j = k) := fun he => h he.symm
    simp [h, h']

/-- Setting bit `d` sets exactly bit `d`. -/
theorem maskBit_setBitmaskBit (m : ByteArray) (d g : Nat) (hd : d / 8 < m.size) :
    maskBit (setBitmaskBit m d) g = ((g == d) || maskBit m g) := by
  have hset : setBitmaskBit m d
      = m.set (d / 8) (UInt8.ofNat ((m[d / 8]'hd).toNat ||| 1 <<< (d % 8))) hd := by
    show (if h : d / 8 < m.size then
            m.set (d / 8) (UInt8.ofNat ((m[d / 8]'h).toNat ||| 1 <<< (d % 8))) h
          else m) = _
    rw [dite_eq_left hd]
  rw [hset]
  have hsize : (m.set (d / 8)
      (UInt8.ofNat ((m[d / 8]'hd).toNat ||| 1 <<< (d % 8))) hd).size = m.size :=
    byteArray_size_set _ _ _ _
  by_cases hg : g / 8 < m.size
  · rw [maskBit_eq_testBit _ _ (by rw [hsize]; exact hg), maskBit_eq_testBit _ _ hg]
    by_cases hqe : g / 8 = d / 8
    · -- Same byte: the OR sets bit `d % 8` and leaves the others.
      have hbyte : (m.set (d / 8)
            (UInt8.ofNat ((m[d / 8]'hd).toNat ||| 1 <<< (d % 8))) hd)[g / 8]'
              (by rw [hsize]; exact hg)
            = UInt8.ofNat ((m[d / 8]'hd).toNat ||| 1 <<< (d % 8)) := by
        simp only [hqe]
        exact byteArray_getElem_set_self m (d / 8) hd _ (by rw [hsize]; exact hd)
      rw [hbyte]
      -- The OR stays inside a byte, so `UInt8.ofNat` is exact.
      have hlt : ((m[d / 8]'hd).toNat ||| 1 <<< (d % 8)) < 256 := by
        have h1 : (m[d / 8]'hd).toNat < 2 ^ 8 := (m[d / 8]'hd).toNat_lt_size
        have h2 : (1 <<< (d % 8)) < 2 ^ 8 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
        exact Nat.or_lt_two_pow h1 h2
      rw [show (UInt8.ofNat ((m[d / 8]'hd).toNat ||| 1 <<< (d % 8))).toNat
            = ((m[d / 8]'hd).toNat ||| 1 <<< (d % 8)) from by
          exact UInt8.toNat_ofNat_of_lt' hlt,
        testBit_or_shift _ _ _ (Nat.mod_lt _ (by decide))]
      simp only [hqe]
      by_cases hmod : g % 8 = d % 8
      · have hgd : g = d := by omega
        subst hgd
        simp only [beq_self_eq_true, Bool.true_or]
      · have hgd : ¬ (g = d) := fun he => hmod (by rw [he])
        rw [show (g % 8 == d % 8) = false from by simp [hmod],
          show (g == d) = false from by simp [hgd]]
    · -- A different byte is untouched, so no new bit appears.
      have hne : g ≠ d := fun he => hqe (by rw [he])
      rw [byteArray_getElem_set_ne m (d / 8) (g / 8) hd _ (by rw [hsize]; exact hg) hqe,
        show (g == d) = false from by simp [hne], Bool.false_or]
  · -- Past the mask both readers are `false`.
    have h1 : maskBit (m.set (d / 8)
        (UInt8.ofNat ((m[d / 8]'hd).toNat ||| 1 <<< (d % 8))) hd) g = false := by
      unfold maskBit; rw [dite_eq_right (by rw [hsize]; exact hg)]
    have h2 : maskBit m g = false := by unfold maskBit; rw [dite_eq_right hg]
    have hne : g ≠ d := fun he => hg (he ▸ hd)
    rw [h1, h2, Bool.or_false, show (g == d) = false from by simp [hne]]

/-- Folding a list of bit indices sets exactly those bits. -/
theorem maskBit_foldl (l : List Nat) (m : ByteArray) (g : Nat)
    (hd : ∀ d ∈ l, d / 8 < m.size) :
    maskBit (l.foldl setBitmaskBit m) g = ((l.contains g) || maskBit m g) := by
  induction l generalizing m with
  | nil => simp
  | cons d rest ih =>
    have hsize := setBitmaskBit_size m d
    rw [List.foldl_cons,
      ih (setBitmaskBit m d) (fun e he => by rw [hsize]; exact hd e (List.mem_cons_of_mem _ he)),
      maskBit_setBitmaskBit m d g (hd d List.mem_cons_self)]
    simp only [List.contains_cons]
    cases h1 : rest.contains g <;> cases h2 : (g == d) <;>
      simp_all [Bool.or_comm]

/-- The empty mask reads `false` everywhere. -/
theorem maskBit_replicate (n g : Nat) :
    maskBit (ByteArray.mk (Array.replicate n (0 : UInt8))) g = false := by
  unfold maskBit
  by_cases h : g / 8 < (ByteArray.mk (Array.replicate n (0 : UInt8))).size
  · rw [dite_eq_left h]
    have : (ByteArray.mk (Array.replicate n (0 : UInt8)))[g / 8]'h = 0 := by
      show (Array.replicate n (0 : UInt8))[g / 8]'h = 0
      simp
    rw [this]
    simp
  · rw [dite_eq_right h]

/-- How many gaps below `g` carry a sibling — the wire cursor's value
    when the walk reaches gap `g`. -/
def cursorAt (p : SmtMultiProof) (g : Nat) : Nat :=
  ((List.range g).filter (fun i => p.gapBit i)).length

/-- A filtered `range`'s entry at the count of earlier survivors is
    the element itself. -/
theorem filter_range_getElem? (q : Nat → Bool) (n g : Nat) (hg : g < n) (hq : q g = true) :
    ((List.range n).filter q)[((List.range g).filter q).length]? = some g := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.filter_append]
    by_cases h : g = k
    · subst h
      rw [List.getElem?_append_right (by simp)]
      simp [hq]
    · have hgk : g < k := by omega
      have hsome := ih hgk
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hsome
      rw [List.getElem?_append_left hlt]
      exact hsome

/-- Folding `setBitmaskBit` preserves the mask's size. -/
theorem foldl_setBitmaskBit_size (l : List Nat) (m : ByteArray) :
    (l.foldl setBitmaskBit m).size = m.size := by
  induction l generalizing m with
  | nil => rfl
  | cons d rest ih => rw [List.foldl_cons, ih, setBitmaskBit_size]


/-- `expandMultiProof`'s fold, as a `map`. -/
theorem expandMultiProof_eq_map (n : Nat) (p : SmtMultiProof) :
    expandMultiProof n p
      = (List.range n).map (fun g =>
          if p.gapBit g then p.siblings[cursorAt p g]?.getD emptyHash
          else emptyHash) := by
  unfold expandMultiProof
  suffices h : ∀ n : Nat,
      ((List.range n).foldl
        (fun (acc : List ByteArray × Nat) g =>
          if p.gapBit g then (acc.1 ++ [p.siblings[acc.2]?.getD emptyHash], acc.2 + 1)
          else (acc.1 ++ [emptyHash], acc.2))
        ([], 0))
      = ((List.range n).map (fun g =>
          if p.gapBit g then p.siblings[cursorAt p g]?.getD emptyHash
          else emptyHash), cursorAt p n) from by
    rw [h n]
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, List.map_append]
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
    by_cases hb : p.gapBit k
    · rw [ite_eq_left hb, ite_eq_left hb]
      refine Prod.ext rfl ?_
      show cursorAt p k + 1 = cursorAt p (k + 1)
      unfold cursorAt
      rw [List.range_succ, List.filter_append]
      simp [hb]
    · rw [ite_eq_right hb, ite_eq_right hb]
      refine Prod.ext rfl ?_
      show cursorAt p k = cursorAt p (k + 1)
      unfold cursorAt
      rw [List.range_succ, List.filter_append]
      simp [hb]

/-- **The mask marks exactly the gaps worth sending.** -/
theorem gapBit_buildMultiProof (ws : List (ByteArray × ByteArray)) (gaps : List ByteArray) (g : Nat)
    (hg : g < gaps.length) :
    (buildMultiProof ws gaps).gapBit g = keptOf gaps g := by
  rw [SmtMultiProof.gapBit]
  show maskBit (((List.range gaps.length).filter (keptOf gaps)).foldl
    setBitmaskBit (ByteArray.mk (Array.replicate ((gaps.length + 7) / 8) (0 : UInt8)))) g = _
  rw [maskBit_foldl _ _ _ (fun d hd => by
        have : d < gaps.length := List.mem_range.mp (List.mem_filter.mp hd).1
        show d / 8 < (ByteArray.mk (Array.replicate ((gaps.length + 7) / 8) (0:UInt8))).size
        show d / 8 < (Array.replicate ((gaps.length + 7) / 8) (0:UInt8)).size
        rw [Array.size_replicate]
        omega),
      maskBit_replicate, Bool.or_false]
  by_cases hk : keptOf gaps g
  · simp [List.mem_filter, List.mem_range, hg, hk]
  · simp [List.mem_filter, hk]

/-- **The wire round-trips.**  Expanding a built wire recovers the
    gap list it was built from. -/
@[headline "M" "The wire round-trips"]
theorem expandMultiProof_buildMultiProof (ws : List (ByteArray × ByteArray)) (gaps : List ByteArray) :
    expandMultiProof gaps.length (buildMultiProof ws gaps) = gaps := by
  rw [expandMultiProof_eq_map]
  have h_each : ∀ g ∈ List.range gaps.length,
      (if (buildMultiProof ws gaps).gapBit g then
          (buildMultiProof ws gaps).siblings[cursorAt (buildMultiProof ws gaps) g]?.getD
            emptyHash
        else emptyHash) = gaps[g]! := by
    intro g hg_mem
    have hg : g < gaps.length := List.mem_range.mp hg_mem
    -- The bit is set iff the gap is worth sending.
    have hbit : ∀ i, i < gaps.length →
        (buildMultiProof ws gaps).gapBit i = keptOf gaps i :=
      fun i hi => gapBit_buildMultiProof ws gaps i hi
    by_cases hk : keptOf gaps g
    · rw [ite_eq_left (by rw [hbit g hg]; exact hk)]
      -- The cursor counts kept gaps below `g`, and the sibling list is
      -- the kept gaps' values in order.
      have hcur : cursorAt (buildMultiProof ws gaps) g
          = ((List.range g).filter (keptOf gaps)).length := by
        unfold cursorAt
        congr 1
        refine List.filter_congr (fun i hi => ?_)
        exact hbit i (Nat.lt_trans (List.mem_range.mp hi) hg)
      rw [hcur]
      show ((((List.range gaps.length).filter (keptOf gaps)).map
        (fun i => gaps[i]!)).toArray)[_]?.getD emptyHash = _
      rw [List.getElem?_toArray, List.getElem?_map,
        filter_range_getElem? (keptOf gaps) gaps.length g hg hk]
      rfl
    · rw [ite_eq_right (by rw [hbit g hg]; simpa using hk)]
      exact (by simpa [keptOf] using hk : gaps[g]! = emptyHash).symm
  -- Pointwise agreement plus equal length is list equality.
  have hmap : (List.range gaps.length).map (fun g => gaps[g]!) = gaps := by
    refine List.ext_getElem (by simp) (fun i _ h2 => ?_)
    simp [List.getElem_map, List.getElem_range, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem h2]
  exact (List.map_congr_left h_each).trans hmap

/-- The built mask is exactly `ceil(G/8)` bytes. -/
theorem gapMask_size_buildMultiProof (ws : List (ByteArray × ByteArray)) (gaps : List ByteArray) :
    (buildMultiProof ws gaps).gapMask.size = (gaps.length + 7) / 8 := by
  show (((List.range gaps.length).filter (keptOf gaps)).foldl setBitmaskBit
    (ByteArray.mk (Array.replicate ((gaps.length + 7) / 8) (0 : UInt8)))).size = _
  rw [foldl_setBitmaskBit_size]
  show (Array.replicate ((gaps.length + 7) / 8) (0 : UInt8)).size = _
  rw [Array.size_replicate]

/-- The sibling count is exactly the mask's popcount. -/
theorem siblings_size_buildMultiProof (ws : List (ByteArray × ByteArray)) (gaps : List ByteArray) :
    (buildMultiProof ws gaps).siblings.size
      = (buildMultiProof ws gaps).gapPopcount gaps.length := by
  show (((List.range gaps.length).filter (keptOf gaps)).map
    (fun g => gaps[g]!)).toArray.size = _
  rw [List.size_toArray, List.length_map]
  unfold SmtMultiProof.gapPopcount
  congr 1
  refine List.filter_congr (fun i hi => ?_)
  exact (gapBit_buildMultiProof ws gaps i (List.mem_range.mp hi)).symm

/-- **The built wire passes the shape check.**  All four conditions. -/
@[headline "M" "An honest wire passes the shape check"]
theorem isWellFormedFor_buildMultiProof (ws : List (ByteArray × ByteArray)) (gaps : List ByteArray)
    (h_size : ∀ g < gaps.length, (gaps[g]!).size = 32)
    (h_ws : ∀ w ∈ ws, w.1.size = 32 ∧ w.2.size = 32) :
    (buildMultiProof ws gaps).isWellFormedFor gaps.length = true := by
  unfold SmtMultiProof.isWellFormedFor
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨gapMask_size_buildMultiProof ws gaps, ?_⟩,
    siblings_size_buildMultiProof ws gaps⟩, ?_⟩, ?_⟩
  · -- No padding bit past `G`: `buildMultiProof` only ever sets bits
    -- drawn from `range n`.
    refine List.all_eq_true.mpr (fun g _ => ?_)
    by_cases hg : g < gaps.length
    · simp [hg]
    · have : (buildMultiProof ws gaps).gapBit g = false := by
        rw [SmtMultiProof.gapBit]
        show maskBit (((List.range gaps.length).filter (keptOf gaps)).foldl
          setBitmaskBit (ByteArray.mk (Array.replicate ((gaps.length + 7) / 8) (0:UInt8)))) g
          = false
        rw [maskBit_foldl _ _ _ (fun d hd => by
              have hd' : d < gaps.length := List.mem_range.mp (List.mem_filter.mp hd).1
              show d / 8 < (Array.replicate ((gaps.length + 7) / 8) (0:UInt8)).size
              rw [Array.size_replicate]
              omega),
            maskBit_replicate, Bool.or_false]
        simp [List.mem_filter, List.mem_range, hg]
      simp [this]
  · -- Every sibling is 32 bytes: they are drawn from `gaps`.
    show (((List.range gaps.length).filter (keptOf gaps)).map
      (fun g => gaps[g]!)).toArray.all (fun s => s.size == 32) = true
    rw [List.all_toArray]
    refine List.all_eq_true.mpr (fun s hs => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
    have hsz := h_size g (List.mem_range.mp (List.mem_filter.mp hg).1)
    show ((gaps[g]!).size == 32) = true
    rw [hsz]
    rfl
  · exact List.all_eq_true.mpr (fun w hw => by simp [(h_ws w hw).1, (h_ws w hw).2])

/-! ## Proving and verifying -/

/-- The honest proof that opens `opened` in the tree of `entries`. -/
def proveCells (H : ByteArray → ByteArray) (entries : SmtEntries) (opened : List OpenedCell) :
    SmtMultiProof :=
  let ws := gapWitnesses H smtDepth entries opened
  buildMultiProof (ws.filterMap (fun w => w.2.map (fun vh => (w.1, vh))))
    (multiSiblings H smtDepth entries (opened ++ ws))

/-- **The root a proof walks the opened cells to**, or `none` on a
    refusal.  A verifier walks strictly against a root it was given; the
    same proof then carries other values to their root without the
    refusal (`root_of_agree`). -/
def SmtMultiProof.root (H : ByteArray → ByteArray) (p : SmtMultiProof) (strict : Bool)
    (opened : List OpenedCell) : Option ByteArray :=
  let cells := opened ++ p.witnessCells
  let n := gapCount smtDepth cells
  if p.isWellFormedFor n then
    match multiWalk H strict smtDepth cells (expandMultiProof n p) with
    | some (r, []) => some r
    | _            => none
  else none

/-- The pre-images a verifier's strict walk of the opened cells hashes. -/
def SmtMultiProof.preimages (H : ByteArray → ByteArray) (p : SmtMultiProof)
    (opened : List OpenedCell) : List ByteArray :=
  walkPreimages H true smtDepth (opened ++ p.witnessCells)
    (expandMultiProof (gapCount smtDepth (opened ++ p.witnessCells)) p)

variable {H : ByteArray → ByteArray}

/-- Every honest gap is 32 bytes. -/
theorem multiSiblings_size {α : Type} (hH : Hash32 H) :
    ∀ (d : Nat) (entries : SmtEntries) (opened : List (ByteArray × α)),
      ∀ s ∈ multiSiblings H d entries opened, s.size = 32 := by
  intro d
  induction d with
  | zero => intro _ opened s hs; cases opened <;> cases hs
  | succ k ih =>
    intro entries opened s hs
    by_cases h_ne : opened = []
    · subst h_ne; cases hs
    · rcases level_cases k h_ne with ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩ | ⟨h_l, h_h⟩
      · rw [multiSiblings_gapLow h_l h_h] at hs
        rcases List.mem_append.mp hs with hs | hs
        · exact ih _ _ s hs
        · rw [List.mem_singleton.mp hs]; exact smtRoot_size hH _ _
      · rw [multiSiblings_gapHigh h_l h_h] at hs
        rcases List.mem_append.mp hs with hs | hs
        · exact ih _ _ s hs
        · rw [List.mem_singleton.mp hs]; exact smtRoot_size hH _ _
      · rw [multiSiblings_merge h_l h_h] at hs
        exact (List.mem_append.mp hs).elim (ih _ _ s) (ih _ _ s)

/-- The honest proof's witnesses are the walk's. -/
theorem witnessCells_proveCells (entries : SmtEntries) (opened : List OpenedCell) :
    (proveCells H entries opened).witnessCells = gapWitnesses H smtDepth entries opened := by
  have h : ∀ l : List OpenedCell, (∀ w ∈ l, ∃ vh, w.2 = some vh) →
      (l.filterMap (fun w => w.2.map (fun vh => (w.1, vh)))).map
        (fun w => ((w.1, some w.2) : OpenedCell)) = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons w t ih =>
      obtain ⟨k, v⟩ := w
      obtain ⟨vh, rfl⟩ : ∃ vh, v = some vh := hl (k, v) (by simp)
      simp [ih fun w hw => hl w (List.mem_cons_of_mem _ hw)]
  exact h _ (fun w hw => by
    obtain ⟨e, _, rfl⟩ := mem_gapWitnesses _ _ _ _ hw
    exact ⟨_, rfl⟩)

/-- What the walk of a well-shaped proof returned. -/
theorem SmtMultiProof.root_eq_some {p : SmtMultiProof} {strict : Bool}
    {opened : List OpenedCell} {r : ByteArray} :
    p.root H strict opened = some r ↔
      p.isWellFormedFor (gapCount smtDepth (opened ++ p.witnessCells)) = true ∧
      multiWalk H strict smtDepth (opened ++ p.witnessCells)
        (expandMultiProof (gapCount smtDepth (opened ++ p.witnessCells)) p) = some (r, []) := by
  unfold SmtMultiProof.root
  simp only []
  split
  · next h_wf =>
    split
    · next r' h_w => simp [h_wf, h_w]
    · next h_no =>
      simp only [reduceCtorEq, false_iff, not_and]
      exact fun _ h_w => h_no r h_w
  · next h_wf => simp [h_wf]

/-- The honest proof has the shape its cells imply and expands to the
    tree's gaps. -/
theorem proveCells_shape (hH : Hash32 H) (entries : SmtEntries) (opened : List OpenedCell)
    (h_ke : ∀ e ∈ entries, e.1.size = 32) :
    let p := proveCells H entries opened
    let n := gapCount smtDepth (opened ++ p.witnessCells)
    p.isWellFormedFor n = true ∧
      expandMultiProof n p = multiSiblings H smtDepth entries (opened ++ p.witnessCells) := by
  simp only []
  rw [witnessCells_proveCells, ← multiSiblings_length (H := H) smtDepth entries]
  refine ⟨isWellFormedFor_buildMultiProof _ _ (fun g hg => ?_) (fun w hw => ?_),
    expandMultiProof_buildMultiProof _ _⟩
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    exact multiSiblings_size hH _ _ _ _ (List.getElem_mem hg)
  · obtain ⟨c, hc, h_eq⟩ := List.mem_filterMap.mp hw
    obtain ⟨e, he, rfl⟩ := mem_gapWitnesses _ _ _ _ hc
    simp only [Option.map_some, Option.some.injEq] at h_eq
    subst h_eq
    exact ⟨h_ke e he, hH _⟩

/-- **Completeness.**  The honest proof walks honest openings to the
    root, strictly or not. -/
@[headline "M" "An honest proof walks to the root"]
theorem SmtMultiProof.root_proveCells (hH : Hash32 H) (strict : Bool) (entries : SmtEntries)
    (opened : List OpenedCell) (h_ne : opened ≠ [])
    (h_open : ∀ o ∈ opened, Opens H entries o)
    (h_do : BitsDistinctBelow smtDepth opened) (h_de : BitsDistinctBelow smtDepth entries)
    (h_ko : ∀ o ∈ opened, o.1.size = 32) (h_ke : ∀ e ∈ entries, e.1.size = 32) :
    (proveCells H entries opened).root H strict opened = some (smtRoot H smtDepth entries) := by
  obtain ⟨h_wf, h_g⟩ := proveCells_shape hH entries opened h_ke
  refine SmtMultiProof.root_eq_some.mpr ⟨h_wf, ?_⟩
  rw [h_g, witnessCells_proveCells]
  obtain ⟨h_dist, h_guard⟩ := gapWitnesses_complete (H := H) smtDepth entries opened h_do
  have h_wit : ∀ o ∈ gapWitnesses H smtDepth entries opened,
      Opens H entries o ∧ o.1.size = 32 := by
    intro o ho
    obtain ⟨e, he, rfl⟩ := mem_gapWitnesses _ _ _ _ ho
    exact ⟨opens_of_mem he, h_ke e he⟩
  have h_walk := multiWalk_append hH strict smtDepth entries
    (opened ++ gapWitnesses H smtDepth entries opened) []
    (fun h_c => h_ne (List.append_eq_nil_iff.mp h_c).1)
    (fun o ho => (List.mem_append.mp ho).elim (h_open o) (fun h => (h_wit o h).1))
    h_dist h_de
    (separatedBelow_of_size
      (fun o ho => (List.mem_append.mp ho).elim (h_ko o) (fun h => (h_wit o h).2)) h_ke)
    (fun _ => h_guard)
  rwa [List.append_nil] at h_walk

/-- The expanded wire of a well-shaped proof is 32-byte siblings. -/
theorem expandMultiProof_size {p : SmtMultiProof} {n : Nat} (h : p.isWellFormedFor n = true) :
    ∀ s ∈ expandMultiProof n p, s.size = 32 := by
  simp only [SmtMultiProof.isWellFormedFor, Bool.and_eq_true] at h
  intro s hs
  rw [expandMultiProof_eq_map] at hs
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hs
  split
  · cases h_g : p.siblings[cursorAt p g]? with
    | none   => exact emptyHash_size
    | some x =>
      have := Array.all_eq_true_iff_forall_mem.mp h.1.2 x (Array.mem_of_getElem? h_g)
      simpa using this
  · exact emptyHash_size

/-- The witnesses of a well-shaped proof have 32-byte keys. -/
theorem witnessCells_key_size {p : SmtMultiProof} {n : Nat} (h : p.isWellFormedFor n = true) :
    ∀ o ∈ p.witnessCells, o.1.size = 32 := by
  intro o ho
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ho
  simp only [SmtMultiProof.isWellFormedFor, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.2 w hw
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

/-- **Soundness.**  A proof that walks strictly to a tree's root opened
    every cell, its own witnesses included, to what the tree holds, and
    carries exactly the tree's gaps. -/
@[headline "M" "A verified proof opens the tree's own cells"]
theorem SmtMultiProof.opens_of_root (hH : Hash32 H) {p : SmtMultiProof}
    {entries : SmtEntries} {opened : List OpenedCell}
    (h : p.root H true opened = some (smtRoot H smtDepth entries))
    (h_de : BitsDistinctBelow smtDepth entries)
    (h_ko : ∀ o ∈ opened, o.1.size = 32) (h_ke : ∀ e ∈ entries, e.1.size = 32)
    (h_cf : CollisionFreeOn (p.preimages H opened ++ smtPreimages H smtDepth entries)
      (cutHash H)) :
    (∀ o ∈ opened ++ p.witnessCells, Opens H entries o) ∧
      expandMultiProof (gapCount smtDepth (opened ++ p.witnessCells)) p
        = multiSiblings H smtDepth entries (opened ++ p.witnessCells) := by
  obtain ⟨h_wf, h_walk⟩ := SmtMultiProof.root_eq_some.mp h
  obtain ⟨h_o, h_g⟩ := multiWalk_sound hH smtDepth entries _ _ _ h_walk h_de h_ke
    (fun o ho => (List.mem_append.mp ho).elim (h_ko o) (witnessCells_key_size h_wf o))
    (expandMultiProof_size h_wf) h_cf
  exact ⟨h_o, by rw [h_g, List.append_nil]⟩

/-- **Two proofs against one root agree on every cell both open.**  The
    root need not be any tree's: this is what a verifier holding only
    the root can rely on. -/
@[headline "M" "One root opens a cell one way"]
theorem SmtMultiProof.opened_unique (hH : Hash32 H) {p q : SmtMultiProof} {r : ByteArray}
    {o₁ o₂ : List OpenedCell} (h₁ : p.root H true o₁ = some r) (h₂ : q.root H true o₂ = some r)
    (h_k₁ : ∀ o ∈ o₁, o.1.size = 32) (h_k₂ : ∀ o ∈ o₂, o.1.size = 32)
    (h_cf : CollisionFreeOn (p.preimages H o₁ ++ q.preimages H o₂) (cutHash H))
    {k : ByteArray} {v₁ v₂ : Option ByteArray} (m₁ : (k, v₁) ∈ o₁) (m₂ : (k, v₂) ∈ o₂) :
    v₁ = v₂ := by
  obtain ⟨wf₁, w₁⟩ := SmtMultiProof.root_eq_some.mp h₁
  obtain ⟨wf₂, w₂⟩ := SmtMultiProof.root_eq_some.mp h₂
  exact multiWalk_opened_unique hH h_cf _ _ _ _ _ _ _ _ w₁ w₂
    (fun o ho => (List.mem_append.mp ho).elim (h_k₁ o) (witnessCells_key_size wf₁ o))
    (fun o ho => (List.mem_append.mp ho).elim (h_k₂ o) (witnessCells_key_size wf₂ o))
    (expandMultiProof_size wf₁) (expandMultiProof_size wf₂)
    (fun _ hx => List.mem_append_left _ hx) (fun _ hx => List.mem_append_right _ hx)
    k v₁ v₂ (List.mem_append_left _ m₁) (List.mem_append_left _ m₂)

/-- A proof whose expansion is one tree's gaps, and whose witnesses open
    there, walks every tree that differs only at the opened cells to that
    tree's root. -/
private theorem root_of_gaps (hH : Hash32 H) {p : SmtMultiProof}
    {entries entries' : SmtEntries} {opened opened' : List OpenedCell}
    (h_wf : p.isWellFormedFor (gapCount smtDepth (opened ++ p.witnessCells)) = true)
    (h_g : expandMultiProof (gapCount smtDepth (opened ++ p.witnessCells)) p
      = multiSiblings H smtDepth entries (opened ++ p.witnessCells))
    (h_o : ∀ w ∈ p.witnessCells, Opens H entries w)
    (h_dist : BitsDistinctBelow smtDepth (opened ++ p.witnessCells))
    (h_ne : opened ≠ [])
    (h_de : BitsDistinctBelow smtDepth entries) (h_de' : BitsDistinctBelow smtDepth entries')
    (h_ko : ∀ o ∈ opened, o.1.size = 32) (h_ke' : ∀ e ∈ entries', e.1.size = 32)
    (h_keys : opened'.map Prod.fst = opened.map Prod.fst)
    (h_open' : ∀ o ∈ opened', Opens H entries' o)
    (h_agree : AgreeOffOpened opened entries entries') :
    p.root H false opened' = some (smtRoot H smtDepth entries') := by
  have h_all : (opened' ++ p.witnessCells).map Prod.fst
      = (opened ++ p.witnessCells).map Prod.fst := by
    rw [List.map_append, List.map_append, h_keys]
  -- A cell's key is an opened key on either side.
  have h_mem : ∀ o ∈ opened', ∃ o₀ ∈ opened, o₀.1 = o.1 := by
    intro o ho
    have : o.1 ∈ opened.map Prod.fst := h_keys ▸ List.mem_map_of_mem ho
    obtain ⟨o₀, h₀, h_eq⟩ := List.mem_map.mp this
    exact ⟨o₀, h₀, h_eq⟩
  have h_count : gapCount smtDepth (opened' ++ p.witnessCells)
      = gapCount smtDepth (opened ++ p.witnessCells) := by
    rw [← multiSiblings_length (H := H) smtDepth [], ← multiSiblings_length (H := H) smtDepth [],
      multiSiblings_key_congr _ _ _ _ h_all]
  have h_dist' : BitsDistinctBelow smtDepth (opened' ++ p.witnessCells) := by
    have key_form : ∀ l : List OpenedCell, BitsDistinctBelow smtDepth l ↔
        (l.map Prod.fst).Pairwise (fun a b => ∃ i, i < smtDepth ∧ keyBit a i ≠ keyBit b i) :=
      fun l => by rw [List.pairwise_map]; rfl
    rw [key_form, h_all, ← key_form]; exact h_dist
  have h_wit : ∀ w ∈ p.witnessCells, w.1.size = 32 ∧ Opens H entries' w := by
    intro w hw
    obtain ⟨wp, hwp, rfl⟩ := List.mem_map.mp hw
    simp only [SmtMultiProof.isWellFormedFor, Bool.and_eq_true] at h_wf
    have h_sz := List.all_eq_true.mp h_wf.2 wp hwp
    simp only [Bool.and_eq_true, beq_iff_eq] at h_sz
    obtain ⟨v, h_v, h_hv⟩ := h_o _ hw
    refine ⟨h_sz.1, v, (h_agree _ ?_).mp h_v, h_hv⟩
    rintro ⟨o, ho, h_eq⟩
    obtain ⟨_, _, h_x⟩ := (List.pairwise_append.mp h_dist).2.2 o ho _ hw
    exact h_x (by rw [h_eq])
  refine SmtMultiProof.root_eq_some.mpr ⟨h_count ▸ h_wf, ?_⟩
  rw [h_count, h_g, multiSiblings_congr hH smtDepth entries entries' _ (fun q hq => h_agree q
      (fun ⟨o, ho, h_eq⟩ => hq ⟨o, List.mem_append_left _ ho, h_eq⟩)) h_de h_de',
    ← multiSiblings_key_congr smtDepth entries' (opened' ++ p.witnessCells) _ h_all]
  have h_walk' := multiWalk_append hH false smtDepth entries' (opened' ++ p.witnessCells) []
    (fun h_c => h_ne (by
      have h_e := (List.append_eq_nil_iff.mp h_c).1
      rw [h_e] at h_keys
      exact List.map_eq_nil_iff.mp h_keys.symm))
    (fun o ho => (List.mem_append.mp ho).elim (h_open' o) (fun h => (h_wit o h).2))
    h_dist' h_de'
    (separatedBelow_of_size (fun o ho => (List.mem_append.mp ho).elim
      (fun h => by obtain ⟨o₀, h₀, h_eq⟩ := h_mem o h; rw [← h_eq]; exact h_ko o₀ h₀)
      (fun h => (h_wit o h).1)) h_ke')
    (fun h => by cases h)
  rwa [List.append_nil] at h_walk'

/-- **One proof, two roots.**  Once a proof has opened cells against one
    tree's root, it walks any tree that differs only at those cells to
    that tree's root, from that tree's values. -/
@[headline "M" "One proof, both roots"]
theorem SmtMultiProof.root_of_agree (hH : Hash32 H) {p : SmtMultiProof}
    {entries entries' : SmtEntries} {opened opened' : List OpenedCell}
    (h : p.root H true opened = some (smtRoot H smtDepth entries))
    (h_ne : opened ≠ [])
    (h_de : BitsDistinctBelow smtDepth entries) (h_de' : BitsDistinctBelow smtDepth entries')
    (h_ko : ∀ o ∈ opened, o.1.size = 32)
    (h_ke : ∀ e ∈ entries, e.1.size = 32) (h_ke' : ∀ e ∈ entries', e.1.size = 32)
    (h_keys : opened'.map Prod.fst = opened.map Prod.fst)
    (h_open' : ∀ o ∈ opened', Opens H entries' o)
    (h_agree : AgreeOffOpened opened entries entries')
    (h_cf : CollisionFreeOn (p.preimages H opened ++ smtPreimages H smtDepth entries)
      (cutHash H)) :
    p.root H false opened' = some (smtRoot H smtDepth entries') := by
  obtain ⟨h_o, h_g⟩ := SmtMultiProof.opens_of_root hH h h_de h_ko h_ke h_cf
  obtain ⟨h_wf, h_walk⟩ := SmtMultiProof.root_eq_some.mp h
  exact root_of_gaps hH h_wf h_g (fun w hw => h_o w (List.mem_append_right _ hw))
    (bitsDistinctBelow_of_multiWalk _ _ _ _ _ h_walk) h_ne h_de h_de' h_ko h_ke' h_keys
    h_open' h_agree

/-- **The honest proof's second root**: `root_of_agree` for the honest
    proof, which needs no hash hypothesis. -/
theorem SmtMultiProof.root_proveCells_of_agree (hH : Hash32 H)
    {entries entries' : SmtEntries} {opened opened' : List OpenedCell} (h_ne : opened ≠ [])
    (h_do : BitsDistinctBelow smtDepth opened)
    (h_de : BitsDistinctBelow smtDepth entries) (h_de' : BitsDistinctBelow smtDepth entries')
    (h_ko : ∀ o ∈ opened, o.1.size = 32)
    (h_ke : ∀ e ∈ entries, e.1.size = 32) (h_ke' : ∀ e ∈ entries', e.1.size = 32)
    (h_keys : opened'.map Prod.fst = opened.map Prod.fst)
    (h_open' : ∀ o ∈ opened', Opens H entries' o)
    (h_agree : AgreeOffOpened opened entries entries') :
    (proveCells H entries opened).root H false opened' = some (smtRoot H smtDepth entries') := by
  obtain ⟨h_wf, h_g⟩ := proveCells_shape hH entries opened h_ke
  refine root_of_gaps hH h_wf h_g ?_ ?_ h_ne h_de h_de' h_ko h_ke' h_keys h_open' h_agree
  · intro w hw
    rw [witnessCells_proveCells] at hw
    obtain ⟨e, he, rfl⟩ := mem_gapWitnesses _ _ _ _ hw
    exact opens_of_mem he
  · rw [witnessCells_proveCells]
    exact (gapWitnesses_complete smtDepth entries opened h_do).1

end FaultProof
end LegalKernel
