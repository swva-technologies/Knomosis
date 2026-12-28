-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Encoding.PostedAction: the short form a signed action takes
in a blob.

A blob slot has room for 123 bytes of an action
(`docs/planning/blob_da_design.md` §4).  The short form leaves out what
the verifier already knows, the signer's nonce, and writes each number in
as few bytes as it needs: one byte saying how many, then the bytes.  A
transfer comes to about 90 bytes instead of 161.

  * `readPosted_encode`: a posted action is read back whatever follows it;
  * `posted_fits_slots`: any action the ledger could admit fits the ten
    slots an action may take;
  * `expandProjection_sound`: with the signer's nonce put back, a posted
    action is the signed action it was made from, so the signature is
    checked over the same bytes.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.Encoding.BlobSlots
import LegalKernel.Encoding.SignedAction

namespace LegalKernel
namespace Encoding

open LegalKernel.Authority

/-! ## Numbers -/

/-- The fewest bytes that hold `n`. -/
def shortWidth (n : Nat) : Nat := if n = 0 then 0 else n.log2 / 8 + 1

/-- Write `n` in as few bytes as it needs: how many, then the bytes,
    lowest first. -/
def encodeShort (n : Nat) : Stream :=
  UInt8.ofNat (shortWidth n) :: natToBytesLE n (shortWidth n)

/-- Read a number of at most `maxWidth` bytes. -/
def readShort (maxWidth : Nat) : Stream → Option (Nat × Stream)
  | []         => none
  | w :: rest  =>
    if w.toNat ≤ maxWidth then (natFromBytesLE rest w.toNat).toOption else none

/-- `shortWidth` bytes are enough. -/
theorem lt_pow_shortWidth (n : Nat) : n < 256 ^ shortWidth n := by
  unfold shortWidth
  split
  · omega
  · have h : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have hle : (2 : Nat) ^ (n.log2 + 1) ≤ 2 ^ (8 * (n.log2 / 8 + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : (256 : Nat) ^ (n.log2 / 8 + 1) = 2 ^ (8 * (n.log2 / 8 + 1)) := by
      rw [Nat.pow_mul]
    omega

/-- A number below `256 ^ k` needs at most `k` bytes. -/
theorem shortWidth_le (n k : Nat) (h : n < 256 ^ k) : shortWidth n ≤ k := by
  unfold shortWidth
  split
  · omega
  · rename_i hn
    have hpow : (256 : Nat) ^ k = 2 ^ (8 * k) := by rw [Nat.pow_mul]
    have hlog : n.log2 < 8 * k := (Nat.log2_lt hn).mpr (hpow ▸ h)
    omega

/-- Read back a number, whatever follows it. -/
theorem readShort_encodeShort (n k : Nat) (rest : Stream)
    (hk : k < 256) (h : n < 256 ^ k) :
    readShort k (encodeShort n ++ rest) = some (n, rest) := by
  have hw := shortWidth_le n k h
  have hbyte : (UInt8.ofNat (shortWidth n)).toNat = shortWidth n := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hw hk)
  simp only [encodeShort, List.cons_append, readShort, hbyte, ite_eq_left hw,
    natFromBytesLE_append_natToBytesLE n _ rest (lt_pow_shortWidth n), Except.toOption]

/-- A short number's length. -/
theorem encodeShort_length_le (n k : Nat) (h : n < 256 ^ k) :
    (encodeShort n).length ≤ k + 1 := by
  simpa only [encodeShort, List.length_cons, natToBytesLE_length, Nat.add_le_add_iff_right]
    using shortWidth_le n k h

/-! ## Fields -/

/-- Read an identifier. -/
def readId (s : Stream) : Option (UInt64 × Stream) :=
  (readShort 8 s).map fun (n, rest) => (n.toUInt64, rest)

/-- Read an amount. -/
def readAmount (s : Stream) : Option (Nat × Stream) := readShort 32 s

/-- Take exactly `k` bytes. -/
def readBytes (k : Nat) (s : Stream) : Option (Stream × Stream) :=
  if k ≤ s.length then some (s.take k, s.drop k) else none

/-- Read back an identifier. -/
theorem readId_encodeShort (x : UInt64) (rest : Stream) :
    readId (encodeShort x.toNat ++ rest) = some (x, rest) := by
  simp only [readId, readShort_encodeShort x.toNat 8 rest (by decide) x.toNat_lt,
    Option.map_some, Nat.toUInt64_eq, UInt64.ofNat_toNat]

/-- Read back an amount. -/
theorem readAmount_encodeShort (n : Nat) (rest : Stream) (h : n < 256 ^ 32) :
    readAmount (encodeShort n ++ rest) = some (n, rest) :=
  readShort_encodeShort n 32 rest (by decide) h

/-- Read back a run of bytes. -/
theorem readBytes_append (bs rest : Stream) (k : Nat) (h : bs.length = k) :
    readBytes k (bs ++ rest) = some (bs, rest) := by
  subst h
  simp [readBytes]

/-- Write a key: its length, then its bytes. -/
def encodeKey (key : PublicKey) : Stream := UInt8.ofNat key.size :: key.data.toList

/-- Read a key.  One of a length no key has is read all the same, and the
    width gate refuses it. -/
def readKey : Stream → Option (PublicKey × Stream)
  | []       => none
  | w :: s   =>
    if w.toNat ≤ compressedKeySize then
      (readBytes w.toNat s).map fun (key, s) => (⟨key.toArray⟩, s)
    else none

/-- Read back a key. -/
theorem readKey_encodeKey (key : PublicKey) (rest : Stream) (h : key.size ≤ compressedKeySize) :
    readKey (encodeKey key ++ rest) = some (key, rest) := by
  have hw : (UInt8.ofNat key.size).toNat = key.size := by
    rw [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))
  simp only [encodeKey, List.cons_append, readKey, hw, ite_eq_left h,
    readBytes_append _ _ key.size (show key.data.toList.length = key.size from rfl),
    Option.map_some]

/-- A key the width gate admits is no longer than a compressed one. -/
theorem key_size_le {pk : PublicKey} (h : pk.size = compressedKeySize ∨ pk.size = 0) :
    pk.size ≤ compressedKeySize := by omega

/-! ## Deals

A hash is its 32 bytes, and a yes or no and a side are numbers. -/

/-- Write a hash. -/
def encodeRawHash (h : ByteArray) : Stream := h.data.toList

/-- Read a hash. -/
def readRawHash (s : Stream) : Option (ByteArray × Stream) :=
  (readBytes 32 s).map fun (bs, s) => (⟨bs.toArray⟩, s)

/-- Read back a hash. -/
theorem readRawHash_encode (h : ByteArray) (rest : Stream) (hs : h.size = 32) :
    readRawHash (encodeRawHash h ++ rest) = some (h, rest) := by
  simp only [readRawHash, encodeRawHash,
    readBytes_append _ _ 32 (show h.data.toList.length = 32 from hs), Option.map_some]

/-- Read a yes or no. -/
def readBool (s : Stream) : Option (Bool × Stream) := do
  let (n, s) ← readShort 1 s
  if n < 2 then return (n == 1, s) else none

/-- Read back a yes or no. -/
theorem readBool_encodeShort (b : Bool) (rest : Stream) :
    readBool (encodeShort b.toNat ++ rest) = some (b, rest) := by
  have h : b.toNat < 256 ^ 1 := Nat.lt_of_lt_of_le b.toNat_lt (by decide)
  simp only [readBool, readShort_encodeShort _ 1 rest (by decide) h, Option.bind_eq_bind,
    Option.bind_some]
  cases b <;> rfl

/-- The number of a side: whether it is the payee's. -/
def sideBit : Deals.Side → Bool
  | .payer => false
  | .payee => true

/-- The side with a number. -/
def sideOfBit (b : Bool) : Deals.Side := if b then .payee else .payer

/-- A side's number is its own. -/
theorem sideOfBit_sideBit (c : Deals.Side) : sideOfBit (sideBit c) = c := by cases c <;> rfl

/-- The short form of a deal's terms. -/
def encodeShortTerms (t : Deals.DealTerms) : Stream :=
  encodeRawHash t.text ++ (encodeShort t.resource.toNat ++ (encodeShort t.payer.toNat ++
    (encodeShort t.agent.toNat ++ (encodeShort t.payee.toNat ++ (encodeShort t.pool.toNat ++
      (encodeShort t.amount ++ (encodeShort t.fallback ++ (encodeShort t.last.toNat ++
        encodeShort t.minPay))))))))

/-- Read terms.  An amount that no deal can hold is read all the same, and
    the width gate refuses it. -/
def readShortTerms (s : Stream) : Option (Deals.DealTerms × Stream) := do
  let (text, s) ← readRawHash s
  let (resource, s) ← readId s
  let (payer, s) ← readId s
  let (agent, s) ← readId s
  let (payee, s) ← readId s
  let (pool, s) ← readId s
  let (amount, s) ← readAmount s
  let (fallback, s) ← readAmount s
  let (last, s) ← readId s
  let (minPay, s) ← readAmount s
  return ({ text, resource, payer, agent, payee, pool, amount, fallback, last, minPay }, s)

/-- What a deal may hold is an amount. -/
theorem lt_of_lt_sizeLimit {n : Nat} (h : n < Swaps.sizeLimit) : n < 256 ^ 32 :=
  Nat.lt_trans h (by decide)

/-- Read back terms. -/
theorem readShortTerms_encode (t : Deals.DealTerms) (rest : Stream)
    (h : DealTerms.fieldsBounded t) :
    readShortTerms (encodeShortTerms t ++ rest) = some (t, rest) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [readShortTerms, encodeShortTerms, readRawHash_encode _ _ h1, readId_encodeShort,
    readAmount_encodeShort _ _ (lt_of_lt_sizeLimit h2),
    readAmount_encodeShort _ _ (lt_of_lt_sizeLimit h3),
    readAmount_encodeShort _ _ (lt_of_lt_sizeLimit h4)]

/-- The short form of a deal action's fields. -/
def encodeShortDeal : Deals.DealAction → Stream
  | .openPool pool maxDeal maxOpen =>
    encodeShort pool.toNat ++ (encodeShort maxDeal ++ encodeShort maxOpen)
  | .setPlace pool place juror =>
    encodeShort pool.toNat ++ (encodeShort place.toNat ++ encodeShort juror.toNat)
  | .openDeal number terms => encodeShort number.toNat ++ encodeShortTerms terms
  | .accept (payer, n) pool =>
    encodeShort payer.toNat ++ (encodeShort n.toNat ++ encodeShort pool.toNat)
  | .offer (payer, n) pool share file resource deposit =>
    encodeShort payer.toNat ++ (encodeShort n.toNat ++ (encodeShort pool.toNat ++
      (encodeShort share ++ (encodeRawHash file ++ (encodeShort resource.toNat ++
        encodeShort deposit)))))
  | .ballot (payer, n) pool onAppeal seat place period random choice resource pay =>
    encodeShort payer.toNat ++ (encodeShort n.toNat ++ (encodeShort pool.toNat ++
      (encodeShort onAppeal.toNat ++
      (encodeShort seat.toNat ++ (encodeShort place.toNat ++ (encodeShort period.toNat ++
        (encodeShort random.toNat ++ (encodeShort (sideBit choice).toNat ++
          (encodeShort resource.toNat ++ encodeShort pay)))))))))
  | .appeal (payer, n) pool resource bond =>
    encodeShort payer.toNat ++ (encodeShort n.toNat ++ (encodeShort pool.toNat ++
      (encodeShort resource.toNat ++ encodeShort bond)))
  | .close (payer, n) pool resource payee appellant toPayer toPayee toAppellant =>
    encodeShort payer.toNat ++ (encodeShort n.toNat ++ (encodeShort pool.toNat ++
      (encodeShort resource.toNat ++
      (encodeShort payee.toNat ++ (encodeShort appellant.toNat ++ (encodeShort toPayer ++
        (encodeShort toPayee ++ encodeShort toAppellant)))))))

/-- Read the fields of the deal action with this kind. -/
def readShortDeal (kind : Nat) (s : Stream) : Option (Deals.DealAction × Stream) :=
  match kind with
  | 35 => do
    let (pool, s) ← readId s
    let (maxDeal, s) ← readAmount s
    let (maxOpen, s) ← readAmount s
    return (.openPool pool maxDeal maxOpen, s)
  | 36 => do
    let (pool, s) ← readId s
    let (place, s) ← readId s
    let (juror, s) ← readId s
    return (.setPlace pool place juror, s)
  | 37 => do
    let (number, s) ← readId s
    let (terms, s) ← readShortTerms s
    return (.openDeal number terms, s)
  | 38 => do
    let (payer, s) ← readId s
    let (n, s) ← readId s
    let (pool, s) ← readId s
    return (.accept (payer, n) pool, s)
  | 39 => do
    let (payer, s) ← readId s
    let (n, s) ← readId s
    let (pool, s) ← readId s
    let (share, s) ← readAmount s
    let (file, s) ← readRawHash s
    let (resource, s) ← readId s
    let (deposit, s) ← readAmount s
    return (.offer (payer, n) pool share file resource deposit, s)
  | 40 => do
    let (payer, s) ← readId s
    let (n, s) ← readId s
    let (pool, s) ← readId s
    let (onAppeal, s) ← readBool s
    let (seat, s) ← readId s
    let (place, s) ← readId s
    let (period, s) ← readId s
    let (random, s) ← readId s
    let (choice, s) ← readBool s
    let (resource, s) ← readId s
    let (pay, s) ← readAmount s
    return (.ballot (payer, n) pool onAppeal seat place period random (sideOfBit choice) resource pay, s)
  | 41 => do
    let (payer, s) ← readId s
    let (n, s) ← readId s
    let (pool, s) ← readId s
    let (resource, s) ← readId s
    let (bond, s) ← readAmount s
    return (.appeal (payer, n) pool resource bond, s)
  | 42 => do
    let (payer, s) ← readId s
    let (n, s) ← readId s
    let (pool, s) ← readId s
    let (resource, s) ← readId s
    let (payee, s) ← readId s
    let (appellant, s) ← readId s
    let (toPayer, s) ← readAmount s
    let (toPayee, s) ← readAmount s
    let (toAppellant, s) ← readAmount s
    return (.close (payer, n) pool resource payee appellant toPayer toPayee toAppellant, s)
  | _ => none

/-- Read back an amount that a deal may hold. -/
private theorem readAmount_small (n : Nat) (rest : Stream) (h : n < Swaps.sizeLimit) :
    readAmount (encodeShort n ++ rest) = some (n, rest) :=
  readAmount_encodeShort _ _ (lt_of_lt_sizeLimit h)

/-- Read back a deal action. -/
theorem readShortDeal_encode (a : Deals.DealAction) (rest : Stream)
    (h : DealAction.fieldsBounded a) :
    readShortDeal a.tag (encodeShortDeal a ++ rest) = some (a, rest) := by
  cases a <;> (repeat (rename Deals.DealId => d; cases d)) <;>
    simp only [DealAction.fieldsBounded] at h <;>
    simp [readShortDeal, Deals.DealAction.tag, encodeShortDeal, readId_encodeShort, h,
      readAmount_encodeShort, readShortTerms_encode, readRawHash_encode, readBool_encodeShort,
      sideOfBit_sideBit, readAmount_small]

/-- The short form of a deal action's fields takes at most 225 bytes. -/
theorem encodeShortDeal_length_le (a : Deals.DealAction) (h : DealAction.fieldsBounded a) :
    (encodeShortDeal a).length ≤ 225 := by
  have hid : ∀ x : UInt64, (encodeShort x.toNat).length ≤ 9 :=
    fun x => encodeShort_length_le x.toNat 8 x.toNat_lt
  have hbool : ∀ b : Bool, (encodeShort b.toNat).length ≤ 2 :=
    fun b => encodeShort_length_le _ 1 (Nat.lt_of_lt_of_le b.toNat_lt (by decide))
  have hamount : ∀ {n : Nat}, n < 256 ^ 32 → (encodeShort n).length ≤ 33 :=
    fun h => encodeShort_length_le _ 32 h
  have hhash : ∀ {b : ByteArray}, b.size = 32 → (encodeRawHash b).length = 32 := fun h => h
  cases a with
  | openPool p x y =>
    have := hid p; have := hamount (lt_of_lt_sizeLimit h.1); have := hamount (lt_of_lt_sizeLimit h.2)
    simp only [encodeShortDeal, List.length_append]; omega
  | setPlace p i x =>
    have := hid p; have := hid i; have := hid x
    simp only [encodeShortDeal, List.length_append]; omega
  | openDeal n t =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := hid n; have := hhash h1; have := hid t.resource; have := hid t.payer
    have := hid t.agent; have := hid t.payee; have := hid t.pool; have := hid t.last
    have := hamount (lt_of_lt_sizeLimit h2); have := hamount (lt_of_lt_sizeLimit h3)
    have := hamount (lt_of_lt_sizeLimit h4)
    simp only [encodeShortDeal, encodeShortTerms, List.length_append]; omega
  | accept d l =>
    have := hid d.1; have := hid d.2; have := hid l
    simp only [encodeShortDeal, List.length_append]; omega
  | offer d l x f r y =>
    have := hid d.1; have := hid d.2; have := hid l; have := hamount h.1; have := hhash h.2.1
    have := hid r; have := hamount h.2.2
    simp only [encodeShortDeal, List.length_append]; omega
  | ballot d l b i j k x c r y =>
    have := hid d.1; have := hid d.2; have := hid l; have := hbool b; have := hid i; have := hid j
    have := hid k; have := hid x; have := hbool (sideBit c); have := hid r; have := hamount h
    simp only [encodeShortDeal, List.length_append]; omega
  | appeal d l r x =>
    have := hid d.1; have := hid d.2; have := hid l; have := hid r; have := hamount h
    simp only [encodeShortDeal, List.length_append]; omega
  | close d l r p q x y z =>
    have := hid d.1; have := hid d.2; have := hid l; have := hid r; have := hid p; have := hid q
    have := hamount h.1; have := hamount h.2.1; have := hamount h.2.2
    simp only [encodeShortDeal, List.length_append]; omega

/-! ## Actions -/

/-- An action's short form: its kind, then its fields. -/
def encodeShortAction : Action → Stream
  | .transfer r s r' a => 0 :: (encodeShort r.toNat ++ (encodeShort s.toNat ++
      (encodeShort r'.toNat ++ encodeShort a)))
  | .mint r to a => 1 :: (encodeShort r.toNat ++ (encodeShort to.toNat ++ encodeShort a))
  | .burn r fr a => 2 :: (encodeShort r.toNat ++ (encodeShort fr.toNat ++ encodeShort a))
  | .freezeResource r => 3 :: encodeShort r.toNat
  | .replaceKey actor key => 4 :: (encodeShort actor.toNat ++ encodeKey key)
  | .reward r to a => 5 :: (encodeShort r.toNat ++ (encodeShort to.toNat ++ encodeShort a))
  | .distributeOthers r e a =>
      6 :: (encodeShort r.toNat ++ (encodeShort e.toNat ++ encodeShort a))
  | .proportionalDilute r e a =>
      7 :: (encodeShort r.toNat ++ (encodeShort e.toNat ++ encodeShort a))
  | .deposit r recipient a d => 13 :: (encodeShort r.toNat ++ (encodeShort recipient.toNat ++
      (encodeShort a ++ encodeShort d)))
  | .withdraw r sender a rcp maxFee => 14 :: (encodeShort r.toNat ++ (encodeShort sender.toNat ++
      (encodeShort a ++ ((Bridge.EthAddress.toBytes rcp).data.toList ++ encodeShort maxFee))))
  | .declareLocalPolicy p => 15 :: Encodable.encode (T := LocalPolicy) p
  | .revokeLocalPolicy => [16]
  | .depositWithFee recipient ua pa d seed => 19 :: (encodeShort recipient.toNat ++
      (encodeShort ua ++ (encodeShort pa ++ (encodeShort d ++ encodeShort seed))))
  | .topUpActionBudget recipient units =>
      20 :: (encodeShort recipient.toNat ++ encodeShort units)
  | .room a => UInt8.ofNat a.tag :: Codec.roomAction.encodeFields a
  | .deal a => UInt8.ofNat a.tag :: encodeShortDeal a
  | .sellBudget units => 32 :: encodeShort units
  | .swap (.order number r amount minOut) => 33 :: (encodeShort number.toNat ++
      (encodeShort r.toNat ++ (encodeShort amount ++ encodeShort minOut)))
  | .swap (.settle number r account out) => 34 :: (encodeShort number.toNat ++
      (encodeShort r.toNat ++ (encodeShort account.toNat ++ encodeShort out)))

/-- Read a resource, an account and an amount, the fields of six kinds. -/
def readMove (mk : ResourceId → ActorId → Amount → Action) (s : Stream) :
    Option (Action × Stream) := do
  let (r, s) ← readId s
  let (x, s) ← readId s
  let (a, s) ← readAmount s
  return (mk r x a, s)

/-- Read an account and a key. -/
def readKeyed (mk : ActorId → PublicKey → Action) (s : Stream) : Option (Action × Stream) := do
  let (actor, s) ← readId s
  let (key, s) ← readKey s
  return (mk actor key, s)

/-- Read an action from the front of `s`; a kind nobody uses is nothing. -/
def readShortAction : Stream → Option (Action × Stream)
  | []        => none
  | kind :: s =>
    match kind.toNat with
    | 0 => do
      let (r, s) ← readId s
      let (x, s) ← readId s
      let (y, s) ← readId s
      let (a, s) ← readAmount s
      return (.transfer r x y a, s)
    | 1 => readMove .mint s
    | 2 => readMove .burn s
    | 3 => do
      let (r, s) ← readId s
      return (.freezeResource r, s)
    | 4 => readKeyed .replaceKey s
    | 5 => readMove .reward s
    | 6 => readMove .distributeOthers s
    | 7 => readMove .proportionalDilute s
    | 13 => do
      let (r, s) ← readId s
      let (x, s) ← readId s
      let (a, s) ← readAmount s
      let (d, s) ← readShort 8 s
      return (.deposit r x a d, s)
    | 14 => do
      let (r, s) ← readId s
      let (x, s) ← readId s
      let (a, s) ← readAmount s
      let (bytes, s) ← readBytes 20 s
      let rcp ← Bridge.EthAddress.ofBytes ⟨bytes.toArray⟩
      let (maxFee, s) ← readAmount s
      return (.withdraw r x a rcp maxFee, s)
    | 15 => do
      let (p, s) ← (Encodable.decode (T := LocalPolicy) s).toOption
      return (.declareLocalPolicy p, s)
    | 16 => some (.revokeLocalPolicy, s)
    | 19 => do
      let (x, s) ← readId s
      let (ua, s) ← readAmount s
      let (pa, s) ← readAmount s
      let (d, s) ← readShort 8 s
      let (seed, s) ← readAmount s
      return (.depositWithFee x ua pa d seed, s)
    | 20 => do
      let (x, s) ← readId s
      let (units, s) ← readShort 8 s
      return (.topUpActionBudget x units, s)
    | 32 => do
      let (units, s) ← readShort 8 s
      return (.sellBudget units, s)
    | 33 => do
      let (number, s) ← readId s
      let (r, s) ← readId s
      let (amount, s) ← readAmount s
      let (minOut, s) ← readAmount s
      return (.swap (.order number r amount minOut), s)
    | 34 => do
      let (number, s) ← readId s
      let (r, s) ← readId s
      let (account, s) ← readId s
      let (out, s) ← readAmount s
      return (.swap (.settle number r account out), s)
    | kind => do
      if 35 ≤ kind then
        let (a, s) ← readShortDeal kind s
        return (.deal a, s)
      else
        let (a, s) ← (Codec.roomAction.decodeFields kind s).toOption
        return (.room a, s)

/-- Read back an action, whatever follows it. -/
theorem readShortAction_encode (a : Action) (rest : Stream) (hb : Action.fieldsBounded a)
    (hkey : registeredKeyFits a = true) :
    readShortAction (encodeShortAction a ++ rest) = some (a, rest) := by
  cases a with
  | room a =>
    have h : Codec.roomAction.decodeFields a.tag _ = _ := Codec.roomAction.roundtrip a rest hb
    cases a <;>
      simp only [Governance.RoomAction.tag] at h <;>
      simp [encodeShortAction, readShortAction, Governance.RoomAction.tag, h, Except.toOption]
  | declareLocalPolicy p =>
    have h : Encodable.decode (T := LocalPolicy) (Encodable.encode p ++ rest) = .ok (p, rest) :=
      localPolicy_roundtrip p rest hb
    simp [encodeShortAction, readShortAction, h, Except.toOption]
  | withdraw r sender amount rcp maxFee =>
    have hlen : (Bridge.EthAddress.toBytes rcp).data.toList.length = 20 :=
      Bridge.EthAddress.toBytes_size rcp
    have hrcp : Bridge.EthAddress.ofBytes { data := (Bridge.EthAddress.toBytes rcp).data } =
        some rcp := Bridge.EthAddress.ofBytes_toBytes rcp
    simp [encodeShortAction, readShortAction, readId_encodeShort,
      readAmount_encodeShort _ _ hb.2.2.1, readAmount_encodeShort _ _ hb.2.2.2,
      readBytes_append _ _ 20 hlen, hrcp]
  | replaceKey actor key =>
    simp [encodeShortAction, readShortAction, readKeyed, readId_encodeShort,
      readKey_encodeKey _ _ (key_size_le (of_decide_eq_true hkey))]
  | depositWithFee x ua pa d seed =>
    obtain ⟨_, hsum, hd, hseed⟩ := hb
    simp [encodeShortAction, readShortAction, readId_encodeShort,
      readAmount_encodeShort _ _ (Nat.lt_of_le_of_lt (Nat.le_add_right ua pa) hsum),
      readAmount_encodeShort _ _ (Nat.lt_of_le_of_lt (Nat.le_add_left pa ua) hsum),
      readShort_encodeShort _ 8 _ (by decide) hd, readAmount_encodeShort _ _ hseed]
  | deal a =>
    have h := readShortDeal_encode a rest hb
    cases a <;> simp only [Deals.DealAction.tag] at h <;>
      simp [encodeShortAction, readShortAction, Deals.DealAction.tag, h]
  | swap a =>
    cases a <;> simp only [Action.fieldsBounded, SwapAction.fieldsBounded] at hb <;>
      simp [encodeShortAction, readShortAction, readId_encodeShort, readAmount_encodeShort, hb]
  | _ =>
    simp only [Action.fieldsBounded] at hb
    simp [encodeShortAction, readShortAction, readMove, readId_encodeShort,
      readAmount_encodeShort, readShort_encodeShort, hb]

/-- An action's short form is at most its kind and a full-size policy. -/
theorem encodeShortAction_length_le (a : Action) (hb : Action.fieldsBounded a)
    (hkey : registeredKeyFits a = true) :
    (encodeShortAction a).length ≤ 1 + LocalPolicy.MAX_POLICY_ENCODE_BYTES := by
  have hid : ∀ x : UInt64, (encodeShort x.toNat).length ≤ 9 :=
    fun x => encodeShort_length_le x.toNat 8 x.toNat_lt
  cases a with
  | room a =>
    have : _ ≤ 221 := Codec.roomAction.length_le a hb
    simp only [encodeShortAction, List.length_cons, LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | declareLocalPolicy p =>
    have := hb.2.2
    show (LocalPolicy.encode p).length + 1 ≤ _
    omega
  | withdraw r sender amount rcp maxFee =>
    have := hid r; have := hid sender
    have := encodeShort_length_le amount 32 hb.2.2.1
    have := encodeShort_length_le maxFee 32 hb.2.2.2
    have hrcp : (Bridge.EthAddress.toBytes rcp).data.toList.length = 20 :=
      Bridge.EthAddress.toBytes_size rcp
    simp only [encodeShortAction, List.length_cons, List.length_append, hrcp,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | replaceKey actor key =>
    have := hid actor
    have hlen : key.data.toList.length ≤ compressedKeySize := key_size_le (by
      first | exact of_decide_eq_true hkey | exact .inl (of_decide_eq_true hkey))
    simp only [compressedKeySize] at hlen
    simp only [encodeShortAction, encodeKey, List.length_cons, List.length_append,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | depositWithFee x ua pa d seed =>
    obtain ⟨_, hsum, hd, hseed⟩ := hb
    have := hid x
    have := encodeShort_length_le ua 32 (Nat.lt_of_le_of_lt (Nat.le_add_right ua pa) hsum)
    have := encodeShort_length_le pa 32 (Nat.lt_of_le_of_lt (Nat.le_add_left pa ua) hsum)
    have := encodeShort_length_le d 8 hd
    have := encodeShort_length_le seed 32 hseed
    simp only [encodeShortAction, List.length_cons, List.length_append,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | revokeLocalPolicy => decide
  | freezeResource r =>
    have := hid r
    simp only [encodeShortAction, List.length_cons, LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | sellBudget units =>
    have := encodeShort_length_le units 8 hb
    simp only [encodeShortAction, List.length_cons, LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | deal a =>
    have := encodeShortDeal_length_le a hb
    simp only [encodeShortAction, List.length_cons, LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | swap a =>
    cases a with
    | order n r q m =>
      have := hid n; have := hid r
      have := encodeShort_length_le q 32 hb.1; have := encodeShort_length_le m 32 hb.2
      simp only [encodeShortAction, List.length_cons, List.length_append,
        LocalPolicy.MAX_POLICY_ENCODE_BYTES]
      omega
    | settle n r x o =>
      have := hid n; have := hid r; have := hid x
      have := encodeShort_length_le o 32 hb
      simp only [encodeShortAction, List.length_cons, List.length_append,
        LocalPolicy.MAX_POLICY_ENCODE_BYTES]
      omega
  | topUpActionBudget x units =>
    have := hid x; have := encodeShort_length_le units 8 hb.2
    simp only [encodeShortAction, List.length_cons, List.length_append,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | deposit r x a d =>
    have := hid r; have := hid x
    have := encodeShort_length_le a 32 hb.2.2.1; have := encodeShort_length_le d 8 hb.2.2.2
    simp only [encodeShortAction, List.length_cons, List.length_append,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | transfer r x y a =>
    have := hid r; have := hid x; have := hid y
    have := encodeShort_length_le a 32 hb.2.2.2
    simp only [encodeShortAction, List.length_cons, List.length_append,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega
  | mint r x a | burn r x a | reward r x a | distributeOthers r x a
  | proportionalDilute r x a =>
    have := hid r; have := hid x
    have := encodeShort_length_le a 32 hb.2.2
    simp only [encodeShortAction, List.length_cons, List.length_append,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES]
    omega

/-! ## Posted actions -/

/-- A signed action without its nonce, as a blob holds it. -/
structure PostedAction where
  /-- What is done. -/
  action : Action
  /-- Who signed it. -/
  signer : ActorId
  /-- The signature, over the other members and the signer's nonce. -/
  sig    : Signature
  /-- What the signer agrees to at most. -/
  limits : Limits
  deriving Repr, DecidableEq

/-- What a poster writes for a signed action. -/
def projectSigned (st : SignedAction) : PostedAction :=
  { action := st.action, signer := st.signer, sig := st.sig, limits := st.limits }

/-- The signed action a posted one stands for in state `es`: its nonce is
    the one the ledger expects from the signer.  An action signed for
    another nonce then fails its signature check. -/
def expandProjection (es : ExtendedState) (p : PostedAction) : SignedAction :=
  { action := p.action, signer := p.signer, nonce := expectsNonce es p.signer, sig := p.sig,
    limits := p.limits }

/-- Write a signer's limits: one byte for "relay only", 1 or 0, then the
    highest charge and the last turn. -/
def encodeLimits (l : Limits) : Stream :=
  UInt8.ofNat l.relayOnly.toNat :: (encodeShort l.maxCharge.toNat ++ encodeShort l.lastTurn.toNat)

/-- Read a signer's limits. -/
def readLimits : Stream → Option (Limits × Stream)
  | [] => none
  | flags :: s =>
    if flags ≤ 1 then do
      let (maxCharge, s) ← readId s
      let (lastTurn, s) ← readId s
      return ({ maxCharge, lastTurn, relayOnly := flags == 1 }, s)
    else none

/-- Read back a signer's limits. -/
theorem readLimits_encode (l : Limits) (rest : Stream) :
    readLimits (encodeLimits l ++ rest) = some (l, rest) := by
  obtain ⟨maxCharge, lastTurn, relayOnly⟩ := l
  cases relayOnly <;>
    simp [encodeLimits, readLimits, List.append_assoc, readId_encodeShort]

/-- Limits take at most 19 bytes. -/
theorem encodeLimits_length_le (l : Limits) : (encodeLimits l).length ≤ 19 := by
  have := encodeShort_length_le _ 8 l.maxCharge.toNat_lt
  have := encodeShort_length_le _ 8 l.lastTurn.toNat_lt
  simp only [encodeLimits, List.length_cons, List.length_append]
  omega

/-- The bytes of a posted action: signer, signature, limits, action. -/
def PostedAction.encode (p : PostedAction) : Stream :=
  encodeShort p.signer.toNat ++
    (p.sig.data.toList ++ (encodeLimits p.limits ++ encodeShortAction p.action))

/-- What a posted action needs in order to be written: every field inside
    its width and a signature of the one length.  The width gate asks the
    same of an admitted action. -/
def PostedAction.fits (p : PostedAction) : Prop :=
  Action.fieldsBounded p.action ∧ registeredKeyFits p.action = true ∧
    p.sig.size = wireSignatureSize

instance (p : PostedAction) : Decidable p.fits := by
  unfold PostedAction.fits; infer_instance

/-- Read a posted action, refusing one the width gate would refuse
    whatever the state.  What follows it is left to the slot reader, which
    accepts zeros only. -/
def PostedAction.decode (s : Stream) : Option PostedAction := do
  let (signer, s) ← readId s
  let (sig, s) ← readBytes wireSignatureSize s
  let (limits, s) ← readLimits s
  let (action, _) ← readShortAction s
  let p : PostedAction := { action, signer, sig := ⟨sig.toArray⟩, limits }
  if p.fits then some p else none

/-- How many slots a posted action takes. -/
def PostedAction.slots (p : PostedAction) : Nat := slotCount p.encode

/-- How many slots an action takes: a signed one as many as its posted
    bytes fill, and a queued one is one entry. -/
def _root_.LegalKernel.Authority.LedgerAction.slots (st : LedgerAction) : Nat :=
  match st.origin with
  | .signed _ sig _ limits => PostedAction.slots ⟨st.action, st.signer, sig, limits⟩
  | .queued | .deposited => 1

/-- A posted action as the ledger runs it in state `es`, at a posting's
    rates. -/
def PostedAction.toLedger (es : ExtendedState) (rates : SlotRates) (p : PostedAction) :
    LedgerAction :=
  (expandProjection es p).toLedger (rates.terms p.slots)

/-- Posted actions as slot contents. -/
def postedCodec : SlotCodec PostedAction :=
  { encode := PostedAction.encode, decode := PostedAction.decode }

/-- An action the width gate lets through, with a signature of the right
    length, can be posted. -/
@[api] theorem projectSigned_fits (st : SignedAction) (terms : Terms) (es : ExtendedState)
    (hgate : widthGate (st.toLedger terms) es = true) (hsig : st.sig.size = wireSignatureSize) :
    (projectSigned st).fits := by
  simp only [widthGate, widthGateAt, Bool.and_eq_true, decide_eq_true_eq] at hgate
  exact ⟨hgate.1.1.1, hgate.1.1.2, hsig⟩

/-- Read back a posted action, whatever follows it. -/
theorem readPosted_encode (p : PostedAction) (rest : Stream) (h : p.fits) :
    PostedAction.decode (p.encode ++ rest) = some p := by
  have hlen : p.sig.data.toList.length = wireSignatureSize := h.2.2
  simp [PostedAction.decode, PostedAction.encode, readId_encodeShort,
    readBytes_append _ _ _ hlen, readLimits_encode, readShortAction_encode _ _ h.1 h.2.1, h]

/-- What is read fits. -/
theorem fits_of_decode {s : Stream} {p : PostedAction} (h : PostedAction.decode s = some p) :
    p.fits := by
  simp only [PostedAction.decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  split at h <;> simp_all

/-- **What a slot does fits**: every field inside its width, a policy
    inside its limit, a key and a signature of the one length. -/
@[api] theorem headResult_fits {slots : List Stream} {p : PostedAction}
    (h : headResult postedCodec slots = some p) : p.fits := by
  unfold headResult at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · next hdec =>
      split at h
      · cases h; exact fits_of_decode hdec
      · cases h

/-- **An admissible action fits its slots.**  Whatever its kind, it is read
    back from a blob and takes at most ten of them. -/
@[api] theorem posted_fits_slots (p : PostedAction) (h : p.fits) : postedCodec.Writes p := by
  refine ⟨by simp [postedCodec, PostedAction.encode, encodeShort], ?_, ?_⟩
  · have := encodeShort_length_le p.signer.toNat 8 p.signer.toNat_lt
    have hlen : p.sig.data.toList.length = wireSignatureSize := h.2.2
    have := encodeLimits_length_le p.limits
    have := encodeShortAction_length_le p.action h.1 h.2.1
    simp only [postedCodec, PostedAction.encode, List.length_append, hlen, wireSignatureSize,
      LocalPolicy.MAX_POLICY_ENCODE_BYTES, slotContentBytes, maxActionSlots] at this ⊢
    omega
  · exact fun k => readPosted_encode p _ h

/-- **What a blob holds is what was signed.**  In a state where a signed
    action is admissible, its posted form expands to that very action, so
    the verifier checks the signature over the bytes the signer saw. -/
@[api] theorem expandProjection_sound
    (verify : PublicKey → ByteArray → Signature → Bool) (P : AuthorityPolicy)
    (deploymentId : ByteArray) (es : ExtendedState) (st : SignedAction)
    (h : AdmissibleWith verify P deploymentId es st) :
    expandProjection es (projectSigned st) = st := by
  have hn : st.nonce = expectsNonce es st.signer := h.2.1.1
  cases st
  simp_all [expandProjection, projectSigned]

end Encoding
end LegalKernel
