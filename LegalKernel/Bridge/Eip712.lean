-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Bridge.Eip712: the parts of EIP-712 every typed signature
here shares (Genesis Plan §15D.7).

EIP-712 signs `0x19 ‖ 0x01 ‖ domainSeparator ‖ structHash`.  This module
holds the prefix, the 32-byte number encoding, and the domain separator
of the L1-scoped messages (`KnomosisEip712.sol`).  What a user signs to
act on the ledger is `Authority/TypedAction.lean`.

The L1 domain declares `verifyingContract` as `bytes` and adds a
`rollupId`; a type string fixes how its members are encoded, so a
compliant signer computes these same bytes.

It also holds `CollisionFreeOn`, the one form in which this project
assumes anything about a hash: a hypothesis on the finite set of inputs
a theorem hashes, never an axiom.

This module is not part of the trusted computing base.
-/

import LegalKernel.Runtime.Hash
import LegalKernel.Meta.Attributes

namespace LegalKernel.Bridge

open LegalKernel.Encoding
open LegalKernel.Runtime

/-! ## Hash collision-resistance hypothesis

`CollisionFreeOn S h` says: `h` does not collide on the finite set
of pre-images `S`.  Stated as a Prop parameter (not an axiom), so
the EIP-712 theorems are *conditional* on the deployment-supplied
hash being collision-resistant on the pre-images each theorem
actually hashes.  Real-world security requires linking the
keccak256 binding (Workstream A.2).

**Why the hypothesis is scoped to a pre-image set.**  The obvious
statement — `∀ b₁ b₂, h b₁ = h b₂ → b₁ = b₂`, i.e. `h` injective on
*all* of `ByteArray` — is unsatisfiable for any hash with bounded
output, and Knomosis proves that bound: `Runtime.hashBytes_size`
gives `(hashBytes b).size = 32` for every `b`.  `ByteArray` is
infinite and the 32-byte arrays are finite, so no injection exists;
a global-injectivity hypothesis is refutable *inside Lean* and every
theorem conditioned on it is vacuously true.

Scoping to a finite pre-image set removes the contradiction while
keeping exactly the strength each proof uses: every proof below
applies the hypothesis at finitely many points, so the pre-image
list is read straight off the proof.  Satisfiability is exhibited:
`Meta/HashWitnesses.lean` gives a hash and a pre-image list for each
headline. -/

/-- A hash with 32-byte outputs, as `hashBytes` is
    (`Runtime.hashBytes_size`). -/
def Hash32 (H : ByteArray → ByteArray) : Prop := ∀ x, (H x).size = 32

/-- Hash collision-resistance predicate, scoped to a set of
    pre-images.  `CollisionFreeOn S h` says `h` is injective on `S`.
    Stated for any `ByteArray → ByteArray` function so it composes
    with both `hashBytes` and any future hash adaptor.  The Lean
    fallback (FNV-1a-64 padded) collides even on small sets;
    production deployments link keccak256 via `@[extern]`. -/
def CollisionFreeOn (S : List ByteArray) (h : ByteArray → ByteArray) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, h x = h y → x = y

/-- Apply the hypothesis at a pair of pre-images drawn from the set. -/
theorem CollisionFreeOn.apply {S : List ByteArray} {h : ByteArray → ByteArray}
    (hcf : CollisionFreeOn S h) {x y : ByteArray}
    (hx : x ∈ S) (hy : y ∈ S) (heq : h x = h y) : x = y :=
  hcf x hx y hy heq

/-- Collision-freeness on a set restricts to any subset.  This is
    what lets an inductive proof hand its induction hypothesis the
    tail of the pre-image list. -/
theorem CollisionFreeOn.mono {S S' : List ByteArray} {h : ByteArray → ByteArray}
    (hsub : ∀ x ∈ S', x ∈ S) (hcf : CollisionFreeOn S h) :
    CollisionFreeOn S' h :=
  fun x hx y hy heq => hcf x (hsub x hx) y (hsub y hy) heq

/-- Both halves of a concatenated pre-image list inherit the
    hypothesis. -/
theorem CollisionFreeOn.append_left {S₁ S₂ : List ByteArray}
    {h : ByteArray → ByteArray} (hcf : CollisionFreeOn (S₁ ++ S₂) h) :
    CollisionFreeOn S₁ h :=
  hcf.mono (fun _ hx => List.mem_append_left _ hx)

/-- Symmetric counterpart of `CollisionFreeOn.append_left`. -/
theorem CollisionFreeOn.append_right {S₁ S₂ : List ByteArray}
    {h : ByteArray → ByteArray} (hcf : CollisionFreeOn (S₁ ++ S₂) h) :
    CollisionFreeOn S₂ h :=
  hcf.mono (fun _ hx => List.mem_append_right _ hx)

/-! ## ByteArray helper lemmas

Two small auxiliary lemmas for ByteArray manipulation.  Both lift
List-level identities to ByteArray-level ones via `.data.toList`. -/

/-- ByteArray equality reduces to `.data.toList` equality (since
    arrays are determined by their underlying lists). -/
theorem byteArray_eq_of_data_toList_eq (a b : ByteArray)
    (h : a.data.toList = b.data.toList) : a = b := by
  cases a with
  | mk a' =>
    cases b with
    | mk b' =>
      show ByteArray.mk _ = ByteArray.mk _
      congr 1
      exact Array.toList_inj.mp h

/-- ByteArray append injectivity at a fixed-size left boundary:
    if `a ++ b = c ++ d` and `a.size = c.size`, then `a = c`
    and `b = d`.  Lifts `List.append_inj` via `.data.toList`. -/
theorem byteArray_append_inj_of_size_left
    (a b c d : ByteArray) (h : a ++ b = c ++ d) (hs : a.size = c.size) :
    a = c ∧ b = d := by
  have hlist : (a ++ b).data.toList = (c ++ d).data.toList := by rw [h]
  have hlist' :
      a.data.toList ++ b.data.toList = c.data.toList ++ d.data.toList := hlist
  have ha_size : a.data.toList.length = c.data.toList.length := by
    show a.size = c.size
    exact hs
  obtain ⟨h_a, h_b⟩ := List.append_inj hlist' ha_size
  exact ⟨byteArray_eq_of_data_toList_eq a c h_a,
         byteArray_eq_of_data_toList_eq b d h_b⟩

/-! ## EIP-712 prefix and type strings -/

/-- The EIP-712 magic bytes "\x19\x01" prefix.  Required by the
    EIP-712 spec to distinguish typed-data signatures from raw
    signatures and personal-sign messages. -/
def eip712Prefix : ByteArray := ByteArray.mk #[0x19, 0x01]

/-- The EIP-712 prefix is exactly 2 bytes.  Used in the
    fixed-size-boundary extraction proofs. -/
theorem eip712Prefix_size : eip712Prefix.size = 2 := rfl

/-- The canonical EIP-712 type string for the Knomosis-on-Ethereum
    domain separator.  Five fields: `name`, `version`, `chainId`,
    `rollupId`, `verifyingContract`.  The first two are standard
    EIP-712 `EIP712Domain` fields; `chainId` is the L1 chain id;
    `rollupId` is our deployment-specific extension; and
    `verifyingContract` is declared `bytes` (rather than the
    standard `address`) so the EIP-712 spec's
    "hash-before-encoding" rule applies — matching the hash-based
    canonicalisation in `domainPreHash`.  Hashed once per
    deployment to produce `eip712DomainTypeHash`. -/
def eip712DomainTypeString : String :=
  "EIP712Domain(string name,string version,uint256 chainId," ++
  "uint256 rollupId,bytes verifyingContract)"

variable {H : ByteArray → ByteArray}

/-- The 32-byte type hash for the EIP-712 domain.  Equals
    `keccak256(eip712DomainTypeString)` under a production
    keccak256 binding. -/
def eip712DomainTypeHash (H : ByteArray → ByteArray) : ByteArray :=
  H eip712DomainTypeString.toUTF8

/-- The domain type hash has size 32 (matching the unified hash
    width). -/
theorem eip712DomainTypeHash_size (hH : Hash32 H) : (eip712DomainTypeHash H).size = 32 :=
  hH _

/-! ## 32-byte big-endian uint encoding

EIP-712 encodes `uint256` (and any uint that fits) as 32-byte
big-endian.  Composes `natToBytesLE n 32` with `List.reverse` to
get the BE form. -/

/-- 32-byte big-endian encoding of a `Nat` (EIP-712 `uint256` shape).
    Pads with leading zero bytes; truncates to 32 bytes for inputs
    exceeding `2^256`. -/
def encodeUint256BE (n : Nat) : ByteArray :=
  ByteArray.mk (natToBytesLE n 32).reverse.toArray

/-- The 32-byte BE encoding has size exactly 32. -/
theorem encodeUint256BE_size (n : Nat) : (encodeUint256BE n).size = 32 := by
  show (ByteArray.mk (natToBytesLE n 32).reverse.toArray).size = 32
  show (natToBytesLE n 32).reverse.toArray.size = 32
  rw [List.size_toArray, List.length_reverse]
  exact natToBytesLE_length n 32

/-- `encodeUint256BE` is injective on inputs `< 2^256`.  Lifted from
    the LE-codec round-trip via `List.reverse_inj`. -/
theorem encodeUint256BE_injective
    (n₁ n₂ : Nat) (h₁ : n₁ < 256 ^ 32) (h₂ : n₂ < 256 ^ 32)
    (h : encodeUint256BE n₁ = encodeUint256BE n₂) : n₁ = n₂ := by
  -- Lift to the underlying lists.
  have hbytes : (natToBytesLE n₁ 32).reverse = (natToBytesLE n₂ 32).reverse := by
    have hba : ByteArray.mk (natToBytesLE n₁ 32).reverse.toArray =
               ByteArray.mk (natToBytesLE n₂ 32).reverse.toArray := h
    have harr : (natToBytesLE n₁ 32).reverse.toArray =
                (natToBytesLE n₂ 32).reverse.toArray := by
      injection hba
    -- Lift Array equality to List equality via toList.
    have hl : (natToBytesLE n₁ 32).reverse.toArray.toList =
              (natToBytesLE n₂ 32).reverse.toArray.toList := by rw [harr]
    rwa [List.toList_toArray, List.toList_toArray] at hl
  -- Reverse-inject to get LE bytes equal.
  have hle : natToBytesLE n₁ 32 = natToBytesLE n₂ 32 :=
    List.reverse_inj.mp hbytes
  -- Apply LE round-trip to recover n.
  have hr₁ := natFromBytesLE_natToBytesLE n₁ 32 h₁
  have hr₂ := natFromBytesLE_natToBytesLE n₂ 32 h₂
  rw [hle] at hr₁
  -- hr₁ : natFromBytesLE (natToBytesLE n₂ 32) 32 = .ok (n₁, [])
  -- hr₂ : natFromBytesLE (natToBytesLE n₂ 32) 32 = .ok (n₂, [])
  have heq : (Except.ok (n₁, ([] : Stream)) : Except DecodeError (Nat × Stream)) =
             Except.ok (n₂, []) := hr₁.symm.trans hr₂
  exact (Prod.mk.injEq _ _ _ _).mp (Except.ok.inj heq) |>.1

/-- `2 ^ 64 ≤ 256 ^ 32` — used to widen UInt64-bounded nonces /
    chainIds to the `< 256 ^ 32` precondition of
    `encodeUint256BE_injective`. -/
private theorem pow_2_64_le_pow_256_32 : (2 : Nat) ^ 64 ≤ 256 ^ 32 := by
  have h : (256 : Nat) ^ 32 = 2 ^ 256 := by
    show ((2 : Nat) ^ 8) ^ 32 = 2 ^ 256
    rw [← Nat.pow_mul]
  rw [h]
  exact Nat.pow_le_pow_right (by decide : (1 : Nat) ≤ 2) (by decide : 64 ≤ 256)

/-- Convenience: `encodeUint256BE` is injective on UInt64-bounded
    inputs (which is the deployment-relevant case for `chainId`
    and `rollupId`). -/
theorem encodeUint256BE_injective_uint64
    (n₁ n₂ : Nat) (h₁ : n₁ < 2 ^ 64) (h₂ : n₂ < 2 ^ 64)
    (h : encodeUint256BE n₁ = encodeUint256BE n₂) : n₁ = n₂ := by
  have hb₁ : n₁ < 256 ^ 32 := Nat.lt_of_lt_of_le h₁ pow_2_64_le_pow_256_32
  have hb₂ : n₂ < 256 ^ 32 := Nat.lt_of_lt_of_le h₂ pow_2_64_le_pow_256_32
  exact encodeUint256BE_injective n₁ n₂ hb₁ hb₂ h

/-! ## Domain separator -/

/-- EIP-712 domain parameters.  Bundled as a structure so the
    `eip712DomainSeparator_distinguishes` theorem can quantify
    over all five fields uniformly. -/
structure DomainParams where
  /-- Application name, e.g. `"KnomosisRollup"`.  Hashed for
      canonicalisation. -/
  name : ByteArray
  /-- Protocol version, e.g. `"1"`.  Hashed for canonicalisation. -/
  version : ByteArray
  /-- The L1 chain id: these messages are verified by a contract on L1,
      so their replay protection is scoped to its chain. -/
  chainId : Nat
  /-- Deployment-specific rollup id.  `0` today. -/
  rollupId : Nat
  /-- L1 contract address that verifies signatures (the
      `KnomosisBridge.sol` deployment).  Hashed in our canonical
      form (deviation from EIP-712 spec, which left-pads). -/
  verifyingContract : ByteArray
  deriving DecidableEq

/-- The canonical pre-hash bytes for the domain separator.
    Concatenates the six 32-byte fields in EIP-712 order. -/
def domainPreHash (H : ByteArray → ByteArray) (p : DomainParams) : ByteArray :=
  eip712DomainTypeHash H ++
  H p.name ++
  H p.version ++
  encodeUint256BE p.chainId ++
  encodeUint256BE p.rollupId ++
  H p.verifyingContract

/-- The EIP-712 domain separator.  Equals `keccak256(domainPreHash p)`
    under production. -/
def eip712DomainSeparator (H : ByteArray → ByteArray) (p : DomainParams) : ByteArray :=
  H (domainPreHash H p)

/-- The domain separator has size 32. -/
theorem eip712DomainSeparator_size (hH : Hash32 H) (p : DomainParams) :
    (eip712DomainSeparator H p).size = 32 :=
  hH _

/-! ## `eip712DomainSeparator_distinguishes`

Distinct `DomainParams` produce distinct `eip712DomainSeparator`
outputs under collision-free hashing.

The proof argues that distinct params produce distinct
`domainPreHash` byte sequences (by injectivity of the per-field
encodings), and collision-free hashing preserves
distinguishability.

For the per-field injectivity:
  * `name` and `version` differ ⇒ `hashBytes name`, `hashBytes
    version` differ (under collision-free `hashBytes`).
  * `chainId` and `rollupId` differ ⇒ their 32-byte BE encodings
    differ at fixed positions.
  * `verifyingContract` differs ⇒ `hashBytes verifyingContract`
    differs.

Composing these via fixed-size-boundary extraction gives
`domainPreHash`-injectivity. -/

/-- The pre-images `domainPreHash_injective` hashes: the three
    variable-width `DomainParams` fields, for both parameter sets.
    The fixed-width fields (`chainId`, `rollupId`) are recovered by
    encoding injectivity, not by hashing, so they do not appear. -/
def domainPreHashPreimages (p₁ p₂ : DomainParams) : List ByteArray :=
  [ p₁.name, p₂.name
  , p₁.version, p₂.version
  , p₁.verifyingContract, p₂.verifyingContract ]

/-- Auxiliary: `domainPreHash` is injective on `DomainParams`
    under collision-free hashing of the variable-width fields.

    The `chainId` and `rollupId` fields require additional
    bounded-input hypotheses (since `encodeUint256BE` is only
    injective for inputs `< 2^256`), which we supply as side
    conditions.  Real-world `chainId`s and `rollupId`s fit in
    `uint64` (well below the bound). -/
theorem domainPreHash_injective
    (hH : Hash32 H) (p₁ p₂ : DomainParams)
    (hcf : CollisionFreeOn (domainPreHashPreimages p₁ p₂) H)
    (hcb₁ : p₁.chainId < 256 ^ 32) (hcb₂ : p₂.chainId < 256 ^ 32)
    (hrb₁ : p₁.rollupId < 256 ^ 32) (hrb₂ : p₂.rollupId < 256 ^ 32)
    (h : domainPreHash H p₁ = domainPreHash H p₂) :
    p₁ = p₂ := by
  unfold domainPreHash at h
  -- The concatenation tree is left-associative.  We peel off fields
  -- right-to-left at fixed 32-byte boundaries, producing one field
  -- equality per peel.  Each `byteArray_append_inj_of_size_left`
  -- call discharges the `.size` equality with a chain of
  -- `ByteArray.size_append` rewrites + the per-field size lemmas.
  -- 1) Peel verifyingContract:
  have h_size₅ :
      (eip712DomainTypeHash H ++ H p₁.name ++ H p₁.version ++
          encodeUint256BE p₁.chainId ++ encodeUint256BE p₁.rollupId).size =
      (eip712DomainTypeHash H ++ H p₂.name ++ H p₂.version ++
          encodeUint256BE p₂.chainId ++ encodeUint256BE p₂.rollupId).size := by
    simp only [ByteArray.size_append, eip712DomainTypeHash_size hH,
      hH _, encodeUint256BE_size]
  obtain ⟨h_left₅, h_vc⟩ :=
    byteArray_append_inj_of_size_left _ _ _ _ h h_size₅
  have hvc : p₁.verifyingContract = p₂.verifyingContract :=
    hcf.apply (by simp [domainPreHashPreimages])
      (by simp [domainPreHashPreimages]) h_vc
  -- 2) Peel rollupId:
  have h_size₄ :
      (eip712DomainTypeHash H ++ H p₁.name ++ H p₁.version ++
          encodeUint256BE p₁.chainId).size =
      (eip712DomainTypeHash H ++ H p₂.name ++ H p₂.version ++
          encodeUint256BE p₂.chainId).size := by
    simp only [ByteArray.size_append, eip712DomainTypeHash_size hH,
      hH _, encodeUint256BE_size]
  obtain ⟨h_left₄, h_rid⟩ :=
    byteArray_append_inj_of_size_left _ _ _ _ h_left₅ h_size₄
  have hrid : p₁.rollupId = p₂.rollupId :=
    encodeUint256BE_injective _ _ hrb₁ hrb₂ h_rid
  -- 3) Peel chainId:
  have h_size₃ :
      (eip712DomainTypeHash H ++ H p₁.name ++ H p₁.version).size =
      (eip712DomainTypeHash H ++ H p₂.name ++ H p₂.version).size := by
    simp only [ByteArray.size_append, eip712DomainTypeHash_size hH,
      hH _]
  obtain ⟨h_left₃, h_cid⟩ :=
    byteArray_append_inj_of_size_left _ _ _ _ h_left₄ h_size₃
  have hcid : p₁.chainId = p₂.chainId :=
    encodeUint256BE_injective _ _ hcb₁ hcb₂ h_cid
  -- 4) Peel version:
  have h_size₂ :
      (eip712DomainTypeHash H ++ H p₁.name).size =
      (eip712DomainTypeHash H ++ H p₂.name).size := by
    simp only [ByteArray.size_append, eip712DomainTypeHash_size hH,
      hH _]
  obtain ⟨h_left₂, h_ver⟩ :=
    byteArray_append_inj_of_size_left _ _ _ _ h_left₃ h_size₂
  have hver : p₁.version = p₂.version :=
    hcf.apply (by simp [domainPreHashPreimages])
      (by simp [domainPreHashPreimages]) h_ver
  -- 5) Peel name (the only remaining field at the leftmost position):
  have h_size₁ :
      (eip712DomainTypeHash H).size = (eip712DomainTypeHash H).size := rfl
  obtain ⟨_, h_name⟩ :=
    byteArray_append_inj_of_size_left _ _ _ _ h_left₂ h_size₁
  have hname : p₁.name = p₂.name :=
    hcf.apply (by simp [domainPreHashPreimages])
      (by simp [domainPreHashPreimages]) h_name
  -- Combine all field equalities into structure equality.
  cases p₁; cases p₂
  simp_all

/-- Theorem #25: distinct `DomainParams` produce distinct
    `eip712DomainSeparator` values, under collision-free hashing
    plus bounded-input hypotheses on `chainId` and `rollupId`.

    The bounded-input hypothesis is satisfied for every real-world
    chain (Ethereum mainnet uses chainId = 1; the largest
    standardised chainId fits in `uint64`).  At the deployment
    boundary, the runtime adaptor enforces the bound. -/
theorem eip712DomainSeparator_distinguishes
    (hH : Hash32 H) (p₁ p₂ : DomainParams)
    (hcf : CollisionFreeOn
      (domainPreHash H p₁ :: domainPreHash H p₂ :: domainPreHashPreimages p₁ p₂) H)
    (hcb₁ : p₁.chainId < 256 ^ 32) (hcb₂ : p₂.chainId < 256 ^ 32)
    (hrb₁ : p₁.rollupId < 256 ^ 32) (hrb₂ : p₂.rollupId < 256 ^ 32)
    (h_neq : p₁ ≠ p₂) :
    eip712DomainSeparator H p₁ ≠ eip712DomainSeparator H p₂ := by
  intro h_eq
  apply h_neq
  unfold eip712DomainSeparator at h_eq
  have h_pre : domainPreHash H p₁ = domainPreHash H p₂ :=
    hcf.apply (by simp) (by simp) h_eq
  exact domainPreHash_injective hH p₁ p₂
    (hcf.mono (fun _ hx => by simp [hx])) hcb₁ hcb₂ hrb₁ hrb₂ h_pre

end LegalKernel.Bridge
