-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Blanc.Lift.MemFacts
import Knomosis.Blob.Domain

/-!
Knomosis.Blob.Spec: when an opening shows what cells of a blob hold (MV.2b).

`Opens` is the check of `CellOpening` as mathematics: the commitment in the
opening has the versioned hash that L1 recorded, and one pairing equation
holds for all the cells, each multiplied by a factor that nobody can choose.
That the elements of such an opening are those of the blob is the assumption
on KZG commitments that EIP-4844 itself makes, with the Fiat-Shamir one for
the factors.
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Finset

/-- What the precompiled contracts compute, by address: `none` where one refuses its input. -/
abbrev Precompiles : Type := U256 → Bytes → Option Bytes

/-- The word at byte `i`. -/
def wordIn (xs : Bytes) (i : ℕ) : U256 := Bytes.toU256 (xs.sliceD i 32 0)

/-- The modulus of the base field of BLS12-381. -/
def fieldModulus : ℕ :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

variable (o : Bytes) (first cells : ℕ)

/-- The commitment's y coordinate. -/
def commitmentY : ℕ := (wordIn o 64).toNat * 2 ^ 256 + (wordIn o 96).toNat

/-- The commitment's x coordinate, in 48 bytes. -/
def commitmentX : Bytes := o.sliceD 16 48 0

open Classical in
/-- The first byte's flags in the 48-byte form: compressed; infinity; and the larger root of the two. -/
noncomputable def flags : UInt8 :=
  if commitmentY o = 0 ∧ commitmentX o = List.replicate 48 0 then 0xc0
  else if fieldModulus < 2 * commitmentY o then 0xa0 else 0x80

/-- The commitment in the 48-byte form that is hashed. -/
noncomputable def compressed : Bytes :=
  ((commitmentX o).headD 0 ||| flags o) :: (commitmentX o).tail

/-- EIP-4844's hash: a SHA-256 with its first byte set to one. -/
def versioned (digest : U256) : U256 := (2 ^ 248 + digest.toNat % 2 ^ 248).toU256

/-- Element `j` of the opened cells. -/
def element (j : ℕ) : U256 := wordIn o (128 * (cells + 1) + 32 * j)

/-- The proof of the cell `k` places after the first. -/
def proof (k : ℕ) : Bytes := o.sliceD (128 * (k + 1)) 128 0

/-- The hash of the whole input, from which the factors come. -/
def seed : U256 := keccakBytes (first.toU256.toBytes ++ o)

/-- The factor of cell `k`: one, and then 128 bits of a hash. -/
def factor (k : ℕ) : Scalar :=
  if k = 0 then 1 else ((keccakBytes ((seed o first).toBytes ++ k.toU256.toBytes)).toNat / 2 ^ 128 : ℕ)

/-- The values of cell `k`. -/
def values (k m : ℕ) : Scalar := (element o cells (64 * k + m)).toNat

/-- Coefficient `i` of minus the sum of the cells' polynomials, each times its factor. -/
def interpolated (i : ℕ) : Scalar :=
  -∑ k ∈ range cells, factor o first k * coeff (first + k) (values o cells k) i

/-- A term of a multi-scalar multiplication, for EIP-2537. -/
def term (point : Bytes) (s : Scalar) : Bytes := point ++ s.val.toU256.toBytes

/-- Power `i` of τ on the first curve, from the trusted setup's code. -/
def setupPoint (setup : ByteArray) (i : ℕ) : Bytes := setup.sliceD (1 + 128 * i) 128 0

/-- The terms of `Σ r_k (C - [I_k] + h_k^64 π_k)`. -/
def leftTerms (setup : ByteArray) : Bytes :=
  (List.range 64).flatMap (fun i => term (setupPoint setup i) (interpolated o first cells i)) ++
    term (o.sliceD 0 128 0) (∑ k ∈ range cells, factor o first k) ++
    (List.range cells).flatMap fun k => term (proof o k) (point (64 * (first + k)) ^ 64 * factor o first k)

/-- The terms of `Σ r_k π_k`. -/
def rightTerms : Bytes := (List.range cells).flatMap fun k => term (proof o k) (factor o first k)

/-- Minus the generator of the second curve. -/
def negG2 : Bytes := [
  0x00000000000000000000000000000000024aa2b2f08f0a91260805272dc51051,
  0xc6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
  0x0000000000000000000000000000000013e02b6052719f607dacd3a088274f65,
  0x596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e,
  0x000000000000000000000000000000000d1b3cc2c7027888be51d9ef691d77bc,
  0xb679afda66c73f17f9ee3837a55024f78c71363275a75d75d86bab79f74782aa,
  0x0000000000000000000000000000000013fa4d4a0ad8b1ce186ed5061789213d,
  0x993923066dddaf1040bc3ff59f825c78df74f2d75467e25e0f55f8a00fa030ed].flatMap fun n => (Nat.toU256 n).toBytes

/-- The 64th power of τ on the second curve, of Ethereum's trusted setup. -/
def tau64G2 : Bytes := [
  0x0000000000000000000000000000000012838a761053437883c3e01ba616670c,
  0xea843754548ef84bcc397de2369adcca2ab54cd73c55dc68d87aec3fc2fe4f10,
  0x0000000000000000000000000000000012dcc5a1c8c3e1b28b1524e3dd6dbecd,
  0x63017c9201da9dbe077f1b82adc08c50169f56fc7b5a3b28ec6b89254de3e2fd,
  0x0000000000000000000000000000000001ae6000d8e795efa3e96b939df6861d,
  0xb9f6bcff35b4694605ad5fdaf950fec9ae3e9c7e28da965024ed859c18db9c73,
  0x00000000000000000000000000000000056e7a04ea62222711a986e4f4f38ba4,
  0x909ea2f4cb8abe56fec9fe9bcfadbcea5fb660bc4b1032ed359261d74d2ba725].flatMap fun n => (Nat.toU256 n).toBytes

/-- The precompiled contracts that the check asks: SHA-256, sums of points, and pairings. -/
def Used (t : U256) : Prop := t = Nat.toU256 2 ∨ t = Nat.toU256 12 ∨ t = Nat.toU256 15

/-- `e(l, -G2) · e(r, [τ^64]G2) = 1`, for the sums `l` and `r` of the terms. -/
def PairingHolds (pre : Precompiles) (left right : Bytes) : Prop :=
  ∃ l r, pre (Nat.toU256 12) left = some l ∧ l.length = 128 ∧ pre (Nat.toU256 12) right = some r ∧ r.length = 128 ∧
    pre (Nat.toU256 15) (l ++ negG2 ++ r ++ tau64G2) = some (Nat.toU256 1).toBytes

/-- **The opening `o` shows the `cells` cells from `first` on** of the blob with versioned hash `content`. -/
structure Opens (pre : Precompiles) (setup : ByteArray) (content : U256) : Prop where
  /-- There is a cell. -/
  some : 0 < cells
  /-- They hold data. -/
  data : first + cells ≤ 64
  /-- The commitment, a proof for each cell, and their elements. -/
  length : o.length = 128 * (cells + 1) + 2048 * cells
  /-- The commitment is the blob's. -/
  hash : ∃ d, pre (Nat.toU256 2) (compressed o) = Option.some d ∧ versioned (Bytes.toU256 d) = content
  /-- The elements are scalars. -/
  scalars : ∀ j < 64 * cells, (element o cells j).toNat < order
  /-- The equation of the opening. -/
  pairing : PairingHolds pre (leftTerms o first cells setup) (rightTerms o first cells)

end Knomosis.Blob
