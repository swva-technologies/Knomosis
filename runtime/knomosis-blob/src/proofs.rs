// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Commitments and openings.
//!
//! L1 checks an opening with the EIP-2537 precompiles, which take G1
//! points uncompressed: 128 bytes, each coordinate padded to 64.  The
//! point-evaluation precompile takes them compressed.

use c_kzg::{ethereum_kzg_settings, Blob, Bytes32, KzgSettings};
use crypto_bigint::{NonZero, U256};
use sha2::{Digest, Sha256};

/// Bytes of a blob: 4,096 field elements.
pub const BLOB_BYTES: usize = 32 * ELEMENTS;

/// Elements in a blob.
const ELEMENTS: usize = 4096;
/// Elements in a cell.
const CELL_ELEMENTS: usize = 64;
/// Cells that hold data; the rest are the extension `PeerDAS` samples.
const DATA_CELLS: usize = ELEMENTS / CELL_ELEMENTS;

/// The order of the BLS12-381 scalar field.
const SCALAR_ORDER: &str = "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001";
/// The 4,096th root of unity EIP-4844 evaluates at.
const ROOT_OF_UNITY: &str = "564c0a11a0f704f4fc3e8acfe0f8245f0ad1347b378fbf96e206da11a5d36306";

/// Why a proof cannot be made.
#[derive(Debug, thiserror::Error)]
pub enum ProofError {
    /// Not the size of a blob.
    #[error("a blob is {BLOB_BYTES} bytes, not {0}")]
    BlobSize(usize),
    /// The range is empty or runs past the blob's data.
    #[error("{count} from {first} is outside the blob's data")]
    OutOfRange {
        /// The first cell or element asked for.
        first: usize,
        /// How many.
        count: usize,
    },
    /// The KZG library refused; an element at or above the scalar order is
    /// the usual cause.
    #[error("KZG: {0}")]
    Kzg(#[from] c_kzg::Error),
    /// The library returned a commitment or proof that is not on the curve.
    #[error("not a G1 point")]
    NotAPoint,
}

/// Neighbouring cells of one blob with their proofs, as the L1 opening
/// check takes them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CellOpening {
    /// The blob's commitment, uncompressed.
    pub commitment: [u8; 128],
    /// The first cell opened.
    pub first_cell: usize,
    /// The elements of the cells, 64 each.
    pub elements: Vec<[u8; 32]>,
    /// One proof for each cell, uncompressed.
    pub proofs: Vec<[u8; 128]>,
}

impl CellOpening {
    /// The bytes `BlobActionSource` takes: the commitment, the proofs, the
    /// elements.  The first cell is not in them, L1 works it out.
    #[must_use]
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.commitment.to_vec();
        out.extend(self.proofs.iter().flatten());
        out.extend(self.elements.iter().flatten());
        out
    }
}

/// One element of a blob with its proof, as the point-evaluation
/// precompile takes them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElementOpening {
    /// The versioned hash the blob transaction recorded.
    pub versioned_hash: [u8; 32],
    /// Where the blob's polynomial is evaluated.
    pub point: [u8; 32],
    /// The element.
    pub value: [u8; 32],
    /// The blob's commitment, compressed.
    pub commitment: [u8; 48],
    /// The proof, compressed.
    pub proof: [u8; 48],
}

impl ElementOpening {
    /// The precompile's 192-byte input.
    #[must_use]
    pub fn precompile_input(&self) -> [u8; 192] {
        let mut input = [0; 192];
        input[..32].copy_from_slice(&self.versioned_hash);
        input[32..64].copy_from_slice(&self.point);
        input[64..96].copy_from_slice(&self.value);
        input[96..144].copy_from_slice(&self.commitment);
        input[144..].copy_from_slice(&self.proof);
        input
    }
}

/// A blob, its commitment and the means to open it.
pub struct BlobProver {
    settings: &'static KzgSettings,
    blob: Box<Blob>,
    commitment: [u8; 48],
}

impl BlobProver {
    /// Commit to a blob, under Ethereum's own trusted setup.
    ///
    /// # Errors
    ///
    /// [`ProofError::BlobSize`] for the wrong length, [`ProofError::Kzg`]
    /// for an element that is not a scalar.
    pub fn new(blob: &[u8]) -> Result<Self, ProofError> {
        if blob.len() != BLOB_BYTES {
            return Err(ProofError::BlobSize(blob.len()));
        }
        let settings = ethereum_kzg_settings(0);
        let blob = Box::new(Blob::from_bytes(blob)?);
        let commitment = settings
            .blob_to_kzg_commitment(&blob)?
            .to_bytes()
            .into_inner();
        Ok(Self {
            settings,
            blob,
            commitment,
        })
    }

    /// The commitment, compressed.
    #[must_use]
    pub fn commitment(&self) -> [u8; 48] {
        self.commitment
    }

    /// The hash of the commitment that L1 records.
    #[must_use]
    pub fn versioned_hash(&self) -> [u8; 32] {
        let mut hash: [u8; 32] = Sha256::digest(self.commitment).into();
        hash[0] = 1;
        hash
    }

    /// Element `index` of the blob.
    fn element(&self, index: usize) -> [u8; 32] {
        let mut out = [0; 32];
        out.copy_from_slice(&self.blob[32 * index..32 * (index + 1)]);
        out
    }

    /// The blob's bytes.
    #[must_use]
    pub fn blob(&self) -> &[u8] {
        &self.blob[..]
    }

    /// The proofs of all 128 cells, compressed: what a transaction with
    /// blobs brings along for the nodes that sample them.
    ///
    /// # Errors
    ///
    /// The library fails.
    pub fn cell_proofs(&self) -> Result<Vec<[u8; 48]>, ProofError> {
        let (_, proofs) = self.settings.compute_cells_and_kzg_proofs(&self.blob)?;
        Ok(proofs.iter().map(|p| p.to_bytes().into_inner()).collect())
    }

    /// Open `count` cells from `first_cell` on.
    ///
    /// # Errors
    ///
    /// [`ProofError::OutOfRange`] when the range is empty or reaches past
    /// the data, and [`ProofError::Kzg`] when the library fails.
    pub fn open_cells(&self, first_cell: usize, count: usize) -> Result<CellOpening, ProofError> {
        let range = checked_range(first_cell, count, DATA_CELLS)?;
        let proofs = self.cell_proofs()?;
        Ok(CellOpening {
            commitment: uncompress(&self.commitment)?,
            first_cell,
            elements: (range.start * CELL_ELEMENTS..range.end * CELL_ELEMENTS)
                .map(|i| self.element(i))
                .collect(),
            proofs: proofs[range]
                .iter()
                .map(uncompress)
                .collect::<Result<_, _>>()?,
        })
    }

    /// Open one element.
    ///
    /// # Errors
    ///
    /// [`ProofError::OutOfRange`] when the blob has no such element, and
    /// [`ProofError::Kzg`] when the library fails.
    pub fn open_element(&self, index: usize) -> Result<ElementOpening, ProofError> {
        checked_range(index, 1, ELEMENTS)?;
        let point = evaluation_point(index);
        let (proof, value) = self
            .settings
            .compute_kzg_proof(&self.blob, &Bytes32::new(point))?;
        Ok(ElementOpening {
            versioned_hash: self.versioned_hash(),
            point,
            value: *value,
            commitment: self.commitment,
            proof: proof.to_bytes().into_inner(),
        })
    }
}

/// `first .. first + count`, when it is not empty and ends by `limit`.
fn checked_range(
    first: usize,
    count: usize,
    limit: usize,
) -> Result<std::ops::Range<usize>, ProofError> {
    match first.checked_add(count) {
        Some(end) if count > 0 && end <= limit => Ok(first..end),
        _ => Err(ProofError::OutOfRange { first, count }),
    }
}

/// Where element `index` sits: the root of unity whose exponent is the
/// index with its 12 bits reversed.
fn evaluation_point(index: usize) -> [u8; 32] {
    let order = NonZero::new(U256::from_be_hex(SCALAR_ORDER)).expect("the order is not zero");
    let mut power = U256::from_be_hex(ROOT_OF_UNITY);
    let mut point = U256::ONE;
    // Reversed, the highest of the 12 bits is the lowest of the exponent.
    for bit in (0..ELEMENTS.trailing_zeros()).rev() {
        if index >> bit & 1 == 1 {
            point = point.mul_mod(&power, &order);
        }
        power = power.mul_mod(&power, &order);
    }
    let mut out = [0; 32];
    out.copy_from_slice(point.to_be_bytes().as_ref());
    out
}

/// A compressed G1 point in EIP-2537's 128 bytes.
fn uncompress(point: &[u8; 48]) -> Result<[u8; 128], ProofError> {
    let mut out = [0; 128];
    // The point at infinity is all zeros there; an all-zero blob commits to it.
    if point[0] == 0xc0 {
        return Ok(out);
    }
    let affine = blst::min_pk::PublicKey::uncompress(point)
        .map_err(|_| ProofError::NotAPoint)?
        .serialize();
    out[16..64].copy_from_slice(&affine[..48]);
    out[80..].copy_from_slice(&affine[48..]);
    Ok(out)
}
