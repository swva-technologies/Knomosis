// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What the holders of turns promised, kept on disk.
//!
//! A holder loses its bond if L1 ends up with something else in a slot than
//! it promised.  So a promise is on disk before anybody sees it, and what is
//! kept here is what is posted, whatever becomes of the log.  Another node
//! keeps what it was promised, for that is the evidence.
//!
//! Each turn has a file, named after the block that opened it as well.  If L1
//! replaces that block, its promises count for nothing, unless L1 changes its
//! mind once more.

use std::fs::{File, OpenOptions};
use std::io::{Read, Write};
use std::path::PathBuf;

use knomosis_kernel_process::peers::Promise;
use knomosis_kernel_process::wire::SLOT_BYTES;

use crate::inbox::{Word, TURN_BLOCKS, TURN_SLOTS};

/// For how many turns a file is kept.  L1 takes evidence for 8,191 blocks,
/// and only once the turn has closed.
const KEPT_TURNS: u64 = 8191 / TURN_BLOCKS + 2;

/// The directory with a file for each turn.
#[derive(Clone, Debug)]
pub struct Store(PathBuf);

impl Store {
    /// The store in a directory, which is made if it is not there.
    ///
    /// # Errors
    ///
    /// It cannot be made.
    pub fn open(directory: PathBuf) -> std::io::Result<Self> {
        std::fs::create_dir_all(&directory)?;
        Ok(Self(directory))
    }

    /// What was promised in `turn`, which the block `opening` opened, from the
    /// slot `first` on.
    ///
    /// # Errors
    ///
    /// The file cannot be read or written.
    pub fn turn(&self, turn: u64, opening: Word, first: u32) -> std::io::Result<Kept> {
        let path = self.0.join(format!("{turn}-{}", hex::encode(opening)));
        let mut file = OpenOptions::new()
            .read(true)
            .append(true)
            .create(true)
            .open(path)?;
        // The name is on disk with the first promise.
        File::open(&self.0)?.sync_all()?;
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)?;
        let (promises, length) = Promise::read_all(&bytes);
        // What a crash cut short was seen by nobody.
        if length < bytes.len() {
            file.set_len(length as u64)?;
        }
        let mut kept = Kept {
            file,
            opening,
            first,
            promises: Vec::new(),
            elements: Vec::new(),
        };
        for promise in promises {
            kept.take(promise);
        }
        Ok(kept)
    }

    /// The turns that something is kept of, each with the hash of the block that
    /// opened it.
    ///
    /// # Errors
    ///
    /// The directory cannot be read.
    pub fn turns(&self) -> std::io::Result<Vec<(u64, Word)>> {
        let mut turns = Vec::new();
        for entry in std::fs::read_dir(&self.0)? {
            let entry = entry?;
            let of = |name: &str| {
                let (turn, opening) = name.split_once('-')?;
                let opening = hex::decode(opening).ok()?.try_into().ok()?;
                Some((turn.parse().ok()?, opening))
            };
            // A holder that has run nothing has promised nothing.
            if entry.metadata()?.len() != 0 {
                turns.extend(entry.file_name().to_str().and_then(of));
            }
        }
        Ok(turns)
    }

    /// Delete what nobody can be held to any more when `turn` is open.
    ///
    /// # Errors
    ///
    /// The directory cannot be read, or a file not deleted.
    pub fn forget(&self, turn: u64) -> std::io::Result<()> {
        for entry in std::fs::read_dir(&self.0)? {
            let entry = entry?;
            let of = |name: &str| name.split_once('-')?.0.parse::<u64>().ok();
            let of = entry.file_name().to_str().and_then(of);
            if of.is_some_and(|of| of + KEPT_TURNS < turn) {
                std::fs::remove_file(entry.path())?;
            }
        }
        Ok(())
    }
}

/// What the holder of a turn promised in it.
#[derive(Debug)]
pub struct Kept {
    file: File,
    /// The hash of the block that opened the turn.
    pub(crate) opening: Word,
    /// The holder's first slot.
    pub(crate) first: u32,
    promises: Vec<Promise>,
    /// The field elements of the slots from `first` on.
    elements: Vec<u8>,
}

impl Kept {
    /// The first slot that nothing is promised for, nor for one after it.
    #[must_use]
    pub fn next(&self) -> u32 {
        // A turn has 3,272 slots.
        let slots = u32::try_from(self.elements.len() / SLOT_BYTES).unwrap_or(u32::MAX);
        self.first.saturating_add(slots)
    }

    /// The promises, in the order of their slots.
    #[must_use]
    pub fn promises(&self) -> &[Promise] {
        &self.promises
    }

    /// The field elements that a posting has to have, from the holder's first
    /// slot on.  A slot between two promises is empty.
    #[must_use]
    pub fn elements(&self) -> &[u8] {
        &self.elements
    }

    /// Whether a promise can come behind the others.
    fn fits(&self, promise: &Promise) -> bool {
        promise.opening == self.opening
            && (self.next()..promise.end()).contains(&promise.first)
            && promise.end() <= TURN_SLOTS
    }

    /// Put a promise behind the others, if it goes there.
    fn take(&mut self, promise: Promise) -> bool {
        if !self.fits(&promise) {
            return false;
        }
        let start = (promise.first - self.first) as usize * SLOT_BYTES;
        self.elements.resize(start, 0);
        self.elements.extend_from_slice(&promise.elements);
        self.promises.push(promise);
        true
    }

    /// Keep more promises, up to the first that does not go behind the ones
    /// before it.  They are on disk when this returns them.
    ///
    /// # Errors
    ///
    /// They cannot be written.  Some may be kept then, but this does not say
    /// so.
    pub fn append(&mut self, promises: Vec<Promise>) -> std::io::Result<&[Promise]> {
        let before = self.promises.len();
        for promise in promises {
            if !self.take(promise) {
                break;
            }
        }
        let mut bytes = Vec::new();
        for promise in &self.promises[before..] {
            promise.write(&mut bytes);
        }
        if !bytes.is_empty() {
            self.file.write_all(&bytes)?;
            self.file.sync_data()?;
        }
        Ok(&self.promises[before..])
    }
}

#[cfg(test)]
mod tests {
    use super::{Store, KEPT_TURNS, TURN_SLOTS};
    use knomosis_kernel_process::peers::Promise;
    use knomosis_kernel_process::wire::SLOT_BYTES;

    /// A promise whose elements repeat its first slot.
    fn promise(first: u32, slots: usize) -> Promise {
        Promise {
            opening: [1; 32],
            first,
            signature: [2; 65],
            elements: vec![first.to_be_bytes()[3]; slots * SLOT_BYTES],
        }
    }

    /// Promises go behind each other, with empty slots between them, and are
    /// there again after a restart, without what a crash cut short.
    #[test]
    fn promises_are_kept() {
        let dir = tempfile::tempdir().unwrap();
        let store = Store::open(dir.path().join("promises")).unwrap();
        let mut kept = store.turn(7, [1; 32], 8).unwrap();
        assert_eq!((kept.next(), kept.elements()), (8, &[][..]));
        let (one, two) = (promise(8, 1), promise(10, 2));
        assert_eq!(
            kept.append(vec![one.clone(), two.clone()]).unwrap().len(),
            2
        );
        let mut other = promise(12, 1);
        other.opening = [3; 32];
        for wrong in [
            other,
            promise(11, 1),
            promise(12, 0),
            promise(TURN_SLOTS, 1),
        ] {
            let more = vec![wrong, promise(13, 1)];
            assert_eq!(kept.append(more).unwrap().len(), 0);
        }
        let elements = [
            vec![8; SLOT_BYTES],
            vec![0; SLOT_BYTES],
            vec![10; 2 * SLOT_BYTES],
        ]
        .concat();
        for cut in [0, 100] {
            assert_eq!((kept.next(), kept.elements()), (12, &elements[..]));
            assert_eq!(kept.promises(), [one.clone(), two.clone()]);
            let mut bytes = Vec::new();
            promise(12, 1).write(&mut bytes);
            std::io::Write::write_all(&mut kept.file, &bytes[..cut]).unwrap();
            kept = store.turn(7, [1; 32], 8).unwrap();
        }
        assert_eq!(kept.append(vec![promise(12, 1)]).unwrap().len(), 1);
        assert_eq!(store.turn(7, [1; 32], 8).unwrap().promises().len(), 3);
        // Another block opened the turn.
        assert_eq!(store.turn(7, [3; 32], 8).unwrap().next(), 8);
        store.forget(7 + KEPT_TURNS).unwrap();
        assert_eq!(store.turn(7, [1; 32], 8).unwrap().next(), 13);
        store.forget(8 + KEPT_TURNS).unwrap();
        assert_eq!(store.turn(7, [1; 32], 8).unwrap().next(), 8);
    }
}
