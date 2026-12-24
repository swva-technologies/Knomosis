// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The blobs that turns were posted in, and an archive of them.
//!
//! A beacon node drops a blob after some 18 days.  Whoever wants the ledger's
//! history after that needs it from somebody who kept the blobs, so a node can
//! keep every one that it reads ([`Archive`]) and give them to others.  It
//! answers as a beacon node does, so to its reader an archive is one more
//! beacon node ([`Blobs`]).
//!
//! Nobody has to be trusted for a blob: L1 has its hash.

use std::fs::File;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;

use knomosis_blob::BlobProver;
use knomosis_kernel_process::wire::Until;
use serde_json::{json, Value};

use crate::inbox::Word;
use crate::rpc::{bytes, shown, Endpoint, L1Error};

/// Where a beacon node has the blobs of a block.
const PATH: &str = "/eth/v1/beacon/blobs/";

/// Where blobs are read.
#[derive(Clone, Debug)]
pub struct Blobs {
    archive: Option<Archive>,
    servers: Vec<Endpoint>,
}

impl Blobs {
    /// Read blobs from `archive`, and those that it lacks from the first of
    /// the beacon APIs below `urls` that has them, `http://host[:port][/path]`
    /// each.  The archive keeps them then.
    ///
    /// # Errors
    ///
    /// [`L1Error::Url`].
    pub fn new<T: AsRef<str>>(urls: &[T], archive: Option<Archive>) -> Result<Self, L1Error> {
        let server = |url: &T| Endpoint::new(url.as_ref().trim_end_matches('/'));
        Ok(Self {
            archive,
            servers: urls.iter().map(server).collect::<Result<_, _>>()?,
        })
    }

    /// The blob of the beacon block `root` that has this versioned hash.  The
    /// hash is computed from what was read, so any server will do.
    ///
    /// # Errors
    ///
    /// Why the first server has not given it, if no other has either.
    pub fn blob(&self, root: &Word, hash: &Word) -> Result<BlobProver, L1Error> {
        let kept = self.archive.as_ref().and_then(|kept| kept.read(hash).ok());
        if let Some(blob) = kept.and_then(|blob| checked(&blob, hash)) {
            return Ok(blob);
        }
        let mut refused = None;
        for server in &self.servers {
            match ask(server, root, hash) {
                Ok(blob) => {
                    if let Some(Err(error)) = self.archive.as_ref().map(|a| a.keep(hash, &blob)) {
                        tracing::error!(%error, "a blob is not in the archive");
                    }
                    return Ok(blob);
                }
                Err(error) => refused = refused.or(Some(error)),
            }
        }
        Err(refused.unwrap_or(L1Error::Answer("the blob asked for")))
    }
}

/// A blob, if it is one and has this versioned hash.
fn checked(blob: &[u8], hash: &Word) -> Option<BlobProver> {
    let blob = BlobProver::new(blob).ok()?;
    (blob.versioned_hash() == *hash).then_some(blob)
}

/// Ask a beacon node for a blob.
fn ask(server: &Endpoint, root: &Word, hash: &Word) -> Result<BlobProver, L1Error> {
    let path = format!("{PATH}{}?versioned_hashes={}", shown(root), shown(hash));
    let answer: Value = serde_json::from_slice(&server.send("GET", &path, "")?)
        .map_err(|_| L1Error::Answer("JSON"))?;
    let blobs = answer["data"].as_array().into_iter().flatten();
    blobs
        .filter_map(bytes)
        .find_map(|blob| checked(&blob, hash))
        .ok_or(L1Error::Answer("the blob asked for"))
}

/// A directory with a file for every blob, named after its versioned hash.
/// Several processes can use one.
#[derive(Clone, Debug)]
pub struct Archive(PathBuf);

impl Archive {
    /// How long a request and its answer may take.
    const TIMEOUT: Duration = Duration::from_secs(30);

    /// The most clients at a time.
    const MAX_CLIENTS: usize = 16;

    /// The longest request head read.
    const MAX_HEAD_BYTES: u64 = 4096;

    /// The archive in a directory, which is made if it is not there.
    ///
    /// # Errors
    ///
    /// It cannot be made.
    pub fn open(directory: PathBuf) -> std::io::Result<Self> {
        std::fs::create_dir_all(&directory)?;
        Ok(Self(directory))
    }

    fn read(&self, hash: &Word) -> std::io::Result<Vec<u8>> {
        std::fs::read(self.0.join(hex::encode(hash)))
    }

    fn keep(&self, hash: &Word, blob: &BlobProver) -> std::io::Result<()> {
        let name = hex::encode(hash);
        // A file with a blob's name is whole.
        let part = self.0.join(format!("{name}.{}", std::process::id()));
        let mut file = File::create(&part)?;
        file.write_all(blob.blob())?;
        file.sync_all()?;
        std::fs::rename(part, self.0.join(name))?;
        File::open(&self.0)?.sync_all()
    }

    /// Give the blobs to whoever asks, for as long as the process lives.
    pub fn serve(self, listener: TcpListener) {
        std::thread::spawn(move || {
            let archive = Arc::new(self);
            for client in listener.incoming() {
                let client = match client {
                    Ok(client) => client,
                    Err(error) => {
                        tracing::warn!(%error, "accept on the archive's listener failed");
                        std::thread::sleep(Duration::from_secs(1));
                        continue;
                    }
                };
                // Every client's thread has a copy.
                if Self::MAX_CLIENTS < Arc::strong_count(&archive) {
                    continue;
                }
                let archive = Arc::clone(&archive);
                let answered = move || {
                    if let Err(error) = archive.answer(&client) {
                        tracing::debug!(%error, "a client of the archive left");
                    }
                };
                if let Err(error) = std::thread::Builder::new().spawn(answered) {
                    tracing::warn!(%error, "no thread for a client of the archive");
                }
            }
        });
    }

    /// Answer a client's one request.
    fn answer(&self, client: &TcpStream) -> std::io::Result<()> {
        let mut client = Until::new(client, Self::TIMEOUT);
        let mut head = BufReader::new((&mut client).take(Self::MAX_HEAD_BYTES));
        let mut request = String::new();
        head.read_line(&mut request)?;
        // A client that is still sending when the answer comes may lose it.
        let mut line = String::new();
        while head.read_line(&mut line)? > 2 {
            line.clear();
        }
        let (status, body) = match asked(&request).map(|hash| self.read(&hash)) {
            Some(Ok(blob)) => ("200 OK", json!({"data": [shown(&blob)]})),
            Some(Err(_)) => ("404 Not Found", json!({"message": "no such blob"})),
            None => (
                "400 Bad Request",
                json!({"message": "GET /eth/v1/beacon/blobs/{block}?versioned_hashes={hash}"}),
            ),
        };
        let body = body.to_string();
        write!(
            client,
            "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\
             Connection: close\r\n\r\n{body}",
            body.len()
        )
    }
}

/// The versioned hash that a request line asks for.  An archive has no blocks,
/// so it does not look at the one that is named.
fn asked(request: &str) -> Option<Word> {
    let target = request.strip_prefix("GET ")?.split(' ').next()?;
    let (_, hash) = target
        .strip_prefix(PATH)?
        .split_once("?versioned_hashes=0x")?;
    hex::decode(hash).ok()?.try_into().ok()
}

#[cfg(test)]
mod tests {
    use super::{asked, Archive, Blobs};
    use crate::rpc::L1Error;
    use knomosis_blob::BlobProver;
    use std::net::TcpListener;

    /// Whoever reads a blob from an archive has it from then on, and a file
    /// that is no longer the blob is read anew.
    #[test]
    fn an_archive_serves_what_it_keeps() {
        let dir = tempfile::tempdir().unwrap();
        let open = |name| Archive::open(dir.path().join(name)).unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        open("first").serve(listener);

        let blob = BlobProver::new(&[7; 32].repeat(4096)).unwrap();
        let hash = blob.versioned_hash();
        let lost = Blobs::new(&["http://127.0.0.1:1", &url], Some(open("second"))).unwrap();
        // The first server says why there is none.
        assert!(matches!(lost.blob(&[0; 32], &hash), Err(L1Error::Io(_))));
        let asked = Blobs::new(&[&url], None).unwrap();
        let answer = asked.blob(&[0; 32], &hash);
        assert!(matches!(answer, Err(L1Error::Http(status)) if status.contains("404")));

        open("first").keep(&hash, &blob).unwrap();
        let read = |blobs: &Blobs| blobs.blob(&[0; 32], &hash).unwrap().blob().to_vec();
        assert_eq!(read(&asked), blob.blob());
        assert_eq!(read(&lost), blob.blob());
        let alone = Blobs::new::<&str>(&[], Some(open("second"))).unwrap();
        assert_eq!(read(&alone), blob.blob());

        let file = dir.path().join("second").join(hex::encode(hash));
        std::fs::write(&file, vec![0; 131_072]).unwrap();
        assert!(alone.blob(&[0; 32], &hash).is_err());
        assert_eq!(read(&lost), blob.blob());
        assert_eq!(std::fs::read(&file).unwrap(), blob.blob());
        // No part of a blob is left behind.
        assert_eq!(
            std::fs::read_dir(dir.path().join("second"))
                .unwrap()
                .count(),
            1
        );
    }

    /// Only a request for one blob is one, and none leads out of the archive.
    #[test]
    fn requests() {
        let hash = "ab".repeat(32);
        let line = |target: String| asked(&format!("{target} HTTP/1.0\r\n"));
        let path = "/eth/v1/beacon/blobs/head?versioned_hashes=0x";
        assert_eq!(line(format!("GET {path}{hash}")), Some([0xAB; 32]));
        for target in [
            format!("POST {path}{hash}"),
            format!("GET {path}{hash}ab"),
            format!("GET {path}../../{hash}"),
            "GET /".to_owned(),
            String::new(),
        ] {
            assert_eq!(line(target.clone()), None, "{target}");
        }
    }
}
