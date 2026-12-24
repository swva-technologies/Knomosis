// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The `knomosis-l1` program; the library has the rest.

use std::path::{Path, PathBuf};

use knomosis_cli_common::exit::OperatorExitCode;
use knomosis_l1::inbox::read_address;

const USAGE: &str = "\
knomosis-l1: tells the ledger what L1 has of each turn

Usage:
  knomosis-l1 --l1-rpc <URL> --l1-beacon <URL> --inbox <ADDRESS>
              --host-socket <PATH> --promises <DIR>
              [--key-file <PATH> [--relay]] [--allow-local-nodes]

  --l1-rpc <URL>         the Ethereum node's JSON-RPC, http://host[:port][/path]
  --l1-beacon <URL>      a beacon node's API, http://host[:port][/path], for the
                         blobs of posted turns
  --inbox <ADDRESS>      the KnomosisInbox contract
  --host-socket <PATH>   knomosis-host's --l1-socket
  --promises <DIR>       where to keep what the holders of turns promise.  A
                         holder that loses its own promises can lose its bond
  --key-file <PATH>      the L1 key, in hex, of an address with a sequencer's
                         seat.  The ledger then takes signed actions in the
                         turns of that seat, and they are posted to L1.
                         Nobody but the owner may read the file.
  --relay                bring signed actions to L1 that no sequencer has run
                         within a turn, and those that ask for it.  The key
                         pays for that and its account is paid back with a
                         tenth more by the actions that run.  It needs no seat
  --allow-local-nodes    let another sequencer's node be at an address that is
                         not public, for tests on one machine
  --help / -h            print this text
  --version / -v         print the version
";

/// What the command line asks for.
#[derive(Debug, Eq, PartialEq)]
enum Command {
    Help,
    Version,
    Follow(Options),
}

/// What to follow, and how.
#[derive(Debug, Eq, PartialEq)]
struct Options {
    l1_rpc: String,
    l1_beacon: String,
    inbox: [u8; 20],
    host_socket: PathBuf,
    promises: PathBuf,
    key_file: Option<PathBuf>,
    relay: bool,
    local_nodes: bool,
}

/// Read the command line, without the program's name.
fn parse(mut args: impl Iterator<Item = String>) -> Result<Command, String> {
    let (mut l1_rpc, mut l1_beacon, mut inbox) = (None, None, None);
    let (mut host_socket, mut promises, mut key_file) = (None, None, None);
    let (mut relay, mut local_nodes) = (false, false);
    while let Some(flag) = args.next() {
        let slot = match flag.as_str() {
            "--help" | "-h" => return Ok(Command::Help),
            "--version" | "-v" => return Ok(Command::Version),
            "--l1-rpc" => &mut l1_rpc,
            "--l1-beacon" => &mut l1_beacon,
            "--inbox" => &mut inbox,
            "--host-socket" => &mut host_socket,
            "--promises" => &mut promises,
            "--key-file" => &mut key_file,
            "--relay" => {
                relay = true;
                continue;
            }
            "--allow-local-nodes" => {
                local_nodes = true;
                continue;
            }
            _ => return Err(format!("unknown flag {flag}")),
        };
        *slot = Some(args.next().ok_or(format!("{flag} needs a value"))?);
    }
    let (Some(l1_rpc), Some(l1_beacon), Some(inbox), Some(host_socket), Some(promises)) =
        (l1_rpc, l1_beacon, inbox, host_socket, promises)
    else {
        return Err("only --key-file, --relay and --allow-local-nodes can be left out".to_owned());
    };
    if relay && key_file.is_none() {
        return Err("--relay needs --key-file".to_owned());
    }
    Ok(Command::Follow(Options {
        l1_rpc,
        l1_beacon,
        inbox: read_address(&inbox).ok_or(format!("not an address: {inbox}"))?,
        host_socket: host_socket.into(),
        promises: promises.into(),
        key_file: key_file.map(PathBuf::from),
        relay,
        local_nodes,
    }))
}

/// The key in a file that only its owner can read.
#[cfg(unix)]
fn read_key(path: &Path) -> Result<knomosis_action::key::ActionKey, String> {
    use std::io::Read;
    use std::os::unix::fs::PermissionsExt;

    let shown = path.display();
    let mut file = std::fs::File::open(path).map_err(|e| format!("{shown}: {e}"))?;
    let mode = file
        .metadata()
        .map_err(|e| format!("{shown}: {e}"))?
        .permissions()
        .mode();
    if mode & 0o077 != 0 {
        return Err(format!("{shown} can be read by others: chmod 600 it"));
    }
    let mut text = String::new();
    file.read_to_string(&mut text)
        .map_err(|e| format!("{shown}: {e}"))?;
    let text = text.trim();
    hex::decode(text.strip_prefix("0x").unwrap_or(text))
        .ok()
        .and_then(|bytes| bytes.try_into().ok())
        .and_then(|bytes| knomosis_action::key::ActionKey::from_private_bytes(&bytes).ok())
        .ok_or(format!("{shown} does not hold a private key in hex"))
}

fn main() {
    let command = match parse(std::env::args().skip(1)) {
        Ok(command) => command,
        Err(e) => {
            eprintln!("knomosis-l1: {e}\n\n{USAGE}");
            OperatorExitCode::GeneralFailure.terminate()
        }
    };
    match command {
        Command::Help => print!("{USAGE}"),
        Command::Version => println!("knomosis-l1 v{}", env!("CARGO_PKG_VERSION")),
        Command::Follow(options) => {
            if let Err(e) = knomosis_cli_common::logging::init(tracing::Level::INFO) {
                eprintln!("knomosis-l1: no logging: {e}");
                OperatorExitCode::GeneralFailure.terminate()
            }
            run(options).terminate()
        }
    }
}

/// Follow L1; return only if that cannot start.
#[cfg(unix)]
fn run(options: Options) -> OperatorExitCode {
    use knomosis_action::key::ActionKey;
    use knomosis_l1::follower::{follow, Source, POLL};
    use knomosis_l1::inbox::Inbox;
    use knomosis_l1::poster::Poster;
    use knomosis_l1::promises::Store;
    use knomosis_l1::rpc::{Beacon, L1Error, Rpc};

    let key = match options.key_file.as_deref().map(read_key).transpose() {
        Ok(key) => key,
        Err(e) => {
            tracing::error!(error = %e, "cannot read the key");
            return OperatorExitCode::OperatorAction;
        }
    };
    let promises = match Store::open(options.promises) {
        Ok(promises) => promises,
        Err(e) => {
            tracing::error!(error = %e, "cannot keep promises");
            return OperatorExitCode::OperatorAction;
        }
    };
    let open = || {
        let beacon = Beacon::new(&options.l1_beacon)?;
        Ok((
            Inbox::open(Rpc::new(&options.l1_rpc)?, options.inbox)?,
            beacon,
        ))
    };
    let refused = |e: &L1Error| {
        tracing::error!(error = %e, "cannot open the inbox");
        match e {
            L1Error::Io(_) | L1Error::Http(_) => OperatorExitCode::Transient,
            _ => OperatorExitCode::OperatorAction,
        }
    };
    match open() {
        Ok((inbox, beacon)) => {
            if let Some(owner) = key.as_ref().map(ActionKey::address) {
                match inbox.account(&owner) {
                    Ok(0) => {
                        tracing::error!(
                            owner = %format!("0x{}", hex::encode(owner)),
                            "the key's address has no account to be paid into: queue an action \
                             or make a deposit with it first"
                        );
                        return OperatorExitCode::OperatorAction;
                    }
                    Ok(_) => {}
                    Err(e) => return refused(&e),
                }
            }
            let source = Source {
                inbox,
                beacon,
                promises,
                local_nodes: options.local_nodes,
            };
            let poster = key.map(Poster::new).map(|poster| {
                if options.relay {
                    poster.relaying()
                } else {
                    poster
                }
            });
            follow(&source, &options.host_socket, POLL, poster)
        }
        Err(e) => refused(&e),
    }
}

/// The host's socket is a Unix one.
#[cfg(not(unix))]
fn run(_: Options) -> OperatorExitCode {
    eprintln!("knomosis-l1 needs a Unix system");
    OperatorExitCode::GeneralFailure
}

#[cfg(test)]
mod tests {
    use super::{parse, Command, Options};

    fn parsed(line: &str) -> Result<Command, String> {
        parse(line.split_whitespace().map(str::to_owned))
    }

    /// Only the key, relaying with it and local nodes are optional, and the address has 20
    /// bytes.
    #[test]
    fn command_lines() {
        let address = "0x".to_owned() + &"ab".repeat(20);
        let rest = format!("--inbox {address} --host-socket /s --promises /p");
        let all = format!("--l1-rpc http://a --l1-beacon http://b {rest}");
        for (line, key_file, relay, local_nodes) in [
            (all.clone(), None, false, false),
            (
                format!("{all} --relay --key-file /k"),
                Some("/k".into()),
                true,
                false,
            ),
            (
                format!("{all} --allow-local-nodes --key-file /k"),
                Some("/k".into()),
                false,
                true,
            ),
        ] {
            assert_eq!(
                parsed(&line).unwrap(),
                Command::Follow(Options {
                    l1_rpc: "http://a".to_owned(),
                    l1_beacon: "http://b".to_owned(),
                    inbox: [0xab; 20],
                    host_socket: "/s".into(),
                    promises: "/p".into(),
                    key_file,
                    relay,
                    local_nodes,
                })
            );
        }
        assert_eq!(parsed("-h"), Ok(Command::Help));
        assert_eq!(parsed("--version"), Ok(Command::Version));
        for bad in [
            "",
            &all.replace(&address, "0xab"),
            &all.replace("--l1-beacon http://b", ""),
            &all.replace("--promises /p", ""),
            &format!("{all} --host-socket"),
            &format!("{all} --relay"),
            &format!("{all} --state-file /x"),
        ] {
            assert!(parsed(bad).is_err(), "{bad}");
        }
    }

    /// A key file is refused if others can read it or it holds no key.
    #[cfg(unix)]
    #[test]
    fn key_files() {
        use std::os::unix::fs::PermissionsExt;

        let read = |text: &str, mode| {
            let file = tempfile::NamedTempFile::new().unwrap();
            std::fs::write(file.path(), text).unwrap();
            std::fs::set_permissions(file.path(), std::fs::Permissions::from_mode(mode)).unwrap();
            super::read_key(file.path()).map(|key| key.address())
        };
        let key = "42".repeat(32);
        assert_eq!(read(&key, 0o600), read(&format!("0x{key}\n"), 0o400));
        assert!(read(&key, 0o600).is_ok());
        assert!(read(&key, 0o640).is_err());
        for text in ["", "42", &"00".repeat(32), &"zz".repeat(32)] {
            assert!(read(text, 0o600).is_err(), "{text}");
        }
    }
}
