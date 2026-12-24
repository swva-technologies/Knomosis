// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The `knomosis-l1` program; the library has the rest.

use std::path::{Path, PathBuf};

use knomosis_cli_common::exit::OperatorExitCode;

const USAGE: &str = "\
knomosis-l1: tells the ledger what L1 has of each turn

Usage:
  knomosis-l1 --l1-rpc <URL> --l1-beacon <URL> --inbox <ADDRESS>
              --host-socket <PATH> [--key-file <PATH>]

  --l1-rpc <URL>         the Ethereum node's JSON-RPC, http://host[:port][/path]
  --l1-beacon <URL>      a beacon node's API, http://host[:port][/path], for the
                         blobs of posted turns
  --inbox <ADDRESS>      the KnomosisInbox contract
  --host-socket <PATH>   knomosis-host's --l1-socket
  --key-file <PATH>      the L1 key, in hex, of an address with a sequencer's
                         seat.  The ledger then takes signed actions in the
                         turns of that seat, and they are posted to L1.
                         Nobody but the owner may read the file.
  --help / -h            print this text
  --version / -v         print the version
";

/// What the command line asks for.
#[derive(Debug, Eq, PartialEq)]
enum Command {
    Help,
    Version,
    Follow {
        l1_rpc: String,
        l1_beacon: String,
        inbox: [u8; 20],
        host_socket: PathBuf,
        key_file: Option<PathBuf>,
    },
}

/// Read the command line, without the program's name.
fn parse(mut args: impl Iterator<Item = String>) -> Result<Command, String> {
    let (mut l1_rpc, mut l1_beacon, mut inbox) = (None, None, None);
    let (mut host_socket, mut key_file) = (None, None);
    while let Some(flag) = args.next() {
        let slot = match flag.as_str() {
            "--help" | "-h" => return Ok(Command::Help),
            "--version" | "-v" => return Ok(Command::Version),
            "--l1-rpc" => &mut l1_rpc,
            "--l1-beacon" => &mut l1_beacon,
            "--inbox" => &mut inbox,
            "--host-socket" => &mut host_socket,
            "--key-file" => &mut key_file,
            _ => return Err(format!("unknown flag {flag}")),
        };
        *slot = Some(args.next().ok_or(format!("{flag} needs a value"))?);
    }
    let (Some(l1_rpc), Some(l1_beacon), Some(inbox), Some(host_socket)) =
        (l1_rpc, l1_beacon, inbox, host_socket)
    else {
        return Err("only --key-file can be left out".to_owned());
    };
    let address = hex::decode(inbox.strip_prefix("0x").unwrap_or(&inbox));
    Ok(Command::Follow {
        l1_rpc,
        l1_beacon,
        inbox: address
            .ok()
            .and_then(|bytes| bytes.try_into().ok())
            .ok_or(format!("not an address: {inbox}"))?,
        host_socket: host_socket.into(),
        key_file: key_file.map(PathBuf::from),
    })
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
    let Command::Follow {
        l1_rpc,
        l1_beacon,
        inbox,
        host_socket,
        key_file,
    } = command
    else {
        return match command {
            Command::Help => print!("{USAGE}"),
            _ => println!("knomosis-l1 v{}", env!("CARGO_PKG_VERSION")),
        };
    };
    if let Err(e) = knomosis_cli_common::logging::init(tracing::Level::INFO) {
        eprintln!("knomosis-l1: no logging: {e}");
        OperatorExitCode::GeneralFailure.terminate()
    }
    let key_file = key_file.as_deref();
    run(&l1_rpc, &l1_beacon, inbox, &host_socket, key_file).terminate()
}

/// Follow L1; return only if the inbox cannot be opened.
#[cfg(unix)]
fn run(
    l1_rpc: &str,
    l1_beacon: &str,
    address: [u8; 20],
    host_socket: &Path,
    key_file: Option<&Path>,
) -> OperatorExitCode {
    use knomosis_l1::follower::{follow, Source, POLL};
    use knomosis_l1::inbox::Inbox;
    use knomosis_l1::poster::Poster;
    use knomosis_l1::rpc::{Beacon, L1Error, Rpc};

    let key = match key_file.map(read_key).transpose() {
        Ok(key) => key,
        Err(e) => {
            tracing::error!(error = %e, "cannot read the key");
            return OperatorExitCode::OperatorAction;
        }
    };
    let open = || {
        let beacon = Beacon::new(l1_beacon)?;
        let inbox = Inbox::open(Rpc::new(l1_rpc)?, address)?;
        let poster = key.map(|key| Poster::new(&inbox, key)).transpose()?;
        Ok((Source { inbox, beacon }, poster))
    };
    match open() {
        Ok((source, poster)) => follow(&source, host_socket, POLL, poster),
        Err(e) => {
            tracing::error!(error = %e, "cannot open the inbox");
            match e {
                L1Error::Io(_) | L1Error::Http(_) => OperatorExitCode::Transient,
                _ => OperatorExitCode::OperatorAction,
            }
        }
    }
}

/// The host's socket is a Unix one.
#[cfg(not(unix))]
fn run(_: &str, _: &str, _: [u8; 20], _: &Path, _: Option<&Path>) -> OperatorExitCode {
    eprintln!("knomosis-l1 needs a Unix system");
    OperatorExitCode::GeneralFailure
}

#[cfg(test)]
mod tests {
    use super::{parse, Command};

    fn parsed(line: &str) -> Result<Command, String> {
        parse(line.split_whitespace().map(str::to_owned))
    }

    /// Only the key is optional, and the address has 20 bytes.
    #[test]
    fn command_lines() {
        let address = "0x".to_owned() + &"ab".repeat(20);
        let all =
            format!("--l1-rpc http://a --l1-beacon http://b --inbox {address} --host-socket /s");
        for (line, key_file) in [
            (all.clone(), None),
            (format!("{all} --key-file /k"), Some("/k".into())),
        ] {
            assert_eq!(
                parsed(&line).unwrap(),
                Command::Follow {
                    l1_rpc: "http://a".to_owned(),
                    l1_beacon: "http://b".to_owned(),
                    inbox: [0xab; 20],
                    host_socket: "/s".into(),
                    key_file,
                }
            );
        }
        assert_eq!(parsed("-h"), Ok(Command::Help));
        assert_eq!(parsed("--version"), Ok(Command::Version));
        for bad in [
            "",
            "--l1-rpc http://a --l1-beacon http://b --inbox 0xab --host-socket /s",
            &format!("--l1-rpc http://a --inbox {address} --host-socket /s"),
            &format!("{all} --host-socket"),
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
