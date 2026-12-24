// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The `knomosis-l1` program; the library has the rest.

use std::path::PathBuf;

use knomosis_cli_common::exit::OperatorExitCode;

const USAGE: &str = "\
knomosis-l1: tells the ledger what L1's inbox has of each turn

Usage:
  knomosis-l1 --l1-rpc <URL> --inbox <ADDRESS> --host-socket <PATH>

  --l1-rpc <URL>         the Ethereum node's JSON-RPC, http://host[:port][/path]
  --inbox <ADDRESS>      the KnomosisInbox contract
  --host-socket <PATH>   knomosis-host's --l1-socket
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
        inbox: [u8; 20],
        host_socket: PathBuf,
    },
}

/// Read the command line, without the program's name.
fn parse(mut args: impl Iterator<Item = String>) -> Result<Command, String> {
    let (mut l1_rpc, mut inbox, mut host_socket) = (None, None, None);
    while let Some(flag) = args.next() {
        let slot = match flag.as_str() {
            "--help" | "-h" => return Ok(Command::Help),
            "--version" | "-v" => return Ok(Command::Version),
            "--l1-rpc" => &mut l1_rpc,
            "--inbox" => &mut inbox,
            "--host-socket" => &mut host_socket,
            _ => return Err(format!("unknown flag {flag}")),
        };
        *slot = Some(args.next().ok_or(format!("{flag} needs a value"))?);
    }
    let (Some(l1_rpc), Some(inbox), Some(host_socket)) = (l1_rpc, inbox, host_socket) else {
        return Err("--l1-rpc, --inbox and --host-socket are all needed".to_owned());
    };
    let address = hex::decode(inbox.strip_prefix("0x").unwrap_or(&inbox));
    Ok(Command::Follow {
        l1_rpc,
        inbox: address
            .ok()
            .and_then(|bytes| bytes.try_into().ok())
            .ok_or(format!("not an address: {inbox}"))?,
        host_socket: host_socket.into(),
    })
}

fn main() {
    let (l1_rpc, address, host_socket) = match parse(std::env::args().skip(1)) {
        Ok(Command::Help) => return print!("{USAGE}"),
        Ok(Command::Version) => return println!("knomosis-l1 v{}", env!("CARGO_PKG_VERSION")),
        Ok(Command::Follow {
            l1_rpc,
            inbox,
            host_socket,
        }) => (l1_rpc, inbox, host_socket),
        Err(e) => {
            eprintln!("knomosis-l1: {e}\n\n{USAGE}");
            OperatorExitCode::GeneralFailure.terminate()
        }
    };
    if let Err(e) = knomosis_cli_common::logging::init(tracing::Level::INFO) {
        eprintln!("knomosis-l1: no logging: {e}");
        OperatorExitCode::GeneralFailure.terminate()
    }
    run(&l1_rpc, address, &host_socket).terminate()
}

/// Follow the inbox; return only if it cannot be opened.
#[cfg(unix)]
fn run(l1_rpc: &str, address: [u8; 20], host_socket: &std::path::Path) -> OperatorExitCode {
    use knomosis_l1::follower::{follow, POLL};
    use knomosis_l1::inbox::Inbox;
    use knomosis_l1::rpc::{L1Error, Rpc};

    match Rpc::new(l1_rpc).and_then(|rpc| Inbox::open(rpc, address)) {
        Ok(inbox) => follow(&inbox, host_socket, POLL),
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
fn run(_: &str, _: [u8; 20], _: &std::path::Path) -> OperatorExitCode {
    eprintln!("knomosis-l1 needs a Unix system");
    OperatorExitCode::GeneralFailure
}

#[cfg(test)]
mod tests {
    use super::{parse, Command};

    fn parsed(line: &str) -> Result<Command, String> {
        parse(line.split_whitespace().map(str::to_owned))
    }

    /// All three flags are needed, with an address of 20 bytes.
    #[test]
    fn command_lines() {
        let address = "0x".to_owned() + &"ab".repeat(20);
        let all = format!("--l1-rpc http://a --inbox {address} --host-socket /s");
        assert_eq!(
            parsed(&all).unwrap(),
            Command::Follow {
                l1_rpc: "http://a".to_owned(),
                inbox: [0xab; 20],
                host_socket: "/s".into(),
            }
        );
        assert_eq!(parsed("-h"), Ok(Command::Help));
        assert_eq!(parsed("--version"), Ok(Command::Version));
        for bad in [
            "",
            "--l1-rpc http://a --inbox 0xab --host-socket /s",
            &format!("--l1-rpc http://a --inbox {address}"),
            &format!("{all} --host-socket"),
            &format!("{all} --state-file /x"),
        ] {
            assert!(parsed(bad).is_err(), "{bad}");
        }
    }
}
