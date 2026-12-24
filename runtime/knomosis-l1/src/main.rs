// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The `knomosis-l1` program; the library has the rest.

use std::net::SocketAddr;
use std::path::{Path, PathBuf};

#[cfg(unix)]
use knomosis_action::key::ActionKey;
use knomosis_cli_common::exit::OperatorExitCode;
use knomosis_l1::inbox::read_address;
use knomosis_l1::terms::Terms;

const USAGE: &str = "\
knomosis-l1: tells the ledger what L1 has of each turn

Usage:
  knomosis-l1 --l1-rpc <URL> --l1-beacon <URL>... --inbox <ADDRESS>
              --host-socket <PATH> --promises <DIR>
              [--blobs <DIR> [--blobs-listen <ADDR>]]
              [--key-file <PATH> [--relay]] [--allow-local-nodes]
  knomosis-l1 --watch --l1-rpc <URL> --l1-beacon <URL>... --inbox <ADDRESS>
              --host-socket <PATH> [--blobs <DIR> [--blobs-listen <ADDR>]]
              [--key-file <PATH> [--claim] [--private-rpc <URL>]]
  knomosis-l1 --buy <TERMS> [--buy <TERMS>]... --max-base-fee <WEI>
              --l1-rpc <URL> --inbox <ADDRESS> --host-socket <PATH>
              --key-file <PATH>

  --l1-rpc <URL>         the Ethereum node's JSON-RPC, http://host[:port][/path]
  --l1-beacon <URL>      a beacon node's API, http://host[:port][/path], for the
                         blobs of posted turns.  With several, one that lacks
                         a blob is followed by the next.  A beacon node drops
                         blobs after some 18 days; a node with --blobs-listen
                         can stand in for one
  --blobs <DIR>          keep every blob that is read, for good.  Turns that are
                         all full take some 120 MB a day
  --blobs-listen <ADDR>  give the kept blobs to whoever asks here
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
  --watch                in a process of its own, beside the one above: compare
                         every claim about the ledger's roots with what this
                         node has, and have L1 burn the bond of a false one.
                         The key, which no other program may use, pays for
                         that.  Without one false claims are only logged
  --claim                claim every period too, under the bond that the key's
                         address has locked, and settle what can be
  --private-rpc <URL>    send transactions here first, http://host[:port][/path],
                         and to --l1-rpc after three blocks, so that one that
                         comes too late costs nothing
  --buy <TERMS>          in a process of its own: buy withdrawals of a resource
                         from their owners, for a fee, and collect them when
                         the bridge pays them a week later.  The terms are
                         RESOURCE:MOST:LEAST:MILLIONTHS.  At most MOST is tied
                         up at once, and the fee is at least LEAST and so many
                         millionths of the amount.  MOST and LEAST are in the
                         resource's smallest unit, wei for resource 0.  Of a
                         token, the key's address has to approve the bridge for
                         MOST.  No other program may use the key
  --max-base-fee <WEI>   buy and collect nothing while a block's base fee is
                         higher: LEAST should cover some 400,000 gas at it
  --help / -h            print this text
  --version / -v         print the version
";

/// What the command line asks for.
#[derive(Debug, Eq, PartialEq)]
enum Command {
    Help,
    Version,
    Run(Box<Options>),
}

/// What to follow, and how.
#[derive(Debug, Eq, PartialEq)]
struct Options {
    l1_rpc: String,
    /// Empty for a buyer, which reads no blobs.
    l1_beacons: Vec<String>,
    blobs: Option<PathBuf>,
    blobs_listen: Option<SocketAddr>,
    inbox: [u8; 20],
    host_socket: PathBuf,
    key_file: Option<PathBuf>,
    task: Task,
}

/// What to do.
#[derive(Debug, Eq, PartialEq)]
enum Task {
    /// Keep the ledger's list a copy of L1's.
    Follow {
        promises: PathBuf,
        relay: bool,
        local_nodes: bool,
    },
    /// Judge the claims about its roots.
    Watch {
        claim: bool,
        private_rpc: Option<String>,
    },
    /// Buy withdrawals.
    Buy {
        terms: Vec<Terms>,
        max_base_fee: u64,
    },
}

/// Read what `--buy` says.
fn add_terms(buy: &mut Vec<Terms>, text: &str) -> Result<(), String> {
    let terms = Terms::parse(text).ok_or(format!("no terms: {text:?}"))?;
    if buy.iter().any(|other| other.resource == terms.resource) {
        return Err(format!("two terms for resource {}", terms.resource));
    }
    buy.push(terms);
    Ok(())
}

/// Read the command line, without the program's name.
fn parse(mut args: impl Iterator<Item = String>) -> Result<Command, String> {
    let (mut l1_rpc, mut l1_beacons, mut inbox) = (None, Vec::new(), None);
    let (mut blobs, mut blobs_listen) = (None, None);
    let (mut host_socket, mut promises, mut key_file) = (None, None, None);
    let mut private_rpc = None;
    let (mut buy, mut max_base_fee) = (Vec::new(), None);
    let (mut relay, mut local_nodes, mut watch, mut claim) = (false, false, false, false);
    while let Some(flag) = args.next() {
        let switch = match flag.as_str() {
            "--relay" => Some(&mut relay),
            "--allow-local-nodes" => Some(&mut local_nodes),
            "--watch" => Some(&mut watch),
            "--claim" => Some(&mut claim),
            _ => None,
        };
        if let Some(switch) = switch {
            *switch = true;
            continue;
        }
        let slot = match flag.as_str() {
            "--help" | "-h" => return Ok(Command::Help),
            "--version" | "-v" => return Ok(Command::Version),
            "--l1-rpc" => &mut l1_rpc,
            "--l1-beacon" => {
                l1_beacons.push(args.next().ok_or("--l1-beacon needs a value")?);
                continue;
            }
            "--blobs" => &mut blobs,
            "--blobs-listen" => &mut blobs_listen,
            "--inbox" => &mut inbox,
            "--host-socket" => &mut host_socket,
            "--promises" => &mut promises,
            "--key-file" => &mut key_file,
            "--private-rpc" => &mut private_rpc,
            "--max-base-fee" => &mut max_base_fee,
            "--buy" => {
                add_terms(&mut buy, &args.next().unwrap_or_default())?;
                continue;
            }
            _ => return Err(format!("unknown flag {flag}")),
        };
        *slot = Some(args.next().ok_or(format!("{flag} needs a value"))?);
    }
    let (Some(l1_rpc), Some(inbox), Some(host_socket)) = (l1_rpc, inbox, host_socket) else {
        return Err("--l1-rpc, --inbox and --host-socket are always needed".to_owned());
    };
    if l1_beacons.is_empty() == buy.is_empty() {
        return Err("--l1-beacon is needed, except for --buy".to_owned());
    }
    if blobs.is_none() && blobs_listen.is_some() || blobs.is_some() && !buy.is_empty() {
        return Err("--blobs-listen needs --blobs, which is not for --buy".to_owned());
    }
    if key_file.is_none() && (relay || claim || private_rpc.is_some()) {
        return Err("--relay, --claim and --private-rpc need --key-file".to_owned());
    }
    let max_base_fee = max_base_fee.map(|fee| fee.parse());
    let task = match (watch, promises) {
        (false, None) if !buy.is_empty() => {
            let (Some(Ok(max_base_fee)), Some(_)) = (max_base_fee, &key_file) else {
                return Err("--buy needs --max-base-fee, in wei, and --key-file".to_owned());
            };
            if relay || local_nodes || claim || private_rpc.is_some() {
                return Err("only --max-base-fee and --key-file go with --buy".to_owned());
            }
            Task::Buy {
                terms: buy,
                max_base_fee,
            }
        }
        _ if !buy.is_empty() || max_base_fee.is_some() => {
            return Err("--buy is a task of its own, and --max-base-fee is for it".to_owned())
        }
        (true, None) if !relay && !local_nodes => Task::Watch { claim, private_rpc },
        (true, _) => {
            return Err(
                "--promises, --relay and --allow-local-nodes are not for --watch".to_owned(),
            )
        }
        (false, Some(promises)) if !claim && private_rpc.is_none() => Task::Follow {
            promises: promises.into(),
            relay,
            local_nodes,
        },
        (false, Some(_)) => return Err("--claim and --private-rpc need --watch".to_owned()),
        (false, None) => return Err("without --watch, --promises is needed".to_owned()),
    };
    Ok(Command::Run(Box::new(Options {
        l1_rpc,
        l1_beacons,
        blobs: blobs.map(PathBuf::from),
        blobs_listen: blobs_listen
            .map(|at| at.parse().map_err(|_| format!("not an address: {at}")))
            .transpose()?,
        inbox: read_address(&inbox).ok_or(format!("not an address: {inbox}"))?,
        host_socket: host_socket.into(),
        key_file: key_file.map(PathBuf::from),
        task,
    })))
}

/// The key in a file that only its owner can read.
#[cfg(unix)]
fn read_key(path: &Path) -> Result<ActionKey, String> {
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
        .and_then(|bytes| ActionKey::from_private_bytes(&bytes).ok())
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
        Command::Run(options) => {
            if let Err(e) = knomosis_cli_common::logging::init(tracing::Level::INFO) {
                eprintln!("knomosis-l1: no logging: {e}");
                OperatorExitCode::GeneralFailure.terminate()
            }
            run(*options).terminate()
        }
    }
}

/// Do what is asked for; return only if that cannot start.
#[cfg(unix)]
fn run(options: Options) -> OperatorExitCode {
    use knomosis_l1::buyer::Buyer;
    use knomosis_l1::follower::POLL;
    use knomosis_l1::inbox::Inbox;
    use knomosis_l1::rpc::Rpc;

    let key = match options.key_file.as_deref().map(read_key).transpose() {
        Ok(key) => key,
        Err(e) => {
            tracing::error!(error = %e, "cannot read the key");
            return OperatorExitCode::OperatorAction;
        }
    };
    let inbox = Rpc::new(&options.l1_rpc).and_then(|rpc| Inbox::open(rpc, options.inbox));
    let inbox = match inbox {
        Ok(inbox) => inbox,
        Err(e) => return refused(&e),
    };
    let socket = &options.host_socket;
    let blobs = match open_blobs(&options) {
        Ok(blobs) => blobs,
        Err(code) => return code,
    };
    match options.task {
        Task::Follow {
            promises,
            relay,
            local_nodes,
        } => run_follower(inbox, blobs, socket, key, promises, relay, local_nodes),
        Task::Watch { claim, private_rpc } => {
            run_watcher(inbox, blobs, socket, key, claim, private_rpc.as_deref())
        }
        Task::Buy {
            terms,
            max_base_fee,
        } => match key.map(|key| Buyer::new(inbox, key, terms, max_base_fee)) {
            Some(Ok(buyer)) => buyer.buy(socket, POLL),
            Some(Err(e)) => refused(&e),
            None => OperatorExitCode::OperatorAction,
        },
    }
}

/// L1 does not answer, or not as it should.
#[cfg(unix)]
fn refused(e: &knomosis_l1::rpc::L1Error) -> OperatorExitCode {
    use knomosis_l1::rpc::L1Error;

    tracing::error!(error = %e, "cannot open the inbox");
    match e {
        L1Error::Io(_) | L1Error::Http(_) => OperatorExitCode::Transient,
        _ => OperatorExitCode::OperatorAction,
    }
}

/// Where blobs are read, kept and given away.
#[cfg(unix)]
fn open_blobs(options: &Options) -> Result<knomosis_l1::blobs::Blobs, OperatorExitCode> {
    use knomosis_l1::blobs::{Archive, Blobs};

    let failed = |e: std::io::Error| {
        tracing::error!(error = %e, "cannot keep or serve blobs");
        OperatorExitCode::OperatorAction
    };
    let archive = options.blobs.clone().map(Archive::open);
    let archive = archive.transpose().map_err(failed)?;
    if let (Some(archive), Some(at)) = (&archive, options.blobs_listen) {
        archive
            .clone()
            .serve(std::net::TcpListener::bind(at).map_err(failed)?);
    }
    Blobs::new(&options.l1_beacons, archive).map_err(|e| refused(&e))
}

/// Follow L1.
#[cfg(unix)]
fn run_follower(
    inbox: knomosis_l1::inbox::Inbox,
    blobs: knomosis_l1::blobs::Blobs,
    socket: &Path,
    key: Option<ActionKey>,
    promises: PathBuf,
    relay: bool,
    local_nodes: bool,
) -> OperatorExitCode {
    use knomosis_l1::follower::{follow, Source, POLL};
    use knomosis_l1::poster::Poster;
    use knomosis_l1::promises::Store;

    let promises = match Store::open(promises) {
        Ok(promises) => promises,
        Err(e) => {
            tracing::error!(error = %e, "cannot keep promises");
            return OperatorExitCode::OperatorAction;
        }
    };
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
        blobs,
        promises,
        local_nodes,
    };
    let poster = key.map(Poster::new);
    let poster = poster.map(|poster| if relay { poster.relaying() } else { poster });
    follow(&source, socket, POLL, poster)
}

/// Watch the claims.
#[cfg(unix)]
fn run_watcher(
    inbox: knomosis_l1::inbox::Inbox,
    blobs: knomosis_l1::blobs::Blobs,
    socket: &Path,
    key: Option<ActionKey>,
    claim: bool,
    private_rpc: Option<&str>,
) -> OperatorExitCode {
    use knomosis_l1::follower::POLL;
    use knomosis_l1::rpc::Rpc;
    use knomosis_l1::watcher::Watcher;

    let private = match private_rpc.map(Rpc::new).transpose() {
        Ok(private) => private,
        Err(e) => return refused(&e),
    };
    let mut watcher = match Watcher::new(inbox, blobs) {
        Ok(watcher) => watcher,
        Err(e) => return refused(&e),
    };
    if let Some(key) = key {
        watcher = watcher.acting(key, private, claim);
    }
    watcher.watch(socket, POLL)
}

/// The host's socket is a Unix one.
#[cfg(not(unix))]
fn run(_: Options) -> OperatorExitCode {
    eprintln!("knomosis-l1 needs a Unix system");
    OperatorExitCode::GeneralFailure
}

#[cfg(test)]
mod tests {
    use super::{parse, Command, Options, Task, Terms};

    fn parsed(line: &str) -> Result<Command, String> {
        parse(line.split_whitespace().map(str::to_owned))
    }

    /// What all tasks share, and a line for each task.
    fn lines() -> [String; 4] {
        let address = "0x".to_owned() + &"ab".repeat(20);
        let shared =
            format!("--l1-rpc http://a --l1-beacon http://b --inbox {address} --host-socket /s");
        let follow = format!("{shared} --promises /p");
        let watch = format!("{shared} --watch");
        let buy = format!(
            "{} --buy 0:{}:5:1000 --buy 1:9:0:0 --max-base-fee 7 --key-file /k",
            shared.replace(" --l1-beacon http://b", ""),
            1_u128 << 70
        );
        [shared, follow, watch, buy]
    }

    /// Each task has its own flags, and the address has 20 bytes.
    #[test]
    fn command_lines() {
        let [_, follow, watch, buy] = lines();
        let following = |relay, local_nodes| Task::Follow {
            promises: "/p".into(),
            relay,
            local_nodes,
        };
        let watching = |claim, private: Option<&str>| Task::Watch {
            claim,
            private_rpc: private.map(str::to_owned),
        };
        let buying = Task::Buy {
            terms: [(0, 1 << 70, 5, 1000), (1, 9, 0, 0)]
                .map(|(resource, most, least, millionths)| Terms {
                    resource,
                    most,
                    least,
                    millionths,
                })
                .to_vec(),
            max_base_fee: 7,
        };
        for (line, more, key_file, task) in [
            (&follow, "", None, following(false, false)),
            (
                &follow,
                "--relay --key-file /k",
                Some("/k"),
                following(true, false),
            ),
            (
                &follow,
                "--allow-local-nodes --key-file /k",
                Some("/k"),
                following(false, true),
            ),
            (&watch, "", None, watching(false, None)),
            (&watch, "--key-file /k", Some("/k"), watching(false, None)),
            (
                &watch,
                "--claim --private-rpc http://c --key-file /k",
                Some("/k"),
                watching(true, Some("http://c")),
            ),
            (&buy, "", Some("/k"), buying),
        ] {
            assert_eq!(
                parsed(&format!("{line} {more}")).unwrap(),
                Command::Run(Box::new(Options {
                    l1_rpc: "http://a".to_owned(),
                    l1_beacons: if *line == buy {
                        Vec::new()
                    } else {
                        vec!["http://b".to_owned()]
                    },
                    blobs: None,
                    blobs_listen: None,
                    inbox: [0xab; 20],
                    host_socket: "/s".into(),
                    key_file: key_file.map(Into::into),
                    task,
                })),
                "{more}"
            );
        }
        assert_eq!(parsed("-h"), Ok(Command::Help));
        assert_eq!(parsed("--version"), Ok(Command::Version));
    }

    /// Flags that do not go together, lack a value or have a bad one.
    #[test]
    fn bad_command_lines() {
        let [shared, follow, watch, buy] = lines();
        for bad in [
            "",
            &shared,
            &follow.replace(&"ab".repeat(20), "ab"),
            &follow.replace("--l1-beacon http://b", ""),
            &format!("{follow} --host-socket"),
            &format!("{follow} --relay"),
            &format!("{follow} --claim --key-file /k"),
            &format!("{follow} --watch"),
            &format!("{follow} --state-file /x"),
            &format!("{watch} --claim"),
            &format!("{watch} --private-rpc http://c"),
            &format!("{watch} --relay --key-file /k"),
            &format!("{watch} --max-base-fee 7"),
            &buy.replace(" --key-file /k", ""),
            &buy.replace(" --max-base-fee 7", ""),
            &buy.replace("fee 7", "fee x"),
            &buy.replace("1:9:0:0", "0:9:0:0"),
            &buy.replace("1:9:0:0", "1:9:0"),
            &buy.replace("1:9:0:0", "1:9:0:0:0"),
            &buy.replace("1:9:0:0", "1:9:0:-1"),
            &format!("{buy} --l1-beacon http://b"),
            &format!("{buy} --blobs /b"),
            &format!("{follow} --l1-beacon"),
            &format!("{follow} --blobs-listen 127.0.0.1:9"),
            &format!("{follow} --blobs /b --blobs-listen here"),
            &format!("{buy} --watch"),
            &format!("{buy} --claim"),
            &format!("{buy} --promises /p"),
            &format!("{buy} --buy"),
        ] {
            assert!(parsed(bad).is_err(), "{bad}");
        }
    }

    /// Blobs come from one server or more, and are kept and served if asked.
    #[test]
    fn where_blobs_come_from() {
        let [_, _, watch, _] = lines();
        let archive = Some("/b".into());
        for (more, servers, blobs, blobs_listen) in [
            (
                "--l1-beacon http://d",
                &["http://b", "http://d"][..],
                None,
                None,
            ),
            ("--blobs /b", &["http://b"], archive.clone(), None),
            (
                "--blobs /b --blobs-listen 127.0.0.1:9",
                &["http://b"],
                archive,
                Some("127.0.0.1:9".parse().unwrap()),
            ),
        ] {
            let Command::Run(options) = parsed(&format!("{watch} {more}")).unwrap() else {
                panic!("{more}");
            };
            assert_eq!(options.l1_beacons, servers);
            assert_eq!((options.blobs, options.blobs_listen), (blobs, blobs_listen));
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
